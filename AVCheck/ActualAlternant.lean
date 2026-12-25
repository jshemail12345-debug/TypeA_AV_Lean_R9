import AVCheck.Small
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Module.LinearMap.End

/-!
An explicit tensor-coordinate realization of Section 3.  A basis tensor
in (A^n)^⊗m is indexed by a function Fin m → Fin n.  Simultaneous action
of matrices on the tensor factors is represented by the finite matrix
whose coefficients are products of ordinary matrix entries.  All
identities below use this actual action rather than an abstract
annihilator hypothesis.
-/
namespace AVCheck.ActualAlternant

open scoped BigOperators Matrix Polynomial
open Finset
noncomputable section

section Tensor

variable {A : Type*} [CommRing A]

abbrev TensorCoord (A : Type*) (m n : ℕ) := (Fin m → Fin n) → A

/-- Matrix on the actual tensor-coordinate basis, for one ordinary
matrix on each factor. -/
def tensorMatrix {m n : ℕ} (X : Fin m → Matrix (Fin n) (Fin n) A) :
    Matrix (Fin m → Fin n) (Fin m → Fin n) A :=
  Matrix.of fun i j => ∏ a : Fin m, X a (i a) (j a)

def tensorAct {m n : ℕ} (X : Fin m → Matrix (Fin n) (Fin n) A)
    (v : TensorCoord A m n) : TensorCoord A m n :=
  tensorMatrix X *ᵥ v

theorem tensorAct_apply {m n : ℕ} (X : Fin m → Matrix (Fin n) (Fin n) A)
    (v : TensorCoord A m n) (i : Fin m → Fin n) :
    tensorAct X v i = ∑ j : Fin m → Fin n, (∏ a, X a (i a) (j a)) * v j := rfl

/-- The simultaneous actual matrix action respects composition of
ordinary matrices in every tensor factor. -/
theorem tensorMatrix_mul {m n : ℕ}
    (X Y : Fin m → Matrix (Fin n) (Fin n) A) :
    tensorMatrix X * tensorMatrix Y = tensorMatrix (fun a => X a * Y a) := by
  classical
  ext i j
  change (∑ k : Fin m → Fin n, (∏ a, X a (i a) (k a)) *
    (∏ a, Y a (k a) (j a))) =
    ∏ a, ∑ k : Fin n, X a (i a) k * Y a k (j a)
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro k hk
  exact (Finset.prod_mul_distrib).symm

theorem tensorMatrix_one (m n : ℕ) :
    tensorMatrix (fun _ : Fin m => (1 : Matrix (Fin n) (Fin n) A)) = 1 := by
  classical
  ext i j
  by_cases he : i = j
  · subst j
    simp [tensorMatrix]
  · have hm : ∃ a : Fin m, i a ≠ j a := by
      by_contra! h
      exact he (funext h)
    obtain ⟨a, ha⟩ := hm
    change (∏ b : Fin m, (1 : Matrix (Fin n) (Fin n) A) (i b) (j b)) = _
    rw [Matrix.one_apply_ne he]
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    exact Matrix.one_apply_ne ha

theorem tensorAct_mul {m n : ℕ}
    (X Y : Fin m → Matrix (Fin n) (Fin n) A)
    (v : TensorCoord A m n) :
    tensorAct X (tensorAct Y v) = tensorAct (fun a => X a * Y a) v := by
  unfold tensorAct
  rw [Matrix.mulVec_mulVec, tensorMatrix_mul]

theorem tensorAct_one {m n : ℕ} (v : TensorCoord A m n) :
    tensorAct (fun _ => (1 : Matrix (Fin n) (Fin n) A)) v = v := by
  rw [tensorAct, tensorMatrix_one, Matrix.one_mulVec]

/-- Ordinary matrix X acting in just one slot. -/
def slotFamily {m n : ℕ} (a : Fin m) (X : Matrix (Fin n) (Fin n) A) :
    Fin m → Matrix (Fin n) (Fin n) A :=
  fun b => if b = a then X else 1

/-- Distinct slot operators commute on the actual tensor space. -/
theorem slotMatrix_commute {m n : ℕ} (a b : Fin m) (hab : a ≠ b)
    (X Y : Matrix (Fin n) (Fin n) A) :
    Commute (tensorMatrix (slotFamily a X)) (tensorMatrix (slotFamily b Y)) := by
  change tensorMatrix (slotFamily a X) * tensorMatrix (slotFamily b Y) =
    tensorMatrix (slotFamily b Y) * tensorMatrix (slotFamily a X)
  rw [tensorMatrix_mul, tensorMatrix_mul]
  apply congrArg tensorMatrix
  funext i
  by_cases ha : i = a
  · subst i
    simp [slotFamily, hab]
  · by_cases hb : i = b
    · subst i
      simp [slotFamily, Ne.symm hab]
    · simp [slotFamily, ha, hb]

/-- Actual permutation sign cast to the coefficient ring. -/
def signScalar {n : ℕ} (s : Equiv.Perm (Fin n)) : A :=
  ((↑(Equiv.Perm.sign s) : ℤ) : A)

/-- Alternating tensor, evaluated in the multilinear tensor basis. -/
def alternant (n : ℕ) : TensorCoord A n n :=
  fun i => ∑ s : Equiv.Perm (Fin n),
    if i = (s : Fin n → Fin n) then signScalar s else 0

theorem alternant_perm {n : ℕ} (s : Equiv.Perm (Fin n)) :
    alternant n (s : Fin n → Fin n) = (signScalar s : A) := by
  classical
  unfold alternant
  rw [Finset.sum_eq_single s]
  · simp
  · intro t ht hts
    rw [if_neg]
    intro he
    apply hts
    ext a
    exact congrArg Fin.val (congrFun he.symm a)
  · simp

theorem alternant_noninjective {n : ℕ} (i : Fin n → Fin n)
    (h : ¬ Function.Injective i) : (alternant n i : A) = 0 := by
  classical
  unfold alternant
  apply Finset.sum_eq_zero
  intro s hs
  rw [if_neg]
  intro he
  exact h (he ▸ s.injective)

/-- Evaluate an actual product of slot matrices on the alternating
tensor: only the permutation input coordinates contribute. -/
theorem tensorAct_alternant_expand {n : ℕ}
    (X : Fin n → Matrix (Fin n) (Fin n) A) (i : Fin n → Fin n) :
    tensorAct X (alternant n) i =
      ∑ s : Equiv.Perm (Fin n), (signScalar s : A) *
        ∏ a, X a (i a) (s a) := by
  classical
  rw [tensorAct_apply]
  simp only [alternant, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.sum_eq_single (s : Fin n → Fin n)]
  · simp [mul_comm]
  · intro j hj hne
    simp [hne]
  · simp

/-- For a common factor matrix X, the coordinate is exactly a
determinant with the rows indexed by the output multi-index. -/
theorem tensorAct_alternant_det {n : ℕ} (X : Matrix (Fin n) (Fin n) A)
    (i : Fin n → Fin n) :
    tensorAct (fun _ => X) (alternant n) i = (X.submatrix i id).det := by
  rw [tensorAct_alternant_expand, ← Matrix.det_transpose, Matrix.det_apply']
  rfl

/-- Determinant action on the actual alternant line.  The case of
repeated rows is treated in the genuine determinant, not assumed. -/
theorem tensorAct_alternant_line {n : ℕ} (X : Matrix (Fin n) (Fin n) A) :
    tensorAct (fun _ => X) (alternant n) = X.det • (alternant n : TensorCoord A n n) := by
  classical
  funext i
  rw [tensorAct_alternant_det]
  change (X.submatrix i id).det = X.det * alternant n i
  by_cases hi : Function.Injective i
  · have hs := Finite.injective_iff_bijective.mp hi
    let s := Equiv.ofBijective i hs
    change (X.submatrix s id).det = X.det * alternant n (s : Fin n → Fin n)
    rw [Matrix.det_permute, alternant_perm, mul_comm]
    rfl
  · simp only [Function.Injective, not_forall, _root_.not_imp] at hi
    obtain ⟨a,b,hab,hne⟩ := hi
    have hrow : (X.submatrix i id) a = (X.submatrix i id) b := by
      funext j
      simp [hab]
    rw [Matrix.det_zero_of_row_eq hne hrow]
    have han : ¬ Function.Injective i := by
      intro hinj
      exact hne (hinj hab)
    rw [alternant_noninjective i han, mul_zero]

/-- Exact determinant for the triangular Jordan basis of an eigenvalue
block.  Here z may be a scalar or the actual polynomial indeterminate,
and no nilpotence exponent is needed for the characteristic identity. -/
theorem characteristic_constdiag_upper {n : ℕ}
    (X : Matrix (Fin n) (Fin n) A) (u z : A)
    (diag : ∀ i, X i i = u)
    (upper : ∀ i j, j < i → X i j = 0) :
    ((1 : Matrix (Fin n) (Fin n) A) - z • X).det = (1-z*u)^n := by
  rw [Matrix.det_of_upperTriangular]
  · have hd : ∀ i : Fin n, ((1 : Matrix (Fin n) (Fin n) A) - z • X) i i = 1-z*u := by
      intro i
      simp [diag]
    simp [hd]
  · intro i j h
    change j < i at h
    have hn : i ≠ j := Ne.symm (ne_of_lt h)
    simp [Matrix.one_apply_ne hn, upper i j h]

/-- Literal block product of (1-zX) in every tensor slot acts by
(1-zu)^n on the explicit alternant. -/
theorem characteristic_alternant_line {n : ℕ}
    (X : Matrix (Fin n) (Fin n) A) (u z : A)
    (diag : ∀ i, X i i = u)
    (upper : ∀ i j, j < i → X i j = 0) :
    tensorAct (fun _ => (1 : Matrix (Fin n) (Fin n) A) - z • X) (alternant n) =
      (1-z*u)^n • (alternant n : TensorCoord A n n) := by
  rw [tensorAct_alternant_line, characteristic_constdiag_upper X u z diag upper]


/-- The actual simultaneous matrix is the ordered product of the
individual slot matrices. Reordering is safe by slotMatrix_commute. -/
theorem slotProduct_eq {m n : ℕ}
    (X : Fin m → Matrix (Fin n) (Fin n) A)
    (L : List (Fin m)) (hn : L.Nodup) :
    (L.map fun a => tensorMatrix (slotFamily a (X a))).prod =
      tensorMatrix (fun a => if a ∈ L then X a else 1) := by
  classical
  induction L with
  | nil => simpa using (tensorMatrix_one (A := A) m n).symm
  | cons a L IH =>
    obtain ⟨hnot,hL⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, List.prod_cons, IH hL, tensorMatrix_mul]
    apply congrArg tensorMatrix
    funext b
    by_cases h : b = a
    · subst b
      simp [slotFamily, hnot]
    · simp [slotFamily, h]

theorem tensorSlot_pow {m n : ℕ} (a : Fin m)
    (X : Matrix (Fin n) (Fin n) A) (k : ℕ) :
    tensorMatrix (slotFamily a X)^k = tensorMatrix (slotFamily a (X^k)) := by
  classical
  induction k with
  | zero =>
    change (1 : Matrix (Fin m → Fin n) (Fin m → Fin n) A) = tensorMatrix _
    have he : slotFamily a (X^0) = fun _ => 1 := by
      funext i
      simp [slotFamily]
    rw [he, tensorMatrix_one]
  | succ k IH =>
    rw [pow_succ, IH, tensorMatrix_mul]
    apply congrArg tensorMatrix
    funext b
    by_cases he : b=a
    · subst b
      simp [slotFamily, pow_succ]
    · simp [slotFamily, he]

/-- Actual diagonal action is diagonal on the tensor coordinate
space, with eigenvalue the product of the chosen slot eigenvalues. -/
theorem tensorMatrix_diagonal {m n : ℕ} (d : Fin m → Fin n → A) :
    tensorMatrix (fun a => Matrix.diagonal (d a)) =
      Matrix.diagonal (fun i => ∏ a, d a (i a)) := by
  classical
  ext i j
  by_cases he : i=j
  · subst j
    simp [tensorMatrix]
  · rw [Matrix.diagonal_apply_ne _ he]
    obtain ⟨a,ha⟩ : ∃ a : Fin m, i a ≠ j a := by
      by_contra! h
      exact he (funext h)
    change (∏ b : Fin m, Matrix.diagonal (d b) (i b) (j b)) = 0
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    exact Matrix.diagonal_apply_ne _ ha


/-- Diagonal projection onto a specified basis subset in each slot. -/
def slotMask {n : ℕ} (S : Finset (Fin n)) : Matrix (Fin n) (Fin n) A :=
  Matrix.diagonal fun i => if i ∈ S then 1 else 0

def assignmentProjection {m n : ℕ} (S : Fin m → Finset (Fin n))
    (v : TensorCoord A m n) : TensorCoord A m n :=
  tensorAct (fun a => slotMask (S a)) v

/-- The actual projection has exactly the expected coordinate support. -/
theorem assignmentProjection_apply {m n : ℕ} (S : Fin m → Finset (Fin n))
    (v : TensorCoord A m n) (i : Fin m → Fin n) :
    assignmentProjection S v i = if ∀ a, i a ∈ S a then v i else 0 := by
  classical
  unfold assignmentProjection tensorAct slotMask
  rw [tensorMatrix_diagonal, Matrix.mulVec_diagonal]
  by_cases h : ∀ a, i a ∈ S a
  · simp [h]
  · rw [if_neg h]
    obtain ⟨a,ha⟩ : ∃ a, i a ∉ S a := by push_neg at h; exact h
    have hz : (∏ a : Fin m, if i a ∈ S a then (1:A) else 0) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ a)
      exact if_neg ha
    rw [hz, zero_mul]

/-- The mask commutes with every ordinary matrix preserving its
selected basis subspace AND its complementary subspace. -/
theorem slotMask_commute {n : ℕ} (S : Finset (Fin n))
    (X : Matrix (Fin n) (Fin n) A)
    (preserves : ∀ i j, (i ∈ S ∧ j ∉ S) ∨ (j ∈ S ∧ i ∉ S) → X i j = 0) :
    slotMask S * X = X * slotMask S := by
  ext i j
  unfold slotMask
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · simp [hi,hj]
  · simp [hi,hj,preserves i j (Or.inl ⟨hi,hj⟩)]
  · simp [hi,hj,preserves i j (Or.inr ⟨hj,hi⟩)]
  · simp [hi,hj]

/-- Hence the projection onto an assignment of invariant chain
subspaces commutes with each simultaneous slot action. -/
theorem assignmentProjection_commute {m n : ℕ} (S : Fin m → Finset (Fin n))
    (X : Fin m → Matrix (Fin n) (Fin n) A)
    (preserves : ∀ a i j, (i ∈ S a ∧ j ∉ S a) ∨ (j ∈ S a ∧ i ∉ S a) → X a i j = 0)
    (v : TensorCoord A m n) :
    assignmentProjection S (tensorAct X v) =
      tensorAct X (assignmentProjection S v) := by
  unfold assignmentProjection
  rw [tensorAct_mul, tensorAct_mul]
  have he : (fun a => slotMask (S a) * X a) = (fun a => X a * slotMask (S a)) := by
    funext a
    exact slotMask_commute (S a) (X a) (preserves a)
  rw [he]

/-- Assign each tensor slot a prescribed chain label. -/
def assignedSlots {R : Type*} [DecidableEq R] {n : ℕ}
    (chain assign : Fin n → R) (a : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i => chain i = assign a

theorem assignedSlots_mem {R : Type*} [DecidableEq R] {n : ℕ}
    (chain assign : Fin n → R) (a i : Fin n) :
    i ∈ assignedSlots chain assign a ↔ chain i = assign a := by
  simp [assignedSlots]

/-- On the actual alternating tensor, an assignment projection
retains exactly the permutation coordinates compatible with the chain
labels. The retained coefficients are the original signs. -/
theorem assignmentProjection_alternant_perm {R : Type*} [DecidableEq R] {n : ℕ}
    (chain assign : Fin n → R) (s : Equiv.Perm (Fin n)) :
    assignmentProjection (assignedSlots chain assign) (alternant n) (s : Fin n → Fin n) =
      (if ∀ a, chain (s a) = assign a then signScalar s else 0 : A) := by
  rw [assignmentProjection_apply, alternant_perm]
  simp only [assignedSlots_mem]

/-- In particular an assignment with no compatible permutation has
zero actual projected alternant. -/
theorem assignmentProjection_zero_of_no_perm {R : Type*} [DecidableEq R] {n : ℕ}
    (chain assign : Fin n → R)
    (h : ¬ ∃ s : Equiv.Perm (Fin n), ∀ a, chain (s a) = assign a) :
    assignmentProjection (assignedSlots chain assign) (alternant n : TensorCoord A n n) = 0 := by
  classical
  funext i
  by_cases hinj : Function.Injective i
  · let s := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hinj)
    change assignmentProjection (assignedSlots chain assign) (alternant n)
      (s : Fin n → Fin n) = 0
    rw [assignmentProjection_alternant_perm, if_neg (fun hs => h ⟨s,hs⟩)]
  · rw [assignmentProjection_apply, alternant_noninjective i hinj]
    simp

/-- Compatible assignments have exactly the correct multiplicity of
every chain label, because the permutation preserves the sum of the
indicator of each label. -/
theorem assignment_label_counts {R : Type*} [DecidableEq R] {n : ℕ}
    (chain assign : Fin n → R) (s : Equiv.Perm (Fin n))
    (hs : ∀ a, chain (s a) = assign a) (r : R) :
    (∑ a : Fin n, if assign a = r then (1:ℕ) else 0) =
      ∑ i : Fin n, if chain i = r then 1 else 0 := by
  simp_rw [← hs]
  exact Equiv.sum_comp s (fun i : Fin n => if chain i = r then 1 else 0)

/-- The projection really is nonzero for a compatible permutation
over any nontrivial coefficient ring. -/
theorem assignmentProjection_nonzero_of_perm [Nontrivial A] {R : Type*} [DecidableEq R] {n : ℕ}
    (chain assign : Fin n → R) (s : Equiv.Perm (Fin n))
    (hs : ∀ a, chain (s a) = assign a) :
    assignmentProjection (assignedSlots chain assign) (alternant n : TensorCoord A n n) ≠ 0 := by
  intro h
  have hh := congrFun h (s : Fin n → Fin n)
  rw [assignmentProjection_alternant_perm, if_pos hs] at hh
  change (signScalar s : A) = 0 at hh
  rcases Int.units_eq_one_or (Equiv.Perm.sign s) with he | he <;>
    simp [signScalar, he] at hh


/-- With all slots listed once, the actual tensor product is the
literal ordered product of individual factor matrices. -/
theorem allSlots_product_eq {m n : ℕ}
    (X : Fin m → Matrix (Fin n) (Fin n) A) :
    ((List.finRange m).map fun a => tensorMatrix (slotFamily a (X a))).prod =
      tensorMatrix X := by
  rw [slotProduct_eq X _ (List.nodup_finRange m)]
  simp only [List.mem_finRange, if_true]

/-- Actual product of the operators 1-zX^(i) on the alternant line,
expressed as a product of matrices on the tensor-coordinate space. -/
theorem characteristic_slotProduct_line {n : ℕ}
    (X : Matrix (Fin n) (Fin n) A) (u z : A)
    (diag : ∀ i, X i i = u)
    (upper : ∀ i j, j < i → X i j = 0) :
    (((List.finRange n).map fun a => tensorMatrix
      (slotFamily a ((1 : Matrix (Fin n) (Fin n) A) - z • X))).prod) *ᵥ alternant n =
      (1-z*u)^n • (alternant n : TensorCoord A n n) := by
  rw [allSlots_product_eq]
  exact characteristic_alternant_line X u z diag upper

end Tensor


section ActualPolynomialAction

variable {A : Type*} [CommRing A]
variable {m n : ℕ}

def slotOperator (X : Fin m → Matrix (Fin n) (Fin n) A) (a : Fin m) :
    Matrix (Fin m → Fin n) (Fin m → Fin n) A :=
  tensorMatrix (slotFamily a (X a))

theorem slotOperator_pairwise (X : Fin m → Matrix (Fin n) (Fin n) A) (a b : Fin m) :
    Commute (slotOperator X a) (slotOperator X b) := by
  by_cases h : a=b
  · subst b
    exact Commute.refl _
  · exact slotMatrix_commute a b h (X a) (X b)

/-- Actual commutative subalgebra generated by the pairwise commuting
slot operators, inside the full ordinary matrix ring. -/
def slotAlgebra (X : Fin m → Matrix (Fin n) (Fin n) A) :
    Subalgebra A (Matrix (Fin m → Fin n) (Fin m → Fin n) A) :=
  Algebra.adjoin A (Set.range (slotOperator X))

theorem slotOperator_mem (X : Fin m → Matrix (Fin n) (Fin n) A) (a : Fin m) :
    slotOperator X a ∈ slotAlgebra X :=
  Algebra.subset_adjoin ⟨a,rfl⟩

theorem slotOperator_range_comm (X : Fin m → Matrix (Fin n) (Fin n) A) :
    ∀ a ∈ Set.range (slotOperator X), ∀ b ∈ Set.range (slotOperator X), a*b=b*a := by
  rintro a ⟨i,rfl⟩ b ⟨j,rfl⟩
  exact (slotOperator_pairwise X i j).eq

/-- Evaluate actual multivariate polynomials in the commuting slot
matrices in their genuine commutative generated subalgebra. -/
def slotEvalInternal (X : Fin m → Matrix (Fin n) (Fin n) A) :
    MvPolynomial (Fin m) A →ₐ[A] slotAlgebra X := by
  letI : CommRing (slotAlgebra X) :=
    Algebra.adjoinCommRingOfComm A (slotOperator_range_comm X)
  exact MvPolynomial.aeval (fun a => (⟨slotOperator X a, slotOperator_mem X a⟩ : slotAlgebra X))

def slotEval (X : Fin m → Matrix (Fin n) (Fin n) A) :
    MvPolynomial (Fin m) A →ₐ[A] Matrix (Fin m → Fin n) (Fin m → Fin n) A :=
  (slotAlgebra X).val.comp (slotEvalInternal X)

theorem slotEval_X (X : Fin m → Matrix (Fin n) (Fin n) A) (a : Fin m) :
    slotEval X (MvPolynomial.X a) = slotOperator X a := by
  letI : CommRing (slotAlgebra X) := Algebra.adjoinCommRingOfComm A (slotOperator_range_comm X)
  unfold slotEval slotEvalInternal
  rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
  rfl

theorem slotEval_mem (X : Fin m → Matrix (Fin n) (Fin n) A)
    (P : MvPolynomial (Fin m) A) : slotEval X P ∈ slotAlgebra X :=
  (slotEvalInternal X P).property

/-- The genuine polynomial module on tensor coordinates, obtained
from the matrix-evaluation homomorphism and the standard matrix to
linear-endomorphism algebra equivalence. -/
def slotModule (X : Fin m → Matrix (Fin n) (Fin n) A) :
    Module (MvPolynomial (Fin m) A) (TensorCoord A m n) :=
  Module.compHom _ (Matrix.toLinAlgEquiv'.toAlgHom.comp (slotEval X)).toRingHom

theorem slotModule_smul (X : Fin m → Matrix (Fin n) (Fin n) A)
    (P : MvPolynomial (Fin m) A) (v : TensorCoord A m n) :
    letI := slotModule X
    P • v = slotEval X P *ᵥ v := rfl

def actualAnnihilator (X : Fin m → Matrix (Fin n) (Fin n) A)
    (v : TensorCoord A m n) : Ideal (MvPolynomial (Fin m) A) :=
  letI := slotModule X
  AVCheck.Small.tensorAnnihilator v

theorem mem_actualAnnihilator (X : Fin m → Matrix (Fin n) (Fin n) A)
    (v : TensorCoord A m n) (P : MvPolynomial (Fin m) A) :
    P ∈ actualAnnihilator X v ↔ slotEval X P *ᵥ v = 0 := Iff.rfl

/-- The actual assignment projection commutes with all polynomial
operators, using the commuting-subalgebra construction and each
individual chain-preserving slot matrix. -/
theorem assignmentProjection_eval_commute (S : Fin m → Finset (Fin n))
    (X : Fin m → Matrix (Fin n) (Fin n) A)
    (preserves : ∀ a i j, (i ∈ S a ∧ j ∉ S a) ∨ (j ∈ S a ∧ i ∉ S a) → X a i j = 0)
    (P : MvPolynomial (Fin m) A) (v : TensorCoord A m n) :
    assignmentProjection S (slotEval X P *ᵥ v) =
      slotEval X P *ᵥ assignmentProjection S v := by
  have hcomm : Commute (tensorMatrix (fun a => slotMask (S a))) (slotEval X P) := by
    apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute (slotEval_mem X P)
    rintro b ⟨a,rfl⟩
    change tensorMatrix (fun a => slotMask (S a)) * tensorMatrix (slotFamily a (X a)) =
      tensorMatrix (slotFamily a (X a)) * tensorMatrix (fun a => slotMask (S a))
    rw [tensorMatrix_mul, tensorMatrix_mul]
    apply congrArg tensorMatrix
    funext b
    by_cases h : b=a
    · subst b
      simp only [slotFamily, if_pos rfl]
      exact slotMask_commute (S a) (X a) (preserves a)
    · simp [slotFamily, h]
  change tensorMatrix (fun a => slotMask (S a)) *ᵥ (slotEval X P *ᵥ v) =
    slotEval X P *ᵥ (tensorMatrix (fun a => slotMask (S a)) *ᵥ v)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcomm.eq]

/-- An annihilating polynomial on an alternating tensor remains
annihilating after projection to a preserving chain assignment. -/
theorem actualAnnihilator_projection (S : Fin m → Finset (Fin n))
    (X : Fin m → Matrix (Fin n) (Fin n) A)
    (preserves : ∀ a i j, (i ∈ S a ∧ j ∉ S a) ∨ (j ∈ S a ∧ i ∉ S a) → X a i j = 0)
    (v : TensorCoord A m n) :
    actualAnnihilator X v ≤ actualAnnihilator X (assignmentProjection S v) := by
  intro P h
  have hzero := (mem_actualAnnihilator X v P).mp h
  apply (mem_actualAnnihilator X (assignmentProjection S v) P).mpr
  rw [← assignmentProjection_eval_commute S X preserves, hzero]
  unfold assignmentProjection tensorAct
  exact Matrix.mulVec_zero _

end ActualPolynomialAction

section JordanChain

variable {A : Type*} [CommRing A]

/-- Matrix of the k-step lowering operation on the actual standard
Jordan-chain basis. -/
def shiftMatrix (n k : ℕ) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j => if j.val = i.val+k then 1 else 0

theorem shiftMatrix_zero (n : ℕ) : shiftMatrix (A := A) n 0 = 1 := by
  ext i j
  by_cases he : i = j
  · subst j
    simp [shiftMatrix]
  · have hv : j.val ≠ i.val := by
      intro e
      exact he (Fin.ext e.symm)
    simp [shiftMatrix, Matrix.one_apply_ne he, hv]

theorem shiftMatrix_mul (n k l : ℕ) :
    shiftMatrix (A := A) n k * shiftMatrix n l = shiftMatrix n (k+l) := by
  classical
  ext i j
  change (∑ a : Fin n, (if a.val = i.val+k then (1:A) else 0) *
      (if j.val = a.val+l then 1 else 0)) =
    (if j.val = i.val+(k+l) then 1 else 0)
  by_cases he : j.val = i.val+(k+l)
  · rw [if_pos he]
    let mid : Fin n := ⟨i.val+k, by have hj := j.isLt; omega⟩
    rw [Finset.sum_eq_single mid]
    · have hj : j.val = mid.val+l := by change j.val = i.val+k+l; omega
      simp [mid, hj, he, Nat.add_assoc]
    · intro a ha hne
      have hn : a.val ≠ i.val+k := by
        intro H
        apply hne
        exact Fin.ext H
      simp [hn]
    · simp
  · rw [if_neg he]
    apply Finset.sum_eq_zero
    intro a ha
    by_cases h : a.val = i.val+k
    · have h' : j.val ≠ a.val+l := by intro h'; omega
      rw [if_pos h, if_neg h', mul_zero]
    · simp [h]

/-- The kth power of the Jordan shift is exactly its k-step shift
matrix, so the following determinant expansion really uses powers
of the ordinary nilpotent Jordan matrix. -/
theorem jordan_power (n k : ℕ) :
    (shiftMatrix (A := A) n 1)^k = shiftMatrix n k := by
  induction k with
  | zero => simp [shiftMatrix_zero]
  | succ k IH => rw [pow_succ, IH, shiftMatrix_mul]

/-- The determinant of the array of commuting Jordan slot powers
acting on the explicit alternating tensor. The monomial in a
determinant term is the actual tensor product of the slot powers. -/
def chainDetAction {n : ℕ} (w : Fin n → Fin n) : ℤ :=
  ∑ t : Equiv.Perm (Fin n), (signScalar t : ℤ) *
    tensorAct (fun i => (shiftMatrix n 1 : Matrix (Fin n) (Fin n) ℤ)^(t i).val)
      (alternant n) w

/-- Match the true Jordan matrix-power determinant action against
the finite permutation-indexed expansion proved in Small.lean. -/
theorem chainDetAction_expansion {n : ℕ} (w : Fin n → Fin n) :
    chainDetAction w = AVCheck.Small.chainDetExpansion w := by
  classical
  unfold chainDetAction AVCheck.Small.chainDetExpansion
  simp_rw [tensorAct_alternant_expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro t ht
  simp_rw [jordan_power]
  by_cases h : ∀ i, (s i).val = (t i).val + (w i).val
  · have hone : (∏ i : Fin n, (shiftMatrix n (t i).val :
      Matrix (Fin n) (Fin n) ℤ) (w i) (s i)) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      change (if (s i).val = (w i).val+(t i).val then (1:ℤ) else 0) = 1
      rw [if_pos (by rw [Nat.add_comm]; exact h i)]
    rw [hone, if_pos h]
    simp [signScalar, mul_comm]
  · have hex : ∃ i, (s i).val ≠ (t i).val + (w i).val := by
      push_neg at h
      exact h
    obtain ⟨i,hi⟩ := hex
    have hz : (∏ i : Fin n, (shiftMatrix n (t i).val :
      Matrix (Fin n) (Fin n) ℤ) (w i) (s i)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      change (if (s i).val = (w i).val+(t i).val then (1:ℤ) else 0) = 0
      rw [if_neg (by rw [Nat.add_comm]; exact hi)]
    rw [hz, if_neg h]
    simp

theorem chainDetAction_full (l : ℕ) (w : Fin (l+1) → Fin (l+1)) :
    chainDetAction w = if ∀ i, w i = 0 then ((l+1).factorial : ℤ) else 0 := by
  rw [chainDetAction_expansion, AVCheck.Small.chainDetExpansion_eq]

theorem chainDetAction_nonzero (l : ℕ) :
    chainDetAction (fun _ : Fin (l+1) => (0 : Fin (l+1))) ≠ 0 := by
  rw [chainDetAction_expansion]
  exact AVCheck.Small.chainDetExpansion_nonzero l


end JordanChain

section PolynomialNormalization

variable {R : Type*} [CommRing R]

/-- Actual block characteristic polynomial identity on the explicit
polynomial-coefficient tensor space, with the true indeterminate z. -/
theorem polynomial_characteristic_line {p : ℕ}
    (X : Matrix (Fin p) (Fin p) R) (u : R)
    (diag : ∀ i, X i i = u) (upper : ∀ i j, j < i → X i j = 0) :
    tensorAct (fun _ => (1 : Matrix (Fin p) (Fin p) R[X]) -
      (Polynomial.X : R[X]) • (Polynomial.C.mapMatrix X)) (alternant p) =
      (1-Polynomial.X * Polynomial.C u)^p • (alternant p : TensorCoord R[X] p p) := by
  apply characteristic_alternant_line
  · intro i
    simp [RingHom.mapMatrix_apply, diag]
  · intro i j h
    simp [RingHom.mapMatrix_apply, upper i j h]

/-- Coefficients of the exact normalized eigenvalue block kernel
(1-u z)^q, which are the entries of H in the R1 blockGenerator. -/
theorem normalized_kernel_coeff (q j : ℕ) (u : R) (hj : j ≤ q) :
    ((1 - Polynomial.C u * Polynomial.X)^q).coeff j =
      (-u)^j * (Nat.choose q j : R) := by
  have heq : ((1 : R[X]) - Polynomial.C u * Polynomial.X) =
      Polynomial.C (-u) * Polynomial.X + 1 := by
    simp [sub_eq_add_neg, add_comm, neg_mul]
  rw [heq, add_pow, Polynomial.finset_sum_coeff]
  simp only [one_pow, mul_one, mul_pow, ← map_pow, ← Polynomial.C_eq_natCast,
    Polynomial.coeff_mul_C, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k hk hne
    simp [hne.symm]
  · exact fun h => False.elim (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

/-- Consequently the literal polynomial generator in the converse of
Proposition 3 normalizes to the qth shifted power. -/
theorem normalized_kernel_generator (q : ℕ) (u T : R) :
    AVCheck.Small.blockGenerator q
      (fun j => ((1 - Polynomial.C u * Polynomial.X)^q).coeff j) T =
      (T-u)^q := by
  apply AVCheck.Small.blockGenerator_normalized q _ u
  intro j hj
  exact normalized_kernel_coeff q j u hj

end PolynomialNormalization

end
end AVCheck.ActualAlternant
