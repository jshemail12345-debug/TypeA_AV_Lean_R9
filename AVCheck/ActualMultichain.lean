import AVCheck.ActualAlternant
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Vandermonde

/-!
The actual multi-chain tensor action in Section 3.  The ordered chain
basis is indexed by the dependent sum of its Jordan chains.  Chain
assignments are enforced by a coordinate projection, and the global
Vandermonde test is an explicit product of the determinant monomials
for all chains.  Matrix powers and signs are literal, not hypotheses.
-/
namespace AVCheck.ActualMultichain
open scoped BigOperators Matrix
open Finset
noncomputable section

variable {a : ℕ}

abbrev ChainIndex (l : Fin a → ℕ) := Σ r : Fin a, Fin (l r)
abbrev ChainPermFamily (l : Fin a → ℕ) := ∀ r : Fin a, Equiv.Perm (Fin (l r))

def fiberEquiv (l : Fin a → ℕ) (r : Fin a) :
    Fin (l r) ≃ {i : ChainIndex l // i.1 = r} where
  toFun j := ⟨⟨r,j⟩,rfl⟩
  invFun i := cast (congrArg (fun k => Fin (l k)) i.2) i.1.2
  left_inv j := rfl
  right_inv := by
    rintro ⟨⟨r',j⟩,h⟩
    change r'=r at h
    subst r'
    rfl

def globalPerm {l : Fin a → ℕ} (s : ChainPermFamily l) : Equiv.Perm (ChainIndex l) :=
  Equiv.sigmaCongrRight s

/-- The disjoint-chain permutations are genuine permutations and
preserve each chain label. -/
theorem globalPerm_label {l : Fin a → ℕ} (s : ChainPermFamily l) (i : ChainIndex l) :
    (globalPerm s i).1 = i.1 := rfl

theorem globalPerm_injective (l : Fin a → ℕ) :
    Function.Injective (globalPerm (l := l)) :=
  Equiv.Perm.sigmaCongrRightHom_injective

def restrictedFamily {l : Fin a → ℕ} (s : Equiv.Perm (ChainIndex l))
    (pres : ∀ i, (s i).1 = i.1) : ChainPermFamily l :=
  fun r => (fiberEquiv l r).symm.permCongr
    (s.subtypePerm (p := fun i => i.1 = r) (fun i => by change i.1=r ↔ (s i).1=r; rw [pres i]))

/-- Every global permutation preserving the chain labels is uniquely
a family of independent permutations of the chain bases. -/
theorem globalPerm_restrictedFamily {l : Fin a → ℕ} (s : Equiv.Perm (ChainIndex l))
    (pres : ∀ i, (s i).1 = i.1) :
    globalPerm (restrictedFamily s pres) = s := by
  apply Equiv.ext
  rintro ⟨r,j⟩
  change (fiberEquiv l r ((fiberEquiv l r).symm
    (s.subtypePerm (p := fun i => i.1 = r) (fun i => by change i.1=r ↔ (s i).1=r; rw [pres i])
      (fiberEquiv l r j)))).val = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem preserving_perm_iff {l : Fin a → ℕ} (s : Equiv.Perm (ChainIndex l)) :
    (∀ i, (s i).1 = i.1) ↔ ∃ t : ChainPermFamily l, globalPerm t = s := by
  constructor
  · intro h
    exact ⟨restrictedFamily s h, globalPerm_restrictedFamily s h⟩
  · rintro ⟨t,rfl⟩
    exact globalPerm_label t

def intSign {I : Type*} [Fintype I] [DecidableEq I] (s : Equiv.Perm I) : ℤ :=
  (↑(Equiv.Perm.sign s) : ℤ)

def permMatrix {I : Type*} [DecidableEq I] (s : Equiv.Perm I) : Matrix I I ℤ :=
  (1 : Matrix I I ℤ).submatrix s id

theorem permMatrix_det {I : Type*} [DecidableEq I] [Fintype I]
    (s : Equiv.Perm I) : (permMatrix s).det = intSign s := by
  rw [permMatrix, Matrix.det_permute, Matrix.det_one, mul_one]
  rfl

/-- Determinant of the genuinely dependent block diagonal matrix.  This
follows from the standard upper block-triangular determinant theorem
using the actual chain-label fibers, not from assuming a sign identity. -/
theorem dependent_block_det (l : Fin a → ℕ)
    (M : ∀ r : Fin a, Matrix (Fin (l r)) (Fin (l r)) ℤ) :
    (Matrix.blockDiagonal' M).det = ∏ r, (M r).det := by
  have htri : (Matrix.blockDiagonal' M).BlockTriangular
      (fun i : ChainIndex l => i.1) := by
    rintro ⟨r,i⟩ ⟨v,j⟩ h
    change v < r at h
    exact Matrix.blockDiagonal'_apply_ne M i j (ne_of_gt h)
  rw [htri.det_fintype]
  apply Finset.prod_congr rfl
  intro r hr
  rw [← Matrix.det_submatrix_equiv_self (fiberEquiv l r)]
  congr 1
  ext i j
  change Matrix.blockDiagonal' M ⟨r,i⟩ ⟨r,j⟩ = M r i j
  exact Matrix.blockDiagonal'_apply_eq _ _ _ _

theorem globalPerm_permMatrix {l : Fin a → ℕ} (s : ChainPermFamily l) :
    permMatrix (globalPerm s) = Matrix.blockDiagonal' (fun r => permMatrix (s r)) := by
  ext ⟨r,i⟩ ⟨v,j⟩
  by_cases h : r=v
  · subst v
    rw [Matrix.blockDiagonal'_apply_eq]
    change (1 : Matrix (ChainIndex l) (ChainIndex l) ℤ) ⟨r,s r i⟩ ⟨r,j⟩ =
      (1 : Matrix (Fin (l r)) (Fin (l r)) ℤ) (s r i) j
    simp [Matrix.one_apply]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
    change (1 : Matrix (ChainIndex l) (ChainIndex l) ℤ) ⟨r,s r i⟩ ⟨v,j⟩ = 0
    apply Matrix.one_apply_ne
    intro he
    exact h (congrArg Sigma.fst he)

/-- The sign of a chain-preserving permutation is the product of
the signs of its chain permutations. -/
theorem globalPerm_sign {l : Fin a → ℕ} (s : ChainPermFamily l) :
    intSign (globalPerm s) = ∏ r, intSign (s r) := by
  rw [← permMatrix_det, globalPerm_permMatrix, dependent_block_det]
  simp only [permMatrix_det]

theorem intSign_mul_self {I : Type*} [Fintype I] [DecidableEq I]
    (s : Equiv.Perm I) : intSign s * intSign s = 1 :=
  Int.isUnit_mul_self (Equiv.Perm.sign s).isUnit

theorem globalPerm_sign_prod_self {l : Fin a → ℕ} (s : ChainPermFamily l) :
    intSign (globalPerm s) * (∏ r, intSign (s r)) = 1 := by
  rw [← globalPerm_sign]
  exact intSign_mul_self _


section TensorCoordinates

variable (l : Fin a → ℕ)

abbrev MultiTensor := (ChainIndex l → ChainIndex l) → ℤ

/-- Literal simultaneous action of ordinary matrices on the tensor
whose slots and basis both use the dependent chain index. -/
def tensorMatrix (X : ChainIndex l → Matrix (ChainIndex l) (ChainIndex l) ℤ) :
    Matrix (ChainIndex l → ChainIndex l) (ChainIndex l → ChainIndex l) ℤ :=
  Matrix.of fun i j => ∏ k : ChainIndex l, X k (i k) (j k)

def tensorAct (X : ChainIndex l → Matrix (ChainIndex l) (ChainIndex l) ℤ)
    (v : MultiTensor l) : MultiTensor l :=
  tensorMatrix l X *ᵥ v

theorem tensorAct_apply (X : ChainIndex l → Matrix (ChainIndex l) (ChainIndex l) ℤ)
    (v : MultiTensor l) (w : ChainIndex l → ChainIndex l) :
    tensorAct l X v w = ∑ j : ChainIndex l → ChainIndex l,
      (∏ k, X k (w k) (j k)) * v j := rfl


/-- The dependent chain indexing still gives a genuine tensor matrix
representation, multiplicative in each matrix slot. -/
theorem tensorMatrix_mul (X Y : ChainIndex l → Matrix (ChainIndex l) (ChainIndex l) ℤ) :
    tensorMatrix l X * tensorMatrix l Y = tensorMatrix l (fun k => X k * Y k) := by
  classical
  ext i j
  change (∑ v : ChainIndex l → ChainIndex l, (∏ k, X k (i k) (v k)) *
    (∏ k, Y k (v k) (j k))) = ∏ k, ∑ v : ChainIndex l, X k (i k) v * Y k v (j k)
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro v hv
  exact (Finset.prod_mul_distrib).symm

theorem tensorMatrix_one :
    tensorMatrix l (fun _ => (1 : Matrix (ChainIndex l) (ChainIndex l) ℤ)) = 1 := by
  classical
  ext i j
  by_cases he : i=j
  · subst j
    simp [tensorMatrix]
  · have hm : ∃ k : ChainIndex l, i k ≠ j k := by
      by_contra! h
      exact he (funext h)
    obtain ⟨k,hk⟩ := hm
    change (∏ r : ChainIndex l, (1 : Matrix (ChainIndex l) (ChainIndex l) ℤ) (i r) (j r)) = _
    rw [Matrix.one_apply_ne he]
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    exact Matrix.one_apply_ne hk

def slotFamily (i : ChainIndex l) (X : Matrix (ChainIndex l) (ChainIndex l) ℤ) :
    ChainIndex l → Matrix (ChainIndex l) (ChainIndex l) ℤ :=
  fun k => if k=i then X else 1

def slotOperator (i : ChainIndex l) (X : Matrix (ChainIndex l) (ChainIndex l) ℤ) :=
  tensorMatrix l (slotFamily l i X)

theorem slotOperator_commute (i j : ChainIndex l)
    (X Y : Matrix (ChainIndex l) (ChainIndex l) ℤ) (h : i≠j) :
    Commute (slotOperator l i X) (slotOperator l j Y) := by
  change tensorMatrix l (slotFamily l i X) * tensorMatrix l (slotFamily l j Y) =
    tensorMatrix l (slotFamily l j Y) * tensorMatrix l (slotFamily l i X)
  rw [tensorMatrix_mul, tensorMatrix_mul]
  apply congrArg (tensorMatrix l)
  funext k
  by_cases hi : k=i
  · subst k
    simp [slotFamily,h]
  · by_cases hj : k=j
    · subst k; simp [slotFamily,Ne.symm h]
    · simp [slotFamily,hi,hj]

theorem slotOperator_pow (i : ChainIndex l)
    (X : Matrix (ChainIndex l) (ChainIndex l) ℤ) (d : ℕ) :
    slotOperator l i X ^ d = slotOperator l i (X^d) := by
  unfold slotOperator
  induction d with
  | zero =>
    rw [pow_zero]
    have he : slotFamily l i (X^0) = fun _ => 1 := by
      funext k; simp [slotFamily]
    rw [he,tensorMatrix_one]
  | succ d IH =>
    rw [pow_succ,IH,tensorMatrix_mul]
    apply congrArg (tensorMatrix l)
    funext k
    by_cases h : k=i
    · subst k; simp [slotFamily,pow_succ]
    · simp [slotFamily,h]

def alternant : MultiTensor l :=
  fun w => ∑ s : Equiv.Perm (ChainIndex l),
    if w = (s : ChainIndex l → ChainIndex l) then intSign s else 0

theorem alternant_perm (s : Equiv.Perm (ChainIndex l)) :
    alternant l (s : ChainIndex l → ChainIndex l) = intSign s := by
  classical
  unfold alternant
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ hne
    apply if_neg
    intro he
    apply hne
    apply Equiv.ext
    exact congrFun he.symm
  · simp

theorem alternant_noninjective (w : ChainIndex l → ChainIndex l)
    (h : ¬ Function.Injective w) : alternant l w = 0 := by
  classical
  unfold alternant
  apply Finset.sum_eq_zero
  intro s hs
  apply if_neg
  intro he
  exact h (he ▸ s.injective)

/-- Diagonal matrix projecting to one prescribed chain assignment of
the tensor slots. -/
def projectionMatrix (assign : ChainIndex l → Fin a) :
    Matrix (ChainIndex l → ChainIndex l) (ChainIndex l → ChainIndex l) ℤ :=
  Matrix.diagonal (fun w => if ∀ k, (w k).1 = assign k then 1 else 0)

def assignmentProjection (assign : ChainIndex l → Fin a)
    (v : MultiTensor l) : MultiTensor l :=
  projectionMatrix l assign *ᵥ v

theorem assignmentProjection_apply (assign : ChainIndex l → Fin a)
    (v : MultiTensor l) (w : ChainIndex l → ChainIndex l) :
    assignmentProjection l assign v w =
      if ∀ k, (w k).1 = assign k then v w else 0 := by
  classical
  rw [assignmentProjection, projectionMatrix, Matrix.mulVec_diagonal]
  split <;> simp [*]

def projectedAlternant : MultiTensor l :=
  assignmentProjection l (fun k => k.1) (alternant l)

/-- Actual projection of the global alternating tensor into the
canonical chain assignment. Only global permutations preserving
chain labels survive; the actual global sign decomposes into the
product of the local permutation signs. -/
theorem projectedAlternant_family (w : ChainIndex l → ChainIndex l) :
    projectedAlternant l w =
      ∑ s : ChainPermFamily l,
        if w = (globalPerm s : ChainIndex l → ChainIndex l) then
          ∏ r, intSign (s r) else 0 := by
  classical
  by_cases H : ∃ s : ChainPermFamily l, w = (globalPerm s : ChainIndex l → ChainIndex l)
  · obtain ⟨s,rfl⟩ := H
    rw [projectedAlternant, assignmentProjection_apply, if_pos (globalPerm_label s),
      alternant_perm, globalPerm_sign, Finset.sum_eq_single s]
    · simp
    · intro t ht hne
      apply if_neg
      intro he
      exact hne (globalPerm_injective l (Equiv.ext fun k => congrFun he.symm k))
    · simp
  · have rhs_zero : (∑ s : ChainPermFamily l,
        if w = (globalPerm s : ChainIndex l → ChainIndex l) then
          ∏ r, intSign (s r) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      apply if_neg
      exact fun h => H ⟨s,h⟩
    rw [rhs_zero, projectedAlternant, assignmentProjection_apply]
    by_cases hpres : ∀ k, (w k).1 = k.1
    · rw [if_pos hpres]
      apply alternant_noninjective
      intro hi
      let s := Equiv.ofBijective w (Finite.injective_iff_bijective.mp hi)
      obtain ⟨t,ht⟩ := (preserving_perm_iff s).mp hpres
      exact H ⟨t, congrArg (fun g : Equiv.Perm (ChainIndex l) => (g : ChainIndex l → ChainIndex l)) ht.symm⟩
    · exact if_neg hpres

/-- Coefficient formula for the true tensor action on the projected
alternating tensor. The chain-permutation sum is now an exact expansion
of an explicit matrix action. -/
theorem tensorAct_projectedAlternant_expand
    (X : ChainIndex l → Matrix (ChainIndex l) (ChainIndex l) ℤ)
    (w : ChainIndex l → ChainIndex l) :
    tensorAct l X (projectedAlternant l) w =
      ∑ s : ChainPermFamily l, (∏ r, intSign (s r)) *
        ∏ k, X k (w k) (globalPerm s k) := by
  classical
  rw [tensorAct_apply]
  simp_rw [projectedAlternant_family, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.sum_eq_single (globalPerm s : ChainIndex l → ChainIndex l)]
  · simp [mul_comm]
  · intro j hj hne
    simp [hne]
  · simp



/-- Reindex tensor slots using a genuine permutation. -/
def tupleRelabel (s : Equiv.Perm (ChainIndex l)) :
    (ChainIndex l → ChainIndex l) ≃ (ChainIndex l → ChainIndex l) where
  toFun w := fun k => w (s k)
  invFun w := fun k => w (s.symm k)
  left_inv w := by funext k; simp
  right_inv w := by funext k; simp

def relabel (s : Equiv.Perm (ChainIndex l)) (v : MultiTensor l) : MultiTensor l :=
  fun w => v (fun k => w (s.symm k))

theorem intSign_mul {I : Type*} [Fintype I] [DecidableEq I]
    (s t : Equiv.Perm I) :
    intSign (s*t) = intSign s * intSign t := by
  simp [intSign]

theorem intSign_inv {I : Type*} [Fintype I] [DecidableEq I]
    (s : Equiv.Perm I) : intSign s⁻¹ = intSign s := by
  simp [intSign]

/-- The relabelled alternating tensor differs from the original
one only by the sign of the slot permutation. -/
theorem alternant_relabel (s : Equiv.Perm (ChainIndex l))
    (w : ChainIndex l → ChainIndex l) :
    relabel l s (alternant l) w = intSign s * alternant l w := by
  classical
  by_cases hi : Function.Injective w
  · let t := Equiv.ofBijective w (Finite.injective_iff_bijective.mp hi)
    change alternant l ((t*s⁻¹ : Equiv.Perm (ChainIndex l)) : ChainIndex l → ChainIndex l) =
      intSign s * alternant l (t : ChainIndex l → ChainIndex l)
    rw [alternant_perm, alternant_perm, intSign_mul, intSign_inv, mul_comm]
  · have hn : ¬ Function.Injective (fun k => w (s.symm k)) := by
      intro h
      apply hi
      intro i j hij
      have E := h (a₁ := s i) (a₂ := s j) (by simpa using hij)
      exact s.injective E
    rw [relabel, alternant_noninjective l _ hn, alternant_noninjective l _ hi, mul_zero]

/-- Every compatible chain assignment is obtained from the canonical
assignment by the corresponding genuine slot permutation, with its
actual scalar sign. -/
theorem assignmentProjection_relabel (s : Equiv.Perm (ChainIndex l))
    (w : ChainIndex l → ChainIndex l) :
    assignmentProjection l (fun k => (s k).1) (alternant l) w =
      intSign s * relabel l s (projectedAlternant l) w := by
  classical
  have hc : (∀ k, (w k).1 = (s k).1) ↔ (∀ k, (w (s.symm k)).1 = k.1) := by
    constructor
    · intro h k; simpa using h (s.symm k)
    · intro h k; simpa using h (s k)
  rw [assignmentProjection_apply, relabel, projectedAlternant, assignmentProjection_apply]
  by_cases hpr : ∀ k, (w k).1 = (s k).1
  · rw [if_pos hpr, if_pos (hc.mp hpr)]
    have h := alternant_relabel l s w
    change alternant l (fun k => w (s.symm k)) = intSign s * alternant l w at h
    rw [h, ← mul_assoc, intSign_mul_self, one_mul]
  · rw [if_neg hpr, if_neg (fun h => hpr (hc.mpr h)), mul_zero]

/-- Tensor matrix action is exactly equivariant under reindexing the
slots (and their corresponding factor matrices) by a permutation. -/
theorem tensorAct_relabel (s : Equiv.Perm (ChainIndex l))
    (X : ChainIndex l → Matrix (ChainIndex l) (ChainIndex l) ℤ)
    (v : MultiTensor l) (w : ChainIndex l → ChainIndex l) :
    tensorAct l (fun k => X (s k)) (relabel l s v) w =
      relabel l s (tensorAct l X v) w := by
  classical
  rw [tensorAct_apply, relabel, tensorAct_apply]
  rw [← Equiv.sum_comp (tupleRelabel l s) (fun j =>
    (∏ k, X (s k) (w k) (j k)) * relabel l s v j)]
  apply Finset.sum_congr rfl
  intro j hj
  have hv : relabel l s v (tupleRelabel l s j) = v j := by
    unfold relabel
    congr 1
    funext k
    change j (s (s.symm k)) = _
    simp
  rw [hv]
  congr 1
  change (∏ k, X (s k) (w k) (j (s k))) =
    ∏ k, X k (w (s.symm k)) (j k)
  calc
    _ = ∏ k, X (s k) (w (s.symm (s k))) (j (s k)) := by simp
    _ = _ := Equiv.prod_comp s (fun k => X k (w (s.symm k)) (j k))

theorem tensorAct_scalar (X : ChainIndex l → Matrix (ChainIndex l) (ChainIndex l) ℤ)
    (v : MultiTensor l) (c : ℤ) (w : ChainIndex l → ChainIndex l) :
    tensorAct l X (fun j => c * v j) w = c * tensorAct l X v w := by
  rw [tensorAct_apply, tensorAct_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← mul_assoc, mul_comm (∏ k, X k (w k) (j k)) c, mul_assoc]

end TensorCoordinates

section MultiJordan

variable (l : Fin a → ℕ)

/-- Actual block diagonal matrix of the k-step lowering operations
on all Jordan chains. -/
def multiShift (k : ℕ) : Matrix (ChainIndex l) (ChainIndex l) ℤ :=
  Matrix.blockDiagonal' (fun r => ActualAlternant.shiftMatrix (l r) k)

theorem multiJordan_power (k : ℕ) :
    (multiShift l 1)^k = multiShift l k := by
  unfold multiShift
  rw [← Matrix.blockDiagonal'_pow]
  apply congrArg Matrix.blockDiagonal'
  funext r
  exact ActualAlternant.jordan_power (l r) k

def bottom (positive : ∀ r, 0 < l r) (i : ChainIndex l) : ChainIndex l :=
  ⟨i.1, ⟨0,positive i.1⟩⟩

/-- Actual matrix coefficient of a Jordan shift in the indicated
chain and slot, evaluated at the all-bottom tensor coordinate. -/
theorem bottom_entry (positive : ∀ r, 0 < l r) (s t : ChainPermFamily l)
    (k : ChainIndex l) :
    ((multiShift l 1)^((t k.1) k.2).val) (bottom l positive k) (globalPerm s k) =
      if ((s k.1) k.2).val = ((t k.1) k.2).val then 1 else 0 := by
  rcases k with ⟨r,i⟩
  rw [multiJordan_power, multiShift]
  change Matrix.blockDiagonal' (fun r' =>
    ActualAlternant.shiftMatrix (l r') ((t r i).val)) ⟨r,⟨0,positive r⟩⟩
      ⟨r,s r i⟩ = _
  rw [Matrix.blockDiagonal'_apply_eq]
  simp [ActualAlternant.shiftMatrix]

/-- The product of all actual matrix entries in a determinant term
is 1 exactly when its family of exponent permutations matches the
family of input basis permutations, and 0 otherwise. -/
theorem bottom_product (positive : ∀ r, 0 < l r) (s t : ChainPermFamily l) :
    (∏ k : ChainIndex l, ((multiShift l 1)^((t k.1) k.2).val)
      (bottom l positive k) (globalPerm s k)) = if s=t then 1 else 0 := by
  classical
  by_cases he : s=t
  · subst t
    rw [if_pos rfl]
    simp [bottom_entry]
  · rw [if_neg he]
    have hex : ∃ r : Fin a, s r ≠ t r := by
      by_contra! h
      exact he (funext h)
    obtain ⟨r,hr⟩ := hex
    have hy : ∃ i : Fin (l r), (s r i).val ≠ (t r i).val := by
      by_contra! H
      apply hr
      apply Equiv.ext
      intro i
      exact Fin.ext (H i)
    obtain ⟨i,hi⟩ := hy
    apply Finset.prod_eq_zero (Finset.mem_univ ⟨r,i⟩)
    rw [bottom_entry]
    exact if_neg hi

/-- Literal action of the product of the chain Vandermonde
determinant expansions. Its input is the actual alternating tensor
after projection to the canonical chain assignment. -/
def multiDetAction (w : ChainIndex l → ChainIndex l) : ℤ :=
  ∑ t : ChainPermFamily l, (∏ r, intSign (t r)) *
    tensorAct l (fun k => (multiShift l 1)^((t k.1) k.2).val)
      (projectedAlternant l) w

/-- All the chains contribute simultaneously: at the all-bottom
coordinate, the only contributing pairs of local permutation
families are identical, their signs cancel, and the answer is exactly
the product of the chain factorials. -/
theorem multiDetAction_bottom (positive : ∀ r, 0 < l r) :
    multiDetAction l (bottom l positive) = ∏ r, (Nat.factorial (l r) : ℤ) := by
  classical
  unfold multiDetAction
  simp_rw [tensorAct_projectedAlternant_expand, Finset.mul_sum, bottom_product]
  have h (t : ChainPermFamily l) :
      (∑ s : ChainPermFamily l, (∏ r, intSign (t r)) *
        ((∏ r, intSign (s r)) * (if s=t then 1 else 0))) = (1:ℤ) := by
    rw [Finset.sum_eq_single t]
    · simp only [if_pos, mul_one]
      rw [← globalPerm_sign t]
      exact intSign_mul_self _
    · intro s hs hne
      simp [hne]
    · simp
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [Fintype.card_pi, Nat.cast_prod]
  simp [Fintype.card_perm]

/-- The actual multi-chain Vandermonde action on the projected
alternant is nonzero, as required in the proof of the rank bounds. -/
theorem multiDetAction_nonzero (positive : ∀ r, 0 < l r) :
    multiDetAction l (bottom l positive) ≠ 0 := by
  rw [multiDetAction_bottom]
  apply Finset.prod_ne_zero_iff.mpr
  intro r hr
  exact_mod_cast Nat.factorial_ne_zero (l r)


/-- Actual product of chain determinant actions for an arbitrary
compatible chain assignment. The exponent at each slot uses the
corresponding chain index and basis position given by the slot
permutation. -/
def assignedDetAction (s : Equiv.Perm (ChainIndex l))
    (w : ChainIndex l → ChainIndex l) : ℤ :=
  ∑ t : ChainPermFamily l, (∏ r, intSign (t r)) *
    tensorAct l (fun k => (multiShift l 1)^((t (s k).1) (s k).2).val)
      (assignmentProjection l (fun k => (s k).1) (alternant l)) w

theorem assignedDetAction_relabel (s : Equiv.Perm (ChainIndex l))
    (w : ChainIndex l → ChainIndex l) :
    assignedDetAction l s w =
      intSign s * multiDetAction l (fun k => w (s.symm k)) := by
  unfold assignedDetAction multiDetAction
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have h : assignmentProjection l (fun k => (s k).1) (alternant l) =
      fun j => intSign s * relabel l s (projectedAlternant l) j :=
    funext (assignmentProjection_relabel l s)
  rw [h, tensorAct_scalar]
  rw [tensorAct_relabel l s
    (fun k => (multiShift l 1)^((t k.1) k.2).val) (projectedAlternant l) w]
  change (∏ r, intSign (t r)) * (intSign s * tensorAct l _ (projectedAlternant l) _) =
    intSign s * ((∏ r, intSign (t r)) * tensorAct l _ _ _)
  rw [← mul_assoc, mul_comm (∏ r, intSign (t r)) (intSign s), mul_assoc]

/-- The Vandermonde action on every compatible chain-assignment
projection is nonzero, with coefficient the assignment sign times
the product of the chain factorials. -/
theorem assignedDetAction_bottom (positive : ∀ r, 0 < l r)
    (s : Equiv.Perm (ChainIndex l)) :
    assignedDetAction l s (fun k => bottom l positive (s k)) =
      intSign s * ∏ r, (Nat.factorial (l r) : ℤ) := by
  rw [assignedDetAction_relabel]
  have h : (fun k => bottom l positive (s (s.symm k))) = bottom l positive := by
    funext k
    simp
  rw [h, multiDetAction_bottom]

theorem assignedDetAction_nonzero (positive : ∀ r, 0 < l r)
    (s : Equiv.Perm (ChainIndex l)) :
    assignedDetAction l s (fun k => bottom l positive (s k)) ≠ 0 := by
  rw [assignedDetAction_bottom]
  apply mul_ne_zero
  · intro H
    have h := intSign_mul_self s
    rw [H, zero_mul] at h
    cases h
  · apply Finset.prod_ne_zero_iff.mpr
    intro r hr
    exact_mod_cast Nat.factorial_ne_zero (l r)

end MultiJordan

section ActualVandermondePolynomial

variable (l : Fin a → ℕ)

/-- The actual Vandermonde difference product in the polynomial ring
of all tensor slots, restricted to differences between slots within
the same Jordan chain. -/
def chainVandermondePolynomial (r : Fin a) : MvPolynomial (ChainIndex l) ℤ :=
  ∏ i : Fin (l r), ∏ j ∈ Finset.Ioi i,
    (MvPolynomial.X ⟨r,j⟩ - MvPolynomial.X ⟨r,i⟩)

def globalVandermondePolynomial : MvPolynomial (ChainIndex l) ℤ :=
  ∏ r, chainVandermondePolynomial l r

/-- The standard Vandermonde determinant product identity, applied
to actual polynomial indeterminates, yields its exact expansion
in permutation-indexed monomials. -/
theorem chainVandermondePolynomial_expand (r : Fin a) :
    chainVandermondePolynomial l r =
      ∑ t : Equiv.Perm (Fin (l r)), MvPolynomial.C (intSign t) *
        ∏ k : Fin (l r), (MvPolynomial.X (⟨r,k⟩ : ChainIndex l))^(t k).val := by
  unfold chainVandermondePolynomial
  rw [← Matrix.det_vandermonde, ← Matrix.det_transpose, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro t ht
  simp [intSign, Matrix.vandermonde_apply]

theorem globalVandermondePolynomial_expand :
    globalVandermondePolynomial l =
      ∑ t : ChainPermFamily l, MvPolynomial.C (∏ r, intSign (t r)) *
        ∏ k : ChainIndex l, (MvPolynomial.X k)^((t k.1) k.2).val := by
  unfold globalVandermondePolynomial
  simp_rw [chainVandermondePolynomial_expand]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.prod_mul_distrib, map_prod]
  congr 1
  rw [← Finset.univ_sigma_univ, Finset.prod_sigma]

/-- Actual commuting slot-generator matrices for one ordinary
linear map in each slot, with the dependent chain coordinate index. -/
def polynomialSlot
    (X : ChainIndex l → Matrix (ChainIndex l) (ChainIndex l) ℤ)
    (i : ChainIndex l) : Matrix (ChainIndex l → ChainIndex l) (ChainIndex l → ChainIndex l) ℤ :=
  slotOperator l i (X i)

theorem polynomialSlot_pairwise
    (X : ChainIndex l → Matrix (ChainIndex l) (ChainIndex l) ℤ)
    (i j : ChainIndex l) : Commute (polynomialSlot l X i) (polynomialSlot l X j) := by
  by_cases h : i=j
  · subst j
    exact Commute.refl _
  · exact slotOperator_commute l i j (X i) (X j) h

def slotAlgebra (X : ChainIndex l → Matrix (ChainIndex l) (ChainIndex l) ℤ) :
    Subalgebra ℤ (Matrix (ChainIndex l → ChainIndex l) (ChainIndex l → ChainIndex l) ℤ) :=
  Algebra.adjoin ℤ (Set.range (polynomialSlot l X))

theorem polynomialSlot_mem (X : ChainIndex l → Matrix (ChainIndex l) (ChainIndex l) ℤ)
    (i : ChainIndex l) : polynomialSlot l X i ∈ slotAlgebra l X :=
  Algebra.subset_adjoin ⟨i,rfl⟩

theorem polynomialSlot_range_comm
    (X : ChainIndex l → Matrix (ChainIndex l) (ChainIndex l) ℤ) :
    ∀ x ∈ Set.range (polynomialSlot l X), ∀ y ∈ Set.range (polynomialSlot l X), x*y=y*x := by
  rintro x ⟨i,rfl⟩ y ⟨j,rfl⟩
  exact (polynomialSlot_pairwise l X i j).eq

def slotEvalInternal (X : ChainIndex l → Matrix (ChainIndex l) (ChainIndex l) ℤ) :
    MvPolynomial (ChainIndex l) ℤ →ₐ[ℤ] slotAlgebra l X := by
  letI : CommRing (slotAlgebra l X) :=
    Algebra.adjoinCommRingOfComm ℤ (polynomialSlot_range_comm l X)
  exact MvPolynomial.aeval (fun i =>
    (⟨polynomialSlot l X i, polynomialSlot_mem l X i⟩ : slotAlgebra l X))

def slotEval (X : ChainIndex l → Matrix (ChainIndex l) (ChainIndex l) ℤ) :
    MvPolynomial (ChainIndex l) ℤ →ₐ[ℤ]
      Matrix (ChainIndex l → ChainIndex l) (ChainIndex l → ChainIndex l) ℤ :=
  (slotAlgebra l X).val.comp (slotEvalInternal l X)

theorem slotEval_X (X : ChainIndex l → Matrix (ChainIndex l) (ChainIndex l) ℤ)
    (i : ChainIndex l) :
    slotEval l X (MvPolynomial.X i) = polynomialSlot l X i := by
  letI : CommRing (slotAlgebra l X) :=
    Algebra.adjoinCommRingOfComm ℤ (polynomialSlot_range_comm l X)
  unfold slotEval slotEvalInternal
  rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
  rfl

/-- Evaluate an actual monomial on the true tensor matrix, one power
per slot, by an induction covering every factor of the monomial. -/
theorem slotEval_monomial_on_subset
    (X : ChainIndex l → Matrix (ChainIndex l) (ChainIndex l) ℤ)
    (d : ChainIndex l → ℕ) (S : Finset (ChainIndex l)) :
    slotEval l X (∏ i ∈ S, (MvPolynomial.X i)^d i) =
      tensorMatrix l (fun i => if i ∈ S then X i ^ d i else 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [tensorMatrix_one]
  | @insert i S hS IH =>
    rw [Finset.prod_insert hS, map_mul, map_pow, slotEval_X, IH]
    change slotOperator l i (X i)^d i * tensorMatrix l _ = _
    rw [slotOperator_pow, slotOperator, tensorMatrix_mul]
    apply congrArg (tensorMatrix l)
    funext k
    by_cases hk : k=i
    · subst k; simp [slotFamily,hS]
    · simp [slotFamily,hk]

theorem slotEval_monomial
    (X : ChainIndex l → Matrix (ChainIndex l) (ChainIndex l) ℤ)
    (d : ChainIndex l → ℕ) :
    slotEval l X (∏ i, (MvPolynomial.X i)^d i) =
      tensorMatrix l (fun i => X i ^ d i) := by
  rw [slotEval_monomial_on_subset]
  simp

/-- The concrete polynomial module; the action is the evaluated
ordinary matrix acting by mulVec on the actual tensor coordinates. -/
def polynomialModule
    (X : ChainIndex l → Matrix (ChainIndex l) (ChainIndex l) ℤ) :
    Module (MvPolynomial (ChainIndex l) ℤ) (MultiTensor l) :=
  Module.compHom _ (Matrix.toLinAlgEquiv'.toAlgHom.comp (slotEval l X)).toRingHom

theorem polynomialModule_smul
    (X : ChainIndex l → Matrix (ChainIndex l) (ChainIndex l) ℤ)
    (P : MvPolynomial (ChainIndex l) ℤ) (v : MultiTensor l) :
    letI := polynomialModule l X
    P • v = slotEval l X P *ᵥ v := rfl

/-- The actual evaluation of the global Vandermonde polynomial
matches the full matrix-power determinant action on the canonical
projected alternant, with all scalar signs accounted for. -/
theorem globalVandermonde_actual_action (w : ChainIndex l → ChainIndex l) :
    (slotEval l (fun _ => multiShift l 1) (globalVandermondePolynomial l) *ᵥ
      projectedAlternant l) w = multiDetAction l w := by
  letI := polynomialModule l (fun _ => multiShift l 1)
  change ((globalVandermondePolynomial l) • projectedAlternant l) w = _
  rw [globalVandermondePolynomial_expand, Finset.sum_smul]
  unfold multiDetAction
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro t ht
  rw [polynomialModule_smul, map_mul, slotEval_monomial]
  have hc : slotEval l (fun _ => multiShift l 1)
      (MvPolynomial.C (∏ r, intSign (t r))) =
      (∏ r, intSign (t r)) • (1 : Matrix (ChainIndex l → ChainIndex l) (ChainIndex l → ChainIndex l) ℤ) := by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact Algebra.algebraMap_eq_smul_one _
  rw [hc, smul_mul_assoc, one_mul, Matrix.smul_mulVec_assoc]
  rfl

/-- Honest nonvanishing of the literal global polynomial under its
actual Jordan matrix-slot evaluation on the projected alternant. -/
theorem globalVandermonde_action_nonzero (positive : ∀ r, 0 < l r) :
    slotEval l (fun _ => multiShift l 1) (globalVandermondePolynomial l) *ᵥ
      projectedAlternant l ≠ 0 := by
  intro H
  have he := congrFun H (bottom l positive)
  rw [globalVandermonde_actual_action] at he
  exact multiDetAction_nonzero l positive he

end ActualVandermondePolynomial

end
end AVCheck.ActualMultichain
