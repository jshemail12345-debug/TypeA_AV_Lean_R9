import AVCheck.ActualAlternantCovariant

/-!
# Reading a determinant-twisted covariant on diagonal matrices

The input is the polynomial-valued tensor coordinate of a horizontal
symbol, embedded into the actual determinant-twisted tensor module.
Conjugation equivariance is the only representation-theoretic input
here.  The vanishing of non-multilinear torus weights, the permutation
signs, and the polynomial ideal and tensor annihilator readouts are
derived, not supplied as coordinate identities.
-/

namespace AVCheck.ActualCovariantReadout
open scoped BigOperators Matrix
open AVCheck.ActualAlternant AVCheck.ActualAlternantCovariant
open AVCheck.ActualSlotLocalization AVCheck.ActualRestriction
noncomputable section
variable {n : ℕ}

abbrev LabelTuple (n : ℕ) := Fin n → Fin n
abbrev DiagPoly (n : ℕ) := MvPolynomial (Fin n) ℂ
abbrev MatrixPoly (n : ℕ) := MvPolynomial (Fin n × Fin n) ℂ

/-- The actual polynomial pullback to diagonal matrix entries. -/
def restrictDiagonal (P : MatrixPoly n) : DiagPoly n :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun ij => if ij.1 = ij.2 then MvPolynomial.X ij.1 else 0) P

theorem eval_restrictDiagonal (P : MatrixPoly n) (d : Fin n → ℂ) :
    MvPolynomial.eval d (restrictDiagonal P) =
      MvPolynomial.eval (matrixCoords n (Matrix.diagonal d)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [restrictDiagonal]
  | add P Q hP hQ =>
    simpa only [restrictDiagonal, map_add] using congrArg₂ (· + ·) hP hQ
  | mul_X P ij hP =>
    simp only [restrictDiagonal, map_mul] at *
    rw [hP, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X]
    rcases ij with ⟨i,j⟩
    by_cases hij : i = j <;> simp [hij, matrixCoords, Matrix.diagonal_apply]

/-- An actual matrix-coordinate polynomial valued tensor, evaluated
    on a literal matrix. -/
def covValue (F : LabelTuple n → MatrixPoly n) (A : Mat (n:=n)) :
    TensorCoord ℂ n n := fun w => MvPolynomial.eval (matrixCoords n A) (F w)

/-- The determinant twist in the manuscript: the inverse change-of-basis
    determinant multiplies the usual tensor action. -/
def detTwistEquivariant (F : LabelTuple n → MatrixPoly n) : Prop :=
  ∀ g gi A : Mat (n:=n), g*gi=1 → gi*g=1 →
    covValue F (g*A*gi) =
      gi.det • (tensorUniform (m:=n) g *ᵥ covValue F A)

/-- Its generating identity coefficient on the diagonal. -/
def principalDiagonal (F : LabelTuple n → MatrixPoly n) : DiagPoly n :=
  restrictDiagonal (F id)

theorem covValue_principal (F : LabelTuple n → MatrixPoly n) (d : Fin n → ℂ) :
    covValue F (Matrix.diagonal d) id = MvPolynomial.eval d (principalDiagonal F) :=
  (eval_restrictDiagonal _ _).symm

theorem tensorUniform_diagonal_apply (d : Fin n → ℂ)
    (v : TensorCoord ℂ n n) (w : LabelTuple n) :
    (tensorUniform (m:=n) (Matrix.diagonal d) *ᵥ v) w =
      (∏ a : Fin n, d (w a)) * v w := by
  unfold tensorUniform
  rw [tensorMatrix_diagonal]
  unfold Matrix.mulVec dotProduct
  rw [Finset.sum_eq_single w]
  · simp
  · intro b hb ne
    simp [Matrix.diagonal_apply_ne _ (Ne.symm ne)]
  · simp

/-- Diagonal coordinate scaling at exactly one label. -/
def scaleAt (i : Fin n) (c : ℂ) (j : Fin n) : ℂ :=
  if j = i then c else 1

theorem prod_scaleAt (i : Fin n) (c : ℂ) :
    (∏ j : Fin n, scaleAt i c j) = c := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have h : (∏ j ∈ Finset.univ.erase i, scaleAt i c j) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    simp [scaleAt, (Finset.mem_erase.mp hj).1]
  rw [h]
  simp [scaleAt]

theorem scaleAt_inverse (i : Fin n) :
    Matrix.diagonal (scaleAt i 2) * Matrix.diagonal (scaleAt i (1/2)) =
      (1 : Mat (n:=n)) := by
  rw [Matrix.diagonal_mul_diagonal]
  ext j k
  by_cases hjk : j = k
  · subst k
    by_cases hj : j = i <;> norm_num [scaleAt, hj]
  · simp [Matrix.diagonal_apply_ne _ hjk, Matrix.one_apply_ne hjk]

theorem scaleAt_inverse_rev (i : Fin n) :
    Matrix.diagonal (scaleAt i (1/2)) * Matrix.diagonal (scaleAt i 2) =
      (1 : Mat (n:=n)) := by
  rw [Matrix.diagonal_mul_diagonal]
  ext j k
  by_cases hjk : j = k
  · subst k
    by_cases hj : j = i <;> norm_num [scaleAt, hj]
  · simp [Matrix.diagonal_apply_ne _ hjk, Matrix.one_apply_ne hjk]

theorem scaleAt_conj_diag (i : Fin n) (d : Fin n → ℂ) :
    Matrix.diagonal (scaleAt i 2) * Matrix.diagonal d *
      Matrix.diagonal (scaleAt i (1/2)) = Matrix.diagonal d := by
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  ext j k
  by_cases hjk : j = k
  · subst k
    by_cases hj : j = i
    · simp [scaleAt, hj]
      ring
    · simp [scaleAt, hj]
  · simp [Matrix.diagonal_apply_ne _ hjk]

/-- If a label tuple repeats an entry, a missing label can be scaled
    independently. The determinant twist changes by 1/2 while that
    tuple's ordinary tensor eigenvalue stays 1, forcing the coordinate
    to vanish on the diagonal. -/
theorem diagonal_nonmultilinear_zero (F : LabelTuple n → MatrixPoly n)
    (heq : detTwistEquivariant F) (d : Fin n → ℂ)
    (w : LabelTuple n) (hw : ¬ Function.Injective w) :
    covValue F (Matrix.diagonal d) w = 0 := by
  classical
  have hns : ¬ Function.Surjective w := fun hs =>
    hw (Finite.injective_iff_surjective.mpr hs)
  unfold Function.Surjective at hns
  push_neg at hns
  obtain ⟨i, hi⟩ := hns
  have H := heq (Matrix.diagonal (scaleAt i 2))
    (Matrix.diagonal (scaleAt i (1/2))) (Matrix.diagonal d)
    (scaleAt_inverse i) (scaleAt_inverse_rev i)
  rw [scaleAt_conj_diag] at H
  have H' := congrFun H w
  change covValue F (Matrix.diagonal d) w =
    (Matrix.diagonal (scaleAt i (1/2))).det *
      (tensorUniform (m:=n) (Matrix.diagonal (scaleAt i 2)) *ᵥ
        covValue F (Matrix.diagonal d)) w at H'
  rw [Matrix.det_diagonal, prod_scaleAt, tensorUniform_diagonal_apply] at H'
  have hp : (∏ a : Fin n, scaleAt i 2 (w a)) = 1 := by
    apply Finset.prod_eq_one
    intro a ha
    simp [scaleAt, hi a]
  rw [hp, one_mul] at H'
  have hz : (1-1/2 : ℂ) * covValue F (Matrix.diagonal d) w = 0 := by
    rw [sub_mul, one_mul, ← H', sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

/-- Row permutation matrix: its action on ordinary column vectors is
    evaluation at the permuted row.  This fixes the orientation of the
    induced Weyl action. -/
def rowPerm (σ : Equiv.Perm (Fin n)) : Mat (n:=n) :=
  Matrix.of fun i j => if j = σ i then 1 else 0

theorem rowPerm_mul (σ : Equiv.Perm (Fin n)) (A : Mat (n:=n)) (i j : Fin n) :
    (rowPerm σ * A) i j = A (σ i) j := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
  · simp [rowPerm]
  · intro b hb hne
    simp [rowPerm, hne]
  · simp

theorem mul_rowPerm (σ : Equiv.Perm (Fin n)) (A : Mat (n:=n)) (i j : Fin n) :
    (A * rowPerm σ) i j = A i (σ.symm j) := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm j)]
  · simp [rowPerm]
  · intro b hb hne
    have h : j ≠ σ b := by
      intro h
      apply hne
      rw [h, Equiv.symm_apply_apply]
    simp [rowPerm,h]
  · simp

theorem rowPerm_inverse (σ : Equiv.Perm (Fin n)) :
    rowPerm σ * rowPerm σ.symm = 1 := by
  ext i j
  rw [rowPerm_mul]
  by_cases h : i = j
  · subst j; simp [rowPerm]
  · simp [rowPerm, Matrix.one_apply_ne h, Ne.symm h]

theorem rowPerm_inverse_rev (σ : Equiv.Perm (Fin n)) :
    rowPerm σ.symm * rowPerm σ = 1 := rowPerm_inverse σ.symm

theorem rowPerm_conj_diag (σ : Equiv.Perm (Fin n)) (d : Fin n → ℂ) :
    rowPerm σ * Matrix.diagonal d * rowPerm σ.symm =
      Matrix.diagonal (fun i => d (σ i)) := by
  ext i j
  rw [mul_rowPerm, rowPerm_mul]
  by_cases hij : i = j
  · subst j; simp
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (σ.injective.ne hij)]

theorem tensorUniform_rowPerm_apply (σ : Equiv.Perm (Fin n))
    (v : TensorCoord ℂ n n) (w : LabelTuple n) :
    (tensorUniform (m:=n) (rowPerm σ) *ᵥ v) w = v (fun a => σ (w a)) := by
  classical
  unfold tensorUniform Matrix.mulVec dotProduct tensorMatrix
  change (∑ b : LabelTuple n, (∏ a : Fin n, rowPerm σ (w a) (b a)) * v b) = _
  rw [Finset.sum_eq_single (fun a => σ (w a))]
  · simp [rowPerm]
  · intro b hb hne
    have h : ∃ a, b a ≠ σ (w a) := by
      by_contra! h
      exact hne (funext h)
    obtain ⟨a,ha⟩ := h
    have hh : (∏ a : Fin n, rowPerm σ (w a) (b a)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ a)
      simp [rowPerm, ha]
    rw [hh, zero_mul]
  · simp

theorem alternant_id : (alternant n id : ℂ) = 1 := by
  change alternant n ((1 : Equiv.Perm (Fin n)) : LabelTuple n) = _
  rw [alternant_perm]
  simp [signScalar]

theorem rowPerm_det_sign (σ : Equiv.Perm (Fin n)) :
    (rowPerm σ).det = signScalar σ := by
  have H := congrFun (tensorAct_alternant_line (rowPerm σ)) id
  change (tensorUniform (m:=n) (rowPerm σ) *ᵥ alternant n) id =
    (rowPerm σ).det * alternant n id at H
  rw [tensorUniform_rowPerm_apply, alternant_id, mul_one] at H
  exact (H.symm.trans (alternant_perm σ))

/-- Equivariance by a genuine permutation matrix determines every
    multilinear diagonal coefficient, including its determinant
    sign, from the identity coefficient at permuted variables. -/
theorem diagonal_permutation_coefficient (F : LabelTuple n → MatrixPoly n)
    (heq : detTwistEquivariant F) (d : Fin n → ℂ)
    (σ : Equiv.Perm (Fin n)) :
    covValue F (Matrix.diagonal d) σ =
      (signScalar σ : ℂ) * MvPolynomial.eval (fun a => d (σ a)) (principalDiagonal F) := by
  let e : Fin n → ℂ := fun a => d (σ a)
  have H := heq (rowPerm σ.symm) (rowPerm σ) (Matrix.diagonal e)
    (rowPerm_inverse_rev σ) (rowPerm_inverse σ)
  have hd : rowPerm σ.symm * Matrix.diagonal e * rowPerm σ = Matrix.diagonal d := by
    calc
      _ = Matrix.diagonal (fun a => e (σ.symm a)) := by
        simpa only [Equiv.symm_symm] using rowPerm_conj_diag σ.symm e
      _ = _ := by
        apply congrArg Matrix.diagonal
        funext a
        simp [e]
  rw [hd] at H
  have H' := congrFun H (σ : LabelTuple n)
  change covValue F (Matrix.diagonal d) σ =
    (rowPerm σ).det * (tensorUniform (m:=n) (rowPerm σ.symm) *ᵥ
      covValue F (Matrix.diagonal e)) σ at H'
  rw [rowPerm_det_sign, tensorUniform_rowPerm_apply] at H'
  have hid : (fun a => σ.symm (σ a)) = (id : LabelTuple n) := by
    funext a
    simp
  rw [hid, covValue_principal] at H'
  exact H'

/-- The complete diagonal coordinate formula needed by
    ActualAlternantCovariant.alternant_covariant_identification. -/
theorem diagonal_coefficients (F : LabelTuple n → MatrixPoly n)
    (heq : detTwistEquivariant F) (d : Fin n → ℂ)
    (w : LabelTuple n) :
    covValue F (Matrix.diagonal d) w =
      MvPolynomial.eval (fun a => d (w a)) (principalDiagonal F) * alternant n w := by
  classical
  by_cases hw : Function.Injective w
  · let σ : Equiv.Perm (Fin n) := Equiv.ofBijective w ⟨hw,Finite.injective_iff_surjective.mp hw⟩
    change covValue F (Matrix.diagonal d) σ =
      MvPolynomial.eval (fun a => d (σ a)) (principalDiagonal F) * alternant n σ
    rw [diagonal_permutation_coefficient F heq d σ, alternant_perm]
    ring
  · rw [diagonal_nonmultilinear_zero F heq d w hw, alternant_noninjective w hw, mul_zero]

/-- Full equality of actual covariant coordinate polynomials; the
    diagonal formula has now been proved rather than assumed. -/
theorem identify_alternant_covariant (hn : 0 < n) (F : LabelTuple n → MatrixPoly n)
    (heq : detTwistEquivariant F) :
    F = alternantPolynomial (principalDiagonal F) := by
  apply alternant_covariant_identification hn _ _ heq
  intro d hd w
  exact diagonal_coefficients F heq d w

theorem signScalar_ne_zero (σ : Equiv.Perm (Fin n)) : (signScalar σ : ℂ) ≠ 0 := by
  unfold signScalar
  exact Int.cast_ne_zero.mpr (Units.ne_zero _)

theorem signScalar_mul (σ τ : Equiv.Perm (Fin n)) :
    (signScalar (σ*τ) : ℂ) = signScalar σ * signScalar τ := by
  simp [signScalar, Equiv.Perm.sign_mul, Int.cast_mul]

/-- On the actual polynomial ring, the non-multilinear coordinate
    diagonal restrictions are the zero polynomial. -/
theorem restrictDiagonal_nonmultilinear (F : LabelTuple n → MatrixPoly n)
    (heq : detTwistEquivariant F) (w : LabelTuple n) (hw : ¬ Function.Injective w) :
    restrictDiagonal (F w) = 0 := by
  apply MvPolynomial.funext
  intro d
  rw [eval_restrictDiagonal, map_zero]
  exact diagonal_nonmultilinear_zero F heq d w hw

/-- The polynomial in each multilinear coordinate is the corresponding
    renaming of P, multiplied by the actual sign. -/
theorem restrictDiagonal_permutation (F : LabelTuple n → MatrixPoly n)
    (heq : detTwistEquivariant F) (σ : Equiv.Perm (Fin n)) :
    restrictDiagonal (F σ) =
      MvPolynomial.C (signScalar σ) * MvPolynomial.rename σ (principalDiagonal F) := by
  apply MvPolynomial.funext
  intro d
  rw [eval_restrictDiagonal, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_rename]
  exact diagonal_permutation_coefficient F heq d σ

/-- Ideal of all the diagonal coordinates of the embedded symbol. -/
def coordinateIdeal (F : LabelTuple n → MatrixPoly n) : Ideal (DiagPoly n) :=
  Ideal.span (Set.range fun w => restrictDiagonal (F w))

/-- Ideal generated by all the variable permutations of P. -/
def permutedIdeal (P : DiagPoly n) : Ideal (DiagPoly n) :=
  Ideal.span (Set.range fun σ : Equiv.Perm (Fin n) => MvPolynomial.rename σ P)

/-- All diagonal coordinates generate exactly the ideal of the
    variable permutations of P. The signs are units. -/
theorem coordinateIdeal_eq_permutedIdeal (F : LabelTuple n → MatrixPoly n)
    (heq : detTwistEquivariant F) :
    coordinateIdeal F = permutedIdeal (principalDiagonal F) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro p ⟨w,rfl⟩
    by_cases hw : Function.Injective w
    · let σ : Equiv.Perm (Fin n) :=
        Equiv.ofBijective w ⟨hw,Finite.injective_iff_surjective.mp hw⟩
      change restrictDiagonal (F σ) ∈ _
      rw [restrictDiagonal_permutation F heq σ]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨σ,rfl⟩)
    · change restrictDiagonal (F w) ∈ _
      rw [restrictDiagonal_nonmultilinear F heq w hw]
      exact Ideal.zero_mem _
  · apply Ideal.span_le.mpr
    rintro p ⟨σ,rfl⟩
    have hm : restrictDiagonal (F σ) ∈ coordinateIdeal F :=
      Ideal.subset_span ⟨σ,rfl⟩
    have H := Ideal.mul_mem_left (coordinateIdeal F)
      (MvPolynomial.C ((signScalar σ : ℂ)⁻¹)) hm
    rw [restrictDiagonal_permutation F heq σ, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ (signScalar_ne_zero σ), map_one, one_mul] at H
    exact H

/-- Literal slot permutation, not a permutation of ambient labels.
    Slot a is sent to slot σ(a). -/
def slotTupleEquiv (σ : Equiv.Perm (Fin n)) : LabelTuple n ≃ LabelTuple n where
  toFun w := fun a => w (σ a)
  invFun w := fun a => w (σ.symm a)
  left_inv w := by funext a; simp
  right_inv w := by funext a; simp

def permSlots (σ : Equiv.Perm (Fin n)) (v : TensorCoord ℂ n n) : TensorCoord ℂ n n :=
  fun w => v (slotTupleEquiv σ w)

theorem permSlots_zero (σ : Equiv.Perm (Fin n)) :
    permSlots σ (0 : TensorCoord ℂ n n) = 0 := rfl

theorem permSlots_add (σ : Equiv.Perm (Fin n)) (v u : TensorCoord ℂ n n) :
    permSlots σ (v+u) = permSlots σ v + permSlots σ u := rfl

theorem permSlots_smul (σ : Equiv.Perm (Fin n)) (c : ℂ) (v : TensorCoord ℂ n n) :
    permSlots σ (c • v) = c • permSlots σ v := rfl

/-- Reindexing the slots of the actual alternating tensor gives the
    permutation sign. -/
theorem permSlots_alternant (σ : Equiv.Perm (Fin n)) :
    permSlots σ (alternant n) = (signScalar σ : ℂ) • alternant n := by
  funext w
  change (alternant n (slotTupleEquiv σ w) : ℂ) =
    signScalar σ * alternant n w
  by_cases hw : Function.Injective w
  · let τ : Equiv.Perm (Fin n) :=
      Equiv.ofBijective w ⟨hw,Finite.injective_iff_surjective.mp hw⟩
    change alternant n ((τ*σ : Equiv.Perm (Fin n)) : LabelTuple n) =
      signScalar σ * alternant n τ
    rw [alternant_perm, alternant_perm, signScalar_mul]
    ring
  · have hcomp : ¬ Function.Injective (slotTupleEquiv σ w) := by
      intro h
      apply hw
      intro a b hab
      have H : slotTupleEquiv σ w (σ.symm a) = slotTupleEquiv σ w (σ.symm b) := by
        change w (σ (σ.symm a)) = w (σ (σ.symm b))
        simpa using hab
      exact σ.symm.injective (h H)
    rw [alternant_noninjective _ hcomp, alternant_noninjective _ hw, mul_zero]

/-- Matrix entries of the single-slot operator transform by the
    corresponding genuine index permutation. -/
theorem slotOperator_perm_entries (A : Mat (n:=n)) (σ : Equiv.Perm (Fin n))
    (a : Fin n) (w v : LabelTuple n) :
    slotOperator (fun _ => A) a (slotTupleEquiv σ w) (slotTupleEquiv σ v) =
      slotOperator (fun _ => A) (σ a) w v := by
  change (∏ b : Fin n, slotFamily a A b (w (σ b)) (v (σ b))) =
    ∏ b : Fin n, slotFamily (σ a) A b (w b) (v b)
  calc
    _ = ∏ b : Fin n, slotFamily (σ a) A (σ b) (w (σ b)) (v (σ b)) := by
      apply Finset.prod_congr rfl
      intro b hb
      by_cases h : b = a
      · subst b; simp [slotFamily]
      · simp [slotFamily, h, σ.injective.ne h]
    _ = _ := Equiv.prod_comp σ (fun b => slotFamily (σ a) A b (w b) (v b))

/-- The actual tensor-vector action intertwines a slot permutation
    with the corresponding index change. -/
theorem permSlots_slotOperator (A : Mat (n:=n)) (σ : Equiv.Perm (Fin n))
    (a : Fin n) (v : TensorCoord ℂ n n) :
    permSlots σ (slotOperator (fun _ => A) a *ᵥ v) =
      slotOperator (fun _ => A) (σ a) *ᵥ permSlots σ v := by
  funext w
  change (∑ b : LabelTuple n, slotOperator (fun _ => A) a (slotTupleEquiv σ w) b * v b) =
    ∑ b : LabelTuple n, slotOperator (fun _ => A) (σ a) w b * v (slotTupleEquiv σ b)
  calc
    _ = ∑ b : LabelTuple n,
          slotOperator (fun _ => A) a (slotTupleEquiv σ w) (slotTupleEquiv σ b) *
            v (slotTupleEquiv σ b) :=
      (Equiv.sum_comp (slotTupleEquiv σ) _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [slotOperator_perm_entries]

theorem slotEval_C_mulVec (A : Mat (n:=n)) (c : ℂ) (v : TensorCoord ℂ n n) :
    slotEval (fun _ => A) (MvPolynomial.C c : DiagPoly n) *ᵥ v = c • v := by
  rw [show (MvPolynomial.C c : DiagPoly n) = algebraMap ℂ _ c from rfl,
    AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec_assoc, Matrix.one_mulVec]

/-- Reindexing actual tensor slots intertwines renaming of the actual
    polynomial variables, by polynomial induction. -/
theorem permSlots_eval (A : Mat (n:=n)) (σ : Equiv.Perm (Fin n))
    (P : DiagPoly n) (v : TensorCoord ℂ n n) :
    permSlots σ (slotEval (fun _ => A) P *ᵥ v) =
      slotEval (fun _ => A) (MvPolynomial.rename σ P) *ᵥ permSlots σ v := by
  induction P using MvPolynomial.induction_on generalizing v with
  | C c =>
    rw [MvPolynomial.rename_C, slotEval_C_mulVec, slotEval_C_mulVec, permSlots_smul]
  | add P Q hP hQ =>
    rw [map_add, map_add, map_add, Matrix.add_mulVec, Matrix.add_mulVec, permSlots_add,
      hP, hQ]
  | mul_X P a hP =>
    rw [map_mul, map_mul, map_mul, MvPolynomial.rename_X, slotEval_X, slotEval_X,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP, permSlots_slotOperator]

/-- If P[A] kills the actual alternant, every variable permutation
    of P also kills it. This uses the slot sign, not an assumed
    stability of the annihilator. -/
theorem permuted_polynomial_annihilates (A : Mat (n:=n)) (σ : Equiv.Perm (Fin n))
    (P : DiagPoly n) (hz : alternantCovariant A P = 0) :
    alternantCovariant A (MvPolynomial.rename σ P) = 0 := by
  have H := permSlots_eval A σ P (alternant n)
  change permSlots σ (alternantCovariant A P) =
    slotEval (fun _ => A) (MvPolynomial.rename σ P) *ᵥ permSlots σ (alternant n) at H
  rw [hz, permSlots_zero, permSlots_alternant, Matrix.mulVec_smul] at H
  exact (smul_eq_zero.mp H.symm).resolve_left (signScalar_ne_zero σ)

/-- The ideal generated by the permuted polynomials annihilates the
    actual alternating tensor iff the principal one does. -/
theorem permutedIdeal_le_annihilator_iff (A : Mat (n:=n)) (P : DiagPoly n) :
    permutedIdeal P ≤ actualAnnihilator (fun _ => A) (alternant n) ↔
      alternantCovariant A P = 0 := by
  constructor
  · intro h
    have hm : P ∈ permutedIdeal P := by
      apply Ideal.subset_span
      refine ⟨1, ?_⟩
      exact MvPolynomial.rename_id_apply P
    exact (mem_actualAnnihilator _ _ _).mp (h hm)
  · intro hz
    apply Ideal.span_le.mpr
    rintro p ⟨σ,rfl⟩
    exact (mem_actualAnnihilator _ _ _).mpr (permuted_polynomial_annihilates A σ P hz)

/-- Evaluation of the complete covariant agrees with actual P[A]Ω. -/
theorem covValue_eq_alternantCovariant (hn : 0 < n)
    (F : LabelTuple n → MatrixPoly n) (heq : detTwistEquivariant F) (A : Mat (n:=n)) :
    covValue F A = alternantCovariant A (principalDiagonal F) := by
  funext w
  change MvPolynomial.eval (matrixCoords n A) (F w) = _
  rw [← eval_alternantPolynomial]
  exact congrArg (MvPolynomial.eval (matrixCoords n A))
    (congrFun (identify_alternant_covariant hn F heq) w)

/-- The full small-symbol vanishing equivalence of (alt): the ideal
    generated by all actual diagonal coordinates annihilates Ω if
    and only if the actual embedded covariant vanishes. -/
theorem covariant_zero_iff_coordinateIdeal_annihilates (hn : 0 < n)
    (F : LabelTuple n → MatrixPoly n) (heq : detTwistEquivariant F) (A : Mat (n:=n)) :
    covValue F A = 0 ↔
      coordinateIdeal F ≤ actualAnnihilator (fun _ => A) (alternant n) := by
  rw [covValue_eq_alternantCovariant hn F heq A,
    coordinateIdeal_eq_permutedIdeal F heq,
    permutedIdeal_le_annihilator_iff]

end
end AVCheck.ActualCovariantReadout
