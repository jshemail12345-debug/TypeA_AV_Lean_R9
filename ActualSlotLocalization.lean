import AVCheck.ActualAlternant
import AVCheck.ActualLocalization
import Mathlib.Data.Complex.Basic

namespace AVCheck.ActualSlotLocalization
noncomputable section
open scoped BigOperators Matrix
open AVCheck.ActualAlternant AVCheck.ActualLocalization AVCheck.Small
variable {m n : ℕ}
abbrev Mat := Matrix (Fin n) (Fin n) ℂ
abbrev TensorMat := Matrix (Fin m→Fin n) (Fin m→Fin n) ℂ

/-- One matrix acting in the actual tensor slot, independently of all
other slots. -/
def slotLift (a : Fin m) (B : Mat (n:=n)) : TensorMat (m:=m) (n:=n) :=
  tensorMatrix (slotFamily a B)

theorem slotLift_entry (a : Fin m) (B : Mat (n:=n)) (v w : Fin m→Fin n) :
    slotLift a B v w = B (v a) (w a) * ∏ b ∈ Finset.univ.erase a, (1:Mat) (v b) (w b) := by
  unfold slotLift tensorMatrix
  change (∏ a_1 : Fin m, slotFamily a B a_1 (v a_1) (w a_1)) = _
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  have E : ∀ b ∈ Finset.univ.erase a, (slotFamily a B b) (v b) (w b) = (1:Mat) (v b) (w b) := by
    intro b hb
    simp [slotFamily,(Finset.mem_erase.mp hb).1]
  rw [Finset.prod_congr rfl E]
  simp [slotFamily]

theorem slotLift_add (a : Fin m) (B C : Mat (n:=n)) :
    slotLift a (B+C)=slotLift a B+slotLift a C := by
  ext v w
  simp [slotLift_entry,add_mul]

theorem slotLift_zero (a : Fin m) : slotLift a (0:Mat (n:=n))=0 := by
  ext v w
  simp [slotLift_entry]

theorem slotLift_one (a : Fin m) : slotLift a (1:Mat (n:=n))=1 := by
  unfold slotLift
  have E : slotFamily a (1:Mat (n:=n)) = fun _ => 1 := by
    funext b
    simp [slotFamily]
  rw [E,tensorMatrix_one]

theorem slotLift_mul (a : Fin m) (B C : Mat (n:=n)) :
    slotLift a (B*C)=slotLift a B*slotLift a C := by
  unfold slotLift
  rw [tensorMatrix_mul]
  apply congrArg tensorMatrix
  funext b
  by_cases h : b=a
  · subst b; simp [slotFamily]
  · simp [slotFamily,h]

theorem slotLift_smul (a : Fin m) (c : ℂ) (B : Mat (n:=n)) :
    slotLift a (c • B) = c • slotLift a B := by
  ext v w
  simp [slotLift_entry,smul_eq_mul,mul_assoc]

/-- This is a genuine algebra homomorphism acting in one slot, so a
nilpotent coordinate difference maps to a nilpotent tensor operator. -/
def slotLiftHom (a : Fin m) : Mat (n:=n) →ₐ[ℂ] TensorMat (m:=m) (n:=n) where
  toFun := slotLift a
  map_zero' := slotLift_zero a
  map_one' := slotLift_one a
  map_add' := slotLift_add a
  map_mul' := slotLift_mul a
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, slotLift_smul,slotLift_one,←Algebra.algebraMap_eq_smul_one]

theorem slotOperator_difference_nilpotent
    (X : Fin m→Mat (n:=n)) (u : Fin m→ℂ)
    (h : ∀ a,IsNilpotent (X a-algebraMap ℂ (Mat (n:=n)) (u a))) :
    ∀ a,IsNilpotent (slotOperator X a-algebraMap ℂ (TensorMat (m:=m) (n:=n)) (u a)) := by
  intro a
  have H := IsNilpotent.map (h a) (slotLiftHom (n:=n) a).toRingHom
  rw [map_sub] at H
  change IsNilpotent ((slotLiftHom (n:=n) a) (X a)-(slotLiftHom (n:=n) a) (algebraMap ℂ (Mat (n:=n)) (u a))) at H
  rw [AlgHom.commutes] at H
  exact H

theorem slotEval_eq_operatorEval
    (X : Fin m→Mat (n:=n)) (f : MvPolynomial (Fin m) ℂ) :
    slotEval X f = operatorEval (K:=ℂ) (slotOperator X) (slotOperator_pairwise X) f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [operatorEval_C]
    exact AlgHom.commutes _ _
  | add f g hf hg => rw [map_add,map_add,hf,hg]
  | mul_X f a hf => rw [map_mul,map_mul,hf,slotEval_X,operatorEval_X]

/-- Actual invertibility on the assigned tensor coordinates of every
polynomial not vanishing at the eigenvalue tuple. -/
theorem slotEval_unit_of_nonzero
    (X : Fin m→Mat (n:=n)) (u : Fin m→ℂ)
    (hn : ∀ a,IsNilpotent (X a-algebraMap ℂ (Mat (n:=n)) (u a)))
    (f : MvPolynomial (Fin m) ℂ) (hf : f.eval u ≠ 0) :
    IsUnit (slotEval X f) := by
  rw [slotEval_eq_operatorEval]
  exact operator_eval_unit (slotOperator X) (slotOperator_pairwise X) u
    (slotOperator_difference_nilpotent X u hn) f hf

theorem slotEval_cancel
    (X : Fin m→Mat (n:=n)) (u : Fin m→ℂ)
    (hn : ∀ a,IsNilpotent (X a-algebraMap ℂ (Mat (n:=n)) (u a)))
    (f : MvPolynomial (Fin m) ℂ) (hf : f.eval u ≠ 0)
    (v : TensorCoord ℂ m n) (hz : slotEval X f *ᵥ v=0) : v=0 := by
  obtain ⟨w,hw⟩ := slotEval_unit_of_nonzero X u hn f hf
  have H := congrArg (fun v=> ((↑(w⁻¹)) : TensorMat (m:=m) (n:=n)) *ᵥ v) hz
  rw [←hw] at H
  change ((↑(w⁻¹)) : TensorMat (m:=m) (n:=n)) *ᵥ ((↑w : TensorMat (m:=m) (n:=n)) *ᵥ v) = ((↑(w⁻¹)) : TensorMat (m:=m) (n:=n)) *ᵥ 0 at H
  rw [Matrix.mulVec_mulVec,Units.inv_mul,Matrix.one_mulVec,Matrix.mulVec_zero] at H
  exact H

/-- The precise ideal pruning used in Section 3, without an abstract
localization-readout premise. The BGS equality is the *original*
global intersection; a discarded choice has an actual polynomial
whose scalar evaluation is nonzero; all good choices contain d. -/
theorem actual_slot_pruned_intersection {C : Type*} [Fintype C] [DecidableEq C]
    (X : Fin m→Mat (n:=n)) (u : Fin m→ℂ)
    (hn : ∀ a,IsNilpotent (X a-algebraMap ℂ (Mat (n:=n)) (u a)))
    (good : C→Prop) [DecidablePred good]
    (v : TensorCoord ℂ m n) (I : Ideal (MvPolynomial (Fin m) ℂ))
    (J : C→Ideal (MvPolynomial (Fin m) ℂ)) (d : MvPolynomial (Fin m) ℂ)
    (intersection : I=⨅ c,J c)
    (kills : I≤actualAnnihilator X v)
    (membership : ∀ c,good c→d∈J c)
    (discard : ∀ c,¬good c→∃ s∈J c,s.eval u≠0) :
    slotEval X d *ᵥ v=0 := by
  letI := slotModule X
  change d • v=0
  apply pruned_intersection_annihilates good v I J d intersection kills membership
  intro c hc
  obtain ⟨s,hs,hne⟩:=discard c hc
  exact ⟨s,hs,fun w hw=>slotEval_cancel X u hn s hne w hw⟩

end
end AVCheck.ActualSlotLocalization
