import AVCheck.ActualHighIdentification

/-! Top-space recognition under the actual row permutation and
finite linear combinations of terminal exchange columns. -/
namespace AVCheck.ActualOccTopPerm
noncomputable section
open scoped BigOperators
open AVCheck.ActualSymmetricWeights AVCheck.ActualOccupancyCasimir AVCheck.ActualHighIdentification
set_option maxHeartbeats 300000
variable {d n : ℕ}

theorem permOcc_val (pi : Equiv.Perm (Fin d)) (a : Occ d n) (j : Fin d) :
    (permOcc pi a).val j=a.val (pi.symm j) := by
  change count (pi ∘ representative a) j = _
  unfold count
  let E : {k : Fin n // (pi ∘ representative a) k=j} ≃
      {k : Fin n // representative a k=pi.symm j} := {
    toFun k := ⟨k.val,by
      have h := congrArg pi.symm k.property
      simpa only [Function.comp_apply,Equiv.symm_apply_apply] using h⟩,
    invFun k := ⟨k.val,by
      have h := congrArg pi k.property
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h⟩,
    left_inv k := Subtype.ext rfl,
    right_inv k := Subtype.ext rfl }
  exact (Fintype.card_congr E).trans (representative_count a (pi.symm j))

theorem permOcc_raiseOcc (pi : Equiv.Perm (Fin d)) (a : Occ d n) (i : Fin d) :
    permOcc pi (raiseOcc a i)=raiseOcc (permOcc pi a) (pi i) := by
  apply Subtype.ext
  funext j
  simp only [permOcc_val,raiseOcc_apply]
  have E : (pi.symm j=i) ↔ j=pi i := by
    constructor
    · intro h; simpa using congrArg pi h
    · intro h; simpa [h]
  rw [if_congr E (by rfl) (by rfl)]

theorem permOcc_inv (pi : Equiv.Perm (Fin d)) (a : Occ d n) :
    permOcc pi (permOcc pi.symm a)=a := by
  apply Subtype.ext
  funext j
  simp [permOcc_val]

theorem contraction_permOcc (pi : Equiv.Perm (Fin d))
    (f : Occ d (n+1)→ℂ) :
    contraction (f ∘ permOcc pi) = (contraction f) ∘ permOcc pi := by
  funext a
  change (∑ i, ((a.val i:ℂ)+1)*f (permOcc pi (raiseOcc a i))) =
    ∑ j, (((permOcc pi a).val j:ℂ)+1)*f (raiseOcc (permOcc pi a) j)
  calc
    _ = ∑ i, (((permOcc pi a).val (pi i):ℂ)+1)*f (raiseOcc (permOcc pi a) (pi i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [permOcc_raiseOcc,permOcc_val,Equiv.symm_apply_apply]
    _ = _ := Equiv.sum_comp pi (fun j => (((permOcc pi a).val j:ℂ)+1)*f (raiseOcc (permOcc pi a) j))

theorem contraction_permOcc_zero_iff (pi : Equiv.Perm (Fin d))
    (f : Occ d (n+1)→ℂ) :
    contraction (f ∘ permOcc pi)=0 ↔ contraction f=0 := by
  rw [contraction_permOcc]
  constructor
  · intro h
    funext a
    have H := congrFun h (permOcc pi.symm a)
    simpa [Function.comp_apply,permOcc_inv] using H
  · intro h; funext a; simp [h,Function.comp_def]

theorem contraction_sum_smul_zero {K : Type*} [Fintype K]
    (w : K→ℂ) (f : K→Occ d (n+1)→ℂ)
    (hf : ∀ k, contraction (f k)=0) :
    contraction (∑ k,w k • f k)=0 := by
  classical
  rw [map_sum]
  simp [hf]

/-- An actual terminal column identified after row restoration as
a finite linear combination of canonical top columns is itself top.
No pointwise top assumption on the transported curved-star column
is needed once its true endpoint identity has been proved. -/
theorem endpoint_top_from_permuted_combination {K : Type*} [Fintype K]
    (pi : Equiv.Perm (Fin d)) (u : Occ d (n+1)→ℂ)
    (w : K→ℂ) (f : K→Occ d (n+1)→ℂ)
    (hf : ∀ k, contraction (f k)=0)
    (h : ∀ a, u (permOcc pi a)=∑ k,w k*f k a) :
    contraction u=0 := by
  apply (contraction_permOcc_zero_iff pi u).mp
  have H : u ∘ permOcc pi = ∑ k,w k • f k := by
    funext a
    simpa [Function.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h a
  rw [H]
  exact contraction_sum_smul_zero w f hf

end
end AVCheck.ActualOccTopPerm
