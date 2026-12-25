import AVCheck.ActualPeriodBasisBridge
import Mathlib.GroupTheory.Perm.Finite

/-! The exact permutation-average factor in a diagonal collapsing-ray block.
Compatible assignments are precisely the permutations preserving the initial
block. Their inner permutations are redundant, leaving the binomial factor. -/
namespace AVCheck.ActualShrinkPermutation
noncomputable section
set_option maxHeartbeats 0
open scoped BigOperators
open Equiv Finset
variable {k m : ℕ}

def splitPermutation (p : Equiv.Perm (Fin k) × Equiv.Perm (Fin m)) : Equiv.Perm (Fin (k+m)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongrHom (Fin k) (Fin m) p)

@[simp] theorem splitPermutation_inner (p : Equiv.Perm (Fin k) × Equiv.Perm (Fin m)) (i : Fin k) :
    splitPermutation p (Fin.castAdd m i) = Fin.castAdd m (p.1 i) := by
  simp [splitPermutation,Equiv.permCongr_apply,Equiv.Perm.sumCongrHom_apply]

@[simp] theorem splitPermutation_outer (p : Equiv.Perm (Fin k) × Equiv.Perm (Fin m)) (i : Fin m) :
    splitPermutation p (Fin.natAdd k i) = Fin.natAdd k (p.2 i) := by
  simp [splitPermutation,Equiv.permCongr_apply,Equiv.Perm.sumCongrHom_apply]

theorem splitPermutation_injective : Function.Injective (@splitPermutation k m) :=
  finSumFinEquiv.permCongr.injective.comp Equiv.Perm.sumCongrHom_injective

def preservesPrefix (π : Equiv.Perm (Fin (k+m))) : Prop :=
  ∀ i : Fin k, ∃ j : Fin k, π (Fin.castAdd m i) = Fin.castAdd m j

instance preservesPrefix_decidable : DecidablePred (@preservesPrefix k m) := fun _ => Classical.propDecidable _

theorem splitPermutation_preservesPrefix (p : Equiv.Perm (Fin k) × Equiv.Perm (Fin m)) :
    preservesPrefix (splitPermutation p) := by
  intro i
  exact ⟨p.1 i,splitPermutation_inner p i⟩

theorem exists_splitPermutation_of_preservesPrefix (π : Equiv.Perm (Fin (k+m)))
    (h : preservesPrefix π) : ∃ p, splitPermutation p=π := by
  let q := finSumFinEquiv.symm.permCongr π
  have hq : Set.MapsTo q (Set.range (Sum.inl : Fin k → Fin k ⊕ Fin m)) (Set.range Sum.inl) := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := h i
    refine ⟨j,?_⟩
    simp only [q,Equiv.permCongr_apply,Equiv.symm_symm,finSumFinEquiv_apply_left]
    rw [hj,finSumFinEquiv_symm_apply_castAdd]
  obtain ⟨p,hp⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hq
  refine ⟨p,?_⟩
  unfold splitPermutation
  rw [hp]
  ext i
  simp [q,Equiv.permCongr_apply]

theorem splitPermutation_filter_eq_image :
    (Finset.univ.filter (@preservesPrefix k m)) =
      Finset.univ.image (@splitPermutation k m) := by
  classical
  ext π
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
  exact ⟨exists_splitPermutation_of_preservesPrefix π,
    fun ⟨p,h⟩ => h ▸ splitPermutation_preservesPrefix p⟩

theorem compatible_permutation_sum (F : Equiv.Perm (Fin (k+m))→ℂ)
    (G : Equiv.Perm (Fin m)→ℂ)
    (h : ∀ p, F (splitPermutation p)=G p.2) :
    (∑ π : Equiv.Perm (Fin (k+m)), if preservesPrefix π then F π else 0) =
      (k.factorial:ℂ)*∑ q : Equiv.Perm (Fin m), G q := by
  classical
  rw [←Finset.sum_filter,splitPermutation_filter_eq_image,Finset.sum_image
    (fun _ _ _ _ he => splitPermutation_injective he)]
  simp_rw [h]
  rw [Fintype.sum_prod_type]
  simp [nsmul_eq_mul,Fintype.card_perm]

theorem compatible_average_binomial (F : Equiv.Perm (Fin (k+m))→ℂ)
    (G : Equiv.Perm (Fin m)→ℂ)
    (h : ∀ p, F (splitPermutation p)=G p.2) :
    (((k+m).factorial:ℂ)⁻¹)* (∑ π : Equiv.Perm (Fin (k+m)),
      if preservesPrefix π then F π else 0) =
      ((Nat.choose (k+m) k:ℂ)⁻¹)*((m.factorial:ℂ)⁻¹*
        ∑ q : Equiv.Perm (Fin m), G q) := by
  classical
  rw [compatible_permutation_sum F G h]
  have hfac : (Nat.choose (k+m) k:ℂ)*(k.factorial:ℂ)*(m.factorial:ℂ) =
      ((k+m).factorial:ℂ) := by
    have H := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ k+m)
    simpa using congrArg (fun n : ℕ => (n:ℂ)) H
  have hk : (k.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hm : (m.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hchoose : (Nat.choose (k+m) k:ℂ)≠0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k≤k+m)).ne'
  rw [←hfac]
  field_simp
  <;> ring

theorem preservesPrefix_iff_all_inner_label {A : Type*} (d : A) (l : Fin m→A)
    (hl : ∀ i,l i≠d) (π : Equiv.Perm (Fin (k+m))) :
    preservesPrefix π ↔
      ∀ i : Fin k, (@Fin.addCases k m (fun _ => A) (fun _ : Fin k => d) l) (π (Fin.castAdd m i))=d := by
  constructor
  · intro h i
    obtain ⟨j,hj⟩ := h i
    rw [hj,Fin.addCases_left]
  · intro h i
    obtain hi := h i
    generalize hπ : π (Fin.castAdd m i) = z at hi ⊢
    revert hi
    refine Fin.addCases (fun j=>?_) (fun j=>?_) z
    · intro hi; exact ⟨j,rfl⟩
    · intro hi; exfalso
      exact hl j (by simpa only [Fin.addCases_right] using hi)

theorem permutation_sum_relabel {N : ℕ} {A : Type*} (l : Fin N → A)
    (p : Equiv.Perm (Fin N)) (F : (Fin N→A)→ℂ) :
    (∑ q : Equiv.Perm (Fin N), F ((l ∘ p) ∘ q)) =
      ∑ q : Equiv.Perm (Fin N), F (l ∘ q) := by
  classical
  apply Fintype.sum_equiv (Equiv.mulLeft p)
  intro q
  rfl


end
end AVCheck.ActualShrinkPermutation
