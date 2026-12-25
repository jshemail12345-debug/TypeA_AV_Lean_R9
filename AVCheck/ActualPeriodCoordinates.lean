import AVCheck.ActualTopCircle
import AVCheck.ActualPeriodIndependence
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The actual period coordinate basis: the columns of the period
matrix belong to the top occupancy kernel, and a nonsingular
minor omitting the common endpoint gives an actual linear basis.
The dimension is proved from the literal contraction, not assumed. -/

namespace AVCheck.ActualPeriodCoordinates
noncomputable section
open scoped BigOperators Matrix
open AVCheck.Uniqueness AVCheck.ActualSymmetricWeights AVCheck.ActualOccupancyCasimir
open AVCheck.ActualTopSymbol AVCheck.ActualPeriodIndependence
local instance (L r : ℕ) : DecidableEq (Composition L r) := Classical.decEq _

def supportedRestrict (L r : ℕ) : supported (K:=ℂ) L r →ₗ[ℂ] (Composition L r→ℂ) where
  toFun v a := v.val a.val
  map_add' v w := by funext a; rfl
  map_smul' c v := by funext a; rfl

def supportedExtend (L r : ℕ) (f : Composition L r→ℂ) : supported (K:=ℂ) L r := by
  classical
  exact ⟨fun l=>if h : Valid L r l then f ⟨l,h⟩ else 0,by
    intro l hl
    exact dif_neg hl⟩

theorem supportedRestrict_extend (L r : ℕ) (f : Composition L r→ℂ) :
    supportedRestrict L r (supportedExtend L r f)=f := by
  classical
  funext a
  change (if h : Valid L r a.val then f ⟨a.val,h⟩ else 0)=f a
  rw [dif_pos a.property]
  rfl

theorem supportedRestrict_injective (L r : ℕ) :
    Function.Injective (supportedRestrict L r) := by
  intro v w h
  apply Subtype.ext
  funext l
  by_cases hl : Valid L r l
  · exact congrFun h ⟨l,hl⟩
  · rw [v.property l hl,w.property l hl]

def supportedEquiv (L r : ℕ) : supported (K:=ℂ) L r ≃ₗ[ℂ] (Composition L r→ℂ) :=
  LinearEquiv.ofBijective (supportedRestrict L r)
    ⟨supportedRestrict_injective L r,fun f=>⟨supportedExtend L r f,supportedRestrict_extend L r f⟩⟩

theorem supported_finrank (L r : ℕ) :
    Module.finrank ℂ (supported (K:=ℂ) L r)=(L+r-1).choose r := by
  rw [(supportedEquiv L r).finrank_eq,Module.finrank_pi,card_composition]

/-- Insert a zero in the common-endpoint coordinate of a weak
composition over the other L punctures. -/
def omitRow (L r : ℕ) (a : Composition L r) : Occ (L+1) r :=
  ⟨Fin.cases 0 ((occCompositionEquiv L r).symm a).val,by
    rw [Fin.sum_univ_succ]
    simp [((occCompositionEquiv L r).symm a).property]⟩

theorem omitRow_zero (L r : ℕ) (a : Composition L r) : (omitRow L r a).val 0=0 := rfl

theorem omitRow_succ (L r : ℕ) (a : Composition L r) (i : Fin L) :
    (omitRow L r a).val i.succ=((occCompositionEquiv L r).symm a).val i := rfl

theorem omitRow_injective (L r : ℕ) : Function.Injective (omitRow L r) := by
  intro a b h
  apply (occCompositionEquiv L r).symm.injective
  apply Subtype.ext
  funext i
  exact congrArg (fun k : Occ (L+1) r=>k.val i.succ) h

theorem omitRow_surjective_onto_zero (L r : ℕ) (a : Occ (L+1) r) (h : a.val 0=0) :
    ∃ b : Composition L r, omitRow L r b=a := by
  let tail : Occ L r := ⟨fun i=>a.val i.succ,by
    have he := a.property
    rw [Fin.sum_univ_succ,h,zero_add] at he
    exact he⟩
  refine ⟨occCompositionEquiv L r tail,?_⟩
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · rw [omitRow_zero,h]
  · rw [omitRow_succ,Equiv.symm_apply_apply]

/-- On the true contraction kernel, rows omitting the common
endpoint determine all other rows. This independently justifies
using the square minor in the period construction. -/
theorem contraction_zero_of_omit_zero (L s : ℕ) (f : Occ (L+1) (s+1)→ℂ)
    (hc : contraction f=0)
    (hzero : ∀ b : Composition L (s+1),f (omitRow L (s+1) b)=0) : f=0 := by
  classical
  have H : ∀ k : ℕ, ∀ a : Occ (L+1) (s+1), a.val 0=k→f a=0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro a ha
      cases k with
      | zero =>
        obtain ⟨b,hb⟩ := omitRow_surjective_onto_zero L (s+1) a ha
        rw [←hb]
        exact hzero b
      | succ k =>
        have hpos : 0<a.val 0 := by omega
        let b := lowerOcc a 0 hpos
        have h := congrFun hc b
        change (∑ i : Fin (L+1), ((b.val i:ℂ)+1)*f (raiseOcc b i))=0 at h
        rw [Finset.sum_eq_single 0] at h
        · rw [show raiseOcc b 0=a from raise_lower a 0 hpos] at h
          have he : (b.val 0:ℂ)+1≠0 := by
            exact_mod_cast (Nat.succ_ne_zero (b.val 0))
          exact (mul_eq_zero.mp h).resolve_left he
        · intro i hi hne
          have he : (raiseOcc b i).val 0=k := by
            rw [raiseOcc_apply,if_neg (Ne.symm hne)]
            simp [b,lowerOcc_apply,ha]
          rw [ih k (by omega) _ he,mul_zero]
        · simp
  exact funext fun a => H (a.val 0) a rfl

/-- The actual matrix of the rows omitting the common endpoint and
columns labelled by compositions on the L rays. -/
def periodMinor (L s : ℕ)
    (columns : Composition L (s+1)→Occ (L+1) (s+1)→ℂ) :
    Matrix (Composition L (s+1)) (Composition L (s+1)) ℂ :=
  fun i j=>columns j (omitRow L (s+1) i)

def periodEvaluation (L s : ℕ)
    (columns : Composition L (s+1)→Occ (L+1) (s+1)→ℂ)
    (hTop : ∀ a,contraction (columns a)=0) :
    supported (K:=ℂ) L (s+1) →ₗ[ℂ]
      LinearMap.ker (contraction (n:=L+1) (s:=s)) where
  toFun v := ⟨∑ a, (v.val a.val) • columns a, by
    rw [LinearMap.mem_ker,map_sum]
    simp [hTop]⟩
  map_add' v w := by
    apply Subtype.ext
    change (∑ a : Composition L (s+1), (v.val a.val+w.val a.val) • columns a)=_
    simp only [add_smul,Finset.sum_add_distrib]
    rfl
  map_smul' a v := by
    apply Subtype.ext
    change (∑ b : Composition L (s+1), (a*v.val b.val) • columns b)=
      a•(∑ b : Composition L (s+1),v.val b.val•columns b)
    rw [Finset.smul_sum]
    simp only [smul_smul]

theorem periodEvaluation_injective (L s : ℕ)
    (columns : Composition L (s+1)→Occ (L+1) (s+1)→ℂ)
    (hTop : ∀ a,contraction (columns a)=0)
    (hdet : (periodMinor L s columns).det≠0) :
    Function.Injective (periodEvaluation L s columns hTop) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hz : periodMinor L s columns *ᵥ supportedRestrict L (s+1) v=0 := by
    funext i
    have he := congrArg (fun w : LinearMap.ker (contraction (n:=L+1) (s:=s)) =>
      w.val (omitRow L (s+1) i)) (LinearMap.mem_ker.mp hv)
    change (∑ a : Composition L (s+1), v.val a.val • columns a) (omitRow L (s+1) i)=0 at he
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
    simpa [periodMinor,supportedRestrict,Matrix.mulVec,dotProduct,mul_comm] using he
  apply supportedRestrict_injective L (s+1)
  rw [map_zero]
  exact matrix_kernel_eq_zero (periodMinor L s columns) hdet _ hz

theorem periodEvaluation_surjective (L s : ℕ)
    (columns : Composition L (s+1)→Occ (L+1) (s+1)→ℂ)
    (hTop : ∀ a,contraction (columns a)=0)
    (hdet : (periodMinor L s columns).det≠0) :
    Function.Surjective (periodEvaluation L s columns hTop) := by
  letI : FiniteDimensional ℂ (↥(supported (K:=ℂ) L (s+1))) :=
    FiniteDimensional.of_injective _ (supportedRestrict_injective L (s+1))
  have he : Module.finrank ℂ (supported (K:=ℂ) L (s+1)) =
      Module.finrank ℂ (LinearMap.ker (contraction (n:=L+1) (s:=s))) := by
    rw [supported_finrank,contraction_ker_finrank_top (0 : Fin (L+1))]
    congr 1
    omega
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp
    (periodEvaluation_injective L s columns hTop hdet)

/-- The period columns give a genuine linear coordinate basis of
the concrete top contraction kernel, with no independent
surjectivity or numerical dimension assumption. -/
def periodBasis_from_minor (L s : ℕ)
    (columns : Composition L (s+1)→Occ (L+1) (s+1)→ℂ)
    (hTop : ∀ a,contraction (columns a)=0)
    (hdet : (periodMinor L s columns).det≠0) :
    supported (K:=ℂ) L (s+1) ≃ₗ[ℂ]
      LinearMap.ker (contraction (n:=L+1) (s:=s)) :=
  LinearEquiv.ofBijective (periodEvaluation L s columns hTop)
    ⟨periodEvaluation_injective L s columns hTop hdet,
      periodEvaluation_surjective L s columns hTop hdet⟩

end
end AVCheck.ActualPeriodCoordinates
