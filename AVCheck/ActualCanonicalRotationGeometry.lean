import AVCheck.ActualExchangeSourceOrder
import AVCheck.ActualCanonicalEpsilonFamily
import AVCheck.ActualStraightJoins

namespace AVCheck.ActualCanonicalRotationGeometry
noncomputable section
open Set Complex
open AVCheck.ActualExchangeSourceOrder AVCheck.ActualCanonicalEpsilonFamily
open AVCheck.ActualCanonicalBase AVCheck.ActualStraightJoins
open AVCheck.ActualPeriodBasisBridge AVCheck.ActualPeriodIndependence
open AVCheck.ActualMovingContour AVCheck.ActualMovingContour.ExchangeParams
open AVCheck.ActualEpsilonMotion AVCheck.ActualEpsilonMotion.EpsilonFamily
open AVCheck.ActualHighIdentification AVCheck.ActualSymmetricWeights AVCheck.Uniqueness
open AVCheck.ActualExchangeLimit
variable {L : ℕ}

theorem canonicalRayLabel_stageArcLabel (i j : Fin L) (hij : i≠j) (k : Fin L) :
    (canonicalRayLabelEquiv j i hij.symm).symm k=stageArcLabel i j k := by
  rfl

theorem exchangePuncture_stagePuncture (i j : Fin L) (hij : i≠j) (q : Fin (L+1)) :
    exchangePunctureEquiv j i hij.symm (stagePunctureEquiv i j hij q)=q := by
  have H : exchangePunctureEquiv j i hij.symm (stagePunctureEquiv i j hij q)=
      (stagePunctureEquiv i j hij).symm (stagePunctureEquiv i j hij q) := by
    rcases stagePunctureEquiv i j hij q with z|(_|z)
    · cases z <;> rfl
    · rfl
    · rfl
  rw [H,Equiv.symm_apply_apply]

/-- Each aligned canonical target ray is literally the initial
canonical ray at the swapped slot, multiplied by the same scalar. -/
theorem canonicalExchangeEndpoint_aligned (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (i j : Fin L) (hij : i<j) (hadj : ∀ k,¬(i<k ∧ k<j)) (q : Fin L) :
    exchangeEndpoint j i hij.ne.symm (canonicalEpsilonFamily r hr i j hij hadj) q =
      star (baseDirection i) * rayEndpoints baseDirection r (Equiv.swap i j q) := by
  rw [baseEndpoint_aligned]
  by_cases hqi : q=i
  · subst q
    rw [exchangeEndpoint_B,Equiv.swap_apply_left]
    rfl
  · by_cases hqj : q=j
    · subst q
      rw [exchangeEndpoint_A,Equiv.swap_apply_right,relativeSlope_zero]
      simp [canonicalEpsilonFamily,ray]
    · let e : ExchangeExterior j i := ⟨q,hqi,hqj⟩
      rw [Equiv.swap_apply_of_ne_of_ne hqi hqj]
      exact exchangeEndpoint_ext j i hij.ne.symm (canonicalEpsilonFamily r hr i j hij hadj) e

theorem canonicalExchangeRadii_eq (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (i j : Fin L) (hij : i<j) (hadj : ∀ k,¬(i<k ∧ k<j)) (q : Fin L) :
    exchangeRadii j i hij.ne.symm (canonicalEpsilonFamily r hr i j hij hadj) q =
      r (Equiv.swap i j q) := by
  unfold exchangeRadii
  rw [canonicalExchangeEndpoint_aligned r hr i j hij hadj]
  simp [rayEndpoints,norm_mul,baseDirection_norm,abs_of_pos (hr (Equiv.swap i j q))]

theorem canonicalExchangeDirections_eq (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (i j : Fin L) (hij : i<j) (hadj : ∀ k,¬(i<k ∧ k<j)) (q : Fin L) :
    exchangeDirections j i hij.ne.symm (canonicalEpsilonFamily r hr i j hij hadj) q =
      star (baseDirection i) * baseDirection (Equiv.swap i j q) := by
  unfold exchangeDirections
  rw [canonicalExchangeEndpoint_aligned r hr i j hij hadj,canonicalExchangeRadii_eq r hr i j hij hadj]
  unfold rayEndpoints
  have h : (↑(r (Equiv.swap i j q)):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (hr _).ne'
  field_simp
  ring

end
end AVCheck.ActualCanonicalRotationGeometry
