import AVCheck.ActualPeriodBasisComplete
import AVCheck.ActualCanonicalEndpoint
import AVCheck.ActualComplexScale

namespace AVCheck.ActualCanonicalExchangeInitial
noncomputable section
set_option maxHeartbeats 0
open AVCheck.ActualPeriodBasisComplete AVCheck.ActualCanonicalBasis
open AVCheck.ActualCanonicalEndpoint AVCheck.ActualCanonicalBase
open AVCheck.ActualCanonicalInduction AVCheck.ActualPeriodDilation AVCheck.ActualPeriodBasisBridge
open AVCheck.ActualPeriodIndependence AVCheck.ActualPeriodBasis
open AVCheck.ActualTransportODE AVCheck.ActualHighExchangePath
open AVCheck.ActualSymmetricWeights AVCheck.ActualOccupancyCasimir
open AVCheck.Uniqueness

local instance (L n : ℕ) : DecidableEq (Composition L n) := Classical.decEq _

/-- The actual initial configuration for the exchange proof may be
chosen with strictly ordered slopes, positive radii, a genuine
top-space basis and genuine weighted integral representatives of
every basis column. Neither determinant nor analyticity/top inputs
remain in this initial data. -/
structure CanonicalExchangeInitial (L k : ℕ) (c : ℝ) where
  radii : Fin (L+1)→ℝ
  positive : radii∈positiveRadii (L+1)
  nonsingular : (canonicalPeriodMatrix (L+1) (k+1) baseDirection baseDirection_norm
    (baseDirection_injective (L+1)) (fun _=>c) c radii).det≠0

theorem canonicalExchangeInitial_exists (L k : ℕ) (c : ℝ) (hc : 0<c) :
    Nonempty (CanonicalExchangeInitial L k c) := by
  obtain ⟨r,hr,hdet⟩ := canonicalPeriodMatrix_nonsingular L (k+1) baseDirection baseDirection_norm
    (baseDirection_injective (L+1)) (fun _=>c) (fun _=>hc) c hc
  exact ⟨⟨r,hr,hdet⟩⟩

def CanonicalExchangeInitial.base {L k : ℕ} {c : ℝ} (D : CanonicalExchangeInitial L k c) : Fin (L+2)→ℂ :=
  puncturePoint (rayEndpoints baseDirection D.radii)

theorem CanonicalExchangeInitial.base_regular {L k : ℕ} {c : ℝ} (D : CanonicalExchangeInitial L k c) :
    Function.Injective D.base :=
  canonicalBase_injective baseDirection baseDirection_norm (baseDirection_injective (L+1)) D.radii D.positive

def CanonicalExchangeInitial.basis {L k : ℕ} {c : ℝ} (D : CanonicalExchangeInitial L k c) (hc : 0<c) :
    supported (K:=ℂ) (L+1) (k+1) ≃ₗ[ℂ] LinearMap.ker (contraction (n:=L+2) (s:=k)) :=
  actualCanonicalPeriodBasis (L+1) k baseDirection baseDirection_norm (baseDirection_injective (L+1))
    D.radii D.positive c hc D.nonsingular

def CanonicalExchangeInitial.endpoint {L k : ℕ} {c : ℝ} (D : CanonicalExchangeInitial L k c)
    (y : Composition (L+1) (k+1)) :
    WeightedPeriodEndpoint (Occ (L+2) (k+1)) (Fin (k+1)→ℝ) :=
  canonicalWeightedEndpoint baseDirection baseDirection_norm (baseDirection_injective (L+1))
    (sortedRayAssignment y) D.radii D.positive

theorem CanonicalExchangeInitial.endpoint_basisUnit {L k : ℕ} {c : ℝ} (D : CanonicalExchangeInitial L k c)
    (hc : 0<c) (y : Composition (L+1) (k+1)) :
    (D.endpoint y).value (c:ℂ)=(D.basis hc (supportedUnit y)).val :=
  canonicalWeightedEndpoint_basisUnit (L+1) k baseDirection baseDirection_norm (baseDirection_injective (L+1))
    D.radii D.positive c hc D.nonsingular y

end
end AVCheck.ActualCanonicalExchangeInitial
