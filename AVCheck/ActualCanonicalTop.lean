import AVCheck.ActualPeriodTop
import AVCheck.ActualPeriodBasisBridge

namespace AVCheck.ActualCanonicalTop
noncomputable section
set_option maxHeartbeats 0
open AVCheck.ActualPeriodTop AVCheck.ActualPeriodBasisBridge
open AVCheck.ActualPeriodBasis AVCheck.ActualPeriodContraction
open AVCheck.ActualSymmetricWeights AVCheck.ActualPeriodIndependence
open AVCheck.ActualOccupancyCasimir AVCheck.ActualContourTransport
open AVCheck.ActualPeriodDilation AVCheck.ActualHorizontalTransport
open Set MeasureTheory

/-- Canonical ray branches and the local free-slot differential identity
are now joined without an analytic derivative hypothesis. -/
theorem canonical_freePrimitive_derivative {L k : ℕ} (c : ℝ)
    (a : Fin L → ℂ) (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a)
    (assignment : Fin (k+1) → Fin L) (r : Fin L → ℝ) (hr : r ∈ positiveRadii L)
    (b : Occ (L+1) k) (π : Equiv.Perm (Fin (k+1))) (t : Fin (k+1) → ℝ)
    (ht : t ∈ orderedRayChamber assignment) :
    HasDerivAt (fun u => freePrimitive c (rayEndpoints a r) assignment
      (canonicalStraightChart a ha hinj assignment r hr) b π (Function.update t (π 0) u))
      ((c:ℂ)*weightedFreeDivergence c (rayEndpoints a r) assignment
        (canonicalStraightChart a ha hinj assignment r hr) b π t) (t (π 0)) := by
  apply freePrimitive_derivative
  · exact canonicalStraightChart_puncture_derivative a ha hinj assignment r hr t ht (π 0)
  · exact canonicalStraightChart_pair_derivative a ha hinj assignment r hr t ht (π 0)

end
end AVCheck.ActualCanonicalTop
