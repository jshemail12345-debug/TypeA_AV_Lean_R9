import AVCheck.ActualCanonicalBase
import AVCheck.ActualCanonicalFlux
import AVCheck.ActualShrinkEstimates

namespace AVCheck.ActualCanonicalBasis
noncomputable section
set_option maxHeartbeats 0
open Set Filter
open scoped BigOperators Topology Matrix
open AVCheck.ActualCanonicalFlux AVCheck.ActualCanonicalAnalytic
open AVCheck.ActualCanonicalInduction AVCheck.ActualCanonicalBase
open AVCheck.ActualPeriodCoordinates AVCheck.ActualPeriodIndependence
open AVCheck.ActualPeriodBasis AVCheck.ActualPeriodBasisBridge
open AVCheck.ActualPeriodContraction AVCheck.ActualPeriodDilation
open AVCheck.ActualSymmetricWeights AVCheck.ActualOccupancyCasimir
open AVCheck.ActualHighExchangePath AVCheck.Uniqueness
open AVCheck.ActualShrinkEstimates

local instance (L n : ℕ) : DecidableEq (Composition L n) := Classical.decEq _

/-- Actual canonical columns lie in the top contraction kernel at
every real positive exponent. Both the real c>2 boundary calculation
and its extension in the exponent have been checked internally. -/
theorem canonical_straightColumn_top {L k : ℕ} (c : ℝ) (hc : 0<c)
    (a : Fin L→ℂ) (ha : ∀ i, ‖a i‖=1) (hinj : Function.Injective a)
    (assignment : Fin (k+1)→Fin L) (r : Fin L→ℝ) (hr : r∈positiveRadii L) :
    contraction (straightColumn c (rayEndpoints a r) assignment
      (canonicalStraightChart a ha hinj assignment r hr))=0 :=
  canonicalColumn_top_of_real_top a ha hinj assignment r hr
    (fun t ht => canonical_straightColumn_top_gt_two t ht a ha hinj assignment r hr) c hc

theorem canonicalColumns_top (L k : ℕ) (a : Fin L→ℂ) (ha : ∀ i, ‖a i‖=1)
    (hinj : Function.Injective a) (r : Fin L→ℝ) (hr : r∈positiveRadii L) (c : ℝ) (hc : 0<c)
    (y : Composition L (k+1)) : contraction (canonicalColumns L k a ha hinj r hr c y)=0 :=
  canonical_straightColumn_top c hc a ha hinj (sortedRayAssignment y) r hr

/-- The actual period basis no longer requires a top-membership
hypothesis, just the literal determinant at the selected radii. -/
def actualCanonicalPeriodBasis (L k : ℕ) (a : Fin L→ℂ) (ha : ∀ i, ‖a i‖=1)
    (hinj : Function.Injective a) (r : Fin L→ℝ) (hr : r∈positiveRadii L) (c : ℝ) (hc : 0<c)
    (hdet : (canonicalPeriodMatrix L (k+1) a ha hinj (fun _=>c) c r).det≠0) :
    supported (K:=ℂ) L (k+1) ≃ₗ[ℂ] LinearMap.ker (contraction (n:=L+1) (s:=k)) :=
  periodBasis_from_minor L k (canonicalColumns L k a ha hinj r hr c)
    (canonicalColumns_top L k a ha hinj r hr c hc)
    (by rw [canonicalColumns_minor L k a ha hinj r hr hc]; exact hdet)

theorem actualCanonicalPeriodBasis_unit (L k : ℕ) (a : Fin L→ℂ) (ha : ∀ i, ‖a i‖=1)
    (hinj : Function.Injective a) (r : Fin L→ℝ) (hr : r∈positiveRadii L) (c : ℝ) (hc : 0<c)
    (hdet : (canonicalPeriodMatrix L (k+1) a ha hinj (fun _=>c) c r).det≠0)
    (y : Composition L (k+1)) :
    (actualCanonicalPeriodBasis L k a ha hinj r hr c hc hdet (supportedUnit y)).val =
      canonicalColumns L k a ha hinj r hr c y := by
  unfold actualCanonicalPeriodBasis
  exact periodBasis_from_minor_unit L k _ _ _ y

/-- With the diagonal block identity, both other fields of the
local analytic induction are actual proved facts, not input
conditions. The remaining input is precisely the row-independent
nonzero diagonal column factor. -/
def collapseFromActualDiagonal (L n : ℕ) (a : Fin (L+1)→ℂ)
    (ha : ∀ i, ‖a i‖=1) (hinj : Function.Injective a)
    (γ : Fin (L+2)→ℝ) (hγ : ∀ i, 0<γ i) (c : ℝ) (hc : 0<c)
    (scale : (Fin L→ℝ)→Composition (L+1) n→ℂ)
    (hnz : ∀ r∈positiveRadii L, ∀ b, scale r b≠0)
    (hdiag : ∀ r∈positiveRadii L, ∀ k : Fin (n+1),
      ∀ x y : {x : Composition (L+1) n // headGrade x=k.val},
      shrinkingLimitMatrix L n a γ c r x.val y.val =
        remainingCanonicalMatrix L n a ha hinj γ c k r
          (tailCompositionEquiv L n k.val (by omega) x)
          (tailCompositionEquiv L n k.val (by omega) y)*scale r y.val) :
    CanonicalCollapse L n a ha hinj γ c where
  limitMatrix := shrinkingLimitMatrix L n a γ c
  columnScale := scale
  scale_ne_zero := hnz
  zero_above := fun r _ x y h => shrinkingLimitMatrix_zero_above L n a γ c r x y h
  diagonal := hdiag
  convergence := fun r hr x y => canonicalShrunkMatrix_tendsto L n a ha hinj γ hγ hc hr x y

end
end AVCheck.ActualCanonicalBasis
