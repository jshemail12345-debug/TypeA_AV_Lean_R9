import AVCheck.ActualShrinkDiagonalAssembly
import AVCheck.ActualCanonicalBasis

/-! The Appendix's actual period basis construction, including the
canonical collapsing-ray determinant and top-space identification,
now has no outstanding analytic induction or top-weight premise. -/
namespace AVCheck.ActualPeriodBasisComplete
noncomputable section
set_option maxHeartbeats 0
open AVCheck.ActualShrinkDiagonalAssembly AVCheck.ActualCanonicalBasis
open AVCheck.ActualCanonicalInduction AVCheck.ActualCanonicalBase
open AVCheck.ActualPeriodBasisBridge AVCheck.ActualPeriodBasis
open AVCheck.ActualPeriodIndependence AVCheck.ActualPeriodDilation
open AVCheck.ActualPeriodContraction AVCheck.ActualOccupancyCasimir
open AVCheck.ActualSymmetricWeights AVCheck.ActualHighExchangePath
open AVCheck.Uniqueness
open Set

local instance (L n : ℕ) : DecidableEq (Composition L n) := Classical.decEq _

/-- All three analytic readout fields of the actual shrinking-ray
matrix have been obtained: every entry converges, strict above-block
entries vanish, and the true diagonal block is the smaller canonical
matrix times a nonzero scalar independent of the row. -/
def canonicalCollapseActual (L n : ℕ) (a : Fin (L+1)→ℂ)
    (ha : ∀ i, ‖a i‖=1) (hinj : Function.Injective a)
    (γ : Fin (L+2)→ℝ) (hγ : ∀ i, 0<γ i) (c : ℝ) (hc : 0<c) :
    CanonicalCollapse L n a ha hinj γ c :=
  collapseFromActualDiagonal L n a ha hinj γ hγ c hc
    (fun r y => shrinkingDiagonalScale a ha r γ c y)
    (fun r _ y => shrinkingDiagonalScale_ne_zero a ha r γ hγ c hc y)
    (fun r hr k x y => shrinkingLimitMatrix_diagonal a ha hinj r hr γ c k x y)

/-- Genuine nonsingularity at some positive radii for the true
canonical period matrix, with arbitrary positive puncture exponents.
This is the manuscript's complete ray-shrinking induction. -/
theorem canonicalPeriodMatrix_nonsingular (L n : ℕ) (a : Fin (L+1)→ℂ)
    (ha : ∀ i, ‖a i‖=1) (hinj : Function.Injective a)
    (γ : Fin (L+2)→ℝ) (hγ : ∀ i, 0<γ i) (c : ℝ) (hc : 0<c) :
    ∃ r∈positiveRadii (L+1), (canonicalPeriodMatrix (L+1) n a ha hinj γ c r).det≠0 :=
  canonicalPeriodMatrix_nonsingular_induction
    (fun L n _ a ha hinj γ hγ c hc => ⟨canonicalCollapseActual L n a ha hinj γ hγ c hc⟩)
    L n a ha hinj γ hγ c hc

/-- A concrete regular puncture configuration and a true period
coordinate basis at every positive exponent, in all ranks with at
least one noncommon puncture. The normalized directions are fixed
once and for all, and the radii are chosen by the actual determinant
theorem above. -/
theorem actualCanonicalPeriodBasis_exists (L k : ℕ) (c : ℝ) (hc : 0<c) :
    ∃ r : Fin (L+1)→ℝ, ∃ hr : r∈positiveRadii (L+1),
      ∃ B : supported (K:=ℂ) (L+1) (k+1) ≃ₗ[ℂ]
          LinearMap.ker (contraction (n:=L+2) (s:=k)),
      Function.Injective (puncturePoint (rayEndpoints (@baseDirection (L+1)) r)) ∧
      ∀ y : Composition (L+1) (k+1), (B (supportedUnit y)).val =
        canonicalColumns (L+1) k baseDirection baseDirection_norm
          (baseDirection_injective (L+1)) r hr c y := by
  obtain ⟨r,hr,hdet⟩ := canonicalPeriodMatrix_nonsingular L (k+1)
    baseDirection baseDirection_norm (baseDirection_injective (L+1)) (fun _=>c) (fun _=>hc) c hc
  let B := actualCanonicalPeriodBasis (L+1) k baseDirection baseDirection_norm
    (baseDirection_injective (L+1)) r hr c hc hdet
  exact ⟨r,hr,B,canonicalBase_injective baseDirection baseDirection_norm
      (baseDirection_injective (L+1)) r hr,
    actualCanonicalPeriodBasis_unit (L+1) k baseDirection baseDirection_norm
      (baseDirection_injective (L+1)) r hr c hc hdet⟩

end
end AVCheck.ActualPeriodBasisComplete
