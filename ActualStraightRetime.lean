import AVCheck.ActualStraightGrowthAnchor

namespace AVCheck.ActualStraightTransport
noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology BigOperators
open AVCheck.ActualStraightMotion AVCheck.ActualStraightOcc AVCheck.ActualStraightPhase
open AVCheck.ActualStraightJoins AVCheck.ActualCanonicalBase AVCheck.ActualCanonicalEndpoint
open AVCheck.ActualPeriodBasis AVCheck.ActualPeriodBasisBridge AVCheck.ActualPeriodDilation
open AVCheck.ActualPeriodIndependence AVCheck.ActualCanonicalAnalytic AVCheck.ActualPeriods
open AVCheck.ActualHorizontalTransport AVCheck.ActualContourTransport AVCheck.ActualTransportODE
open AVCheck.ActualHighExchangePath AVCheck.ActualHighIdentification AVCheck.ActualSymmetricWeights
open AVCheck.ActualMovingHorizontal AVCheck.ActualMovingContour AVCheck.ActualMovingCells
open AVCheck.ActualPeriodContraction
set_option maxHeartbeats 120000
set_option maxRecDepth 10000
variable {L n k : ℕ}

open AVCheck.ActualMovingCells.GrowthStage AVCheck.ActualMovingContour.ExchangeParams AVCheck.ActualMovingContour.ExchangeParams.GrowthStage
open AVCheck.ActualMovingGlobalODE AVCheck.ActualMovingEndpoint AVCheck.ActualMovingChartBounds AVCheck.ActualGrowthTransport
/-- Changing the stored active length leaves the actual time domain and
moving contour at every positive time unchanged. -/
theorem timeDomain_retime {p : ExchangeParams} {E : Type*} [DecidableEq E]
    (S : p.GrowthStage E) (a : Fin n→ArcLabel E) (τ : ℝ) (hτ : τ∈Ioc (0:ℝ) 1) :
    timeDomain (stageAtTime S τ hτ) a=timeDomain S a := by
  unfold timeDomain
  simp_rw [arcPieces_stageAtTime]

theorem stageAtTime_twice {p : ExchangeParams} {E : Type*}
    (S : p.GrowthStage E) (s t : ℝ) (hs : s∈Ioc (0:ℝ) 1) (ht : t∈Ioc (0:ℝ) 1) :
    stageAtTime (stageAtTime S s hs) t ht=stageAtTime S t ht := by cases S; rfl

theorem movingPunctureDistance_retime {p : ExchangeParams} {E : Type*} [DecidableEq E]
    (S : p.GrowthStage E) (a : Fin n→ArcLabel E) (τ : ℝ) (hτ : τ∈Ioc (0:ℝ) 1)
    (z : ℝ×(Fin n→ℝ)) (hz : z.1∈Ioc (0:ℝ) 1) (i : Fin n) (j : StagePuncture E) :
    movingGlobalPunctureDistance (stageAtTime S τ hτ) a z i j =
      movingGlobalPunctureDistance S a z i j := by
  unfold movingGlobalPunctureDistance
  rw [movingArcPath_stageAtTime _ _ _ _ hz,movingArcPath_stageAtTime S _ _ _ hz,
    ←puncture_stageAtTime _ _ _ hz,←puncture_stageAtTime S _ _ hz,stageAtTime_twice]

theorem movingPairDistance_retime {p : ExchangeParams} {E : Type*} [DecidableEq E]
    (S : p.GrowthStage E) (a : Fin n→ArcLabel E) (τ : ℝ) (hτ : τ∈Ioc (0:ℝ) 1)
    (z : ℝ×(Fin n→ℝ)) (hz : z.1∈Ioc (0:ℝ) 1) (q : Fin n×Fin n) :
    movingGlobalPairDistance (stageAtTime S τ hτ) a z q =
      movingGlobalPairDistance S a z q := by
  unfold movingGlobalPairDistance
  rw [movingArcPath_stageAtTime (stageAtTime S τ hτ) _ _ _ hz, movingArcPath_stageAtTime (stageAtTime S τ hτ) _ _ _ hz,
    movingArcPath_stageAtTime S _ _ _ hz, movingArcPath_stageAtTime S _ _ _ hz, stageAtTime_twice]

theorem jointStageSheets_retime_iff {p : ExchangeParams} {E : Type*} [Fintype E] [DecidableEq E]
    (S : p.GrowthStage E) (a : Fin (k+1)→ArcLabel E) (τ : ℝ) (hτ : τ∈Ioc (0:ℝ) 1)
    (A : StageLogs E k) (AP : StagePairLogs k) :
    JointStageSheets (stageAtTime S τ hτ) a A AP ↔ JointStageSheets S a A AP := by
  have H := timeDomain_retime S a τ hτ
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [H] using h.punctureCont
    · simpa only [H] using h.pairCont
    · intro z hz i j
      have hh := h.punctureExp z (H.symm ▸ hz) i j
      rw [movingPunctureDistance_retime S a τ hτ z hz.1] at hh
      exact hh
    · intro z hz q hq
      have hh := h.pairExp z (H.symm ▸ hz) q hq
      rw [movingPairDistance_retime S a τ hτ z hz.1] at hh
      exact hh
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [H] using h.punctureCont
    · simpa only [H] using h.pairCont
    · intro z hz i j
      have hz' : z∈timeDomain S a := H ▸ hz
      rw [movingPunctureDistance_retime S a τ hτ z hz'.1]
      exact h.punctureExp z hz' i j
    · intro z hz q hq
      have hz' : z∈timeDomain S a := H ▸ hz
      rw [movingPairDistance_retime S a τ hτ z hz'.1]
      exact h.pairExp z hz' q hq

theorem stageComplexRow_retime {p : ExchangeParams} {E : Type*} [Fintype E] [DecidableEq E]
    (S : p.GrowthStage E) (e : Fin (L+1) ≃ StagePuncture E) (a : Fin (k+1)→ArcLabel E)
    (A : StageLogs E k) (AP : StagePairLogs k) (s t : ℝ) (hs : s∈Ioc (0:ℝ) 1) (ht : t∈Ioc (0:ℝ) 1)
    (c : ℂ) :
    stageComplexRow (stageAtTime S s hs) e a A AP t ht c=stageComplexRow S e a A AP t ht c := by
  funext l
  unfold stageComplexRow
  rw [stageAtTime_twice]

end
end AVCheck.ActualStraightTransport
