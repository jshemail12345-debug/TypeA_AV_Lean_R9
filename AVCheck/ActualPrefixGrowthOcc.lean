import AVCheck.ActualPrefixGrowthCore

namespace AVCheck.ActualPrefixGrowthOcc
noncomputable section
open Set Filter Complex
open scoped Topology BigOperators
open AVCheck.ActualStraightTransport AVCheck.ActualStraightJoins AVCheck.ActualStraightMotion
open AVCheck.ActualStraightOcc AVCheck.ActualCanonicalBase AVCheck.ActualCanonicalEndpoint
open AVCheck.ActualPeriodBasis AVCheck.ActualPeriodBasisBridge AVCheck.ActualPeriodIndependence
open AVCheck.ActualPeriodDilation
open AVCheck.ActualGrowthTransport AVCheck.ActualGrowthOccTransport
open AVCheck.ActualMovingContour AVCheck.ActualMovingCells AVCheck.ActualMovingHorizontal
open AVCheck.ActualMovingCells.GrowthStage
open AVCheck.ActualMovingContour.ExchangeParams AVCheck.ActualMovingContour.ExchangeParams.GrowthStage
open AVCheck.ActualHighExchangePath AVCheck.ActualHighIdentification AVCheck.ActualSymmetricWeights
open AVCheck.ActualTransportODE AVCheck.ActualHorizontalTransport AVCheck.ActualConcreteChain
open AVCheck.ActualMovingGlobalODE AVCheck.ActualMovingEndpoint
set_option maxHeartbeats 150000
set_option maxRecDepth 10000
variable {L k : ℕ}

/-- The same actual straight prefix and five growth stages, now
normalized in the paper's occupation coordinates. The incoming
period is exactly the canonical weighted endpoint. -/
theorem actual_prefix_growth_occ_transport (r : Fin L→ℝ) (hr : r∈positiveRadii L) (i j : Fin L)
    (hij : i<j) (hadj : ∀ k,¬(i<k ∧ k<j)) (eps : ℝ) (he : 0<eps)
    (hx : eps<alignedLength r i i) (hR : eps<alignedLength r i j)
    (hb : eps<relativeSlope (baseSlope i) (baseSlope j)) (hgap : eps<lowerGap L)
    (δ : ℝ) (hd : 0<δ) (hdx : δ<alignedLength r i i)
    (hτ : δ/alignedLength r i i∈Ioc (0:ℝ) 1) (b : Fin (k+1)→Fin L) :
    let S := adjacentGrowthStage r hr i j hij hadj eps he hx hR hb hgap .low (δ/alignedLength r i i) hτ
    let e := stagePunctureEquiv i j hij.ne
    let a := stageArcLabel i j ∘ b
    let ss := prefixStraightStages r hr i j hij hadj eps he hgap δ hd
    let paths := (ss.map StraightStage.concrete)++fiveConcreteGrowthStages S e S.τ S.hτ.1 S.hτ.2
    ∃ G : FiveGrowthSheets S e a,∀ c∈rightHalfPlane,
      growthOccRow (completedPieceStage S .tail) e a (G.logs .tail) (G.pairLogs .tail) 1 growthOneMem c =
        chainTransport (paths.map (ConcreteRadialStage.operator k)) c
          ((canonicalWeightedEndpoint baseDirection baseDirection_norm (baseDirection_injective L) b r hr).value c) := by
  intro S e a ss paths
  obtain ⟨C,hC⟩ := actual_prefix_straight_transport r hr i j hij hadj eps he hgap δ hd b
  obtain ⟨A,AP,HJ,H0⟩ := actual_prefix_low_anchor r hr i j hij hadj eps he hx hR hb hgap δ hd hdx hτ b C
  exact prefix_growth_occ_of_anchor S e a ss C.toStraightBranchChart
    ((canonicalWeightedEndpoint baseDirection baseDirection_norm (baseDirection_injective L) b r hr).value)
    A AP HJ (fun c hc => (hC c hc).1) H0

/-- All positions match through the prefix, every literal growth
stage, and the start of the final common scalar motion. -/
theorem actual_prefix_growth_positions (r : Fin L→ℝ) (hr : r∈positiveRadii L) (i j : Fin L)
    (hij : i<j) (hadj : ∀ k,¬(i<k ∧ k<j)) (eps : ℝ) (he : 0<eps)
    (hx : eps<alignedLength r i i) (hR : eps<alignedLength r i j)
    (hb : eps<relativeSlope (baseSlope i) (baseSlope j)) (hgap : eps<lowerGap L)
    (δ : ℝ) (hd : 0<δ) (hdx : δ<alignedLength r i i)
    (hτ : δ/alignedLength r i i∈Ioc (0:ℝ) 1) :
    let S := adjacentGrowthStage r hr i j hij hadj eps he hx hR hb hgap .low (δ/alignedLength r i i) hτ
    let e := stagePunctureEquiv i j hij.ne
    let ss := prefixStraightStages r hr i j hij hadj eps he hgap δ hd
    let paths := (ss.map StraightStage.concrete)++fiveConcreteGrowthStages S e S.τ S.hτ.1 S.hτ.2
    PositionsJoin paths (puncturePoint (rayEndpoints baseDirection r))
      ((canonicalInverseRotate r hr i j).concrete.position 0) := by
  intro S e ss paths
  have HP := (prefixStraightStages_join r hr i j hij hadj eps he hgap δ hd).punctures
  have hJ := prefix_growth_join r hr i j hij hadj eps he hx hR hb hgap δ hd hdx hτ
  have Hstart := growthX_eq_retimed_puncture (completedPieceStage S .low) e S.τ S.hτ
  have htime : stageAtTime (completedPieceStage S .low) S.τ S.hτ=S := rfl
  rw [htime] at Hstart
  have HHaux := StraightStage.concrete_finish
    (canonicalExtendOthers r hr i j hij hadj eps he hgap δ hd)
  have HH : puncturePoint (fun k=>ray (nextSlope i j eps k) (nextLength r i j δ k))=S.puncture ∘ e :=
    HHaux.symm.trans hJ
  have HP' : PositionsJoin (ss.map StraightStage.concrete)
      (puncturePoint (rayEndpoints baseDirection r)) (growthX (completedPieceStage S .low) e S.τ) := by
    rw [Hstart,←HH]
    exact HP
  have Hfinish := growthX_eq_retimed_puncture (completedPieceStage S .tail) e 1 growthOneMem
  have hterminal :
      stageAtTime (completedPieceStage S .tail) 1 growthOneMem =
        adjacentGrowthStage r hr i j hij hadj eps he hx hR hb hgap .tail 1 (by norm_num) := rfl
  rw [hterminal] at Hfinish
  have Hfinish' : growthX (completedPieceStage S .tail) e 1 =
      (canonicalInverseRotate r hr i j).concrete.position 0 :=
    Hfinish.trans (growth_terminal_inverse_join r hr i j hij hadj eps he hx hR hb hgap)
  exact prefix_growth_positions_of_join S e ss _ _ HP' Hfinish'

end
end AVCheck.ActualPrefixGrowthOcc
