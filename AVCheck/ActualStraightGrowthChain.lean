import AVCheck.ActualStraightRetime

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
def finishStar (S : StraightStage L) : StraightStar L where
  ends := S.finish
  nonzero := fun i=>by simpa using S.nonzero 1 (by norm_num) i
  separate := fun i j hij u v hu hv=>by
    simpa using S.separate 1 (by norm_num) i j hij u v hu hv

open AVCheck.ActualGrowthTransport

/-- Actual initial growth anchor on the canonical low piece, using the
outgoing coherent straight-prefix chart. Every relevant branch is
matched on the whole chamber, not assigned at a single point only. -/
theorem actual_prefix_low_anchor (r : Fin L→ℝ) (hr : r∈positiveRadii L) (i j : Fin L)
    (hij : i<j) (hadj : ∀ k,¬(i<k ∧ k<j)) (eps : ℝ) (he : 0<eps)
    (hx : eps<alignedLength r i i) (hR : eps<alignedLength r i j)
    (hb : eps<relativeSlope (baseSlope i) (baseSlope j)) (hgap : eps<lowerGap L)
    (δ : ℝ) (hd : 0<δ) (hdx : δ<alignedLength r i i)
    (hτ : δ/alignedLength r i i∈Ioc (0:ℝ) 1) (b : Fin (k+1)→Fin L)
    (C : CoherentChart (fun k=>ray (nextSlope i j eps k) (nextLength r i j δ k)) b) :
    let S := adjacentGrowthStage r hr i j hij hadj eps he hx hR hb hgap .low (δ/alignedLength r i i) hτ
    let e := stagePunctureEquiv i j hij.ne
    let a := stageArcLabel i j ∘ b
    ∃ (A : StageLogs (External i j) k) (AP : StagePairLogs k),
      JointStageSheets (completedPieceStage S .low) a A AP ∧
      ∀ c∈rightHalfPlane, stageComplexRow (completedPieceStage S .low) e a A AP S.τ S.hτ c =
        complexTupleRow C.toStraightBranchChart c := by
  intro S e a
  let X := finishStar (canonicalExtendOthers r hr i j hij hadj eps he hgap δ hd)
  have hX : X.ends=(fun k=>ray (nextSlope i j eps k) (nextLength r i j δ k)) := rfl
  let C' : CoherentChart X.ends b := C.cast hX.symm
  have hp (q : Fin (L+1)) : S.puncture (e q)=puncturePoint X.ends q := by
    have H := prefix_growth_join r hr i j hij hadj eps he hx hR hb hgap δ hd hdx hτ
    change (canonicalExtendOthers r hr i j hij hadj eps he hgap δ hd).concrete.position 1=S.puncture∘e at H
    have hh : (1:ℝ)=(canonicalExtendOthers r hr i j hij hadj eps he hgap δ hd).concrete.duration := rfl
    rw [hh,StraightStage.concrete_finish] at H
    exact (congrFun H q).symm
  have hy (q : Fin L) (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
      arcPath S (stageArcLabel i j q) u=(u:ℂ)*X.ends q :=
    prefix_growth_curve_join r hr i j hij hadj eps he hx hR hb hgap δ hτ q u hu
  have hpiece (q : Fin L) : arcPieces S (stageArcLabel i j q)=1 :=
    prefix_growth_one_piece r hr i j hij hadj eps he hx hR hb hgap δ hτ q
  obtain ⟨A,AP,hAc,hAPc,hAe,hAPe,hL,hP⟩ :=
    grow_sheets_from_straight S (stageArcLabel i j) (stageArcLabel_injective i j hij.ne)
      hpiece e X.ends hp hy b C'.toStraightBranchChart C'.punctContinuous C'.pairContinuous
  have HJ : JointStageSheets S a A AP := ⟨hAc,hAPc,hAe,hAPe⟩
  let T := completedPieceStage S .low
  have hRetime : stageAtTime T S.τ S.hτ=S := rfl
  have HJ' : JointStageSheets T a A AP :=
    (jointStageSheets_retime_iff T a S.τ S.hτ A AP).mp (by rw [hRetime]; exact HJ)
  refine ⟨A,AP,HJ',fun c hc=>?_⟩
  have H := onePiece_stageComplexRow_eq_tuple S e (stageArcLabel i j)
    (stageArcLabel_injective i j hij.ne) hpiece X hp hy b C' A AP HJ hL hP c hc
  have H' := stageComplexRow_retime T e a A AP S.τ S.τ S.hτ S.hτ c
  rw [hRetime] at H'
  have E : complexTupleRow C'.toStraightBranchChart c=complexTupleRow C.toStraightBranchChart c := by
    funext l
    exact congrArg (fun v=>((k+1).factorial:ℂ)*v) (complexStraightRow_cast hX.symm C l c)
  exact H'.symm.trans (H.trans E)

end
end AVCheck.ActualStraightTransport
