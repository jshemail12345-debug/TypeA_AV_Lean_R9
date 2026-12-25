import AVCheck.ActualEpsilonMotion
import AVCheck.ActualMovingChartBounds
import AVCheck.ActualFixedPunctureTransport

namespace AVCheck.ActualEpsilonBounds
noncomputable section
open Set Filter Complex MeasureTheory
open scoped BigOperators Topology
open AVCheck.ActualEpsilonMotion AVCheck.ActualEpsilonMotion.EpsilonFamily
open AVCheck.ActualMovingChartBounds AVCheck.ActualMovingChart
open AVCheck.ActualMovingCells AVCheck.ActualMovingCells.GrowthStage
open AVCheck.ActualMovingContour AVCheck.ActualMovingContour.ExchangeParams
open AVCheck.ActualMovingContour.ExchangeParams.GrowthStage
open AVCheck.ActualMovingHorizontal AVCheck.ActualHorizontalTransport
open AVCheck.ActualContourTransport AVCheck.ActualPeriods TypeAAV.ActualRadial
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
variable (F : EpsilonFamily E)

/-- All finite upper bounds on the epsilon motion hold on the
closed compact box, including the limiting zero gap. -/
structure EpsilonUpperBounds (B V : ℝ) : Prop where
  pDist : ∀ e∈Icc (0:ℝ) F.δ,∀ j q u,u∈Icc (0:ℝ) 1 →
    ‖F.epsSlotPath j e u-F.xPoint q‖≤B
  pairDist : ∀ e∈Icc (0:ℝ) F.δ,∀ j k u v,u∈Icc (0:ℝ) 1 → v∈Icc (0:ℝ) 1 →
    ‖F.epsSlotPath j e u-F.epsSlotPath k e v‖≤B
  vel : ∀ e∈Icc (0:ℝ) F.δ,∀ j u,u∈Icc (0:ℝ) 1 → ‖F.epsSlotVelocity j e u‖≤V
  tan : ∀ e∈Icc (0:ℝ) F.δ,∀ j u,u∈Icc (0:ℝ) 1 → ‖F.epsSlotTangent j e u‖≤V
  mixed : ∀ e∈Icc (0:ℝ) F.δ,∀ j u,u∈Icc (0:ℝ) 1 → ‖F.epsSlotMixed j e u‖≤V

theorem actual_epsilon_upper_bounds : ∃ B V : ℝ,1≤B ∧ 0≤V ∧ EpsilonUpperBounds F B V := by
  let T := Icc (0:ℝ) F.δ
  let U := Icc (0:ℝ) 1
  have hT : IsCompact T := isCompact_Icc
  have hU : IsCompact U := isCompact_Icc
  have hTT := hT.prod hU
  obtain ⟨X,hX,hx⟩ := finite_compact_norm_bound T hT
    (fun q : StagePuncture E => fun _=>F.xPoint q) (fun _=>continuousOn_const)
  obtain ⟨Y,hY,hy⟩ := finite_compact_norm_bound (T×ˢ U) hTT
    (fun j : Slot E=>fun z=>F.epsSlotPath j z.1 z.2)
    (fun j=>(F.epsSlotPath_joint_continuous j).continuousOn)
  obtain ⟨V1,hV1,hv1⟩ := finite_compact_norm_bound (T×ˢ U) hTT
    (fun j : Slot E=>fun z=>F.epsSlotVelocity j z.1 z.2)
    (fun j=>(F.epsSlotVelocity_joint_continuous j).continuousOn)
  obtain ⟨V2,hV2,hv2⟩ := finite_compact_norm_bound (T×ˢ U) hTT
    (fun j : Slot E=>fun z=>F.epsSlotTangent j z.1 z.2)
    (fun j=>(F.epsSlotTangent_joint_continuous j).continuousOn)
  obtain ⟨V3,hV3,hv3⟩ := finite_compact_norm_bound (T×ˢ U) hTT
    (fun j : Slot E=>fun z=>F.epsSlotMixed j z.1 z.2)
    (fun j=>(F.epsSlotMixed_joint_continuous j).continuousOn)
  refine ⟨2*(X+Y),V1+V2+V3,by linarith,by linarith,?_⟩
  constructor
  · intro e he j q u hu
    exact (norm_sub_le _ _).trans (by linarith [hy j (e,u) ⟨he,hu⟩,hx q e he])
  · intro e he j k u v hu hv
    exact (norm_sub_le _ _).trans (by linarith [hy j (e,u) ⟨he,hu⟩,hy k (e,v) ⟨he,hv⟩])
  · intro e he j u hu
    linarith [hv1 j (e,u) ⟨he,hu⟩]
  · intro e he j u hu
    linarith [hv2 j (e,u) ⟨he,hu⟩]
  · intro e he j u hu
    linarith [hv3 j (e,u) ⟨he,hu⟩]

theorem EpsilonUpperBounds.chart_bounds {B V : ℝ} (h : EpsilonUpperBounds F B V)
    (hV : 0≤V) (a : Fin n→ArcLabel E) (k : cellOf F.reference a)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ) (eps : ℝ) (he : eps∈Icc (0:ℝ) F.δ)
    (t : Fin n→ℝ) (ht : ∀ i,t i∈Icc (0:ℝ) 1) :
    (F.epsChart a k L LP).AtBounds B V eps t := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro f
    rcases f with ⟨i,j⟩ | ⟨q,hq⟩
    · exact h.pDist eps he (slotOf F.reference a k i) j (t i) (ht i)
    · exact h.pairDist eps he (slotOf F.reference a k q.2) (slotOf F.reference a k q.1)
        (t q.2) (t q.1) (ht q.2) (ht q.1)
  · intro j
    simpa [epsChart] using hV
  · intro i
    exact h.vel eps he (slotOf F.reference a k i) (t i) (ht i)
  · intro i
    exact h.tan eps he (slotOf F.reference a k i) (t i) (ht i)
  · intro i
    exact h.mixed eps he (slotOf F.reference a k i) (t i) (ht i)

/-- All actual regular and internal corner points where the global
sheet is legitimate. This is independent of the numerical gap. -/
def epsFaceDomain (a : Fin n→ArcLabel E) (k : cellOf F.reference a) : Set (ℝ×(Fin n→ℝ)) :=
  F.interval ×ˢ { t | (∀ i,t i∈Icc (0:ℝ) 1) ∧
    cellTranslate k t∈globalChamber (fun i=>arcPieces F.reference (a i)) (arcOrder a)}

theorem epsFaceDomain_contains_open (a : Fin n→ArcLabel E) (k : cellOf F.reference a)
    (hk : admissibleCell (arcOrder a) k) (eps : ℝ) (he : eps∈F.interval)
    (t : Fin n→ℝ) (ht : t∈unitChamber (mixedCellOrder (slotOf F.reference a k))) :
    (eps,t)∈epsFaceDomain F a k :=
  ⟨he,fun i=>⟨(ht.1 i).1.le,(ht.1 i).2.le⟩,(openCell_subset_boundaryDomain F.reference a k hk ht).2⟩

theorem epsChart_position_closed (a : Fin n→ArcLabel E) (k : cellOf F.reference a)
    (eps : ℝ) (t : Fin n→ℝ) (i : Fin n) (hi : t i∈Icc (0:ℝ) 1) :
    F.epsArcPath (a i) eps (cellTranslate k t i)=F.epsSlotPath (slotOf F.reference a k i) eps (t i) := by
  have H : cellTranslate k t i∈Icc ((k i).val:ℝ) ((k i).val+1:ℝ) := by
    rw [cellTranslate_apply]
    exact ⟨by linarith [hi.1],by linarith [hi.2]⟩
  rw [F.epsArcPath_on_closed_cell _ (k i).isLt eps H,cellTranslate_apply,add_sub_cancel_right]
  rfl

theorem epsChart_jointContinuous (a : Fin n→ArcLabel E) (k : cellOf F.reference a)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
    (hL : ∀ i j,ContinuousOn (fun z=>L z i j) (F.epsDomain a))
    (hLP : ∀ q∈orderedPairs n,ContinuousOn (fun z=>LP z q) (F.epsDomain a)) :
    JointChartContinuous (F.epsChart a k L LP) (epsFaceDomain F a k) := by
  let D := epsFaceDomain F a k
  let f : ℝ×(Fin n→ℝ)→ℝ×(Fin n→ℝ) := fun z=>(z.1,cellTranslate k z.2)
  have hf : Continuous f := continuous_fst.prodMk ((cellTranslate_continuous k).comp continuous_snd)
  have hm : MapsTo f D (F.epsDomain a) := fun z hz=>⟨hz.1,hz.2.2⟩
  have hc (i : Fin n) : Continuous (fun z : ℝ×(Fin n→ℝ)=>(z.1,z.2 i)) :=
    continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)
  constructor
  · intro j; exact continuousOn_const
  · intro j; exact continuousOn_const
  · intro i; exact ((F.epsSlotPath_joint_continuous (slotOf F.reference a k i)).comp (hc i)).continuousOn
  · intro i; exact ((F.epsSlotVelocity_joint_continuous (slotOf F.reference a k i)).comp (hc i)).continuousOn
  · intro i; exact ((F.epsSlotTangent_joint_continuous (slotOf F.reference a k i)).comp (hc i)).continuousOn
  · intro i; exact ((F.epsSlotMixed_joint_continuous (slotOf F.reference a k i)).comp (hc i)).continuousOn
  · intro q
    rcases q with ⟨i,j⟩|⟨i,j⟩
    · exact (hL i j).comp hf.continuousOn hm
    · by_cases h : i<j
      · simpa [epsChart,MovingCell.sheets,sheetLogs,h] using
          ((hLP (i,j) (by simp [orderedPairs,h])).comp hf.continuousOn hm).add continuousOn_const
      · simpa [epsChart,MovingCell.sheets,sheetLogs,h] using
          (continuousOn_const : ContinuousOn (fun _ : ℝ×(Fin n→ℝ)=>(0:ℂ)) D)

theorem epsChart_jointDisjoint (a : Fin n→ArcLabel E) (k : cellOf F.reference a)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ) :
    JointChartDisjoint (F.epsChart a k L LP) (epsFaceDomain F a k) := by
  constructor
  · intro z hz i j h
    have hm : (z.1,cellTranslate k z.2)∈F.epsDomain a := ⟨hz.1,hz.2.2⟩
    have H := F.epsGlobalPuncture_nonzero a hm i j
    apply H
    unfold epsGlobalPunctureDistance
    rw [epsChart_position_closed F a k z.1 z.2 i (hz.2.1 i)]
    exact sub_eq_zero.mpr h
  · intro z hz i j h
    have hm : (z.1,cellTranslate k z.2)∈F.epsDomain a := ⟨hz.1,hz.2.2⟩
    rcases lt_trichotomy i j with hij|hij|hij
    · exfalso
      have H := F.epsGlobalPair_nonzero a hm (i,j) hij
      apply H
      unfold epsGlobalPairDistance
      rw [epsChart_position_closed F a k z.1 z.2 i (hz.2.1 i),
        epsChart_position_closed F a k z.1 z.2 j (hz.2.1 j)]
      exact sub_eq_zero.mpr h
    · exact hij
    · exfalso
      have H := F.epsGlobalPair_nonzero a hm (j,i) hij
      apply H
      unfold epsGlobalPairDistance
      rw [epsChart_position_closed F a k z.1 z.2 j (hz.2.1 j),
        epsChart_position_closed F a k z.1 z.2 i (hz.2.1 i)]
      exact sub_eq_zero.mpr h.symm

end
end AVCheck.ActualEpsilonBounds
