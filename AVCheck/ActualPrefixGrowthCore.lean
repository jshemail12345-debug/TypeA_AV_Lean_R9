import AVCheck.ActualStraightGrowthChain
import AVCheck.ActualGrowthOccTransport
import AVCheck.ActualConcreteChain

/-! Normalization and chronological composition of the actual straight
prefix and five-piece growth transport, independently of the particular
canonical exchange geometry. -/
namespace AVCheck.ActualPrefixGrowthOcc
noncomputable section
open Set Filter Complex
open scoped Topology BigOperators
open AVCheck.ActualStraightTransport AVCheck.ActualStraightMotion
open AVCheck.ActualSymmetricWeights AVCheck.ActualHighExchangePath
open AVCheck.ActualGrowthTransport AVCheck.ActualGrowthOccTransport
open AVCheck.ActualMovingGlobalODE AVCheck.ActualMovingContour AVCheck.ActualMovingCells
open AVCheck.ActualMovingCells.GrowthStage AVCheck.ActualMovingContour.ExchangeParams
open AVCheck.ActualMovingContour.ExchangeParams.GrowthStage
open AVCheck.ActualHorizontalTransport AVCheck.ActualTransportODE AVCheck.ActualConcreteChain
open AVCheck.ActualPeriodDilation
set_option maxHeartbeats 100000

variable {L k : ℕ} {p : ExchangeParams} {E : Type*} [Fintype E] [DecidableEq E]

/-- The incoming growth anchor is an equality of actual unnormalized
tuple rows. Evaluating that equality at the canonical representative
and cancelling the nonzero factorial restores exactly the normalized
straight-column anchor, with no new phase choice. -/
theorem normalized_growth_anchor
    (S : p.GrowthStage E) (e : Fin (L+1) ≃ StagePuncture E)
    (a : Fin (k+1)→ArcLabel E) (A : StageLogs E k) (AP : StagePairLogs k)
    (tau : ℝ) (htau : tau∈Ioc (0:ℝ) 1)
    {ends : Fin L→ℂ} {b : Fin (k+1)→Fin L} (C : StraightBranchChart ends b)
    (c : ℂ)
    (H : stageComplexRow S e a A AP tau htau c = complexTupleRow C c) :
    growthOccRow S e a A AP tau htau c = complexStraightColumn C c := by
  funext q
  unfold growthOccRow
  rw [congrFun H (representative q)]
  unfold complexTupleRow complexStraightColumn
  have hf : ((k+1).factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (k+1)
  rw [←mul_assoc,inv_mul_cancel₀ hf,one_mul]

/-- Transport composition uses the same concrete stage list and the
same operator as the paper. -/
theorem concrete_prefix_growth_apply
    (ss : List (StraightStage L)) (tt : List (ConcreteRadialStage (L+1)))
    (c : ℂ) (u : Occ (L+1) (k+1)→ℂ) :
    chainTransport (((ss.map StraightStage.concrete)++tt).map
      (ConcreteRadialStage.operator k)) c u =
      chainTransport (tt.map (ConcreteRadialStage.operator k)) c
        (chainTransport (ss.map (fun S=>S.concrete.operator k)) c u) := by
  rw [List.map_append,List.map_map,chainTransport_append]
  rfl

/-- The actual straight prefix and complete growth stages are joined in
occupation coordinates. This theorem consumes the exact tuple anchor
and the actual incoming straight transport; every intermediate moving
sheet and every real growth seam is constructed by the growth theorem. -/
theorem prefix_growth_occ_of_anchor
    (S : p.GrowthStage E) (e : Fin (L+1) ≃ StagePuncture E)
    (a : Fin (k+1)→ArcLabel E)
    (ss : List (StraightStage L))
    {ends : Fin L→ℂ} {b : Fin (k+1)→Fin L} (C : StraightBranchChart ends b)
    (initial : ℂ→Occ (L+1) (k+1)→ℂ)
    (A : StageLogs E k) (AP : StagePairLogs k)
    (HJ : JointStageSheets (completedPieceStage S .low) a A AP)
    (hprefix : ∀ c∈rightHalfPlane,
      complexStraightColumn C c =
        chainTransport (ss.map (fun S=>S.concrete.operator k)) c (initial c))
    (hanchor : ∀ c∈rightHalfPlane,
      stageComplexRow (completedPieceStage S .low) e a A AP S.τ S.hτ c =
        complexTupleRow C c) :
    ∃ G : FiveGrowthSheets S e a, ∀ c∈rightHalfPlane,
      growthOccRow (completedPieceStage S .tail) e a (G.logs .tail) (G.pairLogs .tail)
        1 growthOneMem c =
      chainTransport (((ss.map StraightStage.concrete)++
        fiveConcreteGrowthStages S e S.τ S.hτ.1 S.hτ.2).map
        (ConcreteRadialStage.operator k)) c (initial c) := by
  obtain ⟨G,hL,hP,hreal,HG⟩ :=
    exists_actual_fiveGrowth_occ_transport S e a A AP HJ S.τ S.hτ.1 S.hτ.2
  refine ⟨G,fun c hc=>?_⟩
  have hN := normalized_growth_anchor (completedPieceStage S .low) e a A AP S.τ S.hτ
    C c (hanchor c hc)
  have H := HG c hc
  rw [hN,hprefix c hc] at H
  rw [concrete_prefix_growth_apply]
  exact H

/-- The concrete moving puncture positions equal the time-retimed
physical configuration, not just the nominal stage endpoint. -/
theorem growthX_eq_retimed_puncture (S : p.GrowthStage E) (e : Fin (L+1) ≃ StagePuncture E)
    (tau : ℝ) (htau : tau∈Ioc (0:ℝ) 1) :
    growthX S e tau = (stageAtTime S tau htau).puncture ∘ e := by
  funext q
  exact (puncture_stageAtTime S (e q) tau htau).symm

/-- A true geometric join of a straight prefix with a five-piece
growth path, using the precise moving start and terminal positions. -/
theorem prefix_growth_positions_of_join
    (S : p.GrowthStage E) (e : Fin (L+1) ≃ StagePuncture E)
    (ss : List (StraightStage L))
    (x y : Fin (L+1)→ℂ)
    (hp : PositionsJoin (ss.map StraightStage.concrete) x
      (growthX (completedPieceStage S .low) e S.τ))
    (hf : growthX (completedPieceStage S .tail) e 1=y) :
    PositionsJoin ((ss.map StraightStage.concrete)++
      fiveConcreteGrowthStages S e S.τ S.hτ.1 S.hτ.2) x y := by
  have HG := fiveConcreteGrowthStages_join S e S.τ S.hτ.1 S.hτ.2
  rw [hf] at HG
  exact positionsJoin_append _ _ _ _ _ hp HG

end
end AVCheck.ActualPrefixGrowthOcc
