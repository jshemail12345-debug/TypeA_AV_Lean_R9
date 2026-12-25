import AVCheck.ActualGrowthTransport
import AVCheck.ActualStraightOcc

/-! The five explicit regular puncture stages in the occupation
coordinates of the paper. Their exact position joins and the
normalized true period path produce the real-c horizontal follower
required by the concrete high exchange system. -/
namespace AVCheck.ActualGrowthOccTransport
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology BigOperators
open AVCheck.ActualGrowthTransport AVCheck.ActualGrowthSeam AVCheck.ActualMovingGlobalODE
open AVCheck.ActualMovingHorizontal AVCheck.ActualMovingContour AVCheck.ActualMovingCells
open AVCheck.ActualMovingCells.GrowthStage
open AVCheck.ActualMovingContour.ExchangeParams AVCheck.ActualMovingContour.ExchangeParams.GrowthStage
open AVCheck.ActualHorizontalTransport AVCheck.ActualTransportODE AVCheck.ActualHighExchangePath
open AVCheck.ActualStraightOcc AVCheck.ActualSymmetricWeights AVCheck.ActualTopSymbol
open AVCheck.ActualHighIdentification AVCheck.ActualHighCollision AVCheck.ActualPeriods
open AVCheck.ActualOccupancyCasimir
set_option maxHeartbeats 800000

variable {p : ExchangeParams} {E : Type*} [Fintype E] [DecidableEq E]
variable {n d : ℕ} (S : p.GrowthStage E) (e : Fin d ≃ StagePuncture E)
variable (a : Fin (n+1)→ArcLabel E)

/-- The complete noninitial piece, as a literal regular concrete
puncture path with its actual derivative. -/
def completeGrowthConcrete (hS : S.active≠.low) : ConcreteRadialStage d where
  duration := 1
  duration_nonneg := zero_le_one
  position := growthX S e
  velocity := growthV S e
  position_continuous := (growthX_continuous S e).continuousOn
  velocity_continuous := (growthV_continuous S e).continuousOn
  regular := growthX_injective S e hS
  differentiable := fun t _ j => S.movingPuncture_tau (e j) t

/-- The first piece starts from a strictly positive length. -/
def positiveGrowthConcrete (alpha beta : ℝ) (hα : 0<alpha) (hab : alpha≤beta)
    (hβ : beta≤1) : ConcreteRadialStage d where
  duration := beta-alpha
  duration_nonneg := sub_nonneg.mpr hab
  position := fun s => growthX S e (alpha+s)
  velocity := fun s => growthV S e (alpha+s)
  position_continuous := ((growthX_continuous S e).comp (continuous_const.add continuous_id)).continuousOn
  velocity_continuous := ((growthV_continuous S e).comp (continuous_const.add continuous_id)).continuousOn
  regular := fun s hs => (S.movingPuncture_injective
    ⟨by linarith [hs.1],by linarith [hs.2]⟩ (Or.inr (by linarith [hs.1]))).comp e.injective
  differentiable := by
    intro s hs j
    have htime : HasDerivAt (fun u : ℝ => alpha+u) 1 s := by
      simpa using (hasDerivAt_id s).const_add alpha
    simpa [growthX,growthV,smul_eq_mul] using
      (S.movingPuncture_tau (e j) (alpha+s)).scomp s htime

/-- The actual list of concrete puncture paths for the five
regular pieces (the initial piece truncated at length α). -/
def fiveConcreteGrowthStages (alpha : ℝ) (hα : 0<alpha) (hα1 : alpha≤1) :
    List (ConcreteRadialStage d) :=
  [positiveGrowthConcrete (completedPieceStage S .low) e alpha 1 hα hα1 le_rfl,
    completeGrowthConcrete (completedPieceStage S .circ) e (by simp),
    completeGrowthConcrete (completedPieceStage S .up) e (by simp),
    completeGrowthConcrete (completedPieceStage S .connect) e (by simp),
    completeGrowthConcrete (completedPieceStage S .tail) e (by simp)]

/-- Literal equality of all puncture positions at every internal
piece seam, established by the actual predecessor geometry. -/
theorem growthX_previous_endpoint (hS : S.active≠.low) :
    growthX S e 0=growthX (previousStage S) e 1 := by
  funext j
  unfold growthX
  rw [movingPuncture_previous_zero S hS]
  exact ((previousStage S).movingPuncture_at_stage (e j)).symm

theorem fiveConcreteGrowthStages_join (alpha : ℝ) (hα : 0<alpha) (hα1 : alpha≤1) :
    PositionsJoin (fiveConcreteGrowthStages S e alpha hα hα1)
      (growthX (completedPieceStage S .low) e alpha)
      (growthX (completedPieceStage S .tail) e 1) := by
  change growthX (completedPieceStage S .low) e (alpha+0)=growthX (completedPieceStage S .low) e alpha ∧
    growthX (completedPieceStage S .circ) e 0=growthX (completedPieceStage S .low) e (alpha+(1-alpha)) ∧
    growthX (completedPieceStage S .up) e 0=growthX (completedPieceStage S .circ) e 1 ∧
    growthX (completedPieceStage S .connect) e 0=growthX (completedPieceStage S .up) e 1 ∧
    growthX (completedPieceStage S .tail) e 0=growthX (completedPieceStage S .connect) e 1 ∧
    growthX (completedPieceStage S .tail) e 1=growthX (completedPieceStage S .tail) e 1
  rw [add_zero,show alpha+(1-alpha)=1 by ring]
  exact ⟨rfl,growthX_previous_endpoint (completedPieceStage S .circ) e (by simp),
    growthX_previous_endpoint (completedPieceStage S .up) e (by simp),
    growthX_previous_endpoint (completedPieceStage S .connect) e (by simp),
    growthX_previous_endpoint (completedPieceStage S .tail) e (by simp),rfl⟩

/-- Re-use the *same* concrete stages in ordered tuple space. -/
def ConcreteRadialStage.tupleOperator (P : ConcreteRadialStage d) (n : ℕ) :
    TransportStage (GrowthRowSpace n d) :=
  makeRadialStage P.duration P.duration_nonneg P.position P.velocity occupancyPairMatrix
    P.position_continuous P.velocity_continuous P.regular

theorem fiveConcreteGrowthStages_tuple_eq (alpha : ℝ) (hα : 0<alpha) (hα1 : alpha≤1) :
    (fiveConcreteGrowthStages S e alpha hα hα1).map (fun P=>ConcreteRadialStage.tupleOperator P n) =
      fiveGrowthStages S e n alpha hα hα1 := rfl

/-- Actual tuple row symmetry follows inside every cell from
the finite sum over permutations, before integration. -/
theorem stageGlobalRow_same_occ (L : StageLogs E n) (LP : StagePairLogs n)
    (c : ℝ) (t : ℝ) (l l' : Fin (n+1)→Fin d) (h : occurrence l=occurrence l') :
    stageGlobalRow S e a L LP c t l=stageGlobalRow S e a L LP c t l' := by
  classical
  unfold stageGlobalRow
  apply Finset.sum_congr rfl
  intro k hk
  unfold stageCellRow
  split
  · exact integral_congr_ae (Eventually.of_forall (fun u =>
      sumPulled_same_occ _ c l l' h t u))
  · rfl

/-- Normalized literal period column in the occupation coordinates
of the high exchange problem. The tuple stage row is unnormalized;
the factorial here restores exactly the paper's normalized average. -/
def growthOccRow (L : StageLogs E n) (LP : StagePairLogs n)
    (tau : ℝ) (htau : tau∈Ioc (0:ℝ) 1) (c : ℂ) (b : Occ d (n+1)) : ℂ :=
  ((n+1).factorial:ℂ)⁻¹ * stageComplexRow S e a L LP tau htau c (representative b)

def growthOccRealRow (L : StageLogs E n) (LP : StagePairLogs n)
    (c tau : ℝ) (b : Occ d (n+1)) : ℂ :=
  ((n+1).factorial:ℂ)⁻¹ * stageGlobalRow S e a L LP c tau (representative b)

theorem growthOccRow_real (L : StageLogs E n) (LP : StagePairLogs n)
    (hs : JointStageSheets S a L LP) (tau : ℝ) (htau : tau∈Ioc (0:ℝ) 1)
    (c : ℝ) (hc : 2<c) :
    growthOccRow S e a L LP tau htau (c:ℂ)=growthOccRealRow S e a L LP c tau := by
  funext b
  unfold growthOccRow growthOccRealRow
  rw [stageComplexRow_real S e a L LP hs tau htau c hc]

theorem growthOccRow_analytic (L : StageLogs E n) (LP : StagePairLogs n)
    (hs : JointStageSheets S a L LP) (tau : ℝ) (htau : tau∈Ioc (0:ℝ) 1) :
    AnalyticOnNhd ℂ (growthOccRow S e a L LP tau htau) rightHalfPlane := by
  apply analyticOnNhd_pi_iff.mpr
  intro b c hc
  have H := analyticOnNhd_pi_iff.mp (stageComplexRow_analytic S e a L LP hs tau htau)
  exact analyticAt_const.mul (H (representative b) c hc)

/-- The actual complete-piece Occ path: the normalized period
value at zero is taken from the preceding completed contour. -/
def completeOccCurve (G : FiveGrowthSheets S e a) (j : Piece) (c : ℝ) :
    ℝ→Occ d (n+1)→ℂ :=
  fun t b => ((n+1).factorial:ℂ)⁻¹ *
    extendAtZero (stageGlobalRow (completedPieceStage S j) e a (G.logs j) (G.pairLogs j) c)
      (stageGlobalRow (completedPieceStage S (predecessorPiece j)) e a
        (G.logs (predecessorPiece j)) (G.pairLogs (predecessorPiece j)) c 1) t (representative b)

theorem completeOccCurve_solution (G : FiveGrowthSheets S e a) (j : Piece)
    (hj : j≠.low) (c : ℝ) (hc : 2<c) :
    RadialPathSolution 1 (growthX (completedPieceStage S j) e)
      (growthV (completedPieceStage S j) e) occPairMatrix (c:ℂ) (completeOccCurve S e a G j c) := by
  let B := completedPieceStage S j
  let A := completedPieceStage S (predecessorPiece j)
  let U := extendAtZero (stageGlobalRow B e a (G.logs j) (G.pairLogs j) c)
    (stageGlobalRow A e a (G.logs (predecessorPiece j)) (G.pairLogs (predecessorPiece j)) c 1)
  have hU : RadialPathSolution 1 (growthX B e) (growthV B e) occupancyPairMatrix (c:ℂ) U :=
    stageGlobalRow_extended_radialPathSolution B e a (G.logs j) (G.pairLogs j) (G.joint j)
      c hc _ (G.seam j hj c hc)
  have hsym : ∀ t l l', occurrence l=occurrence l'→U t l=U t l' := by
    intro t l l' h
    by_cases ht : t=0
    · simp only [U,extendAtZero,ht,if_true]
      exact stageGlobalRow_same_occ A e a _ _ c 1 l l' h
    · simp only [U,extendAtZero,ht,if_false]
      exact stageGlobalRow_same_occ B e a _ _ c t l l' h
  exact radialPathSolution_scale 1 (growthX B e) (growthV B e) occPairMatrix (c:ℂ) _ _
    (radialPathSolution_occ 1 (growthX B e) (growthV B e) (c:ℂ) U hU hsym)

@[simp] theorem completeOccCurve_zero (G : FiveGrowthSheets S e a) (j : Piece) (c : ℝ) :
    completeOccCurve S e a G j c 0 =
      growthOccRealRow (completedPieceStage S (predecessorPiece j)) e a
        (G.logs (predecessorPiece j)) (G.pairLogs (predecessorPiece j)) c 1 := by
  funext b; simp [completeOccCurve,growthOccRealRow,extendAtZero]

@[simp] theorem completeOccCurve_one (G : FiveGrowthSheets S e a) (j : Piece) (c : ℝ) :
    completeOccCurve S e a G j c 1 =
      growthOccRealRow (completedPieceStage S j) e a (G.logs j) (G.pairLogs j) c 1 := by
  funext b; simp [completeOccCurve,growthOccRealRow,extendAtZero]

/-- The actual normalized Occ solution on the positive initial segment. -/
theorem positiveGrowthOcc_solution
    (L : StageLogs E n) (LP : StagePairLogs n) (hs : JointStageSheets S a L LP)
    (c : ℝ) (hc : 2<c) (alpha beta : ℝ) (hα : 0<alpha) (hab : alpha≤beta) (hβ : beta≤1) :
    RadialPathSolution (beta-alpha) (fun s => growthX S e (alpha+s))
      (fun s => growthV S e (alpha+s)) occPairMatrix (c:ℂ)
      (fun s => growthOccRealRow S e a L LP c (alpha+s)) := by
  have hU : RadialPathSolution (beta-alpha) (fun s => growthX S e (alpha+s))
      (fun s => growthV S e (alpha+s)) occupancyPairMatrix (c:ℂ)
      (fun s => stageGlobalRow S e a L LP c (alpha+s)) := by
    apply stageGlobalRow_radialPathSolution_segment S e a L LP hs c hc alpha beta hα hab hβ
    · intro tau ht k hk b i v hval
      exact actual_stage_fiber_continuity S e a L LP hs c hc tau ht k b i v hval
    · intro tau ht l k hk i b
      exact actual_stage_face_integrable S e a L LP hs c hc tau ⟨ht.1,ht.2.le⟩ l k i b
  exact radialPathSolution_scale _ _ _ occPairMatrix (c:ℂ) _ _
    (radialPathSolution_occ _ _ _ (c:ℂ) _ hU
      (fun t l l' h => stageGlobalRow_same_occ S e a L LP c (alpha+t) l l' h))

/-- Directly insert an actual Occ radial solution into a sequence
of concrete stages, using the literal coefficient operator. -/
theorem actual_occ_cons_follow (c : ℂ) (P : ConcreteRadialStage d)
    (Ps : List (ConcreteRadialStage d)) (U : ℝ→Occ d (n+1)→ℂ)
    (hU : RadialPathSolution P.duration P.position P.velocity occPairMatrix c U)
    (u v : Occ d (n+1)→ℂ) (h0 : U 0=u)
    (htail : FollowsStages c (Ps.map (ConcreteRadialStage.operator n)) (U P.duration) v) :
    FollowsStages c ((P::Ps).map (ConcreteRadialStage.operator n)) u v := by
  exact ⟨U,hU.1,h0,fun t ht => radialPathSolution_hasDerivAt _ _ _ _ _ _ hU t ht,htail⟩

theorem completeOccCurve_cons_follow (G : FiveGrowthSheets S e a) (j : Piece)
    (hj : j≠.low) (c : ℝ) (hc : 2<c) (Ps : List (ConcreteRadialStage d))
    (v : Occ d (n+1)→ℂ)
    (htail : FollowsStages (c:ℂ) (Ps.map (ConcreteRadialStage.operator n))
      (growthOccRealRow (completedPieceStage S j) e a (G.logs j) (G.pairLogs j) c 1) v) :
    FollowsStages (c:ℂ)
      ((completeGrowthConcrete (completedPieceStage S j) e (by simpa using hj)::Ps).map
        (ConcreteRadialStage.operator n))
      (growthOccRealRow (completedPieceStage S (predecessorPiece j)) e a
        (G.logs (predecessorPiece j)) (G.pairLogs (predecessorPiece j)) c 1) v := by
  let P := completeGrowthConcrete (completedPieceStage S j) e (by simpa using hj)
  have hU : RadialPathSolution P.duration P.position P.velocity occPairMatrix (c:ℂ)
      (completeOccCurve S e a G j c) := completeOccCurve_solution S e a G j hj c hc
  apply actual_occ_cons_follow _ P Ps (completeOccCurve S e a G j c) hU _ _
    (completeOccCurve_zero S e a G j c)
  change FollowsStages (c:ℂ) (Ps.map (ConcreteRadialStage.operator n))
    (completeOccCurve S e a G j c 1) v
  rw [completeOccCurve_one S e a G j c]
  exact htail

theorem positiveGrowthOcc_cons_follow
    (L : StageLogs E n) (LP : StagePairLogs n) (hs : JointStageSheets S a L LP)
    (c : ℝ) (hc : 2<c) (alpha beta : ℝ) (hα : 0<alpha) (hab : alpha≤beta) (hβ : beta≤1)
    (Ps : List (ConcreteRadialStage d)) (v : Occ d (n+1)→ℂ)
    (htail : FollowsStages (c:ℂ) (Ps.map (ConcreteRadialStage.operator n))
      (growthOccRealRow S e a L LP c beta) v) :
    FollowsStages (c:ℂ) ((positiveGrowthConcrete S e alpha beta hα hab hβ::Ps).map
      (ConcreteRadialStage.operator n)) (growthOccRealRow S e a L LP c alpha) v := by
  let P := positiveGrowthConcrete S e alpha beta hα hab hβ
  let U := fun s => growthOccRealRow S e a L LP c (alpha+s)
  have hU : RadialPathSolution P.duration P.position P.velocity occPairMatrix (c:ℂ) U :=
    positiveGrowthOcc_solution S e a L LP hs c hc alpha beta hα hab hβ
  have h0 : U 0=growthOccRealRow S e a L LP c alpha := by simp [U]
  apply actual_occ_cons_follow _ P Ps U hU _ _ h0
  change FollowsStages (c:ℂ) (Ps.map (ConcreteRadialStage.operator n))
    (growthOccRealRow S e a L LP c (alpha+(beta-alpha))) v
  rw [show alpha+(beta-alpha)=beta by ring]
  exact htail

/-- Direct real-c follower for the actual five growing pieces.
Every intermediate function is the true normalized Occ period
on that piece (with a proved previous-contour seam at zero). -/
theorem actual_fiveGrowth_occ_followsStages (G : FiveGrowthSheets S e a)
    (alpha : ℝ) (hα : 0<alpha) (hα1 : alpha≤1)
    (c : ℝ) (hc : 2<c) :
    FollowsStages (c:ℂ)
      ((fiveConcreteGrowthStages S e alpha hα hα1).map (ConcreteRadialStage.operator n))
      (growthOccRow (completedPieceStage S .low) e a
        (G.logs .low) (G.pairLogs .low) alpha ⟨hα,hα1⟩ (c:ℂ))
      (growthOccRow (completedPieceStage S .tail) e a
        (G.logs .tail) (G.pairLogs .tail) 1 growthOneMem (c:ℂ)) := by
  rw [growthOccRow_real _ e a _ _ (G.joint .low) alpha ⟨hα,hα1⟩ c hc,
    growthOccRow_real _ e a _ _ (G.joint .tail) 1 growthOneMem c hc]
  let v := growthOccRealRow (completedPieceStage S .tail) e a
    (G.logs .tail) (G.pairLogs .tail) c 1
  have Hnil : FollowsStages (c:ℂ) ([] : List (TransportStage (Occ d (n+1)→ℂ))) v v := rfl
  have H4 := completeOccCurve_cons_follow S e a G .tail (by decide) c hc [] v Hnil
  have H3 := completeOccCurve_cons_follow S e a G .connect (by decide) c hc _ v H4
  have H2 := completeOccCurve_cons_follow S e a G .up (by decide) c hc _ v H3
  have H1 := completeOccCurve_cons_follow S e a G .circ (by decide) c hc _ v H2
  exact positiveGrowthOcc_cons_follow (completedPieceStage S .low) e a
    (G.logs .low) (G.pairLogs .low) (G.joint .low) c hc alpha 1 hα hα1 le_rfl _ v H1

/-- The normalized true terminal Occ column is the chronological
transport of its literal initial column, for all Re c>0. -/
theorem actual_fiveGrowth_occ_complex_transport (G : FiveGrowthSheets S e a)
    (alpha : ℝ) (hα : 0<alpha) (hα1 : alpha≤1)
    (c : ℂ) (hc : c∈rightHalfPlane) :
    growthOccRow (completedPieceStage S .tail) e a
      (G.logs .tail) (G.pairLogs .tail) 1 growthOneMem c =
      chainTransport ((fiveConcreteGrowthStages S e alpha hα hα1).map (ConcreteRadialStage.operator n))
        c (growthOccRow (completedPieceStage S .low) e a
          (G.logs .low) (G.pairLogs .low) alpha ⟨hα,hα1⟩ c) :=
  chainTransport_horizontal_continuation _ _ _
    (growthOccRow_analytic _ e a _ _ (G.joint .low) alpha ⟨hα,hα1⟩)
    (growthOccRow_analytic _ e a _ _ (G.joint .tail) 1 growthOneMem)
    (fun r hr=>actual_fiveGrowth_occ_followsStages S e a G alpha hα hα1 r hr) hc

/-- Construct actual coherent five-piece data from the chosen
initial lower lift, with both exact real following and holomorphic
Occ transport. The phase and factorial normalization are literal. -/
theorem exists_actual_fiveGrowth_occ_transport
    (L0 : StageLogs E n) (P0 : StagePairLogs n)
    (H0 : JointStageSheets (completedPieceStage S .low) a L0 P0)
    (alpha : ℝ) (hα : 0<alpha) (hα1 : alpha≤1) :
    ∃ G : FiveGrowthSheets S e a, G.logs .low=L0 ∧ G.pairLogs .low=P0 ∧
      (∀ r : ℝ, 2<r →
        FollowsStages (r:ℂ)
          ((fiveConcreteGrowthStages S e alpha hα hα1).map (ConcreteRadialStage.operator n))
          (growthOccRow (completedPieceStage S .low) e a L0 P0 alpha ⟨hα,hα1⟩ (r:ℂ))
          (growthOccRow (completedPieceStage S .tail) e a
            (G.logs .tail) (G.pairLogs .tail) 1 growthOneMem (r:ℂ))) ∧
      (∀ c∈rightHalfPlane,
        growthOccRow (completedPieceStage S .tail) e a
          (G.logs .tail) (G.pairLogs .tail) 1 growthOneMem c =
        chainTransport ((fiveConcreteGrowthStages S e alpha hα hα1).map (ConcreteRadialStage.operator n))
          c (growthOccRow (completedPieceStage S .low) e a L0 P0 alpha ⟨hα,hα1⟩ c)) := by
  obtain ⟨G,hL,hP⟩ := exists_fiveGrowthSheets_from_initial S e a L0 P0 H0
  refine ⟨G,hL,hP,?_ ,?_⟩
  · intro r hr
    have H := actual_fiveGrowth_occ_followsStages S e a G alpha hα hα1 r hr
    rw [hL,hP] at H
    exact H
  · intro c hc
    have H := actual_fiveGrowth_occ_complex_transport S e a G alpha hα hα1 c hc
    rw [hL,hP] at H
    exact H

end
end AVCheck.ActualGrowthOccTransport
