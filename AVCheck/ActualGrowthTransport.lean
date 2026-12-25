import AVCheck.ActualMovingGlobalODE
import AVCheck.ActualGrowthSeam

/-! Actual regular radial transport for a complete growing piece,
including the genuine zero-length seam, and chronological assembly
of the five explicit exchange pieces. -/
namespace AVCheck.ActualGrowthTransport
noncomputable section
open Set Filter Complex
open scoped Topology BigOperators
open AVCheck.ActualMovingContour AVCheck.ActualMovingCells AVCheck.ActualMovingCells.GrowthStage
open AVCheck.ActualMovingContour.ExchangeParams AVCheck.ActualMovingContour.ExchangeParams.GrowthStage
open AVCheck.ActualMovingGlobalODE AVCheck.ActualHorizontalTransport AVCheck.ActualTransportODE
open AVCheck.ActualHighCollision AVCheck.ActualGrowthSeam
set_option maxHeartbeats 1000000

/-- The genuine endpoint value of a positive-time curve. -/
def extendAtZero {V : Type*} (f : ℝ→V) (v : V) (t : ℝ) : V :=
  if t=0 then v else f t

@[simp] theorem extendAtZero_zero {V : Type*} (f : ℝ→V) (v : V) :
    extendAtZero f v 0=v := by simp [extendAtZero]

theorem extendAtZero_ne {V : Type*} (f : ℝ→V) (v : V) (t : ℝ) (ht : t≠0) :
    extendAtZero f v t=f t := if_neg ht

theorem extendAtZero_continuousOn {V : Type*} [TopologicalSpace V]
    (f : ℝ→V) (v : V) (hf : ContinuousOn f (Ioc (0:ℝ) 1))
    (h0 : Tendsto f (𝓝[Ioc (0:ℝ) 1] 0) (𝓝 v)) :
    ContinuousOn (extendAtZero f v) (Icc (0:ℝ) 1) := by
  have hI : Icc (0:ℝ) 1=insert 0 (Ioc (0:ℝ) 1) := by
    ext x
    constructor
    · intro hx
      rcases hx.1.lt_or_eq with h|h
      · exact mem_insert_of_mem _ ⟨h,hx.2⟩
      · exact mem_insert_iff.mpr (Or.inl h.symm)
    · intro hx
      rcases mem_insert_iff.mp hx with h|h
      · simp [h]
      · exact ⟨h.1.le,h.2⟩
  intro t ht
  rw [hI,continuousWithinAt_insert]
  by_cases ht0 : t=0
  · subst t
    change Tendsto (extendAtZero f v) (𝓝[Ioc (0:ℝ) 1] 0) (𝓝 (extendAtZero f v 0))
    rw [extendAtZero_zero]
    apply h0.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (extendAtZero_ne f v u hu.1.ne').symm
  · have ht' : t∈Ioc (0:ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),ht.2⟩
    exact (hf t ht').congr (fun u hu => extendAtZero_ne f v u hu.1.ne')
      (extendAtZero_ne f v t ht0)

variable {p : ExchangeParams} {E : Type*} [Fintype E] [DecidableEq E]
variable {n d : ℕ} (S : p.GrowthStage E) (e : Fin d ≃ StagePuncture E)
variable (a : Fin (n+1)→ArcLabel E)

abbrev GrowthRowSpace (n d : ℕ) := (Fin (n+1)→Fin d)→ℂ

/-- Actual puncture positions and velocities in ordered tuple coordinates. -/
def growthX (s : ℝ) (j : Fin d) : ℂ := S.movingPuncture (e j) s
def growthV (s : ℝ) (j : Fin d) : ℂ := S.movingPunctureVelocity (e j) s

theorem growthX_continuous : Continuous (growthX S e) :=
  continuous_pi (fun j => S.movingPuncture_continuous (e j))

theorem growthV_continuous : Continuous (growthV S e) :=
  continuous_pi (fun j => S.movingPunctureVelocity_continuous (e j))

theorem growthX_injective (hS : S.active≠.low) :
    ∀ s∈Icc (0:ℝ) 1, Function.Injective (growthX S e s) :=
  fun s hs => (S.movingPuncture_injective hs (Or.inl hS)).comp e.injective

/-- An actual full noninitial piece has no collision at time zero,
so its clamped rational radial matrix is continuous on all of ℝ. -/
def completeGrowthTransportStage (hS : S.active≠.low) (n : ℕ) :
    TransportStage (GrowthRowSpace n d) :=
  makeRadialStage 1 (by norm_num) (growthX S e) (growthV S e)
    occupancyPairMatrix (growthX_continuous S e).continuousOn
    (growthV_continuous S e).continuousOn (growthX_injective S e hS)

/-- The initial piece begins at an already positive length α. -/
def positiveGrowthTransportStage (n : ℕ) (alpha beta : ℝ)
    (hα : 0<alpha) (hab : alpha≤beta) (hβ : beta≤1) :
    TransportStage (GrowthRowSpace n d) := by
  have hT : ∀ s∈Icc (0:ℝ) (beta-alpha), alpha+s∈Icc (0:ℝ) 1 :=
    fun s hs => ⟨by linarith [hs.1],by linarith [hs.2]⟩
  refine makeRadialStage (beta-alpha) (sub_nonneg.mpr hab)
    (fun s => growthX S e (alpha+s)) (fun s => growthV S e (alpha+s)) occupancyPairMatrix
    ((growthX_continuous S e).comp (continuous_const.add continuous_id)).continuousOn
    ((growthV_continuous S e).comp (continuous_const.add continuous_id)).continuousOn ?_
  intro s hs
  exact (S.movingPuncture_injective (hT s hs) (Or.inr (by linarith [hs.1]))).comp e.injective

theorem completeGrowthTransportStage_apply (hS : S.active≠.low) (n : ℕ) (c : ℂ)
    (v : GrowthRowSpace n d) :
    stageTransport (completeGrowthTransportStage S e hS n) c v =
      transport (radialPathOperator 1 (growthX S e) (growthV S e) occupancyPairMatrix) c 1 v := rfl

theorem positiveGrowthTransportStage_apply (n : ℕ) (alpha beta : ℝ)
    (hα : 0<alpha) (hab : alpha≤beta) (hβ : beta≤1) (c : ℂ)
    (v : GrowthRowSpace n d) :
    stageTransport (positiveGrowthTransportStage S e n alpha beta hα hab hβ) c v =
      transport (radialPathOperator (beta-alpha)
        (fun s => growthX S e (alpha+s)) (fun s => growthV S e (alpha+s))
          occupancyPairMatrix) c (beta-alpha) v := rfl

/-- An actual positive-time stage whose lower endpoint is the
true seam limit, not an assumed continuation at zero. -/
theorem stageGlobalRow_extended_radialPathSolution
    (L : StageLogs E n) (LP : StagePairLogs n) (hs : JointStageSheets S a L LP)
    (c : ℝ) (hc : 2<c) (v : GrowthRowSpace n d)
    (hseam : ∀ label, Tendsto (fun tau => stageGlobalRow S e a L LP c tau label)
      (𝓝[Ioc (0:ℝ) 1] 0) (𝓝 (v label))) :
    RadialPathSolution 1 (growthX S e) (growthV S e) occupancyPairMatrix (c:ℂ)
      (extendAtZero (stageGlobalRow S e a L LP c) v) := by
  constructor
  · apply continuousOn_pi.mpr
    intro label
    have H := extendAtZero_continuousOn
      (fun s => stageGlobalRow S e a L LP c s label) (v label)
      (stageGlobalRow_continuousOn_Ioc S e a L LP hs c hc label) (hseam label)
    apply H.congr
    · intro s h
      by_cases h0 : s=0 <;> simp [extendAtZero,h0]
  · intro tau htau label
    have H := actual_stageGlobalRow_derivative S e a L LP hs c hc tau htau label
    have hEq : (fun s => extendAtZero (stageGlobalRow S e a L LP c) v s label) =ᶠ[𝓝 tau]
        (fun s => stageGlobalRow S e a L LP c s label) := by
      filter_upwards [eventually_ne_nhds htau.1.ne'] with s hs'
      simp [extendAtZero,hs']
    have H' := H.congr_of_eventuallyEq hEq
    simpa [growthX,growthV,extendAtZero,htau.1.ne'] using H'

theorem actual_growth_real_transport_of_seam
    (hS : S.active≠.low)
    (L : StageLogs E n) (LP : StagePairLogs n) (hs : JointStageSheets S a L LP)
    (c : ℝ) (hc : 2<c) (v : GrowthRowSpace n d)
    (hseam : ∀ label, Tendsto (fun tau => stageGlobalRow S e a L LP c tau label)
      (𝓝[Ioc (0:ℝ) 1] 0) (𝓝 (v label))) :
    stageGlobalRow S e a L LP c 1 =
      stageTransport (completeGrowthTransportStage S e hS n) (c:ℂ) v := by
  have H := radialPath_transport 1 (by norm_num) (growthX S e) (growthV S e)
    occupancyPairMatrix (growthX_continuous S e).continuousOn (growthV_continuous S e).continuousOn
    (growthX_injective S e hS) (c:ℂ) _
    (stageGlobalRow_extended_radialPathSolution S e a L LP hs c hc v hseam)
    (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  simpa [extendAtZero,completeGrowthTransportStage_apply] using H

def growthOneMem : (1:ℝ)∈Ioc 0 1 := ⟨zero_lt_one,le_rfl⟩

/-- The actual holomorphic complete-piece transport, with the
initial period furnished by the genuine real-c seam limit.
No continuity at the collapsed coordinate domain is assumed. -/
theorem actual_growth_complex_transport_of_seam (hS : S.active≠.low)
    (L : StageLogs E n) (LP : StagePairLogs n) (hs : JointStageSheets S a L LP)
    (initial : ℂ → GrowthRowSpace n d)
    (hi : AnalyticOnNhd ℂ initial rightHalfPlane)
    (hseam : ∀ c : ℝ, 2<c → ∀ label,
      Tendsto (fun tau => stageGlobalRow S e a L LP c tau label)
        (𝓝[Ioc (0:ℝ) 1] 0) (𝓝 (initial (c:ℂ) label)))
    (c : ℂ) (hc : c∈rightHalfPlane) :
    stageComplexRow S e a L LP 1 growthOneMem c =
      stageTransport (completeGrowthTransportStage S e hS n) c (initial c) := by
  rw [completeGrowthTransportStage_apply]
  apply radialPath_horizontal_analytic_continuation 1 (by norm_num)
    (growthX S e) (growthV S e) occupancyPairMatrix
    (growthX_continuous S e).continuousOn (growthV_continuous S e).continuousOn
    (growthX_injective S e hS) initial (stageComplexRow S e a L LP 1 growthOneMem)
    hi (stageComplexRow_analytic S e a L LP hs 1 growthOneMem) _ hc
  intro r hr
  refine ⟨extendAtZero (stageGlobalRow S e a L LP r) (initial (r:ℂ)),
    stageGlobalRow_extended_radialPathSolution S e a L LP hs r hr (initial (r:ℂ)) (hseam r hr),
    by simp,
    ?_⟩
  funext label
  simpa [extendAtZero] using (stageComplexRow_real S e a L LP hs 1 growthOneMem r hr label).symm

/-- The predecessor endpoint period supplies exactly the first
value of the full stage, whenever the geometric seam has been
proved for the real actual integrals. -/
theorem actual_growth_complex_transport_of_previous_seam (hS : S.active≠.low)
    (Lprev : StageLogs E n) (LPprev : StagePairLogs n)
    (hprev : JointStageSheets (previousStage S) a Lprev LPprev)
    (L : StageLogs E n) (LP : StagePairLogs n) (hs : JointStageSheets S a L LP)
    (hseam : ∀ c : ℝ, 2<c → ∀ label,
      Tendsto (fun tau => stageGlobalRow S e a L LP c tau label)
       (𝓝[Ioc (0:ℝ) 1] 0)
       (𝓝 (stageGlobalRow (previousStage S) e a Lprev LPprev c 1 label)))
    (c : ℂ) (hc : c∈rightHalfPlane) :
    stageComplexRow S e a L LP 1 growthOneMem c =
      stageTransport (completeGrowthTransportStage S e hS n) c
        (stageComplexRow (previousStage S) e a Lprev LPprev 1 growthOneMem c) := by
  apply actual_growth_complex_transport_of_seam S e a hS L LP hs
    (stageComplexRow (previousStage S) e a Lprev LPprev 1 growthOneMem)
    (stageComplexRow_analytic (previousStage S) e a Lprev LPprev hprev 1 growthOneMem) _ c hc
  intro r hr label
  rw [stageComplexRow_real (previousStage S) e a Lprev LPprev hprev 1 growthOneMem r hr label]
  exact hseam r hr label

/-- Real-positive starting length: the first growth piece uses
the already verified compact positive-time actual transport. -/
theorem actual_positive_growth_complex_transport
    (L : StageLogs E n) (LP : StagePairLogs n) (hs : JointStageSheets S a L LP)
    (alpha beta : ℝ) (hα : 0<alpha) (hab : alpha≤beta) (hβ : beta≤1)
    (c : ℂ) (hc : c∈rightHalfPlane) :
    stageComplexRow S e a L LP beta ⟨hα.trans_le hab,hβ⟩ c =
      stageTransport (positiveGrowthTransportStage S e n alpha beta hα hab hβ) c
        (stageComplexRow S e a L LP alpha ⟨hα,hab.trans hβ⟩ c) := by
  exact actual_stageComplexRow_transport_segment S e a L LP hs alpha beta hα hab hβ c hc

section FivePieces

/-- The five actual stages use the same external rays, lengths and
exchange parameters; only the active piece and its growth length
are updated. -/
def completedPieceStage (j : Piece) : p.GrowthStage E :=
  {S with active:=j,τ:=1,hτ:=growthOneMem}

@[simp] theorem completedPieceStage_active (j : Piece) :
    (completedPieceStage S j).active=j := rfl

def predecessorPiece (j : Piece) : Piece := pieceAt (pieceNumber j-1)

@[simp] theorem predecessorPiece_circ : predecessorPiece .circ=.low := rfl
@[simp] theorem predecessorPiece_up : predecessorPiece .up=.circ := rfl
@[simp] theorem predecessorPiece_connect : predecessorPiece .connect=.up := rfl
@[simp] theorem predecessorPiece_tail : predecessorPiece .tail=.connect := rfl

theorem previousStage_completedPieceStage (j : Piece) :
    previousStage (completedPieceStage S j)=completedPieceStage S (predecessorPiece j) := rfl

/-- Literal chronological sequence of regular radial stages:
a positive initial segment of the lower ray, followed by the
whole circular, upward, connecting and terminal pieces. -/
def fiveGrowthStages (n : ℕ) (alpha : ℝ) (hα : 0<alpha) (hα1 : alpha≤1) :
    List (TransportStage (GrowthRowSpace n d)) :=
  [positiveGrowthTransportStage (completedPieceStage S .low) e n alpha 1 hα hα1 le_rfl,
    completeGrowthTransportStage (completedPieceStage S .circ) e (by simp) n,
    completeGrowthTransportStage (completedPieceStage S .up) e (by simp) n,
    completeGrowthTransportStage (completedPieceStage S .connect) e (by simp) n,
    completeGrowthTransportStage (completedPieceStage S .tail) e (by simp) n]

theorem fiveGrowthStages_entire (n : ℕ) (alpha : ℝ) (hα : 0<alpha) (hα1 : alpha≤1) :
    AnalyticOnNhd ℂ (chainTransport (fiveGrowthStages S e n alpha hα hα1)) univ :=
  chainTransport_entire _

theorem fiveGrowthStages_bijective (n : ℕ) (alpha : ℝ) (hα : 0<alpha) (hα1 : alpha≤1)
    (c : ℂ) : Function.Bijective (chainTransport (fiveGrowthStages S e n alpha hα hα1) c) :=
  chainTransport_bijective _ c

theorem chainTransport_five_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (s0 s1 s2 s3 s4 : TransportStage V) (c : ℂ) (u : V) :
    chainTransport [s0,s1,s2,s3,s4] c u =
      stageTransport s4 c (stageTransport s3 c (stageTransport s2 c
        (stageTransport s1 c (stageTransport s0 c u)))) := by
  simp [chainTransport,ContinuousLinearMap.mul_apply]

/-- A family of actual jointly lifted sheets across all five pieces,
with previous-stage endpoint values identified by the real limits.
The geometric seam proof constructs this family, rather than
using the equality of any transport matrices as an input. -/
structure FiveGrowthSheets where
  logs : Piece→StageLogs E n
  pairLogs : Piece→StagePairLogs n
  joint : ∀ j, JointStageSheets (completedPieceStage S j) a (logs j) (pairLogs j)
  seam : ∀ j, j≠.low → ∀ c : ℝ, 2<c → ∀ label : Fin (n+1)→Fin d,
    Tendsto (fun tau => stageGlobalRow (completedPieceStage S j) e a
      (logs j) (pairLogs j) c tau label) (𝓝[Ioc (0:ℝ) 1] 0)
      (𝓝 (stageGlobalRow (completedPieceStage S (predecessorPiece j)) e a
        (logs (predecessorPiece j)) (pairLogs (predecessorPiece j)) c 1 label))

/-- Full chronological product of the explicit five-piece
transport, evaluated on the literal initial and final period
vectors. The intermediate row values are not assumed
horizontal: each piece's analytic transport has been proved. -/
theorem fiveGrowthSheets_complex_transport
    (G : FiveGrowthSheets S e a)
    (alpha : ℝ) (hα : 0<alpha) (hα1 : alpha≤1)
    (c : ℂ) (hc : c∈rightHalfPlane) :
    stageComplexRow (completedPieceStage S .tail) e a
      (G.logs .tail) (G.pairLogs .tail) 1 growthOneMem c =
      chainTransport (fiveGrowthStages S e n alpha hα hα1) c
        (stageComplexRow (completedPieceStage S .low) e a
          (G.logs .low) (G.pairLogs .low) alpha ⟨hα,hα1⟩ c) := by
  have H0 := actual_positive_growth_complex_transport (completedPieceStage S .low) e a
    (G.logs .low) (G.pairLogs .low) (G.joint .low) alpha 1 hα hα1 le_rfl c hc
  have H1 := actual_growth_complex_transport_of_previous_seam (completedPieceStage S .circ) e a
    (by simp) (G.logs .low) (G.pairLogs .low) (G.joint .low)
    (G.logs .circ) (G.pairLogs .circ) (G.joint .circ) (G.seam .circ (by simp)) c hc
  have H2 := actual_growth_complex_transport_of_previous_seam (completedPieceStage S .up) e a
    (by simp) (G.logs .circ) (G.pairLogs .circ) (G.joint .circ)
    (G.logs .up) (G.pairLogs .up) (G.joint .up) (G.seam .up (by simp)) c hc
  have H3 := actual_growth_complex_transport_of_previous_seam (completedPieceStage S .connect) e a
    (by simp) (G.logs .up) (G.pairLogs .up) (G.joint .up)
    (G.logs .connect) (G.pairLogs .connect) (G.joint .connect) (G.seam .connect (by simp)) c hc
  have H4 := actual_growth_complex_transport_of_previous_seam (completedPieceStage S .tail) e a
    (by simp) (G.logs .connect) (G.pairLogs .connect) (G.joint .connect)
    (G.logs .tail) (G.pairLogs .tail) (G.joint .tail) (G.seam .tail (by simp)) c hc
  change stageComplexRow (completedPieceStage S .circ) e a (G.logs .circ) (G.pairLogs .circ)
      1 growthOneMem c =
    stageTransport (completeGrowthTransportStage (completedPieceStage S .circ) e (by simp) n) c
      (stageComplexRow (completedPieceStage S .low) e a (G.logs .low) (G.pairLogs .low) 1 growthOneMem c) at H1
  change stageComplexRow (completedPieceStage S .up) e a (G.logs .up) (G.pairLogs .up)
      1 growthOneMem c =
    stageTransport (completeGrowthTransportStage (completedPieceStage S .up) e (by simp) n) c
      (stageComplexRow (completedPieceStage S .circ) e a (G.logs .circ) (G.pairLogs .circ) 1 growthOneMem c) at H2
  change stageComplexRow (completedPieceStage S .connect) e a (G.logs .connect) (G.pairLogs .connect)
      1 growthOneMem c =
    stageTransport (completeGrowthTransportStage (completedPieceStage S .connect) e (by simp) n) c
      (stageComplexRow (completedPieceStage S .up) e a (G.logs .up) (G.pairLogs .up) 1 growthOneMem c) at H3
  change stageComplexRow (completedPieceStage S .tail) e a (G.logs .tail) (G.pairLogs .tail)
      1 growthOneMem c =
    stageTransport (completeGrowthTransportStage (completedPieceStage S .tail) e (by simp) n) c
      (stageComplexRow (completedPieceStage S .connect) e a (G.logs .connect) (G.pairLogs .connect) 1 growthOneMem c) at H4
  rw [H4,H3,H2,H1,H0]
  rw [fiveGrowthStages,chainTransport_five_apply]

/-- The actual geometric seam theorem supplies complete complex
transport, with no assumption of a real limit or endpoint
continuity remaining. -/
theorem aligned_growth_complex_transport (hS : S.active≠.low)
    (Lprev : StageLogs E n) (LPprev : StagePairLogs n)
    (hprev : JointStageSheets (previousStage S) a Lprev LPprev)
    (M : StageLogs E n) (MP : StagePairLogs n)
    (H : AlignedGrowthSheets S hS a Lprev LPprev M MP) (c : ℂ) (hc : c∈rightHalfPlane) :
    stageComplexRow S e a M MP 1 growthOneMem c =
      stageTransport (completeGrowthTransportStage S e hS n) c
        (stageComplexRow (previousStage S) e a Lprev LPprev 1 growthOneMem c) :=
  actual_growth_complex_transport_of_previous_seam S e a hS Lprev LPprev hprev
    M MP H.next (fun r hr label =>
      aligned_stageGlobalRow_tendsto_zero S hS e a Lprev LPprev M MP H r hr label) c hc

/-- Starting with any chosen jointly lifted source of the initial
lower piece, construct all four subsequent sources by actual
convex logarithm alignment at the preceding terminal contour.
The finite real seam identities are proved for every constructed
source; the family is not postulated. -/
theorem exists_fiveGrowthSheets_from_initial
    (L0 : StageLogs E n) (P0 : StagePairLogs n)
    (H0 : JointStageSheets (completedPieceStage S .low) a L0 P0) :
    ∃ G : FiveGrowthSheets S e a, G.logs .low=L0 ∧ G.pairLogs .low=P0 := by
  obtain ⟨L1,P1,H1⟩ := exists_alignedGrowthSheets (completedPieceStage S .circ)
    (by simp) a L0 P0 H0
  obtain ⟨L2,P2,H2⟩ := exists_alignedGrowthSheets (completedPieceStage S .up)
    (by simp) a L1 P1 H1.next
  obtain ⟨L3,P3,H3⟩ := exists_alignedGrowthSheets (completedPieceStage S .connect)
    (by simp) a L2 P2 H2.next
  obtain ⟨L4,P4,H4⟩ := exists_alignedGrowthSheets (completedPieceStage S .tail)
    (by simp) a L3 P3 H3.next
  let G : FiveGrowthSheets S e a :=
    { logs := fun j => match j with
        | .low => L0 | .circ => L1 | .up => L2 | .connect => L3 | .tail => L4
      pairLogs := fun j => match j with
        | .low => P0 | .circ => P1 | .up => P2 | .connect => P3 | .tail => P4
      joint := by
        intro j
        cases j
        · exact H0
        · exact H1.next
        · exact H2.next
        · exact H3.next
        · exact H4.next
      seam := by
        intro j hj r hr label
        cases j
        · exact (hj rfl).elim
        · exact aligned_stageGlobalRow_tendsto_zero (completedPieceStage S .circ)
            (by simp) e a L0 P0 L1 P1 H1 r hr label
        · exact aligned_stageGlobalRow_tendsto_zero (completedPieceStage S .up)
            (by simp) e a L1 P1 L2 P2 H2 r hr label
        · exact aligned_stageGlobalRow_tendsto_zero (completedPieceStage S .connect)
            (by simp) e a L2 P2 L3 P3 H3 r hr label
        · exact aligned_stageGlobalRow_tendsto_zero (completedPieceStage S .tail)
            (by simp) e a L3 P3 L4 P4 H4 r hr label }
  exact ⟨G,rfl,rfl⟩

/-- The actual five-piece period transport, with all intermediate
sheets and all seam limits constructed from the initial lower
piece. The terminal complex period is the actual chronological
product of the five regular radial transport matrices. -/
theorem actual_fiveGrowth_complex_transport
    (L0 : StageLogs E n) (P0 : StagePairLogs n)
    (H0 : JointStageSheets (completedPieceStage S .low) a L0 P0)
    (alpha : ℝ) (hα : 0<alpha) (hα1 : alpha≤1) :
    ∃ G : FiveGrowthSheets S e a, G.logs .low=L0 ∧ G.pairLogs .low=P0 ∧
      ∀ c∈rightHalfPlane,
      stageComplexRow (completedPieceStage S .tail) e a (G.logs .tail) (G.pairLogs .tail)
        1 growthOneMem c =
      chainTransport (fiveGrowthStages S e n alpha hα hα1) c
        (stageComplexRow (completedPieceStage S .low) e a L0 P0 alpha ⟨hα,hα1⟩ c) := by
  obtain ⟨G,hL,hP⟩ := exists_fiveGrowthSheets_from_initial S e a L0 P0 H0
  refine ⟨G,hL,hP,?_⟩
  intro c hc
  have H := fiveGrowthSheets_complex_transport S e a G alpha hα hα1 c hc
  rw [hL,hP] at H
  exact H

/-- In particular a coherently lifted five-piece family exists
without any externally supplied sheet choice. -/
theorem exists_actual_fiveGrowth_complex_transport
    (alpha : ℝ) (hα : 0<alpha) (hα1 : alpha≤1) :
    ∃ G : FiveGrowthSheets S e a, ∀ c∈rightHalfPlane,
      stageComplexRow (completedPieceStage S .tail) e a (G.logs .tail) (G.pairLogs .tail)
        1 growthOneMem c =
      chainTransport (fiveGrowthStages S e n alpha hα hα1) c
        (stageComplexRow (completedPieceStage S .low) e a (G.logs .low) (G.pairLogs .low)
          alpha ⟨hα,hα1⟩ c) := by
  obtain ⟨L0,P0,H0⟩ := exists_jointStageSheets (completedPieceStage S .low) a
  obtain ⟨G,hL,hP,h⟩ := actual_fiveGrowth_complex_transport S e a L0 P0 H0 alpha hα hα1
  refine ⟨G,?_⟩
  intro c hc
  rw [hL,hP]
  exact h c hc

end FivePieces

end
end AVCheck.ActualGrowthTransport
