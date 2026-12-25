import AVCheck.ActualGeneratorPhaseChoice
import AVCheck.ActualPrefixGrowthOcc
import AVCheck.ActualTerminalPairColumn
import AVCheck.ActualPairTargetReference
import AVCheck.ActualScalarTransport
import AVCheck.ActualColumnReferenceAssembly

/-! A complete adjacent geometric generator: a fixed actual straight
prefix, five literal growth stages, and the final uniform scalar
rotation. The endpoint is the chronological actual transport, and the
terminal bridge identifies it with the genuinely transported period
sheets for each canonical source column. -/
namespace AVCheck.ActualCanonicalGeneratorGeometry
noncomputable section
open Set Complex
open scoped Topology BigOperators
open AVCheck.ActualGeneratorPhaseChoice AVCheck.ActualCanonicalExchangeInitial
open AVCheck.ActualCanonicalBase AVCheck.ActualCanonicalEpsilonFamily
open AVCheck.ActualCanonicalRotationGeometry AVCheck.ActualTerminalEpsilon
open AVCheck.ActualTerminalPairColumn AVCheck.ActualPairTargetReference
open AVCheck.ActualStraightJoins AVCheck.ActualStraightMotion AVCheck.ActualStraightTransport
open AVCheck.ActualPrefixGrowthOcc AVCheck.ActualGrowthTransport AVCheck.ActualGrowthOccTransport
open AVCheck.ActualMovingGlobalODE AVCheck.ActualMovingCells AVCheck.ActualMovingContour
open AVCheck.ActualMovingCells.GrowthStage
open AVCheck.ActualMovingContour.ExchangeParams AVCheck.ActualMovingContour.ExchangeParams.GrowthStage
open AVCheck.ActualEpsilonMotion AVCheck.ActualEpsilonMotion.EpsilonFamily
open AVCheck.ActualCurvedTarget AVCheck.ActualCurvedRotation AVCheck.ActualScalarTransport
open AVCheck.ActualConcreteChain AVCheck.ActualHighExchangePath AVCheck.ActualHighIdentification
open AVCheck.ActualTransportODE AVCheck.ActualHorizontalTransport
open AVCheck.ActualPeriodBasis AVCheck.ActualPeriodBasisBridge AVCheck.ActualPeriodIndependence
open AVCheck.ActualSymmetricWeights AVCheck.ActualOccupancyCasimir AVCheck.Uniqueness
open AVCheck.ActualExchangeSourceOrder AVCheck.ActualExchangeLimit
set_option maxHeartbeats 700000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false

variable {L k : ℕ} {c0 : ℝ} (D : CanonicalExchangeInitial L k c0)

/-- The actual small geometric parameters, independent of the source
composition and of the complex coupling parameter. -/
structure GeneratorMotion (idx : ℕ) where
  left : Fin (L+1)
  right : Fin (L+1)
  left_val : left.val=idx
  right_val : right.val=idx+1
  eps : ℝ
  he : 0<eps
  hx : eps<alignedLength D.radii left left
  hR : eps<alignedLength D.radii left right
  hb : eps<relativeSlope (baseSlope left) (baseSlope right)
  hgap : eps<lowerGap (L+1)
  delta : ℝ
  hd : 0<delta
  hdx : delta<alignedLength D.radii left left

namespace GeneratorMotion
variable {D} {idx : ℕ} (M : GeneratorMotion D idx)

theorem hij : M.left<M.right := by
  change M.left.val<M.right.val
  rw [M.left_val,M.right_val]
  omega

theorem hadj : ∀ q,¬(M.left<q ∧ q<M.right) := by
  intro q h
  have h1 : M.left.val<q.val := h.1
  have h2 : q.val<M.right.val := h.2
  have hL := M.left_val
  have hR := M.right_val
  omega

theorem initialTimeMem : M.delta/alignedLength D.radii M.left M.left∈Ioc (0:ℝ) 1 :=
  ⟨div_pos M.hd (alignedLength_pos _ D.positive _ _),
    (div_le_one (alignedLength_pos _ D.positive _ _)).mpr M.hdx.le⟩

abbrev Ext := {q : Fin (L+1) // q≠M.left ∧ q≠M.right}
abbrev params := adjacentExchangeParams D.radii M.left M.right M.eps M.he M.hx M.hR M.hb

def stage : M.params.GrowthStage M.Ext :=
  adjacentGrowthStage D.radii D.positive M.left M.right M.hij M.hadj
    M.eps M.he M.hx M.hR M.hb M.hgap .low
      (M.delta/alignedLength D.radii M.left M.left) M.initialTimeMem

def punctureEquiv : Fin (L+2)≃StagePuncture M.Ext :=
  stagePunctureEquiv M.left M.right M.hij.ne

def labels (v : Composition (L+1) (k+1)) : Fin (k+1)→ArcLabel M.Ext :=
  stageArcLabel M.left M.right ∘ sortedRayAssignment v

def prefixStages : List (ConcreteRadialStage (L+2)) :=
  (prefixStraightStages D.radii D.positive M.left M.right M.hij M.hadj
    M.eps M.he M.hgap M.delta M.hd).map StraightStage.concrete ++
    fiveConcreteGrowthStages M.stage M.punctureEquiv M.stage.τ M.stage.hτ.1 M.stage.hτ.2

def inverseStart : Fin (L+2)→ℂ :=
  (canonicalInverseRotate D.radii D.positive M.left M.right).concrete.position 0

theorem inverseStart_regular : Function.Injective M.inverseStart :=
  (canonicalInverseRotate D.radii D.positive M.left M.right).concrete.regular 0
    ⟨le_rfl,(canonicalInverseRotate D.radii D.positive M.left M.right).concrete.duration_nonneg⟩

def inverseLog : ℂ := Complex.log (baseDirection M.left)

def inverseStage : ConcreteRadialStage (L+2) :=
  scalarConcreteStage M.inverseLog M.inverseStart M.inverseStart_regular

def permutation : Equiv.Perm (Fin (L+2)) := Equiv.swap M.left.succ M.right.succ

def stages : List (ConcreteRadialStage (L+2)) := M.prefixStages++[M.inverseStage]

/-- The actual complete growth terminal star equals the initial point
of the final scalar stage. This follows from the proved position join,
not an abstract path comparison. -/
theorem terminal_position :
    (completedPieceStage M.stage .tail).puncture ∘ M.punctureEquiv=M.inverseStart := by
  exact growth_terminal_inverse_join D.radii D.positive M.left M.right M.hij M.hadj
    M.eps M.he M.hx M.hR M.hb M.hgap

theorem inverseScalar_ne_zero : baseDirection M.left≠0 := by
  intro h
  have H := baseDirection_norm M.left
  rw [h,norm_zero] at H
  norm_num at H

theorem inverseStage_join :
    PositionsJoin [M.inverseStage] M.inverseStart (D.base ∘ M.permutation.symm) := by
  refine ⟨scalarPosition_zero _ _,?_⟩
  change scalarPosition M.inverseLog M.inverseStart 1 = _
  rw [scalarPosition_one,show Complex.exp M.inverseLog=baseDirection M.left from
    Complex.exp_log M.inverseScalar_ne_zero,← M.terminal_position]
  change (fun q=>rotatedPuncture (completedPieceStage M.stage .tail) (baseDirection M.left)
    (M.punctureEquiv q))=D.base∘M.permutation.symm
  exact terminal_rotated_punctures D.radii D.positive M.left M.right M.hij M.hadj
    M.eps M.he M.hx M.hR M.hb M.hgap

theorem stages_join :
    PositionsJoin M.stages D.base (D.base ∘ M.permutation.symm) := by
  apply positionsJoin_append _ _ _ M.inverseStart _
  · exact actual_prefix_growth_positions D.radii D.positive M.left M.right M.hij M.hadj
      M.eps M.he M.hx M.hR M.hb M.hgap M.delta M.hd M.hdx M.initialTimeMem
  · exact M.inverseStage_join

/-- The actual chronological transport of all concrete stages. It is
entire in the coupling as an operator, and the actual initial integral
column is holomorphic on the positive half-plane. -/
def geometry : CanonicalGeneratorGeometry D idx where
  stages := M.stages
  permutation := M.permutation
  joins := M.stages_join
  endpoint := fun v c => chainTransport (M.stages.map (ConcreteRadialStage.operator k)) c
    ((D.endpoint v).value c)
  endpoint_analytic := fun v => chainTransport_analytic_vector _ _ _ (weightedPeriodEndpoint_holomorphic (D.endpoint v))
  horizontal_real := fun v r hr => followsStages_chainTransport (r:ℂ) _ _

/-- The actual prefix and five growth stages lift the initial canonical
column to one simultaneous sheet family for every complex coupling. -/
theorem exists_growthSheets (v : Composition (L+1) (k+1)) :
    ∃ G : FiveGrowthSheets M.stage M.punctureEquiv (M.labels v),
      ∀ c∈rightHalfPlane,
        growthOccRow (completedPieceStage M.stage .tail) M.punctureEquiv (M.labels v)
          (G.logs .tail) (G.pairLogs .tail) 1 growthOneMem c =
        chainTransport (M.prefixStages.map (ConcreteRadialStage.operator k)) c ((D.endpoint v).value c) := by
  exact actual_prefix_growth_occ_transport D.radii D.positive M.left M.right M.hij M.hadj
    M.eps M.he M.hx M.hR M.hb M.hgap M.delta M.hd M.hdx M.initialTimeMem (sortedRayAssignment v)

/-- If the literal terminal period is top, the final scalar rotation
takes it to the exact endpoint of the actual chronological chain. -/
theorem endpoint_of_top
    (v : Composition (L+1) (k+1))
    (G : FiveGrowthSheets M.stage M.punctureEquiv (M.labels v))
    (hG : ∀ c∈rightHalfPlane,
      growthOccRow (completedPieceStage M.stage .tail) M.punctureEquiv (M.labels v)
        (G.logs .tail) (G.pairLogs .tail) 1 growthOneMem c =
      chainTransport (M.prefixStages.map (ConcreteRadialStage.operator k)) c ((D.endpoint v).value c))
    (c : ℂ) (hc : c∈rightHalfPlane)
    (htop : contraction (growthOccRow (completedPieceStage M.stage .tail) M.punctureEquiv (M.labels v)
          (G.logs .tail) (G.pairLogs .tail) 1 growthOneMem c)=0) :
    M.geometry.endpoint v c=
      Complex.exp (c*M.inverseLog*(((k:ℂ)+1)*(((L:ℂ)+2)+k))) •
        growthOccRow (completedPieceStage M.stage .tail) M.punctureEquiv (M.labels v)
          (G.logs .tail) (G.pairLogs .tail) 1 growthOneMem c := by
  change chainTransport ((M.prefixStages++[M.inverseStage]).map (ConcreteRadialStage.operator k))
    c ((D.endpoint v).value c)=_
  rw [List.map_append,chainTransport_append]
  change stageTransport (M.inverseStage.operator k) c
      (chainTransport (M.prefixStages.map (ConcreteRadialStage.operator k)) c ((D.endpoint v).value c))=_
  rw [←hG c hc]
  simpa only [inverseStage,Nat.cast_add,Nat.cast_ofNat] using
    scalarConcreteStage_top_transport M.inverseLog c M.inverseStart M.inverseStart_regular _ htop

open AVCheck.ActualColumnReferenceAssembly

/-- The concrete geometric generator restores the exact canonical
pair permutation, for every source composition at its fixed index. -/
theorem permutation_pair_reference (pre post : List ℕ) (A B : ℕ)
    (hv : Valid (L+1) (k+1) (pair pre post A B)) (hp : pre.length=idx) :
    M.geometry.permutation=pairReferencePunctureSwap pre post hv := by
  exact (pairReferencePunctureSwap_eq_fixed pre post hv
    (M.left_val.trans hp.symm) (M.right_val.trans (congrArg (·+1) hp.symm))).symm

/-- Actual terminal witness for any source composition in this fixed
adjacent generator: the constructed branch family is exactly the
canonical pair's completed terminal star. Its true terminal
occupation row is top, so the final actual common rotation is exactly
the homogeneous scalar factor, with no postulated endpoint identity. -/
theorem terminal_comparison_pair (pre post : List ℕ) (A B : ℕ)
    (hv : Valid (L+1) (k+1) (pair pre post A B)) (hp : pre.length=idx) :
    ∃ (eps0 : ℝ) (he0 : eps0∈(pairReferenceFamily D pre post hv).interval)
      (LG : StageLogs (PairExt pre post hv) k) (LPG : StagePairLogs k),
      JointStageSheets ((pairReferenceFamily D pre post hv).stage eps0 he0)
        (canonicalPairSourceLabels pre post hv) LG LPG ∧
      ∀ c∈rightHalfPlane,
        M.geometry.endpoint ⟨pair pre post A B,hv⟩ c =
          Complex.exp (c*pairReferenceRotationExponent pre post hv) •
            growthOccRow ((pairReferenceFamily D pre post hv).stage eps0 he0)
              (pairRowEquiv pre post hv) (canonicalPairSourceLabels pre post hv) LG LPG
              1 terminalOneMem c := by
  classical
  have HI := pairReference_indices pre post hv (M.left_val.trans hp.symm)
    (M.right_val.trans (congrArg (·+1) hp.symm))
  rcases M with ⟨u,w,hu,hw,eps,he,hx,hR,hb,hg,delta,hd,hdx⟩
  rcases HI with ⟨HI,HJ⟩
  dsimp only at HI HJ
  subst u
  subst w
  let M : GeneratorMotion D idx :=
    ⟨exchangeB pre post hv,exchangeA pre post hv,hu,hw,eps,he,hx,hR,hb,hg,delta,hd,hdx⟩
  let v : Composition (L+1) (k+1) := ⟨pair pre post A B,hv⟩
  let F := pairReferenceFamily D pre post hv
  have he0 : M.eps∈F.interval :=
    canonicalAdjacent_eps_mem D.radii D.positive M.left M.right M.hij M.hadj
      M.eps M.he M.hx M.hR M.hb M.hgap
  obtain ⟨G,hG⟩ := M.exists_growthSheets v
  have heq : M.punctureEquiv=pairRowEquiv pre post hv :=
    (pairReferenceRowEquiv_eq_growth pre post hv).symm
  have Hjoint : JointStageSheets (F.stage M.eps he0) (canonicalPairSourceLabels pre post hv)
      (G.logs .tail) (G.pairLogs .tail) := G.joint .tail
  have hrow (LG : StageLogs M.Ext k) (LPG : StagePairLogs k) (c : ℂ) :
      growthOccRow (completedPieceStage M.stage .tail) M.punctureEquiv
        (M.labels v) LG LPG 1 growthOneMem c =
        growthOccRow (F.stage M.eps he0) (pairRowEquiv pre post hv)
          (canonicalPairSourceLabels pre post hv) LG LPG 1 terminalOneMem c := by
    rw [heq]
    rfl
  refine ⟨M.eps,he0,G.logs .tail,G.pairLogs .tail,Hjoint,?_⟩
  intro c hc
  have Htop : contraction (growthOccRow (completedPieceStage M.stage .tail) M.punctureEquiv
      (M.labels v) (G.logs .tail) (G.pairLogs .tail) 1 growthOneMem c)=0 := by
    rw [hrow]
    exact actual_terminal_pair_top pre post hv F M.eps he0 (G.logs .tail) (G.pairLogs .tail) Hjoint c hc
  have H := M.endpoint_of_top v G hG c hc Htop
  rw [hrow] at H
  change M.geometry.endpoint v c = _
  rw [pairReferenceRotationExponent_eq_fixed pre post hv (u:=M.left)
    (M.left_val.trans hp.symm)]
  change M.geometry.endpoint v c =
    Complex.exp (c*(M.inverseLog*(((k:ℂ)+1)*(((L:ℂ)+2)+k)))) • _
  rw [←mul_assoc]
  exact H

end GeneratorMotion

/-- A fixed motion exists for each adjacent generator. The small
connector and initial shortening lengths are chosen once from the
canonical family's strict positive geometric margins. -/
def canonicalGeneratorMotion (idx : ℕ) (hi : idx+1<L+1) : GeneratorMotion D idx := by
  let i : Fin (L+1) := ⟨idx,by omega⟩
  let j : Fin (L+1) := ⟨idx+1,hi⟩
  have hij : i<j := by change idx < idx+1; omega
  have hadj : ∀ q,¬(i<q ∧ q<j) := by
    intro q h
    have h1 : idx < q.val := h.1
    have h2 : q.val < idx+1 := h.2
    omega
  let F := canonicalEpsilonFamily D.radii D.positive i j hij hadj
  let eps := F.refE
  have he : 0<eps := F.refE_mem.1
  have hx : eps<alignedLength D.radii i i := F.refE_mem.2.trans_le F.δx
  have hR : eps<alignedLength D.radii i j := F.refE_mem.2.trans_le F.δR
  have hb : eps<relativeSlope (baseSlope i) (baseSlope j) := F.refE_mem.2.trans_le F.δb
  have hg : eps<lowerGap (L+1) := F.refE_mem.2.trans_le
    (canonicalEpsilon_delta_le_gap D.radii D.positive i j hij hadj)
  refine ⟨i,j,rfl,rfl,eps,he,hx,hR,hb,hg,eps/2,by positivity,?_⟩
  linarith

end
end AVCheck.ActualCanonicalGeneratorGeometry
