import AVCheck.ActualEpsilonEndpoint
import AVCheck.ActualMovingGlobalODE
import AVCheck.ActualExchangeCellLimits
import AVCheck.ActualSymmetricWeights
import AVCheck.ActualGrowthOccTransport
import AVCheck.ActualCanonicalEpsilonFamily

/-!
# Coherent terminal-growth to epsilon-deformation bridge

The completed terminal growth chart supplies the exact reference
logarithm branch for the fixed-puncture epsilon family. Simultaneous
aligned epsilon sheets are constructed, rather than postulated. Their
normalized period equals the transported terminal period for every
positive epsilon, and hence along an explicit epsilon sequence tending
to zero.
-/
namespace AVCheck.ActualTerminalEpsilon
noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology BigOperators
open AVCheck.ActualEpsilonMotion AVCheck.ActualEpsilonMotion.EpsilonFamily
open AVCheck.ActualEpsilonFlux AVCheck.ActualEpsilonEndpoint
open AVCheck.ActualMovingContour AVCheck.ActualMovingContour.ExchangeParams
open AVCheck.ActualMovingCells AVCheck.ActualMovingCells.GrowthStage
open AVCheck.ActualMovingContour.ExchangeParams.GrowthStage
open AVCheck.ActualMovingGlobalODE AVCheck.ActualMovingEndpoint
open AVCheck.ActualMovingChartBounds AVCheck.ActualMovingHorizontal
open AVCheck.ActualHorizontalTransport AVCheck.ActualContourTransport AVCheck.ActualPeriods
open TypeAAV.ActualRadial
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
variable (F : EpsilonFamily E) (a : Fin (n+1)→ArcLabel E)

/-- A single concrete positive sequence suffices for every cut,
factor, and row of this epsilon family. -/
def canonicalEpsilonSeq (m : ℕ) : ℝ := F.δ/((m:ℝ)+2)

theorem canonicalEpsilonSeq_mem (m : ℕ) : canonicalEpsilonSeq F m∈F.interval := by
  unfold canonicalEpsilonSeq EpsilonFamily.interval
  constructor
  · exact div_pos F.δpos (by positivity)
  · apply (div_lt_iff₀ (by positivity : (0:ℝ)<(m:ℝ)+2)).2
    have H : 1<(m:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) m]
    nlinarith [F.δpos,mul_lt_mul_of_pos_left H F.δpos]

theorem canonicalEpsilonSeq_tendsto : Tendsto (canonicalEpsilonSeq F) atTop (𝓝 0) := by
  have H := (tendsto_const_div_atTop_nhds_zero_nat F.δ).comp (tendsto_add_atTop_nat 2)
  simpa [canonicalEpsilonSeq,Function.comp_def,Nat.cast_add] using H

def terminalOneMem : (1:ℝ)∈Ioc 0 1 := ⟨zero_lt_one,le_rfl⟩

theorem epsilon_stageAtTime_one (eps : ℝ) (he : eps∈F.interval) :
    stageAtTime (F.stage eps he) 1 terminalOneMem=F.stage eps he := rfl

abbrev epsilonReferenceChamber : Set (Fin (n+1)→ℝ) :=
  globalChamber (fun i=>arcPieces F.reference (a i)) (arcOrder a)

theorem epsilon_terminalPunctureDistance (eps : ℝ) (he : eps∈F.interval)
    (t : Fin (n+1)→ℝ) (i : Fin (n+1)) (q : StagePuncture E) :
    movingGlobalPunctureDistance (F.stage eps he) a (1,t) i q =
      F.epsGlobalPunctureDistance a (eps,t) i q := by
  unfold movingGlobalPunctureDistance epsGlobalPunctureDistance
  rw [movingArcPath_stageAtTime _ _ _ _ terminalOneMem,epsilon_stageAtTime_one F,
    F.epsArcPath_stage eps he,F.xPoint_eq_stage eps he,
    ←puncture_stageAtTime _ _ _ terminalOneMem,epsilon_stageAtTime_one F]

theorem epsilon_terminalPairDistance (eps : ℝ) (he : eps∈F.interval)
    (t : Fin (n+1)→ℝ) (q : Fin (n+1)×Fin (n+1)) :
    movingGlobalPairDistance (F.stage eps he) a (1,t) q =
      F.epsGlobalPairDistance a (eps,t) q := by
  unfold movingGlobalPairDistance epsGlobalPairDistance
  rw [movingArcPath_stageAtTime _ _ _ _ terminalOneMem,epsilon_stageAtTime_one F,
    movingArcPath_stageAtTime _ _ _ _ terminalOneMem,epsilon_stageAtTime_one F,
    F.epsArcPath_stage eps he,F.epsArcPath_stage eps he]

/-- Coherent epsilon sheets are aligned to the given, already
transported terminal growth branch on the complete ordered chamber. -/
structure TerminalEpsilonSheets (eps0 : ℝ)
    (LG : StageLogs E n) (LPG : StagePairLogs n)
    (L : StageLogs E n) (LP : StagePairLogs n) : Prop where
  source : EpsilonLogSource F a L LP
  alignedPuncture : ∀ t∈epsilonReferenceChamber F a,∀ i j,L (eps0,t) i j=LG (1,t) i j
  alignedPair : ∀ t∈epsilonReferenceChamber F a,∀ q∈orderedPairs (n+1),LP (eps0,t) q=LPG (1,t) q

/-- Any actual completed growth chart yields one epsilon-family
source simultaneously for all rows and all parameter values c. -/
theorem exists_terminalEpsilonSheets (eps0 : ℝ) (he0 : eps0∈F.interval)
    (LG : StageLogs E n) (LPG : StagePairLogs n)
    (H : JointStageSheets (F.stage eps0 he0) a LG LPG) :
    ∃ (L : StageLogs E n) (LP : StagePairLogs n), TerminalEpsilonSheets F a eps0 LG LPG L LP := by
  let D := epsilonReferenceChamber F a
  have hm : MapsTo (fun t : Fin (n+1)→ℝ=>((1:ℝ),t)) D (timeDomain (F.stage eps0 he0) a) :=
    fun t ht => ⟨terminalOneMem,ht⟩
  have hc : Continuous (fun t : Fin (n+1)→ℝ=>((1:ℝ),t)) := continuous_const.prodMk continuous_id
  have hB : ∀ i j,ContinuousOn (fun t=>LG (1,t) i j) D :=
    fun i j => (H.punctureCont i j).comp hc.continuousOn hm
  have hBP : ∀ q∈orderedPairs (n+1),ContinuousOn (fun t=>LPG (1,t) q) D :=
    fun q hq => (H.pairCont q hq).comp hc.continuousOn hm
  have hE : ∀ t∈D,∀ i j,Complex.exp (LG (1,t) i j)=F.epsGlobalPunctureDistance a (eps0,t) i j := by
    intro t ht i j
    exact (H.punctureExp _ (hm ht) i j).trans (epsilon_terminalPunctureDistance F a eps0 he0 t i j)
  have hEP : ∀ t∈D,∀ q∈orderedPairs (n+1),Complex.exp (LPG (1,t) q)=F.epsGlobalPairDistance a (eps0,t) q := by
    intro t ht q hq
    exact (H.pairExp _ (hm ht) q hq).trans (epsilon_terminalPairDistance F a eps0 he0 t q)
  obtain ⟨L,LP,hL,hLP,hLE,hLPE,hLA,hLPA⟩ := F.epsilon_global_period_log_sheets_aligned a
    (orderedPairs (n+1)) (fun q hq => by simpa [orderedPairs] using hq) eps0 he0
    (fun t=>LG (1,t)) (fun t=>LPG (1,t)) hB hBP hE hEP
  exact ⟨L,LP,⟨⟨hL,hLP,hLE,hLPE⟩,hLA,hLPA⟩⟩

/-- Literal cell-period congruence under equality of the global
logarithm source on the open ordered chamber. Pair sheets outside the
ordered pair set are deliberately irrelevant. -/
theorem globalCellPeriod_congr_sheets
    {p : ExchangeParams} (S : p.GrowthStage E)
    (L L' : (Fin (n+1)→ℝ)→Fin (n+1)→StagePuncture E→ℂ)
    (LP LP' : (Fin (n+1)→ℝ)→(Fin (n+1)×Fin (n+1))→ℂ)
    (pairs : Finset (Fin (n+1)×Fin (n+1)))
    (hL : ∀ t∈globalChamber (fun i=>arcPieces S (a i)) (arcOrder a),∀ i j,L t i j=L' t i j)
    (hLP : ∀ t∈globalChamber (fun i=>arcPieces S (a i)) (arcOrder a),∀ q∈pairs,LP t q=LP' t q)
    (label : Fin (n+1)→StagePuncture E) (c : ℂ) :
    globalCellPeriod S a label pairs L LP c=globalCellPeriod S a label pairs L' LP' c := by
  classical
  unfold globalCellPeriod
  apply Finset.sum_congr rfl
  intro k hk
  by_cases h : admissibleCell (arcOrder a) k
  · simp only [h,if_true]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (unitChamber_measurable _)] with t ht
    have hz := (openCell_subset_boundaryDomain S a k h ht).2
    have hl : L (cellTranslate k t)=L' (cellTranslate k t) := funext fun i => funext fun j => hL _ hz i j
    have hp : ∑ q∈pairs,LP (cellTranslate k t) q = ∑ q∈pairs,LP' (cellTranslate k t) q :=
      Finset.sum_congr rfl (fun q hq=>hLP _ hz q hq)
    unfold globalWeightedKernel periodLogSum
    rw [hl,hp]
  · simp [h]

theorem globalAveragedCellPeriod_congr_sheets
    {p : ExchangeParams} (S : p.GrowthStage E)
    (L L' : (Fin (n+1)→ℝ)→Fin (n+1)→StagePuncture E→ℂ)
    (LP LP' : (Fin (n+1)→ℝ)→(Fin (n+1)×Fin (n+1))→ℂ)
    (pairs : Finset (Fin (n+1)×Fin (n+1)))
    (hL : ∀ t∈globalChamber (fun i=>arcPieces S (a i)) (arcOrder a),∀ i j,L t i j=L' t i j)
    (hLP : ∀ t∈globalChamber (fun i=>arcPieces S (a i)) (arcOrder a),∀ q∈pairs,LP t q=LP' t q)
    (label : Fin (n+1)→StagePuncture E) (c : ℂ) :
    globalAveragedCellPeriod S a label pairs L LP c=globalAveragedCellPeriod S a label pairs L' LP' c := by
  unfold globalAveragedCellPeriod
  congr 1
  apply Finset.sum_congr rfl
  intro σ hσ
  exact globalCellPeriod_congr_sheets a S L L' LP LP' pairs hL hLP (label∘σ) c

/-- Normalized terminal growth period, retaining the actual terminal
branch, not an arbitrary new choice of canonical sheets. -/
def terminalNormalizedPeriod (eps0 : ℝ) (he0 : eps0∈F.interval)
    (LG : StageLogs E n) (LPG : StagePairLogs n)
    (label : Fin (n+1)→StagePuncture E) (c : ℂ) : ℂ :=
  globalAveragedCellPeriod (F.stage eps0 he0) a label (orderedPairs (n+1))
    (fun t=>LG (1,t)) (fun t=>LPG (1,t)) c

/-- At the reference epsilon, the aligned epsilon period is exactly the
terminal normalized growth period, for every complex exponent. -/
theorem terminalNormalizedPeriod_eq_reference (eps0 : ℝ) (he0 : eps0∈F.interval)
    (LG : StageLogs E n) (LPG : StagePairLogs n)
    (L : StageLogs E n) (LP : StagePairLogs n)
    (H : TerminalEpsilonSheets F a eps0 LG LPG L LP)
    (label : Fin (n+1)→StagePuncture E) (c : ℂ) :
    terminalNormalizedPeriod F a eps0 he0 LG LPG label c=
      epsilonComplexPeriod F a L LP eps0 he0 label c := by
  unfold terminalNormalizedPeriod epsilonComplexPeriod
  exact globalAveragedCellPeriod_congr_sheets a (F.stage eps0 he0) _ _ _ _ _
    (fun t ht i j => (H.alignedPuncture t ht i j).symm)
    (fun t ht q hq => (H.alignedPair t ht q hq).symm) label c

/-- The full terminal normalized growth period equals the actual
epsilon-deformed period for every positive epsilon in the geometric
family and every c in the open right half-plane. -/
theorem terminalNormalizedPeriod_eq_epsilon (eps0 : ℝ) (he0 : eps0∈F.interval)
    (LG : StageLogs E n) (LPG : StagePairLogs n)
    (L : StageLogs E n) (LP : StagePairLogs n)
    (H : TerminalEpsilonSheets F a eps0 LG LPG L LP)
    (eps : ℝ) (he : eps∈F.interval)
    (label : Fin (n+1)→StagePuncture E) (c : ℂ) (hc : c∈rightHalfPlane) :
    terminalNormalizedPeriod F a eps0 he0 LG LPG label c=
      epsilonComplexPeriod F a L LP eps he label c := by
  rw [terminalNormalizedPeriod_eq_reference F a eps0 he0 LG LPG L LP H label c]
  exact actual_epsilon_period_constant F a L LP H.source eps0 eps he0 he label c hc

/-- The actual stageComplexRow normalization is precisely
factorial times the common reversed-pair phase. This equality keeps the
literal tuple row reindexing by the given puncture equivalence. -/
theorem terminalStageComplexRow_eq_epsilon (eps0 : ℝ) (he0 : eps0∈F.interval)
    (LG : StageLogs E n) (LPG : StagePairLogs n)
    (L : StageLogs E n) (LP : StagePairLogs n)
    (H : TerminalEpsilonSheets F a eps0 LG LPG L LP)
    (eps : ℝ) (he : eps∈F.interval) (e : Fin d≃StagePuncture E)
    (label : Fin (n+1)→Fin d) (c : ℂ) (hc : c∈rightHalfPlane) :
    stageComplexRow (F.stage eps0 he0) e a LG LPG 1 terminalOneMem c label =
      (((n+1).factorial:ℂ)*pairPhase (n+1) c) *
        epsilonComplexPeriod F a L LP eps he (e∘label) c := by
  unfold stageComplexRow
  rw [epsilon_stageAtTime_one F]
  exact congrArg (fun z => (((n+1).factorial:ℂ)*pairPhase (n+1) c)*z)
    (terminalNormalizedPeriod_eq_epsilon F a eps0 he0 LG LPG L LP H eps he (e∘label) c hc)

/-- In particular, the actual transported terminal row provides the
constant-value epsilon sequence needed by the surviving-cell exchange
limit, with no independent equality assumption. -/
theorem terminalStageComplexRow_eq_epsilonSeq (eps0 : ℝ) (he0 : eps0∈F.interval)
    (LG : StageLogs E n) (LPG : StagePairLogs n)
    (L : StageLogs E n) (LP : StagePairLogs n)
    (H : TerminalEpsilonSheets F a eps0 LG LPG L LP)
    (e : Fin d≃StagePuncture E) (c : ℂ) (hc : c∈rightHalfPlane)
    (label : Fin (n+1)→Fin d) (m : ℕ) :
    stageComplexRow (F.stage eps0 he0) e a LG LPG 1 terminalOneMem c label =
      (((n+1).factorial:ℂ)*pairPhase (n+1) c) *
        epsilonComplexPeriod F a L LP (canonicalEpsilonSeq F m) (canonicalEpsilonSeq_mem F m)
          (e∘label) c :=
  terminalStageComplexRow_eq_epsilon F a eps0 he0 LG LPG L LP H
    (canonicalEpsilonSeq F m) (canonicalEpsilonSeq_mem F m) e label c hc

/-- Normalizing the terminal tuple row removes the factorial exactly;
the common pair-orientation phase remains explicit. -/
theorem terminalStageNormalizedRow_eq_epsilon (eps0 : ℝ) (he0 : eps0∈F.interval)
    (LG : StageLogs E n) (LPG : StagePairLogs n)
    (L : StageLogs E n) (LP : StagePairLogs n)
    (H : TerminalEpsilonSheets F a eps0 LG LPG L LP)
    (eps : ℝ) (he : eps∈F.interval) (e : Fin d≃StagePuncture E)
    (label : Fin (n+1)→Fin d) (c : ℂ) (hc : c∈rightHalfPlane) :
    (((n+1).factorial:ℂ)⁻¹) * stageComplexRow (F.stage eps0 he0) e a LG LPG 1 terminalOneMem c label =
      pairPhase (n+1) c * epsilonComplexPeriod F a L LP eps he (e∘label) c := by
  rw [terminalStageComplexRow_eq_epsilon F a eps0 he0 LG LPG L LP H eps he e label c hc,
    ←mul_assoc,←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero (n+1)),one_mul]

open AVCheck.ActualExchangeCellLimits AVCheck.ActualExchangeGlobalLimit
open AVCheck.ActualExchangeLimit AVCheck.ActualExchangeAnalytic AVCheck.ActualExchangeChambers
open AVCheck.ActualSymmetricWeights

/-- The terminal normalized occupation row is exactly the whole
endpoint exchange sum whenever the surviving canonical-cell limits
have been supplied. The common epsilon sequence, its constant endpoint
value, the factorial normalization, the restored row reindexing, the
orientation phase and the finite surviving/disappearing sum are all
proved here, without independent equality premises. -/
theorem terminalOccRow_exchange_sum (eps0 : ℝ) (he0 : eps0∈F.interval)
    (LG : StageLogs E n) (LPG : StagePairLogs n)
    (L : StageLogs E n) (LP : StagePairLogs n)
    (H : TerminalEpsilonSheets F a eps0 LG LPG L LP)
    (e : Fin d≃StagePuncture E) (row : Occ d (n+1))
    {A : ℕ} (en : LongEnumeration a A)
    (pre post : List ℕ) (h : ℕ) (ha : A≤h)
    (P : PhaseExponentFamily) (v : ℕ→ℂ→ℂ)
    (hv : ∀ b,AnalyticOnNhd ℂ (v b) rightHalfPlane)
    (hsurv : ∀ c : ℝ,2<c → ∀ j : Fin (A+1),
      Tendsto (survivingPiecePartial (actualPiecePeriod
        (fun m=>F.params (canonicalEpsilonSeq F m) (canonicalEpsilonSeq_mem F m))
        (fun m=>F.stage (canonicalEpsilonSeq F m) (canonicalEpsilonSeq_mem F m)) (fun _=>rfl)
        a en (e∘representative row) (orderedPairs (n+1))
        (fun m t=>L (canonicalEpsilonSeq F m,t))
        (fun m t=>LP (canonicalEpsilonSeq F m,t)) c) j) atTop
      (𝓝 (exchangeCoefficient (phaseAt P (c:ℂ) pre post A (h-A) j.val)*v (h-A+j.val) (c:ℂ))))
    (c : ℂ) (hc : c∈rightHalfPlane) :
    (((n+1).factorial:ℂ)⁻¹) * stageComplexRow (F.stage eps0 he0) e a LG LPG 1 terminalOneMem c (representative row) =
      pairPhase (n+1) c * ∑ b∈Finset.range (h+1),exchangeFromPhases (phaseAt P c) pre post h A b*v b c := by
  rw [terminalStageNormalizedRow_eq_epsilon F a eps0 he0 LG LPG L LP H eps0 he0 e (representative row) c hc]
  rw [actual_epsilon_endpoint_complex_identity F a L LP en H.source
    (canonicalEpsilonSeq F) (canonicalEpsilonSeq_mem F) (canonicalEpsilonSeq_tendsto F)
    eps0 he0 (e∘representative row) pre post h ha P v hv hsurv c hc]

open AVCheck.ActualGrowthOccTransport

/-- Direct occupation-coordinate form used by the actual five-stage
horizontal transport. -/
theorem terminalGrowthOccRow_eq_epsilon (eps0 : ℝ) (he0 : eps0∈F.interval)
    (LG : StageLogs E n) (LPG : StagePairLogs n)
    (L : StageLogs E n) (LP : StagePairLogs n)
    (H : TerminalEpsilonSheets F a eps0 LG LPG L LP)
    (eps : ℝ) (he : eps∈F.interval) (e : Fin d≃StagePuncture E)
    (row : Occ d (n+1)) (c : ℂ) (hc : c∈rightHalfPlane) :
    growthOccRow (F.stage eps0 he0) e a LG LPG 1 terminalOneMem c row =
      pairPhase (n+1) c * epsilonComplexPeriod F a L LP eps he (e∘representative row) c := by
  exact terminalStageNormalizedRow_eq_epsilon F a eps0 he0 LG LPG L LP H eps he e
    (representative row) c hc

/-- The complete actual terminal occupation vector determines a single
coherent epsilon source, simultaneously for all row labels and all
complex parameters in the open right half-plane. -/
theorem exists_terminalGrowthOccRow_epsilon (eps0 : ℝ) (he0 : eps0∈F.interval)
    (LG : StageLogs E n) (LPG : StagePairLogs n)
    (H : JointStageSheets (F.stage eps0 he0) a LG LPG)
    (e : Fin d≃StagePuncture E) :
    ∃ L LP, TerminalEpsilonSheets F a eps0 LG LPG L LP ∧
      ∀ eps (he : eps∈F.interval) c, c∈rightHalfPlane → ∀ row,
        growthOccRow (F.stage eps0 he0) e a LG LPG 1 terminalOneMem c row =
          pairPhase (n+1) c * epsilonComplexPeriod F a L LP eps he (e∘representative row) c := by
  obtain ⟨L,LP,hA⟩ := exists_terminalEpsilonSheets F a eps0 he0 LG LPG H
  exact ⟨L,LP,hA,fun eps he c hc row =>
    terminalGrowthOccRow_eq_epsilon F a eps0 he0 LG LPG L LP hA eps he e row c hc⟩

/-- The reversed-pair orientation phase is an exponential of c
times a constant, so it can be incorporated into the actual chamber
exponents without changing their dependence on the coupling. -/
def pairPhaseShift (N : ℕ) (P : PhaseExponentFamily) : PhaseExponentFamily :=
  fun pre post a d j ch => P pre post a d j ch+
    2*((orderedPairs N).card:ℂ)*(Real.pi:ℂ)*Complex.I

theorem phaseAt_pairPhaseShift (N : ℕ) (P : PhaseExponentFamily) (c : ℂ)
    (pre post : List ℕ) (a d j : ℕ) (ch : ChamberIndex d j) :
    phaseAt (pairPhaseShift N P) c pre post a d j ch =
      pairPhase N c * phaseAt P c pre post a d j ch := by
  unfold phaseAt pairPhaseShift pairPhase
  rw [mul_add,Complex.exp_add,mul_comm]
  congr 1
  congr 1
  ring

theorem exchangeCoefficient_pairPhaseShift (N : ℕ) (P : PhaseExponentFamily) (c : ℂ)
    (pre post : List ℕ) (a d j : ℕ) :
    exchangeCoefficient (phaseAt (pairPhaseShift N P) c pre post a d j) =
      pairPhase N c * exchangeCoefficient (phaseAt P c pre post a d j) := by
  unfold exchangeCoefficient
  simp_rw [phaseAt_pairPhaseShift]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ch hch
  ring

/-- Uniform phase multiplication is exact at the adjacent matrix
coefficient level, including every unsupported zero entry. -/
theorem exchangeFromPhases_pairPhaseShift (N : ℕ) (P : PhaseExponentFamily) (c : ℂ)
    (pre post : List ℕ) (h a b : ℕ) :
    exchangeFromPhases (phaseAt (pairPhaseShift N P) c) pre post h a b =
      pairPhase N c * exchangeFromPhases (phaseAt P c) pre post h a b := by
  unfold exchangeFromPhases
  split
  · simp
  · exact exchangeCoefficient_pairPhaseShift N P c pre post a (h-a) (b-(h-a))

/-- Absorb the terminal orientation phase into the chamber coefficient
family in the finite endpoint exchange sum. -/
theorem exchangeSum_pairPhaseShift (N : ℕ) (P : PhaseExponentFamily) (c : ℂ)
    (pre post : List ℕ) (h A : ℕ) (v : ℕ→ℂ) :
    ∑ b∈Finset.range (h+1),exchangeFromPhases (phaseAt (pairPhaseShift N P) c) pre post h A b*v b =
      pairPhase N c * ∑ b∈Finset.range (h+1),exchangeFromPhases (phaseAt P c) pre post h A b*v b := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [exchangeFromPhases_pairPhaseShift]
  ring

/-- In particular, the original singleton return/outward winding ratio
is unaffected by the terminal orientation phase. -/
theorem phaseRatio_pairPhaseShift (N : ℕ) (P : PhaseExponentFamily) (c : ℂ)
    (pre post : List ℕ) (h : ℕ)
    (hr : phaseAt P c pre post h 0 1 returnChamber =
      phaseAt P c pre post h 0 1 outwardChamber * Complex.exp (c*(2*Real.pi*Complex.I))) :
    phaseAt (pairPhaseShift N P) c pre post h 0 1 returnChamber =
      phaseAt (pairPhaseShift N P) c pre post h 0 1 outwardChamber * Complex.exp (c*(2*Real.pi*Complex.I)) := by
  rw [phaseAt_pairPhaseShift,phaseAt_pairPhaseShift,hr]
  ring

/-- Arbitrary common c-linear exponent, e.g. the scalar rotation
weight exp(c * ((N+S):ℂ) * log r), or combined with the reversed-pair
phase. This is the common scaling operation on actual branch data. -/
def commonExponentShift (z : ℂ) (P : PhaseExponentFamily) : PhaseExponentFamily :=
  fun pre post a d j ch => P pre post a d j ch+z

theorem phaseAt_commonExponentShift (z : ℂ) (P : PhaseExponentFamily) (c : ℂ)
    (pre post : List ℕ) (A D J : ℕ) (ch : ChamberIndex D J) :
    phaseAt (commonExponentShift z P) c pre post A D J ch =
      Complex.exp (c*z) * phaseAt P c pre post A D J ch := by
  unfold phaseAt commonExponentShift
  rw [mul_add,Complex.exp_add,mul_comm]

theorem exchangeCoefficient_commonExponentShift (z : ℂ) (P : PhaseExponentFamily) (c : ℂ)
    (pre post : List ℕ) (A D J : ℕ) :
    exchangeCoefficient (phaseAt (commonExponentShift z P) c pre post A D J) =
      Complex.exp (c*z) * exchangeCoefficient (phaseAt P c pre post A D J) := by
  unfold exchangeCoefficient
  simp_rw [phaseAt_commonExponentShift]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ch hch
  ring

theorem exchangeFromPhases_commonExponentShift (z : ℂ) (P : PhaseExponentFamily) (c : ℂ)
    (pre post : List ℕ) (h A b : ℕ) :
    exchangeFromPhases (phaseAt (commonExponentShift z P) c) pre post h A b =
      Complex.exp (c*z) * exchangeFromPhases (phaseAt P c) pre post h A b := by
  unfold exchangeFromPhases
  split
  · simp
  · exact exchangeCoefficient_commonExponentShift z P c pre post A (h-A) (b-(h-A))

theorem exchangeSum_commonExponentShift (z : ℂ) (P : PhaseExponentFamily) (c : ℂ)
    (pre post : List ℕ) (h A : ℕ) (v : ℕ→ℂ) :
    ∑ b∈Finset.range (h+1),exchangeFromPhases (phaseAt (commonExponentShift z P) c) pre post h A b*v b =
      Complex.exp (c*z) * ∑ b∈Finset.range (h+1),exchangeFromPhases (phaseAt P c) pre post h A b*v b := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [exchangeFromPhases_commonExponentShift]
  ring

theorem phaseRatio_commonExponentShift (z : ℂ) (P : PhaseExponentFamily) (c : ℂ)
    (pre post : List ℕ) (h : ℕ)
    (hr : phaseAt P c pre post h 0 1 returnChamber =
      phaseAt P c pre post h 0 1 outwardChamber * Complex.exp (c*(2*Real.pi*Complex.I))) :
    phaseAt (commonExponentShift z P) c pre post h 0 1 returnChamber =
      phaseAt (commonExponentShift z P) c pre post h 0 1 outwardChamber * Complex.exp (c*(2*Real.pi*Complex.I)) := by
  rw [phaseAt_commonExponentShift,phaseAt_commonExponentShift,hr]
  ring

theorem pairPhaseShift_eq_commonExponentShift (N : ℕ) (P : PhaseExponentFamily) :
    pairPhaseShift N P =
      commonExponentShift (2*((orderedPairs N).card:ℂ)*(Real.pi:ℂ)*Complex.I) P := rfl

/-- The combined pair orientation and any extra c-linear rotation
exponent act by the literal product of the two common scalars. -/
theorem exchangeSum_pairPhase_rotationShift (N : ℕ) (z : ℂ)
    (P : PhaseExponentFamily) (c : ℂ) (pre post : List ℕ) (h A : ℕ) (v : ℕ→ℂ) :
    ∑ b∈Finset.range (h+1),
      exchangeFromPhases (phaseAt (commonExponentShift z (pairPhaseShift N P)) c) pre post h A b*v b =
      (Complex.exp (c*z)*pairPhase N c) *
        ∑ b∈Finset.range (h+1),exchangeFromPhases (phaseAt P c) pre post h A b*v b := by
  rw [exchangeSum_commonExponentShift,exchangeSum_pairPhaseShift,mul_assoc]

section CanonicalBridge
open AVCheck.ActualCanonicalBase AVCheck.ActualCanonicalEpsilonFamily AVCheck.ActualGrowthTransport
open AVCheck.ActualPeriodBasis AVCheck.ActualPeriodIndependence

variable {K : ℕ} (r : Fin K→ℝ) (hr : r∈positiveRadii K)
variable (i j : Fin K) (hij : i<j) (hadj : ∀ k,¬(i<k ∧ k<j))

/-- The same small-parameter inequalities used for the canonical
adjacent growth geometry are exactly membership in its actual epsilon
family interval. -/
theorem canonicalAdjacent_eps_mem (eps : ℝ) (he : 0<eps)
    (hx : eps<alignedLength r i i) (hR : eps<alignedLength r i j)
    (hb : eps<relativeSlope (baseSlope i) (baseSlope j)) (hg : eps<lowerGap K) :
    eps∈(canonicalEpsilonFamily r hr i j hij hadj).interval := by
  exact ⟨he,lt_min (lt_min hx hR) (lt_min hb hg)⟩

theorem canonicalEpsilon_delta_le_gap :
    (canonicalEpsilonFamily r hr i j hij hadj).δ≤lowerGap K :=
  (min_le_right _ _).trans (min_le_right _ _)

theorem canonicalEpsilonFamily_cut_parameters (eps : ℝ)
    (he : eps∈(canonicalEpsilonFamily r hr i j hij hadj).interval) :
    let F := canonicalEpsilonFamily r hr i j hij hadj
    (F.params eps he).x=alignedLength r i i ∧
    (F.params eps he).R=alignedLength r i j ∧
    (F.params eps he).b=relativeSlope (baseSlope i) (baseSlope j) ∧
    (F.params eps he).r=eps ∧ (F.params eps he).eps=eps :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Exact equality of the actual canonical epsilon parameters and the
adjacent-exchange parameters, with only proof fields differing. -/
theorem canonicalEpsilonParams_eq_adjacent (eps : ℝ) (he : 0<eps)
    (hx : eps<alignedLength r i i) (hR : eps<alignedLength r i j)
    (hb : eps<relativeSlope (baseSlope i) (baseSlope j)) (hg : eps<lowerGap K) :
    (canonicalEpsilonFamily r hr i j hij hadj).params eps
      (canonicalAdjacent_eps_mem r hr i j hij hadj eps he hx hR hb hg) =
    adjacentExchangeParams r i j eps he hx hR hb := rfl

/-- The completed terminal growth star *is* the corresponding member
of the canonical fixed-puncture epsilon family. In particular every
terminal growth logarithm chart applies to this family via definitional
equality, with identical punctures, slopes, lengths and cuts. -/
theorem canonicalEpsilonStage_eq_completedTail (eps : ℝ) (he : 0<eps)
    (hx : eps<alignedLength r i i) (hR : eps<alignedLength r i j)
    (hb : eps<relativeSlope (baseSlope i) (baseSlope j)) (hg : eps<lowerGap K)
    (active : ExchangeParams.Piece) (tau : ℝ) (htau : tau∈Ioc (0:ℝ) 1) :
    (canonicalEpsilonFamily r hr i j hij hadj).stage eps
      (canonicalAdjacent_eps_mem r hr i j hij hadj eps he hx hR hb hg) =
    completedPieceStage (adjacentGrowthStage r hr i j hij hadj eps he hx hR hb hg active tau htau) .tail := rfl

end CanonicalBridge

end
end AVCheck.ActualTerminalEpsilon
