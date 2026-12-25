import AVCheck.ActualTerminalEpsilon
import AVCheck.ActualCanonicalTargetOcc
import AVCheck.ActualOccTopPerm

namespace AVCheck.ActualTerminalPairColumn
noncomputable section
open Set Filter Complex
open scoped BigOperators Topology
open AVCheck.ActualTerminalEpsilon AVCheck.ActualGrowthOccTransport AVCheck.ActualMovingGlobalODE
open AVCheck.ActualEpsilonMotion AVCheck.ActualEpsilonMotion.EpsilonFamily
open AVCheck.ActualEpsilonEndpoint AVCheck.ActualEpsilonFlux
open AVCheck.ActualMovingContour AVCheck.ActualMovingContour.ExchangeParams
open AVCheck.ActualMovingContour.ExchangeParams.GrowthStage
open AVCheck.ActualMovingCells AVCheck.ActualMovingCells.GrowthStage
open AVCheck.ActualExchangeCellLimits AVCheck.ActualExchangeSourceOrder AVCheck.ActualExchangeAnalytic
open AVCheck.ActualExchangeChambers AVCheck.ActualExchangeLimit AVCheck.Uniqueness
open AVCheck.ActualHorizontalTransport AVCheck.ActualSymmetricWeights AVCheck.ActualTopSymbol
open AVCheck.ActualCanonicalTargetOcc AVCheck.ActualCanonicalEndpoint AVCheck.ActualOccupancyCasimir
open AVCheck.ActualCanonicalBasis AVCheck.ActualPeriodBasis AVCheck.ActualPeriodBasisBridge
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {K n a d : ℕ} (pre post : List ℕ) (hv : Valid K (n+1) (pair pre post a d))
abbrev PairExt := ExchangeExterior (exchangeA pre post hv) (exchangeB pre post hv)
variable (G : EpsilonFamily (PairExt pre post hv))

/-- A common shrinking sequence with the additional strict half-length
bound required by the true singleton winding chart. -/
def smallEpsilonSeq {E : Type*} (F : EpsilonFamily E) (m : ℕ) : ℝ := canonicalEpsilonSeq F (m+1)
theorem smallEpsilonSeq_mem {E : Type*} [Fintype E] [DecidableEq E] (F : EpsilonFamily E) (m : ℕ) : smallEpsilonSeq F m∈F.interval :=
  canonicalEpsilonSeq_mem F (m+1)
theorem smallEpsilonSeq_tendsto {E : Type*} [Fintype E] [DecidableEq E] (F : EpsilonFamily E) : Tendsto (smallEpsilonSeq F) atTop (𝓝 0) :=
  (canonicalEpsilonSeq_tendsto F).comp (tendsto_add_atTop_nat 1)
theorem smallEpsilonSeq_half {E : Type*} (G : EpsilonFamily E) (m : ℕ) : smallEpsilonSeq G m<G.x/2 := by
  unfold smallEpsilonSeq canonicalEpsilonSeq
  push_cast
  apply (div_lt_iff₀ (by positivity : (0:ℝ)<(m:ℝ)+1+2)).2
  nlinarith [G.δpos,G.δx,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (G.δpos.trans_le G.δx).le]

/-- Row restoration uses the actual puncture equivalence. -/
def pairRowEquiv : Fin (K+1)≃StagePuncture (PairExt pre post hv) :=
  (exchangePunctureEquiv _ _ (exchangeAB_ne pre post hv)).symm

/-- Actual terminal normalized growth occupation column, decomposed
into the literal canonical target rows for all complex c. Both the
epsilon source and geometric phases are constructed from the given
terminal sheets; the common orientation factor is already absorbed. -/
theorem actual_terminal_pair_column
    (eps0 : ℝ) (he0 : eps0∈G.interval)
    (LG : StageLogs (PairExt pre post hv) n) (LPG : StagePairLogs n)
    (HG : JointStageSheets (G.stage eps0 he0) (canonicalPairSourceLabels pre post hv) LG LPG) :
    ∃ P : PhaseExponentFamily,
      (∀ row (c : ℂ),c∈rightHalfPlane →
        growthOccRow (G.stage eps0 he0) (pairRowEquiv pre post hv)
          (canonicalPairSourceLabels pre post hv) LG LPG 1 terminalOneMem c row =
        ∑ b∈Finset.range (a+d+1),exchangeFromPhases (phaseAt P c) pre post (a+d) a b*
          pairTargetValue pre post hv G (pairRowEquiv pre post hv ∘ representative row) b c) ∧
      (d=0→2≤a→∀ c : ℝ,phaseAt P (c:ℂ) pre post a 0 1 returnChamber=
        phaseAt P (c:ℂ) pre post a 0 1 outwardChamber*Complex.exp ((c:ℂ)*(2*Real.pi*Complex.I))) := by
  obtain ⟨L,LP,H⟩ := exists_terminalEpsilonSheets G (canonicalPairSourceLabels pre post hv)
    eps0 he0 LG LPG HG
  obtain ⟨P,hP,hwind⟩ := actual_canonical_pair_column pre post hv G L LP
    (smallEpsilonSeq G) (smallEpsilonSeq_mem G) H.source (smallEpsilonSeq_tendsto G)
    (smallEpsilonSeq_half G) eps0 he0
  refine ⟨pairPhaseShift (n+1) P,?_,?_⟩
  · intro row c hc
    rw [terminalGrowthOccRow_eq_epsilon G (canonicalPairSourceLabels pre post hv)
      eps0 he0 LG LPG L LP H eps0 he0 (pairRowEquiv pre post hv) row c hc,
      hP _ c hc,exchangeSum_pairPhaseShift]
  · intro hd ha c
    exact phaseRatio_pairPhaseShift (n+1) P (c:ℂ) pre post a (hwind hd ha c)

/-- Each cut target is top in the actual restored occupation rows. -/
theorem pairTargetValue_occ_top (b : ℕ) (c : ℂ) (hc : c∈rightHalfPlane) :
    contraction (fun row : Occ (K+1) (n+1) =>
      pairTargetValue pre post hv G (pairRowEquiv pre post hv ∘ representative row) b c)=0 := by
  classical
  by_cases hb : b≤a+d ∧ d≤b
  · let j : Fin (a+1) := ⟨b-d,by omega⟩
    let dir := exchangeDirections _ _ (exchangeAB_ne pre post hv) G
    let hdir := exchangeDirections_unit _ _ (exchangeAB_ne pre post hv) G
    let hi := exchangeDirections_injective _ _ (exchangeAB_ne pre post hv) G
    let assignment := sortedRayAssignment (canonicalPairTarget pre post hv j)
    let r := exchangeRadii _ _ (exchangeAB_ne pre post hv) G
    let hr := exchangeRadii_positive _ _ (exchangeAB_ne pre post hv) G
    have H : (fun row : Occ (K+1) (n+1) =>
        pairTargetValue pre post hv G (pairRowEquiv pre post hv ∘ representative row) b c)=
        (canonicalWeightedEndpoint dir hdir hi assignment r hr).value c := by
      funext row
      simp only [pairTargetValue,hb,dif_pos]
      unfold pairTargetRow
      have HE : exchangePunctureEquiv _ _ (exchangeAB_ne pre post hv) ∘
            (pairRowEquiv pre post hv ∘ representative row)=representative row := by
        funext k
        simp [pairRowEquiv]
      rw [HE]
      exact (canonicalTargetRow_occ dir hdir hi assignment r hr (representative row) c).trans
        (by rw [representative_occurrence])
    rw [H]
    exact canonicalWeightedEndpoint_top dir hdir hi assignment r hr c hc
  · have H : (fun row : Occ (K+1) (n+1) =>
        pairTargetValue pre post hv G (pairRowEquiv pre post hv ∘ representative row) b c)=0 := by
      funext row
      simp [pairTargetValue,hb]
    rw [H,map_zero]

/-- The genuine terminal column is top as a finite combination of
the actual canonical top columns. -/
theorem actual_terminal_pair_top (eps0 : ℝ) (he0 : eps0∈G.interval)
    (LG : StageLogs (PairExt pre post hv) n) (LPG : StagePairLogs n)
    (HG : JointStageSheets (G.stage eps0 he0) (canonicalPairSourceLabels pre post hv) LG LPG)
    (c : ℂ) (hc : c∈rightHalfPlane) :
    contraction (growthOccRow (G.stage eps0 he0) (pairRowEquiv pre post hv)
      (canonicalPairSourceLabels pre post hv) LG LPG 1 terminalOneMem c)=0 := by
  obtain ⟨P,hP,_⟩ := actual_terminal_pair_column pre post hv G eps0 he0 LG LPG HG
  have H : growthOccRow (G.stage eps0 he0) (pairRowEquiv pre post hv)
        (canonicalPairSourceLabels pre post hv) LG LPG 1 terminalOneMem c =
      ∑ b∈Finset.range (a+d+1),exchangeFromPhases (phaseAt P c) pre post (a+d) a b •
        (fun row : Occ (K+1) (n+1)=>pairTargetValue pre post hv G
          (pairRowEquiv pre post hv ∘ representative row) b c) := by
    funext row
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hP row c hc
  rw [H,map_sum]
  simp [pairTargetValue_occ_top pre post hv G _ c hc]

end
end AVCheck.ActualTerminalPairColumn
