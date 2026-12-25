import AVCheck.ActualColumnPhaseShift
import AVCheck.ActualPairTargetReference

/-! The concrete canonical target comparison is now used to discharge
the geometric target input of the terminal exchange assembly. Only
the actual fixed-path source endpoint identity, obtained by joining
the prefix, five growth stages and inverse rotation, remains to be
supplied by the generator geometry. -/
namespace AVCheck.ActualColumnReferenceAssembly
noncomputable section
open Set Filter Complex
open scoped BigOperators Topology
open AVCheck.ActualTerminalPairColumn AVCheck.ActualTerminalEpsilon
open AVCheck.ActualColumnPhaseShift AVCheck.ActualPairTargetReference
open AVCheck.ActualExchangeAnalytic AVCheck.ActualExchangeChambers
open AVCheck.ActualExchangeLimit AVCheck.ActualExchangeCellLimits AVCheck.ActualExchangeSourceOrder
open AVCheck.ActualGeneratorPhaseChoice AVCheck.ActualCanonicalExchangeAssembly
open AVCheck.ActualCanonicalExchangeInitial AVCheck.ActualCanonicalEndpoint
open AVCheck.ActualGrowthOccTransport AVCheck.ActualMovingGlobalODE
open AVCheck.ActualMovingContour AVCheck.ActualMovingContour.ExchangeParams
open AVCheck.ActualMovingContour.ExchangeParams.GrowthStage
open AVCheck.ActualMovingCells AVCheck.ActualMovingCells.GrowthStage
open AVCheck.ActualEpsilonMotion AVCheck.ActualEpsilonMotion.EpsilonFamily
open AVCheck.ActualHorizontalTransport AVCheck.ActualTransportODE
open AVCheck.ActualSymmetricWeights AVCheck.ActualTopSymbol AVCheck.ActualHighIdentification
open AVCheck.Uniqueness AVCheck.ActualHighExchangePath
open AVCheck.ActualStraightJoins AVCheck.ActualCanonicalRotationGeometry
open AVCheck.ActualCanonicalBase AVCheck.ActualCanonicalEpsilonFamily AVCheck.ActualGrowthTransport
open AVCheck.ActualCurvedRotation AVCheck.ActualPeriodBasisBridge
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {L k : ℕ} {c0 : ℝ}
variable (D : CanonicalExchangeInitial L k c0)
variable {i : ℕ} (G : CanonicalGeneratorGeometry D i)
variable {a d : ℕ} (pre post : List ℕ)
variable (hv : Valid (L+1) (k+1) (pair pre post a d))

/-- The physical puncture numbering used by the terminal pair
calculation is exactly the growth-stage puncture numbering. -/
theorem pairReferenceRowEquiv_eq_growth :
    pairRowEquiv pre post hv =
      stagePunctureEquiv (exchangeB pre post hv) (exchangeA pre post hv)
        (exchangeB_lt_A pre post hv).ne := by
  apply Equiv.ext
  intro q
  apply (exchangePunctureEquiv _ _ (exchangeAB_ne pre post hv)).injective
  rw [exchangePuncture_stagePuncture]
  exact (exchangePunctureEquiv _ _ (exchangeAB_ne pre post hv)).apply_symm_apply q

/-- Compare the literal canonical pair indices with the fixed
generator position. Proof arguments do not change the geometric
puncture family or its labels. -/
theorem pairReference_indices {u v : Fin (L+1)}
    (hu : u.val=pre.length) (hv' : v.val=pre.length+1) :
    exchangeB pre post hv=u ∧ exchangeA pre post hv=v :=
  ⟨Fin.ext hu.symm,Fin.ext hv'.symm⟩

theorem pairReferencePunctureSwap_eq_fixed {u v : Fin (L+1)}
    (hu : u.val=pre.length) (hv' : v.val=pre.length+1) :
    pairReferencePunctureSwap pre post hv=Equiv.swap u.succ v.succ := by
  rw [pairReferencePunctureSwap_eq,(pairReference_indices pre post hv hu hv').1,
    (pairReference_indices pre post hv hu hv').2]

theorem pairReferenceRotationExponent_eq_fixed {u : Fin (L+1)}
    (hu : u.val=pre.length) :
    pairReferenceRotationExponent pre post hv=
      Complex.log (baseDirection u)*(((k:ℂ)+1)*(((L:ℂ)+2)+k)) := by
  rw [pairReferenceRotationExponent_eq,pairReferenceLog,pairReferenceScalar,
    show exchangeB pre post hv=u from Fin.ext hu.symm]

/-- A single actual terminal source comparison suffices. The target
star, swapped variable order, puncture permutation, inverse rotation,
and all logarithmic cut phases are constructed by the checked target
reference theorem; the exact terminal period is checked independently. -/
theorem actual_column_phaseData_of_pairReferenceSource
    (hperm : G.permutation=pairReferencePunctureSwap pre post hv)
    (eps0 : ℝ) (he0 : eps0∈(pairReferenceFamily D pre post hv).interval)
    (LG : StageLogs (PairExt pre post hv) k) (LPG : StagePairLogs k)
    (HG : JointStageSheets ((pairReferenceFamily D pre post hv).stage eps0 he0)
      (canonicalPairSourceLabels pre post hv) LG LPG)
    (hsource : ∀ β (c : ℝ),2<c →
      G.endpoint ⟨pair pre post a d,hv⟩ (c:ℂ) (permOcc G.permutation β) =
        Complex.exp ((c:ℂ)*pairReferenceRotationExponent pre post hv) *
          growthOccRow ((pairReferenceFamily D pre post hv).stage eps0 he0) (pairRowEquiv pre post hv)
            (canonicalPairSourceLabels pre post hv) LG LPG 1 terminalOneMem (c:ℂ)
            (permOcc G.permutation β)) :
    ColumnPhaseData D G pre post a d hv := by
  obtain ⟨T,hT⟩ := actual_pairTarget_rotated_comparisons D pre post hv
  apply columnPhaseData_of_rotated_terminal_comparisons D G pre post hv
    (pairReferenceFamily D pre post hv) eps0 he0 LG LPG HG
    (pairReferenceRotationExponent pre post hv) T hsource
  intro j β c hc
  rw [hperm]
  exact hT j β (c:ℂ) (by simpa [rightHalfPlane] using (show 0<c by linarith))

/-- The same statement with the source comparison given as one
vector equality for the whole endpoint, avoiding row-by-row choices. -/
theorem actual_column_phaseData_of_pairReferenceSource_vector
    (hperm : G.permutation=pairReferencePunctureSwap pre post hv)
    (eps0 : ℝ) (he0 : eps0∈(pairReferenceFamily D pre post hv).interval)
    (LG : StageLogs (PairExt pre post hv) k) (LPG : StagePairLogs k)
    (HG : JointStageSheets ((pairReferenceFamily D pre post hv).stage eps0 he0)
      (canonicalPairSourceLabels pre post hv) LG LPG)
    (hsource : ∀ (c : ℝ),2<c →
      G.endpoint ⟨pair pre post a d,hv⟩ (c:ℂ) =
        Complex.exp ((c:ℂ)*pairReferenceRotationExponent pre post hv) •
          growthOccRow ((pairReferenceFamily D pre post hv).stage eps0 he0) (pairRowEquiv pre post hv)
            (canonicalPairSourceLabels pre post hv) LG LPG 1 terminalOneMem (c:ℂ)) :
    ColumnPhaseData D G pre post a d hv :=
  actual_column_phaseData_of_pairReferenceSource D G pre post hv hperm eps0 he0 LG LPG HG
    (fun β c hc=>by
      rw [hsource c hc]
      rfl)

end
end AVCheck.ActualColumnReferenceAssembly
