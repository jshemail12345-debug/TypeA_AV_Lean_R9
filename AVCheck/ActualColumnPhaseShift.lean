import AVCheck.ActualTerminalPairColumn
import AVCheck.ActualGeneratorPhaseChoice

/-! A geometric target comparison can introduce a different
c-linear phase at each target occupancy. These phases act on the
very same chamber exponent table, not on independent coefficient
matrices. In particular they preserve both singleton phases'
relative winding, and do not change any unsupported zero entry. -/
namespace AVCheck.ActualColumnPhaseShift
noncomputable section
open Set Filter Complex
open scoped BigOperators Topology
open AVCheck.ActualTerminalPairColumn AVCheck.ActualTerminalEpsilon
open AVCheck.ActualExchangeAnalytic AVCheck.ActualExchangeChambers
open AVCheck.ActualExchangeLimit AVCheck.ActualExchangeCellLimits AVCheck.ActualExchangeSourceOrder
open AVCheck.ActualGeneratorPhaseChoice AVCheck.ActualCanonicalExchangeAssembly
open AVCheck.ActualCanonicalExchangeInitial AVCheck.ActualCanonicalEndpoint
open AVCheck.ActualCanonicalTargetOcc AVCheck.ActualGrowthOccTransport AVCheck.ActualMovingGlobalODE
open AVCheck.ActualMovingContour AVCheck.ActualMovingContour.ExchangeParams
open AVCheck.ActualMovingContour.ExchangeParams.GrowthStage
open AVCheck.ActualMovingCells AVCheck.ActualMovingCells.GrowthStage
open AVCheck.ActualEpsilonMotion AVCheck.ActualEpsilonMotion.EpsilonFamily
open AVCheck.ActualHorizontalTransport AVCheck.ActualTransportODE
open AVCheck.ActualSymmetricWeights AVCheck.ActualTopSymbol AVCheck.ActualHighIdentification AVCheck.Uniqueness AVCheck.ActualHighExchangePath
open AVCheck.ActualPeriodBasis AVCheck.ActualPeriodBasisBridge AVCheck.ActualPeriodIndependence
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

/-- Add a cut-dependent geometric exponent, uniformly across all
shuffle chambers at this cut. -/
def cutExponentShift (T : ℕ→ℂ) (P : PhaseExponentFamily) : PhaseExponentFamily :=
  fun pre post a d j ch=>P pre post a d j ch+T j

theorem phaseAt_cutExponentShift (T : ℕ→ℂ) (P : PhaseExponentFamily) (c : ℂ)
    (pre post : List ℕ) (a d j : ℕ) (ch : ChamberIndex d j) :
    phaseAt (cutExponentShift T P) c pre post a d j ch =
      Complex.exp (c*T j) * phaseAt P c pre post a d j ch := by
  unfold phaseAt cutExponentShift
  rw [mul_add,Complex.exp_add,mul_comm]

theorem exchangeCoefficient_cutExponentShift (T : ℕ→ℂ) (P : PhaseExponentFamily) (c : ℂ)
    (pre post : List ℕ) (a d j : ℕ) :
    exchangeCoefficient (phaseAt (cutExponentShift T P) c pre post a d j) =
      Complex.exp (c*T j) * exchangeCoefficient (phaseAt P c pre post a d j) := by
  unfold exchangeCoefficient
  simp_rw [phaseAt_cutExponentShift]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ch _
  ring

theorem exchangeFromPhases_cutExponentShift (T : ℕ→ℂ) (P : PhaseExponentFamily) (c : ℂ)
    (pre post : List ℕ) (h a b : ℕ) :
    exchangeFromPhases (phaseAt (cutExponentShift T P) c) pre post h a b =
      Complex.exp (c*T (b-(h-a))) * exchangeFromPhases (phaseAt P c) pre post h a b := by
  unfold exchangeFromPhases
  split
  · simp
  · exact exchangeCoefficient_cutExponentShift T P c pre post a (h-a) (b-(h-a))

/-- The phases in the same cut are multiplied by the same factor.
The winding relation remains literally the original one. -/
theorem phaseRatio_cutExponentShift (T : ℕ→ℂ) (P : PhaseExponentFamily) (c : ℂ)
    (pre post : List ℕ) (a : ℕ)
    (h : phaseAt P c pre post a 0 1 returnChamber =
      phaseAt P c pre post a 0 1 outwardChamber * Complex.exp (c*(2*Real.pi*Complex.I))) :
    phaseAt (cutExponentShift T P) c pre post a 0 1 returnChamber =
      phaseAt (cutExponentShift T P) c pre post a 0 1 outwardChamber * Complex.exp (c*(2*Real.pi*Complex.I)) := by
  rw [phaseAt_cutExponentShift,phaseAt_cutExponentShift,h]
  ring

/-- Extend the finite geometric cut table, leaving unused cuts
irrelevant. The same source rotation exponent R is added to every
actually used cut. -/
def finiteCutExponent {a : ℕ} (R : ℂ) (T : Fin (a+1)→ℂ) (j : ℕ) : ℂ :=
  R+(if h : j<a+1 then T ⟨j,h⟩ else 0)

theorem finiteCutExponent_at {a : ℕ} (R : ℂ) (T : Fin (a+1)→ℂ) (j : Fin (a+1)) :
    finiteCutExponent R T j.val = R+T j := by
  simp [finiteCutExponent,j.isLt]

/-- Full finite column sum: source rotation and all target-specific
scalar phases are absorbed together. There is no comparison required
for a target outside the actual support (b<d). -/
theorem exchangeColumn_absorb_cut_phases {a d : ℕ}
    (R : ℂ) (T : Fin (a+1)→ℂ) (P : PhaseExponentFamily) (c : ℂ)
    (pre post : List ℕ) (v w : ℕ→ℂ)
    (H : ∀ j : Fin (a+1),w (d+j.val)=Complex.exp (c*T j)*v (d+j.val)) :
    Complex.exp (c*R) * (∑ b∈Finset.range (a+d+1),
      exchangeFromPhases (phaseAt P c) pre post (a+d) a b*w b) =
    ∑ b∈Finset.range (a+d+1),
      exchangeFromPhases (phaseAt (cutExponentShift (finiteCutExponent R T) P) c)
        pre post (a+d) a b*v b := by
  rw [exchangeFromPhases_column _ _ _ _ _ (by omega) w,
    exchangeFromPhases_column _ _ _ _ _ (by omega) v,show a+d-a=d by omega,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [H j,exchangeCoefficient_cutExponentShift,finiteCutExponent_at,mul_add,Complex.exp_add]
  ring

/-- The exact pair target value in a supported cut is the literal
weighted canonical period row in terminal ray coordinates. This
normalization uses the genuine puncture and row equivalences. -/
theorem pairTargetValue_at_weightedEndpoint {K n a d : ℕ}
    (pre post : List ℕ) (hv : Valid K (n+1) (pair pre post a d))
    (F : EpsilonFamily (PairExt pre post hv))
    (j : Fin (a+1)) (row : Occ (K+1) (n+1)) (c : ℂ) :
    pairTargetValue pre post hv F (pairRowEquiv pre post hv ∘ representative row) (d+j.val) c =
    (canonicalWeightedEndpoint
      (exchangeDirections _ _ (exchangeAB_ne pre post hv) F)
      (exchangeDirections_unit _ _ (exchangeAB_ne pre post hv) F)
      (exchangeDirections_injective _ _ (exchangeAB_ne pre post hv) F)
      (sortedRayAssignment (canonicalPairTarget pre post hv j))
      (exchangeRadii _ _ (exchangeAB_ne pre post hv) F)
      (exchangeRadii_positive _ _ (exchangeAB_ne pre post hv) F)).value c row := by
  rw [pairTargetValue_at]
  unfold pairTargetRow
  have HE : exchangePunctureEquiv _ _ (exchangeAB_ne pre post hv) ∘
      (pairRowEquiv pre post hv ∘ representative row)=representative row := by
    funext i
    simp [pairRowEquiv]
  rw [HE,canonicalTargetRow_occ,representative_occurrence]

section ColumnAssembly
variable {L k : ℕ} {c0 : ℝ}
variable (D : CanonicalExchangeInitial L k c0)
variable {i : ℕ} (G : CanonicalGeneratorGeometry D i)
variable {a d : ℕ} (pre post : List ℕ)
variable (hv : Valid (L+1) (k+1) (pair pre post a d))
variable (F : EpsilonFamily (PairExt pre post hv))
variable (eps0 : ℝ) (he0 : eps0∈F.interval)
variable (LG : StageLogs (PairExt pre post hv) k) (LPG : StagePairLogs k)
variable (HG : JointStageSheets (F.stage eps0 he0) (canonicalPairSourceLabels pre post hv) LG LPG)
variable (R : ℂ) (T : Fin (a+1)→ℂ)

include HG in
/-- Assembly directly from the already checked terminal column
calculation and two exact literal geometric comparisons. The source
comparison is the fixed-path terminal row including its common
rotation; the target comparison is the actual canonical swap, unit
rotation and fixed branch shift at each supported cut. They are only
needed for the real comparison half-line. -/
theorem columnPhaseData_of_terminal_comparisons
    (hsource : ∀ β (c : ℝ),2<c →
      G.endpoint ⟨pair pre post a d,hv⟩ (c:ℂ) (permOcc G.permutation β) =
        Complex.exp ((c:ℂ)*R) *
        growthOccRow (F.stage eps0 he0) (pairRowEquiv pre post hv)
          (canonicalPairSourceLabels pre post hv) LG LPG 1 terminalOneMem (c:ℂ)
          (permOcc G.permutation β))
    (htarget : ∀ (j : Fin (a+1)) β (c : ℝ),2<c →
      pairTargetValue pre post hv F
        (pairRowEquiv pre post hv ∘ representative (permOcc G.permutation β)) (d+j.val) (c:ℂ) =
        Complex.exp ((c:ℂ)*T j) *
          canonicalTargetValue D pre post a d hv (d+j.val) β (c:ℂ)) :
    ColumnPhaseData D G pre post a d hv := by
  obtain ⟨P,hP,hwind⟩ := actual_terminal_pair_column pre post hv F eps0 he0 LG LPG HG
  let Q := cutExponentShift (finiteCutExponent R T) P
  refine ⟨Q,?_,?_⟩
  · intro β c hc
    rw [hsource β c hc,hP _ _ (by simpa [rightHalfPlane] using (show 0<c by linarith))]
    exact exchangeColumn_absorb_cut_phases R T P (c:ℂ) pre post
      (fun b=>canonicalTargetValue D pre post a d hv b β (c:ℂ))
      (fun b=>pairTargetValue pre post hv F
        (pairRowEquiv pre post hv ∘ representative (permOcc G.permutation β)) b (c:ℂ))
      (fun j=>htarget j β c hc)
  · intro hd ha t ht
    exact phaseRatio_cutExponentShift (finiteCutExponent R T) P (t:ℂ) pre post a (hwind hd ha t)

include HG in
/-- Same assembly when the geometry theorem works with actual
weighted canonical endpoints, rather than the pair-target wrapper.
The equality converting these is proved above and uses no determinant
hypothesis at the comparison parameters. -/
theorem columnPhaseData_of_weighted_terminal_comparisons
    (hsource : ∀ β (c : ℝ),2<c →
      G.endpoint ⟨pair pre post a d,hv⟩ (c:ℂ) (permOcc G.permutation β) =
        Complex.exp ((c:ℂ)*R) *
        growthOccRow (F.stage eps0 he0) (pairRowEquiv pre post hv)
          (canonicalPairSourceLabels pre post hv) LG LPG 1 terminalOneMem (c:ℂ)
          (permOcc G.permutation β))
    (htarget : ∀ (j : Fin (a+1)) β (c : ℝ),2<c →
      (canonicalWeightedEndpoint
        (exchangeDirections _ _ (exchangeAB_ne pre post hv) F)
        (exchangeDirections_unit _ _ (exchangeAB_ne pre post hv) F)
        (exchangeDirections_injective _ _ (exchangeAB_ne pre post hv) F)
        (sortedRayAssignment (canonicalPairTarget pre post hv j))
        (exchangeRadii _ _ (exchangeAB_ne pre post hv) F)
        (exchangeRadii_positive _ _ (exchangeAB_ne pre post hv) F)).value (c:ℂ)
        (permOcc G.permutation β) =
        Complex.exp ((c:ℂ)*T j) *
          canonicalTargetValue D pre post a d hv (d+j.val) β (c:ℂ)) :
    ColumnPhaseData D G pre post a d hv := by
  apply columnPhaseData_of_terminal_comparisons D G pre post hv F eps0 he0 LG LPG HG R T hsource
  intro j β c hc
  rw [pairTargetValue_at_weightedEndpoint]
  exact htarget j β c hc

include HG in
/-- If the target comparison was performed after restoring the global
rotation, use that exact comparison directly. Its rotation is already
included in T; no separate correction may be added twice. -/
theorem columnPhaseData_of_rotated_terminal_comparisons
    (hsource : ∀ β (c : ℝ),2<c →
      G.endpoint ⟨pair pre post a d,hv⟩ (c:ℂ) (permOcc G.permutation β) =
        Complex.exp ((c:ℂ)*R) *
        growthOccRow (F.stage eps0 he0) (pairRowEquiv pre post hv)
          (canonicalPairSourceLabels pre post hv) LG LPG 1 terminalOneMem (c:ℂ)
          (permOcc G.permutation β))
    (htarget : ∀ (j : Fin (a+1)) β (c : ℝ),2<c →
      Complex.exp ((c:ℂ)*R) *
        pairTargetValue pre post hv F
          (pairRowEquiv pre post hv ∘ representative (permOcc G.permutation β)) (d+j.val) (c:ℂ) =
        Complex.exp ((c:ℂ)*T j) *
          canonicalTargetValue D pre post a d hv (d+j.val) β (c:ℂ)) :
    ColumnPhaseData D G pre post a d hv := by
  apply columnPhaseData_of_terminal_comparisons D G pre post hv F eps0 he0 LG LPG HG R
    (fun j=>T j-R) hsource
  intro j β c hc
  have H := congrArg (fun z : ℂ=>Complex.exp (-((c:ℂ)*R))*z) (htarget j β c hc)
  change Complex.exp (-((c:ℂ)*R)) * (Complex.exp ((c:ℂ)*R)*_) =
    Complex.exp (-((c:ℂ)*R)) * (Complex.exp ((c:ℂ)*T j)*_) at H
  rw [←mul_assoc,←Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul,
    ←mul_assoc,←Complex.exp_add,show -((c:ℂ)*R)+(c:ℂ)*T j=(c:ℂ)*(T j-R) by ring] at H
  exact H

end ColumnAssembly

end
end AVCheck.ActualColumnPhaseShift
