import AVCheck.ActualCanonicalGeneratorGeometry
import AVCheck.ActualColumnReferenceAssembly

/-! Every fixed adjacent motion induces the exact real/analytic
exchange coefficient column required by the paper's period-system
construction. This is the end-to-end geometric identification of
the actual generator: the genuine prefix-growth terminal sheets,
literal terminal pair top property, actual inverse scalar transport,
and exact rotated/sorted canonical target comparisons are joined
without additional geometric or coefficient hypotheses. -/
namespace AVCheck.ActualGeneratorColumnComplete
noncomputable section
open Set Filter Complex
open scoped BigOperators Topology
open AVCheck.ActualCanonicalGeneratorGeometry AVCheck.ActualColumnReferenceAssembly
open AVCheck.ActualCanonicalExchangeInitial AVCheck.ActualGeneratorPhaseChoice
open AVCheck.ActualTerminalPairColumn AVCheck.ActualTerminalEpsilon
open AVCheck.ActualPairTargetReference AVCheck.ActualExchangeSourceOrder
open AVCheck.ActualEpsilonMotion AVCheck.ActualEpsilonMotion.EpsilonFamily
open AVCheck.ActualGrowthTransport AVCheck.ActualGrowthOccTransport
open AVCheck.ActualMovingGlobalODE AVCheck.ActualMovingContour AVCheck.ActualMovingContour.ExchangeParams
open AVCheck.ActualMovingContour.ExchangeParams.GrowthStage
open AVCheck.ActualMovingCells AVCheck.ActualMovingCells.GrowthStage
open AVCheck.ActualStraightJoins AVCheck.ActualCanonicalBase AVCheck.ActualCanonicalEpsilonFamily
open AVCheck.ActualPeriodBasisBridge AVCheck.ActualPeriodIndependence
open AVCheck.ActualHorizontalTransport AVCheck.ActualTransportODE
open AVCheck.ActualOccupancyCasimir AVCheck.ActualTopSymbol AVCheck.ActualSymmetricWeights
open AVCheck.ActualHighExchangePath AVCheck.ActualHighIdentification AVCheck.Uniqueness
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false

variable {L k : ℕ} {c0 : ℝ} (D : CanonicalExchangeInitial L k c0)
variable {i : ℕ}

/-- Complete actual-column identity for any fixed adjacent generator
motion. The exact source terminal theorem constructs the joint sheets;
the exact target theorem constructs the geometric cut exponents. -/
theorem actual_generator_column_phaseData (M : GeneratorMotion D i)
    (pre post : List ℕ) {a d : ℕ}
    (hv : Valid (L+1) (k+1) (pair pre post a d)) (hpre : pre.length=i) :
    ColumnPhaseData D M.geometry pre post a d hv := by
  obtain ⟨eps0,he0,LG,LPG,HG,Hsource⟩ := M.terminal_comparison_pair pre post a d hv hpre
  apply actual_column_phaseData_of_pairReferenceSource_vector D M.geometry pre post hv
    (M.permutation_pair_reference pre post a d hv hpre) eps0 he0 LG LPG HG
  intro c hc
  exact Hsource (c:ℂ) (by simpa [rightHalfPlane] using (show 0<c by linarith))

/-- Give the entire family of concrete actual adjacent generators,
with every valid source column already matched to the canonical
target periods and the singleton winding condition. -/
def checkedGeneratorGeometry (i : ℕ) (hi : i+1<L+1) : CanonicalGeneratorGeometry D i :=
  (canonicalGeneratorMotion D i hi).geometry

theorem checkedGeneratorColumnPhaseData (i : ℕ) (hi : i+1<L+1)
    (pre post : List ℕ) (a d : ℕ)
    (hv : Valid (L+1) (k+1) (pair pre post a d)) (hpre : pre.length=i) :
    ColumnPhaseData D (checkedGeneratorGeometry D i hi) pre post a d hv :=
  actual_generator_column_phaseData D (canonicalGeneratorMotion D i hi) pre post hv hpre

/-- The high period system is now derived from the actual canonical
radii and explicit geometric generator transports. No independent
endpoint, target matching, winding or coefficient table is assumed. -/
def actualHighPeriodSystem (hc0 : 0<c0) (hnonint : ∀ z : ℤ,c0≠(z:ℝ)) :
    HighPeriodSystem (L+2) k (c0:ℂ) :=
  canonicalHighPeriodSystem_from_column_data hc0 hnonint
    (checkedGeneratorGeometry D) (checkedGeneratorColumnPhaseData D)

end
end AVCheck.ActualGeneratorColumnComplete
