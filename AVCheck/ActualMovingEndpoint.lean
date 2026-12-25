import AVCheck.ActualMovingCells

/-! Holomorphy of the actual global moving-star period. The branch
shifts are deduced from its global continuous logs on the full ordered
chamber; each genuine cell is then integrated in its own local chart. -/
namespace AVCheck.ActualMovingEndpoint
noncomputable section
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory
open scoped BigOperators
open AVCheck.ActualMovingContour AVCheck.ActualMovingCells
open AVCheck.ActualPeriods AVCheck.ActualHorizontalTransport AVCheck.ActualContourTransport
open AVCheck.ActualMovingCells.GrowthStage
open AVCheck.ActualMovingContour.ExchangeParams
open AVCheck.ActualMovingContour.ExchangeParams.GrowthStage

variable {p : ExchangeParams} {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
variable (S : p.GrowthStage E)

/-- The actual global pulled-back kernel on the literal multi-piece
parameter domain. Its sheets are fixed independently of c. -/
def globalWeightedKernel (a : Fin n→ArcLabel E) (label : Fin n→StagePuncture E)
    (pairs : Finset (Fin n×Fin n)) (L : (Fin n→ℝ)→Fin n→StagePuncture E→ℂ)
    (LP : (Fin n→ℝ)→(Fin n×Fin n)→ℂ) (c : ℂ) (t : Fin n→ℝ) : ℂ :=
  weightedExp ((∏ i, arcTangent S (a i) (t i)) *
    rationalPoleProduct label (globalPunctureDistance S a t)) (periodLogSum (L t) pairs (LP t)) c

/-- The literally decomposed global integral: each cell is a translate
of the local unit chamber, with the same global branch values. -/
def globalCellPeriod (a : Fin n→ArcLabel E) (label : Fin n→StagePuncture E)
    (pairs : Finset (Fin n×Fin n)) (L : (Fin n→ℝ)→Fin n→StagePuncture E→ℂ)
    (LP : (Fin n→ℝ)→(Fin n×Fin n)→ℂ) (c : ℂ) : ℂ :=
  ∑ k : cellOf S a, if admissibleCell (arcOrder a) k then
    ∫ t in unitChamber (mixedCellOrder (slotOf S a k)),
      globalWeightedKernel S a label pairs L LP c (cellTranslate k t) ∂(cubeMeasure n)
    else 0

theorem globalCellPeriod_eq_integral (a : Fin n→ArcLabel E) (label : Fin n→StagePuncture E)
    (pairs : Finset (Fin n×Fin n)) (L : (Fin n→ℝ)→Fin n→StagePuncture E→ℂ)
    (LP : (Fin n→ℝ)→(Fin n×Fin n)→ℂ) (c : ℂ)
    (hInt : IntegrableOn (globalWeightedKernel S a label pairs L LP c)
      (globalChamber (fun i => arcPieces S (a i)) (arcOrder a))) :
    globalCellPeriod S a label pairs L LP c =
      ∫ t in globalChamber (fun i => arcPieces S (a i)) (arcOrder a),
        globalWeightedKernel S a label pairs L LP c t := by
  exact (actual_star_integral_decomposition S a _ hInt).symm

theorem actual_globalCellPeriod_analytic (a : Fin n→ArcLabel E)
    (label : Fin n→StagePuncture E) (pairs : Finset (Fin n×Fin n))
    (hpairs : ∀ q∈pairs, q.1<q.2)
    (L : (Fin n→ℝ)→Fin n→StagePuncture E→ℂ) (LP : (Fin n→ℝ)→(Fin n×Fin n)→ℂ)
    (hL : ∀ i j, ContinuousOn (fun t => L t i j) (globalChamber (fun i => arcPieces S (a i)) (arcOrder a)))
    (hLP : ∀ q∈pairs, ContinuousOn (fun t => LP t q) (globalChamber (fun i => arcPieces S (a i)) (arcOrder a)))
    (hexp : ∀ t∈globalChamber (fun i => arcPieces S (a i)) (arcOrder a), ∀ i j,
      Complex.exp (L t i j)=globalPunctureDistance S a t i j)
    (hexpp : ∀ t∈globalChamber (fun i => arcPieces S (a i)) (arcOrder a), ∀ q∈pairs,
      Complex.exp (LP t q)=globalPairDistance S a t q) :
    AnalyticOnNhd ℂ (globalCellPeriod S a label pairs L LP) rightHalfPlane := by
  classical
  intro c hc
  unfold globalCellPeriod
  apply Finset.analyticAt_sum
  intro k hk
  by_cases h : admissibleCell (arcOrder a) k
  · simp only [h,if_true]
    obtain ⟨sp,sq,hsp,hsq,hshp,hshq⟩ := global_sheet_shifts S a pairs hpairs L LP hL hLP hexp hexpp k h
    let slots := slotOf S a k
    let C := unitChamber (mixedCellOrder slots)
    let z := fun (t : Fin n→ℝ) i j => S.slotPath (slots i) (t i)-S.puncture j
    let w := fun (t : Fin n→ℝ) (q : Fin n×Fin n) => S.slotPath (slots q.1) (t q.1)-S.slotPath (slots q.2) (t q.2)
    let logs := fun t i j => halfplaneLog (S.slotPunctureRotation (slots i) j) (z t i j)+sp i j
    let pairLogs := fun t q => halfplaneLog (S.slotPairRotation (slots q.1) (slots q.2)) (w t q)+sq q
    let amp := fun (t : Fin n→ℝ) => ∏ i, S.slotTangent (slots i) (t i)
    have H := S.mixed_cell_integral_holomorphic slots label
      (slotOf_valid S a k) (admissible_slot_ordered S a k h) pairs hpairs sp sq hsp hsq c hc
    have HE : (fun c => ∫ t in C, globalWeightedKernel S a label pairs L LP c (cellTranslate k t)
        ∂(cubeMeasure n)) =
      (fun c => ∫ t in C, weightedExp (amp t*rationalPoleProduct label (z t))
        (periodLogSum (logs t) pairs (pairLogs t)) c ∂(cubeMeasure n)) := by
      funext q
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (unitChamber_measurable _)] with t ht
      have hbd := openCell_subset_boundaryDomain S a k h ht
      have hz : globalPunctureDistance S a (cellTranslate k t) = z t := by
        funext i j
        unfold globalPunctureDistance z
        rw [arcPath_at_cellTranslate S a k t i (ht.1 i)]
      have ha : (∏ i, arcTangent S (a i) (cellTranslate k t i)) = amp t := by
        apply Finset.prod_congr rfl
        intro i hi
        exact arcTangent_at_cellTranslate S a k t i (ht.1 i)
      have hl : L (cellTranslate k t) = logs t := by
        funext i j
        exact hshp t hbd i j
      have hp : ∑ q ∈ pairs, LP (cellTranslate k t) q = ∑ q ∈ pairs,pairLogs t q := by
        apply Finset.sum_congr rfl
        intro q hq
        exact hshq t hbd q hq
      unfold globalWeightedKernel
      rw [hz,ha,hl]
      unfold periodLogSum
      rw [hp]
    change AnalyticAt ℂ (fun c => ∫ t in C, globalWeightedKernel S a label pairs L LP c
      (cellTranslate k t) ∂(cubeMeasure n)) c
    rw [HE]
    exact H
  · simp only [h,if_false]
    exact analyticAt_const

/-- The factorial-normalized symmetric kernel on all actual cells. -/
def globalAveragedCellPeriod (a : Fin n→ArcLabel E) (label : Fin n→StagePuncture E)
    (pairs : Finset (Fin n×Fin n)) (L : (Fin n→ℝ)→Fin n→StagePuncture E→ℂ)
    (LP : (Fin n→ℝ)→(Fin n×Fin n)→ℂ) (c : ℂ) : ℂ :=
  ((n.factorial:ℂ)⁻¹)*∑ π : Equiv.Perm (Fin n),
    globalCellPeriod S a (label ∘ π) pairs L LP c

theorem actual_globalAveragedCellPeriod_analytic (a : Fin n→ArcLabel E)
    (label : Fin n→StagePuncture E) (pairs : Finset (Fin n×Fin n))
    (hpairs : ∀ q∈pairs, q.1<q.2)
    (L : (Fin n→ℝ)→Fin n→StagePuncture E→ℂ) (LP : (Fin n→ℝ)→(Fin n×Fin n)→ℂ)
    (hL : ∀ i j, ContinuousOn (fun t => L t i j) (globalChamber (fun i => arcPieces S (a i)) (arcOrder a)))
    (hLP : ∀ q∈pairs, ContinuousOn (fun t => LP t q) (globalChamber (fun i => arcPieces S (a i)) (arcOrder a)))
    (hexp : ∀ t∈globalChamber (fun i => arcPieces S (a i)) (arcOrder a), ∀ i j,
      Complex.exp (L t i j)=globalPunctureDistance S a t i j)
    (hexpp : ∀ t∈globalChamber (fun i => arcPieces S (a i)) (arcOrder a), ∀ q∈pairs,
      Complex.exp (LP t q)=globalPairDistance S a t q) :
    AnalyticOnNhd ℂ (globalAveragedCellPeriod S a label pairs L LP) rightHalfPlane := by
  intro c hc
  unfold globalAveragedCellPeriod
  exact analyticAt_const.mul (Finset.analyticAt_sum _ (fun π _ =>
    actual_globalCellPeriod_analytic S a (label ∘ π) pairs hpairs L LP hL hLP hexp hexpp c hc))

/-- Existence of one global choice of logs giving holomorphic
moving star periods simultaneously for every row, rather than
choosing branch sheets separately for different labels. -/
theorem movingStar_global_analytic_sheets (a : Fin n→ArcLabel E)
    (pairs : Finset (Fin n×Fin n)) (hpairs : ∀ q∈pairs,q.1<q.2) :
    ∃ L : (Fin n→ℝ)→Fin n→StagePuncture E→ℂ,
    ∃ LP : (Fin n→ℝ)→(Fin n×Fin n)→ℂ,
      (∀ i j, ContinuousOn (fun t => L t i j) (globalChamber (fun i => arcPieces S (a i)) (arcOrder a))) ∧
      (∀ q∈pairs, ContinuousOn (fun t => LP t q) (globalChamber (fun i => arcPieces S (a i)) (arcOrder a))) ∧
      (∀ t∈globalChamber (fun i => arcPieces S (a i)) (arcOrder a),∀ i j,
        Complex.exp (L t i j)=globalPunctureDistance S a t i j) ∧
      (∀ t∈globalChamber (fun i => arcPieces S (a i)) (arcOrder a),∀ q∈pairs,
        Complex.exp (LP t q)=globalPairDistance S a t q) ∧
      (∀ label, AnalyticOnNhd ℂ (globalAveragedCellPeriod S a label pairs L LP) rightHalfPlane) := by
  obtain ⟨L,LP,hL,hLP,he,hep⟩ := global_period_log_sheets S a pairs hpairs
  exact ⟨L,LP,hL,hLP,he,hep,fun label =>
    actual_globalAveragedCellPeriod_analytic S a label pairs hpairs L LP hL hLP he hep⟩


end
end AVCheck.ActualMovingEndpoint
