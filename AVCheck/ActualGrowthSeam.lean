import AVCheck.ActualMovingGlobalODE
import AVCheck.ActualGrowingCellLimit

/-!
# Actual growth-stage seam

The new logarithm choice can be aligned with the actual terminal sheets
of the preceding completed segment. At zero new length, surviving cells
are literally the previous cells, with identical kernels; the newly
introduced active cells disappear by the already proved uniform bound.
-/
namespace AVCheck.ActualGrowthSeam
noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology BigOperators
open AVCheck.ActualMovingContour AVCheck.ActualMovingCells
open AVCheck.ActualMovingContour.ExchangeParams AVCheck.ActualMovingContour.ExchangeParams.GrowthStage
open AVCheck.ActualMovingCells.GrowthStage
open AVCheck.ActualMovingGlobalODE AVCheck.ActualMovingChartBounds
open AVCheck.ActualMovingHorizontal AVCheck.ActualMovingChart
open AVCheck.ActualGrowingCellLimit AVCheck.ActualContourTransport
open AVCheck.ActualHorizontalTransport AVCheck.ActualPeriods
open TypeAAV.ActualRadial TypeAAV.Radial
set_option maxHeartbeats 1000000

section Alignment
variable {p : ExchangeParams} {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
variable (S : p.GrowthStage E) (hS : S.active≠.low)
variable (a : Fin (n+1)→ArcLabel E)

abbrev previousChamber : Set (Fin (n+1)→ℝ) :=
  globalChamber (fun i => arcPieces (previousStage S) (a i)) (arcOrder a)

/-- The preceding stage is already completed, so its stage-at-one
configuration is literally itself. -/
theorem previous_stageAtTime_one :
    stageAtTime (previousStage S) 1 (by norm_num) = previousStage S := rfl

theorem previous_at_one_puncture (j : StagePuncture E) :
    (previousStage S).movingPuncture j 1=(previousStage S).puncture j := by
  rw [← puncture_stageAtTime (previousStage S) j 1 (by norm_num),previous_stageAtTime_one S]

theorem previous_at_one_path (b : ArcLabel E) (u : ℝ) :
    movingArcPath (previousStage S) b 1 u=arcPath (previousStage S) b u := by
  rw [movingArcPath_stageAtTime _ _ _ _ (by norm_num),previous_stageAtTime_one S]

theorem previous_at_one_tangent (b : ArcLabel E) (u : ℝ) :
    movingArcTangent (previousStage S) b 1 u=arcTangent (previousStage S) b u := by
  rw [movingArcTangent_stageAtTime _ _ _ _ (by norm_num),previous_stageAtTime_one S]

include hS

theorem seam_punctureDistance (t : Fin (n+1)→ℝ)
    (ht : t∈previousChamber S a) (i : Fin (n+1)) (j : StagePuncture E) :
    movingGlobalPunctureDistance S a (0,t) i j =
      movingGlobalPunctureDistance (previousStage S) a (1,t) i j := by
  unfold movingGlobalPunctureDistance
  rw [(movingArc_previous_zero S hS (a i) (t i) (ht.1 i)).1,
    movingPuncture_previous_zero S hS,previous_at_one_path S,previous_at_one_puncture S]

theorem seam_pairDistance (t : Fin (n+1)→ℝ)
    (ht : t∈previousChamber S a) (q : Fin (n+1)×Fin (n+1)) :
    movingGlobalPairDistance S a (0,t) q =
      movingGlobalPairDistance (previousStage S) a (1,t) q := by
  unfold movingGlobalPairDistance
  rw [(movingArc_previous_zero S hS (a q.1) (t q.1) (ht.1 q.1)).1,
    (movingArc_previous_zero S hS (a q.2) (t q.2) (ht.1 q.2)).1,
    previous_at_one_path S,previous_at_one_path S]

omit hS in
/-- The logarithm difference on a convex noncollision chamber is an
integral period; shifting by that constant aligns the given sheets
everywhere in that chamber. -/
theorem exists_log_alignment {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul ℝ X]
    {D : Set X} (hD : Convex ℝ D) (U V : X→ℂ)
    (hU : ContinuousOn U D) (hV : ContinuousOn V D)
    (hExp : ∀ x∈D,Complex.exp (U x)=Complex.exp (V x)) :
    ∃ shift : ℂ, Complex.exp shift=1 ∧ EqOn (fun x => U x+shift) V D := by
  by_cases he : D.Nonempty
  · obtain ⟨w,hw⟩ := he
    let k := V w-U w
    have hk : Complex.exp k=1 := by
      unfold k
      rw [Complex.exp_sub,← hExp w hw,div_self (Complex.exp_ne_zero _)]
    refine ⟨k,hk,?_⟩
    intro z hz
    have H := log_branch_difference_convex hD U V hU hV hExp hz hw
    unfold k
    linear_combination H
  · refine ⟨0,Complex.exp_zero,?_⟩
    rw [Set.not_nonempty_iff_eq_empty.mp he]
    exact fun _ h => h.elim

omit hS in
/-- One simultaneous stage sheet source, valid for the genuine
positive-time star and extended over its entire surviving chamber.
Its zero-time values equal the *given*, already transported,
predecessor terminal sheets. -/
structure AlignedGrowthSheets (S : p.GrowthStage E) (hS : S.active≠.low)
    (a : Fin (n+1)→ArcLabel E)
    (Lprev : StageLogs E n) (LPprev : StagePairLogs n)
    (M : StageLogs E n) (MP : StagePairLogs n) : Prop where
  next : JointStageSheets S a M MP
  survivingPunctureCont :
    ∀ i j,ContinuousOn (fun z => M z i j) (survivingTimeDomain S a)
  survivingPairCont :
    ∀ q∈orderedPairs (n+1),ContinuousOn (fun z => MP z q) (survivingTimeDomain S a)
  survivingPunctureExp :
    ∀ z∈survivingTimeDomain S a,∀ i j,Complex.exp (M z i j)=movingGlobalPunctureDistance S a z i j
  survivingPairExp :
    ∀ z∈survivingTimeDomain S a,∀ q∈orderedPairs (n+1),Complex.exp (MP z q)=movingGlobalPairDistance S a z q
  alignedPuncture :
    ∀ t∈previousChamber S a,∀ i j,M (0,t) i j=Lprev (1,t) i j
  alignedPair :
    ∀ t∈previousChamber S a,∀ q∈orderedPairs (n+1),MP (0,t) q=LPprev (1,t) q

/-- Given arbitrary coherent terminal predecessor sheets, produce the
actual aligned logarithm source of the next growth stage. No comparison
of period values or assumed seam transport is used in this construction. -/
theorem exists_alignedGrowthSheets
    (Lprev : StageLogs E n) (LPprev : StagePairLogs n)
    (hprev : JointStageSheets (previousStage S) a Lprev LPprev) :
    ∃ (M : StageLogs E n) (MP : StagePairLogs n), AlignedGrowthSheets S hS a Lprev LPprev M MP := by
  classical
  obtain ⟨L,LP,hL⟩ := exists_jointStageSheets S a
  obtain ⟨M,MP,hM,hMP,hE,hEP,hEq,hEqP⟩ := patched_jointStageSheets_previous S hS a L LP hL
  let D := previousChamber S a
  have hD : Convex ℝ D := globalChamber_convex _ _
  have hm0 : MapsTo (fun t : Fin (n+1)→ℝ => ((0:ℝ),t)) D (survivingTimeDomain S a) :=
    fun t ht => ⟨by norm_num,ht⟩
  have hm1 : MapsTo (fun t : Fin (n+1)→ℝ => ((1:ℝ),t)) D (timeDomain (previousStage S) a) :=
    fun t ht => ⟨by norm_num,ht⟩
  have hc0 : Continuous (fun t : Fin (n+1)→ℝ => ((0:ℝ),t)) := continuous_const.prodMk continuous_id
  have hc1 : Continuous (fun t : Fin (n+1)→ℝ => ((1:ℝ),t)) := continuous_const.prodMk continuous_id
  have H (i : Fin (n+1)) (j : StagePuncture E) :
      ∃ s : ℂ,Complex.exp s=1 ∧ ∀ t∈D,M (0,t) i j+s=Lprev (1,t) i j := by
    apply exists_log_alignment hD _ _ ((hM i j).comp hc0.continuousOn hm0)
      ((hprev.punctureCont i j).comp hc1.continuousOn hm1)
    intro t ht
    change Complex.exp (M (0,t) i j)=Complex.exp (Lprev (1,t) i j)
    rw [hE _ (hm0 ht) i j,hprev.punctureExp _ (hm1 ht) i j,seam_punctureDistance S hS a t ht i j]
  have HP (q : Fin (n+1)×Fin (n+1)) :
      ∃ s : ℂ,Complex.exp s=1 ∧ (q∈orderedPairs (n+1) → ∀ t∈D,MP (0,t) q+s=LPprev (1,t) q) := by
    by_cases hq : q∈orderedPairs (n+1)
    · obtain ⟨s,hse,hea⟩ := exists_log_alignment hD _ _
        ((hMP q hq).comp hc0.continuousOn hm0) ((hprev.pairCont q hq).comp hc1.continuousOn hm1)
        (fun t ht => by
          change Complex.exp (MP (0,t) q)=Complex.exp (LPprev (1,t) q)
          rw [hEP _ (hm0 ht) q hq,hprev.pairExp _ (hm1 ht) q hq,seam_pairDistance S hS a t ht q])
      exact ⟨s,hse,fun _ => hea⟩
    · exact ⟨0,Complex.exp_zero,fun h => (hq h).elim⟩
  choose s hs hsa using H
  choose sp hsp hspa using HP
  let N : StageLogs E n := fun z i j => M z i j+s i j
  let NP : StagePairLogs n := fun z q => MP z q+sp q
  refine ⟨N,NP,?_,?_,?_,?_,?_,?_,?_⟩
  · constructor
    · intro i j
      exact ((hL.punctureCont i j).congr (fun z hz => hEq z hz i j)).add continuousOn_const
    · intro q hq
      exact ((hL.pairCont q hq).congr (fun z hz => hEqP z hz q hq)).add continuousOn_const
    · intro z hz i j
      simp only [N,Complex.exp_add,hs,mul_one,hEq z hz i j]
      exact hL.punctureExp z hz i j
    · intro z hz q hq
      simp only [NP,Complex.exp_add,hsp,mul_one,hEqP z hz q hq]
      exact hL.pairExp z hz q hq
  · intro i j
    exact (hM i j).add continuousOn_const
  · intro q hq
    exact (hMP q hq).add continuousOn_const
  · intro z hz i j
    simp only [N,Complex.exp_add,hs,mul_one]
    exact hE z hz i j
  · intro z hz q hq
    simp only [NP,Complex.exp_add,hsp,mul_one]
    exact hEP z hz q hq
  · exact fun t ht i j => hsa i j t ht
  · exact fun t ht q hq => hspa q hq t ht

end Alignment

section CellSeam
variable {p : ExchangeParams} {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
variable (S : p.GrowthStage E) (hS : S.active≠.low)
variable (a : Fin (n+1)→ArcLabel E)

/-- The surviving previous cells have the same actual parametrized
path on the next zero-length and previous unit-length endpoints. -/
theorem previousCell_path_zero_one
    (k : cellOf (previousStage S) a) (i : Fin (n+1)) (u : ℝ) :
    S.movingPath (slotOf S a (previousCellEmbed S hS a k) i) 0 u =
      (previousStage S).movingPath (slotOf (previousStage S) a k i) 1 u := by
  have hn := previousCellEmbed_not_active S hS a k i
  rw [previousCellEmbed_slot S hS a] at hn ⊢
  rw [← slotPath_stageAtTime (previousStage S) _ 1 u (by norm_num),previous_stageAtTime_one S]
  unfold movingPath
  rw [if_neg hn]
  cases h : slotOf (previousStage S) a k i with
  | inl j =>
    have hj : j≠S.active := by simpa [h] using hn
    simp [slotPath,path,scale,previousStage,hj]
  | inr o =>
    cases o <;> rfl

/-- Tangent factors also match exactly; no orientation multiplier
is lost when a previously completed smooth segment survives. -/
theorem previousCell_tangent_zero_one
    (k : cellOf (previousStage S) a) (i : Fin (n+1)) (u : ℝ) :
    S.movingTangent (slotOf S a (previousCellEmbed S hS a k) i) 0 u =
      (previousStage S).movingTangent (slotOf (previousStage S) a k i) 1 u := by
  have hn := previousCellEmbed_not_active S hS a k i
  rw [previousCellEmbed_slot S hS a] at hn ⊢
  rw [← slotTangent_stageAtTime (previousStage S) _ 1 u (by norm_num),previous_stageAtTime_one S]
  unfold movingTangent
  rw [if_neg hn]
  cases h : slotOf (previousStage S) a k i with
  | inl j =>
    have hj : j≠S.active := by simpa [h] using hn
    simp [slotTangent,GrowthStage.tangent,scale,previousStage,hj]
  | inr o =>
    cases o <;> rfl

variable (e : Fin d≃StagePuncture E)

/-- Pointwise identity of the actual unnormalized cell kernels on a
surviving predecessor cell, including all repeated-label permutations
and the exact reversed-pair logarithm phase. -/
theorem previousCell_sumPulled_zero_one
    (Lprev : StageLogs E n) (LPprev : StagePairLogs n)
    (M : StageLogs E n) (MP : StagePairLogs n)
    (H : AlignedGrowthSheets S hS a Lprev LPprev M MP)
    (k : cellOf (previousStage S) a) (hk : admissibleCell (arcOrder a) k)
    (c : ℝ) (l : Fin (n+1)→Fin d) (t : Fin (n+1)→ℝ)
    (ht : t∈unitChamber (mixedCellOrder (slotOf (previousStage S) a k))) :
    (finChart S e a (previousCellEmbed S hS a k) M MP).sumPulled c l 0 t =
      (finChart (previousStage S) e a k Lprev LPprev).sumPulled c l 1 t := by
  let k' := previousCellEmbed S hS a k
  let C := finChart S e a k' M MP
  let P := finChart (previousStage S) e a k Lprev LPprev
  have ht' : cellTranslate k t∈previousChamber S a :=
    (openCell_subset_boundaryDomain (previousStage S) a k hk ht).2
  have hx : C.x 0=P.x 1 := by
    funext j
    change S.movingPuncture (e j) 0=(previousStage S).movingPuncture (e j) 1
    rw [movingPuncture_previous_zero S hS,previous_at_one_puncture S]
  have hy : C.values 0 t=P.values 1 t := by
    funext i
    exact previousCell_path_zero_one S hS a k i (t i)
  have htan : ∀ i,C.tan i 0 (t i)=P.tan i 1 (t i) :=
    fun i => previousCell_tangent_zero_one S hS a k i (t i)
  have hlogs : C.logs 0 t=P.logs 1 t := by
    funext i j
    change M (0,cellTranslate k' t) i (e j)=Lprev (1,cellTranslate k t) i (e j)
    rw [previousCellEmbed_translate S hS a]
    exact H.alignedPuncture _ ht' i (e j)
  have hpairs : ∀ q∈orderedPairs (n+1),C.pairLogs 0 t q=P.pairLogs 1 t q := by
    intro q hq
    change MP (0,cellTranslate k' t) q+(Real.pi:ℂ)*Complex.I=
      LPprev (1,cellTranslate k t) q+(Real.pi:ℂ)*Complex.I
    rw [previousCellEmbed_translate S hS a,H.alignedPair _ ht' q hq]
  have hsheets : C.sheets 0 t=P.sheets 1 t := by
    funext q
    rcases q with ⟨i,j⟩|⟨i,j⟩
    · change C.logs 0 t i j=P.logs 1 t i j
      rw [hlogs]
    · by_cases hij : i<j
      · simp only [MovingCell.sheets,sheetLogs,hij,if_true]
        exact hpairs (i,j) (by simp [orderedPairs,hij])
      · simp only [MovingCell.sheets,sheetLogs,hij,if_false]
  have hkernel (label : Fin (n+1)→Fin d) : C.kernel c label 0 t=P.kernel c label 1 t := by
    unfold MovingCell.kernel
    rw [hx,hy,hsheets]
  change C.sumPulled c l 0 t=P.sumPulled c l 1 t
  simp only [MovingCell.sumPulled,MovingCell.pulled,hkernel,htan]

/-- A surviving cell contributes precisely the previous stage cell's
terminal integral when its new segment has zero length. Inadmissible
cells agree as literal zero, not just almost everywhere. -/
theorem previousCellRow_zero_one
    (Lprev : StageLogs E n) (LPprev : StagePairLogs n)
    (M : StageLogs E n) (MP : StagePairLogs n)
    (H : AlignedGrowthSheets S hS a Lprev LPprev M MP)
    (k : cellOf (previousStage S) a)
    (c : ℝ) (l : Fin (n+1)→Fin d) :
    stageCellRow S e a M MP c (previousCellEmbed S hS a k) 0 l =
      stageCellRow (previousStage S) e a Lprev LPprev c k 1 l := by
  classical
  by_cases hk : admissibleCell (arcOrder a) k
  · have hk' := (previousCellEmbed_admissible S hS a k).2 hk
    simp only [stageCellRow,hk,hk',if_true,previousCellEmbed_slot S hS a]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (unitChamber_measurable _)] with t ht
    exact previousCell_sumPulled_zero_one S hS a e Lprev LPprev M MP H k hk c l t ht
  · have hk' := mt ((previousCellEmbed_admissible S hS a k).1) hk
    simp [stageCellRow,hk,hk']

/-- Each surviving cell converges to its exact predecessor contribution;
there are no residual phases or factors at the growth seam. -/
theorem previousCellRow_tendsto_one
    (Lprev : StageLogs E n) (LPprev : StagePairLogs n)
    (M : StageLogs E n) (MP : StagePairLogs n)
    (H : AlignedGrowthSheets S hS a Lprev LPprev M MP)
    (k : cellOf (previousStage S) a)
    (c : ℝ) (hc : 2<c) (l : Fin (n+1)→Fin d) :
    Tendsto (fun tau => stageCellRow S e a M MP c (previousCellEmbed S hS a k) tau l)
      (𝓝[Ioc (0:ℝ) 1] 0)
      (𝓝 (stageCellRow (previousStage S) e a Lprev LPprev c k 1 l)) := by
  rw [← previousCellRow_zero_one S hS a e Lprev LPprev M MP H k c l]
  by_cases hk : admissibleCell (arcOrder a) k
  · exact previousCell_integral_tendsto_zero S hS e a k hk M MP
      H.survivingPunctureCont H.survivingPairCont H.survivingPunctureExp H.survivingPairExp c hc l
  · have hk' := mt ((previousCellEmbed_admissible S hS a k).1) hk
    simpa [stageCellRow,hk'] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℂ))
      (𝓝[Ioc (0:ℝ) 1] 0) (𝓝 0))

end CellSeam

section GlobalSeam
variable {p : ExchangeParams} {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
variable (S : p.GrowthStage E) (hS : S.active≠.low)
variable (e : Fin d≃StagePuncture E) (a : Fin (n+1)→ArcLabel E)

/-- A cell is new precisely when one of its variables lies on the
active piece. At the seam its contribution vanishes. -/
def activeCell (k : cellOf S a) : Prop :=
  ∃ i,slotOf S a k i=Sum.inl S.active

/-- The zero-time cell sum retaining exactly the surviving cells. -/
def seamCellTarget (M : StageLogs E n) (MP : StagePairLogs n)
    (c : ℝ) (l : Fin (n+1)→Fin d) (k : cellOf S a) : ℂ := by
  classical
  exact if activeCell S a k then 0 else stageCellRow S e a M MP c k 0 l

/-- The actual finite sum of surviving-cell values is the literal
predecessor sum, by its proven bijection of cell indices. -/
theorem seamCellTarget_sum
    (Lprev : StageLogs E n) (LPprev : StagePairLogs n)
    (M : StageLogs E n) (MP : StagePairLogs n)
    (H : AlignedGrowthSheets S hS a Lprev LPprev M MP)
    (c : ℝ) (l : Fin (n+1)→Fin d) :
    ∑ k : cellOf S a,seamCellTarget S e a M MP c l k =
      stageGlobalRow (previousStage S) e a Lprev LPprev c 1 l := by
  classical
  let emb : cellOf (previousStage S) a ↪ cellOf S a :=
    ⟨previousCellEmbed S hS a,previousCellEmbed_injective S hS a⟩
  let J : Finset (cellOf S a) := Finset.univ.map emb
  have hzero (k : cellOf S a) (hk : k∉J) : seamCellTarget S e a M MP c l k=0 := by
    by_cases h : activeCell S a k
    · simp [seamCellTarget,h]
    · have hn : ∀ i,slotOf S a k i≠Sum.inl S.active := fun i hi => h ⟨i,hi⟩
      obtain ⟨k',he⟩ := previousCellEmbed_surj_nonactive S hS a k hn
      exact (hk (Finset.mem_map.mpr ⟨k',Finset.mem_univ _,he⟩)).elim
  have hsum : ∑ k∈J,seamCellTarget S e a M MP c l k =
      ∑ k : cellOf S a,seamCellTarget S e a M MP c l k :=
    Finset.sum_subset (Finset.subset_univ J) (fun k _ hk => hzero k hk)
  rw [← hsum, show J=Finset.univ.map emb from rfl,Finset.sum_map]
  unfold stageGlobalRow
  apply Finset.sum_congr rfl
  intro k hk
  have h : ¬activeCell S a (previousCellEmbed S hS a k) :=
    fun ⟨i,hi⟩ => previousCellEmbed_not_active S hS a k i hi
  change seamCellTarget S e a M MP c l (previousCellEmbed S hS a k) =
    stageCellRow (previousStage S) e a Lprev LPprev c k 1 l
  simp only [seamCellTarget,h,if_false]
  exact previousCellRow_zero_one S hS a e Lprev LPprev M MP H k c l

/-- Every new active-cell contribution tends to zero, and every
surviving one has the literal time-zero integral. -/
theorem stageCellRow_tendsto_seamTarget
    (Lprev : StageLogs E n) (LPprev : StagePairLogs n)
    (M : StageLogs E n) (MP : StagePairLogs n)
    (H : AlignedGrowthSheets S hS a Lprev LPprev M MP)
    (c : ℝ) (hc : 2<c) (l : Fin (n+1)→Fin d) (k : cellOf S a) :
    Tendsto (fun tau => stageCellRow S e a M MP c k tau l)
      (𝓝[Ioc (0:ℝ) 1] 0) (𝓝 (seamCellTarget S e a M MP c l k)) := by
  classical
  by_cases h : activeCell S a k
  · by_cases hk : admissibleCell (arcOrder a) k
    · obtain ⟨i,hi⟩ := h
      simpa only [stageCellRow,seamCellTarget,hk,show activeCell S a k from ⟨i,hi⟩,if_true] using
        finChart_active_cell_tendsto_zero S e a k hk i hi M MP
          H.next.punctureExp H.next.pairExp c hc l
    · simpa [stageCellRow,seamCellTarget,hk,h] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℂ)) (𝓝[Ioc (0:ℝ) 1] 0) (𝓝 0))
  · have hn : ∀ i,slotOf S a k i≠Sum.inl S.active := fun i hi => h ⟨i,hi⟩
    obtain ⟨k',he⟩ := previousCellEmbed_surj_nonactive S hS a k hn
    rw [← he]
    have hn' : ¬activeCell S a (previousCellEmbed S hS a k') := by rw [he]; exact h
    simp only [seamCellTarget,hn',if_false]
    rw [previousCellRow_zero_one S hS a e Lprev LPprev M MP H k' c l]
    exact previousCellRow_tendsto_one S hS a e Lprev LPprev M MP H k' c hc l

/-- **Actual global growth seam.** The full finite moving-star row
at positive growth time converges to its given predecessor terminal
row as the newly introduced segment disappears. No boundary,
integrability, monodromy, or limit hypothesis is left beyond the
coherent branch source, whose existence was proved above. -/
theorem aligned_stageGlobalRow_tendsto_zero
    (Lprev : StageLogs E n) (LPprev : StagePairLogs n)
    (M : StageLogs E n) (MP : StagePairLogs n)
    (H : AlignedGrowthSheets S hS a Lprev LPprev M MP)
    (c : ℝ) (hc : 2<c) (label : Fin (n+1)→Fin d) :
    Tendsto (fun tau => stageGlobalRow S e a M MP c tau label)
      (𝓝[Ioc (0:ℝ) 1] 0)
      (𝓝 (stageGlobalRow (previousStage S) e a Lprev LPprev c 1 label)) := by
  rw [← seamCellTarget_sum S hS e a Lprev LPprev M MP H c label]
  unfold stageGlobalRow
  exact tendsto_finset_sum Finset.univ (fun k _ =>
    stageCellRow_tendsto_seamTarget S hS e a Lprev LPprev M MP H c hc label k)

end GlobalSeam

section Anchor
variable {p : ExchangeParams} {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
variable (S : p.GrowthStage E) (a : Fin (n+1)→ArcLabel E)

abbrev stageChamber : Set (Fin (n+1)→ℝ) :=
  globalChamber (fun i => arcPieces S (a i)) (arcOrder a)

/-- The low-segment stage starts at positive length rather than at
the forbidden collision τ=0. Fixing its branch at any positive anchor
is possible for an arbitrary prescribed actual logarithm source on
that ordered chamber. The construction is one global branch shift,
not a choice of phases per cell or per period row. -/
theorem exists_jointStageSheets_at_anchor
    (tau : ℝ) (htau : tau∈Ioc (0:ℝ) 1)
    (L0 : (Fin (n+1)→ℝ)→Fin (n+1)→StagePuncture E→ℂ)
    (LP0 : (Fin (n+1)→ℝ)→(Fin (n+1)×Fin (n+1))→ℂ)
    (hL0 : ∀ i j, ContinuousOn (fun t => L0 t i j) (stageChamber S a))
    (hLP0 : ∀ q∈orderedPairs (n+1), ContinuousOn (fun t => LP0 t q) (stageChamber S a))
    (hE0 : ∀ t∈stageChamber S a,∀ i j,Complex.exp (L0 t i j)=movingGlobalPunctureDistance S a (tau,t) i j)
    (hEP0 : ∀ t∈stageChamber S a,∀ q∈orderedPairs (n+1),Complex.exp (LP0 t q)=movingGlobalPairDistance S a (tau,t) q) :
    ∃ (L : StageLogs E n) (LP : StagePairLogs n),
      JointStageSheets S a L LP ∧
      (∀ t∈stageChamber S a,∀ i j,L (tau,t) i j=L0 t i j) ∧
      (∀ t∈stageChamber S a,∀ q∈orderedPairs (n+1),LP (tau,t) q=LP0 t q) := by
  classical
  obtain ⟨L,LP,hL⟩ := exists_jointStageSheets S a
  let D := stageChamber S a
  have hD : Convex ℝ D := globalChamber_convex _ _
  have hm : MapsTo (fun t : Fin (n+1)→ℝ => (tau,t)) D (timeDomain S a) :=
    fun t ht => ⟨htau,ht⟩
  have hc : Continuous (fun t : Fin (n+1)→ℝ => (tau,t)) :=
    continuous_const.prodMk continuous_id
  have H (i : Fin (n+1)) (j : StagePuncture E) :
      ∃ s : ℂ,Complex.exp s=1 ∧ ∀ t∈D,L (tau,t) i j+s=L0 t i j := by
    apply exists_log_alignment hD _ _ ((hL.punctureCont i j).comp hc.continuousOn hm) (hL0 i j)
    intro t ht
    change Complex.exp (L (tau,t) i j)=Complex.exp (L0 t i j)
    exact (hL.punctureExp _ (hm ht) i j).trans (hE0 t ht i j).symm
  have HP (q : Fin (n+1)×Fin (n+1)) :
      ∃ s : ℂ,Complex.exp s=1 ∧ (q∈orderedPairs (n+1) → ∀ t∈D,LP (tau,t) q+s=LP0 t q) := by
    by_cases hq : q∈orderedPairs (n+1)
    · obtain ⟨s,hse,hea⟩ := exists_log_alignment hD _ _
        ((hL.pairCont q hq).comp hc.continuousOn hm) (hLP0 q hq)
        (fun t ht => by
          change Complex.exp (LP (tau,t) q)=Complex.exp (LP0 t q)
          exact (hL.pairExp _ (hm ht) q hq).trans (hEP0 t ht q hq).symm)
      exact ⟨s,hse,fun _ => hea⟩
    · exact ⟨0,Complex.exp_zero,fun h => (hq h).elim⟩
  choose s hs hsa using H
  choose sp hsp hspa using HP
  let N : StageLogs E n := fun z i j => L z i j+s i j
  let NP : StagePairLogs n := fun z q => LP z q+sp q
  refine ⟨N,NP,?_,?_,?_⟩
  · constructor
    · intro i j
      exact (hL.punctureCont i j).add continuousOn_const
    · intro q hq
      exact (hL.pairCont q hq).add continuousOn_const
    · intro z hz i j
      simp only [N,Complex.exp_add,hs,mul_one]
      exact hL.punctureExp z hz i j
    · intro z hz q hq
      simp only [NP,Complex.exp_add,hsp,mul_one]
      exact hL.pairExp z hz q hq
  · exact fun t ht i j => hsa i j t ht
  · exact fun t ht q hq => hspa q hq t ht

end Anchor

end
end AVCheck.ActualGrowthSeam
