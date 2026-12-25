import AVCheck.ActualMovingChartBounds
namespace AVCheck.ActualMovingChartIntegral
open AVCheck.ActualMovingChartBounds
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology BigOperators
open AVCheck.ActualMovingHorizontal AVCheck.ActualMovingCells AVCheck.ActualMovingContour
open AVCheck.ActualMovingCells.GrowthStage AVCheck.ActualMovingContour.ExchangeParams
open AVCheck.ActualMovingContour.ExchangeParams.GrowthStage
open AVCheck.ActualContourTransport AVCheck.ActualMovingChart AVCheck.ActualHorizontalTransport
open AVCheck.ActualPeriods AVCheck.ActualMovingEndpoint TypeAAV.ActualRadial TypeAAV.Radial
set_option maxHeartbeats 1000000
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {n : ℕ}

variable {p : ExchangeParams} {E : Type*} [Fintype E] [DecidableEq E]
variable (S : p.GrowthStage E)
/-- Integrability of each genuine moving-cell summand for all
positive times including the terminal time 1. -/
theorem finChart_pulled_integrable {d : ℕ} (e : Fin d ≃ StagePuncture E)
    (a : Fin n→ArcLabel E) (k : cellOf S a) (hk : admissibleCell (arcOrder a) k)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
    (hL : ∀ i j, ContinuousOn (fun z => L z i j) (timeDomain S a))
    (hLP : ∀ q∈orderedPairs n, ContinuousOn (fun z => LP z q) (timeDomain S a))
    (hexp : ∀ z∈timeDomain S a, ∀ i j, Complex.exp (L z i j)=movingGlobalPunctureDistance S a z i j)
    (hexpp : ∀ z∈timeDomain S a, ∀ q∈orderedPairs n, Complex.exp (LP z q)=movingGlobalPairDistance S a z q)
    (tau : ℝ) (htau : tau∈Ioc (0:ℝ) 1) (c : ℝ) (hc : 2<c) (l : Fin n→Fin d) :
    IntegrableOn ((finChart S e a k L LP).pulled c l tau)
      (unitChamber (mixedCellOrder (slotOf S a k))) (cubeMeasure n) := by
  let C := finChart S e a k L LP
  let T := unitChamber (mixedCellOrder (slotOf S a k))
  let mu := (cubeMeasure n).restrict T
  have hT : MeasurableSet T := unitChamber_measurable _
  haveI : IsFiniteMeasure (cubeMeasure n) := by unfold cubeMeasure; infer_instance
  haveI : IsFiniteMeasure mu := by dsimp [mu]; infer_instance
  obtain ⟨B,V,hB,hV,hstage⟩ := actual_stage_upper_bounds S
  have h : JointChartContinuous C (finChartDomain S a k) := finChart_jointContinuous S e a k L LP hL hLP
  have hd : JointChartDisjoint C (finChartDomain S a k) := finChart_jointDisjoint S e a k L LP hexp hexpp
  have hmap : MapsTo (fun t : Fin n→ℝ => (tau,t)) T (finChartDomain S a k) :=
    fun t ht => finChartDomain_unitChamber S a k hk ⟨htau,ht⟩
  have hcont : ContinuousOn (C.pulled c l tau) T :=
    joint_continuous_slice (f:=fun z => C.pulled c l z.1 z.2) tau
      (jointChart_pulled_continuous h hd c l) hmap
  change Integrable (C.pulled c l tau) mu
  apply (integrable_const (μ:=mu) (pulledBound n (Fin d) c B V)).mono'
    (hcont.aestronglyMeasurable hT)
  filter_upwards [ae_restrict_mem (μ:=cubeMeasure n) hT] with t ht
  exact pulled_norm_bound_of_sheet_exp C c B V hc hB hV l tau t
    (finChart_sheet_exp_closed S e a k L LP hexp hexpp (tau,t) (hmap ht))
    (StageUpperBounds.finChart_bounds S hstage e a k L LP tau ⟨htau.1.le,htau.2⟩ t
      (fun i => ⟨(ht.1 i).1.le,(ht.1 i).2.le⟩))

theorem joint_continuous_time_slice {f : ℝ×(Fin n→ℝ) → ℂ}
    {D : Set (ℝ×(Fin n→ℝ))} {U : Set ℝ} (t : Fin n→ℝ)
    (h : ContinuousOn f D) (hmap : MapsTo (fun s => (s,t)) U D) :
    ContinuousOn (fun s => f (s,t)) U :=
  h.comp (continuous_id.prodMk continuous_const).continuousOn hmap

/-- The actual integrated permutation sum varies continuously all
the way to the terminal stage, using one uniform compact majorant.
This includes time 1, without differentiating across the joint. -/
theorem finChart_integrated_continuousOn_Ioc {d : ℕ} (e : Fin d ≃ StagePuncture E)
    (a : Fin n→ArcLabel E) (k : cellOf S a) (hk : admissibleCell (arcOrder a) k)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
    (hL : ∀ i j, ContinuousOn (fun z => L z i j) (timeDomain S a))
    (hLP : ∀ q∈orderedPairs n, ContinuousOn (fun z => LP z q) (timeDomain S a))
    (hexp : ∀ z∈timeDomain S a, ∀ i j, Complex.exp (L z i j)=movingGlobalPunctureDistance S a z i j)
    (hexpp : ∀ z∈timeDomain S a, ∀ q∈orderedPairs n, Complex.exp (LP z q)=movingGlobalPairDistance S a z q)
    (c : ℝ) (hc : 2<c) (l : Fin n→Fin d) :
    ContinuousOn (fun tau => ∫ t in unitChamber (mixedCellOrder (slotOf S a k)),
      (finChart S e a k L LP).sumPulled c l tau t ∂(cubeMeasure n)) (Ioc (0:ℝ) 1) := by
  let C := finChart S e a k L LP
  let T := unitChamber (mixedCellOrder (slotOf S a k))
  let mu := (cubeMeasure n).restrict T
  let D := finChartDomain S a k
  let U := Ioc (0:ℝ) 1
  have hT : MeasurableSet T := unitChamber_measurable _
  haveI : IsFiniteMeasure (cubeMeasure n) := by unfold cubeMeasure; infer_instance
  haveI : IsFiniteMeasure mu := by dsimp [mu]; infer_instance
  obtain ⟨B,V,hB,hV,hstage⟩ := actual_stage_upper_bounds S
  let M := (Fintype.card (Equiv.Perm (Fin n)):ℝ)*pulledBound n (Fin d) c B V
  have h : JointChartContinuous C D := finChart_jointContinuous S e a k L LP hL hLP
  have hd : JointChartDisjoint C D := finChart_jointDisjoint S e a k L LP hexp hexpp
  have hcont := jointChart_sumPulled_continuous h hd c l
  change ContinuousOn (fun tau => ∫ t,C.sumPulled c l tau t ∂mu) U
  intro tau htau
  apply continuousWithinAt_of_dominated (μ:=mu) (F:=fun s t => C.sumPulled c l s t) (s:=U) (x₀:=tau) (bound:=fun _ => M)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hf : MapsTo (fun t : Fin n→ℝ => (s,t)) T D := fun t ht =>
      finChartDomain_unitChamber S a k hk ⟨hs,ht⟩
    have H : ContinuousOn (C.sumPulled c l s) T :=
      joint_continuous_slice (f:=fun z => C.sumPulled c l z.1 z.2) s hcont hf
    exact H.aestronglyMeasurable hT
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [ae_restrict_mem (μ:=cubeMeasure n) hT] with t ht
    have hz : (s,t)∈D := finChartDomain_unitChamber S a k hk ⟨hs,ht⟩
    exact sumPulled_norm_bound_of_sheet_exp C c B V hc hB hV l s t
      (finChart_sheet_exp_closed S e a k L LP hexp hexpp (s,t) hz)
      (StageUpperBounds.finChart_bounds S hstage e a k L LP s ⟨hs.1.le,hs.2⟩ t
        (fun i => ⟨(ht.1 i).1.le,(ht.1 i).2.le⟩))
  · exact integrable_const M
  · filter_upwards [ae_restrict_mem (μ:=cubeMeasure n) hT] with t ht
    have hf : MapsTo (fun s : ℝ => (s,t)) U D := fun s hs =>
      finChartDomain_unitChamber S a k hk ⟨hs,ht⟩
    have hg : Continuous (fun s : ℝ => (s,t)) := continuous_id.prodMk continuous_const
    have H : ContinuousOn (fun s => C.sumPulled c l s t) U :=
      joint_continuous_time_slice (f:=fun z => C.sumPulled c l z.1 z.2) t hcont hf
    exact H tau htau

/-- The single admissible cell integral equals the corresponding
global-sheet contributions, with the literal unnormalized sum over
all permutations and one common phase. -/
theorem finChart_cell_integral_eq_global {d : ℕ} (e : Fin d ≃ StagePuncture E)
    (a : Fin n→ArcLabel E) (k : cellOf S a) (hk : admissibleCell (arcOrder a) k)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
    (hL : ∀ i j, ContinuousOn (fun z => L z i j) (timeDomain S a))
    (hLP : ∀ q∈orderedPairs n, ContinuousOn (fun z => LP z q) (timeDomain S a))
    (hexp : ∀ z∈timeDomain S a, ∀ i j, Complex.exp (L z i j)=movingGlobalPunctureDistance S a z i j)
    (hexpp : ∀ z∈timeDomain S a, ∀ q∈orderedPairs n, Complex.exp (LP z q)=movingGlobalPairDistance S a z q)
    (tau : ℝ) (htau : tau∈Ioc (0:ℝ) 1) (c : ℝ) (hc : 2<c) (l : Fin n→Fin d) :
    (∫ t in unitChamber (mixedCellOrder (slotOf S a k)),
      (finChart S e a k L LP).sumPulled c l tau t ∂(cubeMeasure n)) =
      pairPhase n (c:ℂ) * ∑ q : Equiv.Perm (Fin n),
        ∫ t in unitChamber (mixedCellOrder (slotOf S a k)),
          globalWeightedKernel (stageAtTime S tau htau) a ((e∘l)∘q) (orderedPairs n)
            (fun v => L (tau,v)) (fun v => LP (tau,v)) (c:ℂ) (cellTranslate k t) ∂(cubeMeasure n) := by
  let C := finChart S e a k L LP
  let T := unitChamber (mixedCellOrder (slotOf S a k))
  let mu := (cubeMeasure n).restrict T
  have hT : MeasurableSet T := unitChamber_measurable _
  change (∫ t, C.sumPulled c l tau t ∂mu) = _
  unfold MovingCell.sumPulled
  have hint : ∀ (q : Equiv.Perm (Fin n)) (hq : q∈Finset.univ),
      Integrable (fun t => C.pulled c (l∘q) tau t) mu := by
    intro q hq
    exact finChart_pulled_integrable S e a k hk L LP hL hLP hexp hexpp tau htau c hc (l∘q)
  rw [integral_finset_sum _ hint]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=cubeMeasure n) hT] with t ht
  exact finChart_pulled_eq_globalWeightedKernel S e a k (l∘q) L LP c tau htau t ht.1

end
end AVCheck.ActualMovingChartIntegral
