import AVCheck.ActualEpsilonGlobal
import AVCheck.ActualMovingIntegrable

namespace AVCheck.ActualEpsilonEndpoint
noncomputable section
open Set Filter MeasureTheory Complex
open scoped BigOperators Topology
open AVCheck.ActualEpsilonMotion AVCheck.ActualEpsilonMotion.EpsilonFamily
open AVCheck.ActualEpsilonBounds AVCheck.ActualEpsilonFlux AVCheck.ActualEpsilonGlobal
open AVCheck.ActualMovingEndpoint AVCheck.ActualMovingIntegrable
open AVCheck.ActualMovingChartBounds AVCheck.ActualMovingChart
open AVCheck.ActualMovingCells AVCheck.ActualMovingCells.GrowthStage
open AVCheck.ActualMovingContour AVCheck.ActualMovingContour.ExchangeParams
open AVCheck.ActualMovingContour.ExchangeParams.GrowthStage
open AVCheck.ActualMovingHorizontal AVCheck.ActualHorizontalTransport
open AVCheck.ActualContourTransport AVCheck.ActualPeriods TypeAAV.ActualRadial
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
variable (F : EpsilonFamily E) (a : Fin (n+1)→ArcLabel E)
variable (L : (ℝ×(Fin (n+1)→ℝ))→Fin (n+1)→StagePuncture E→ℂ)
variable (LP : (ℝ×(Fin (n+1)→ℝ))→(Fin (n+1)×Fin (n+1)→ℂ))

theorem epsChart_pulled_eq_global (k : cellOf F.reference a)
    (l : Fin (n+1)→StagePuncture E) (c : ℝ) (eps : ℝ) (he : eps∈F.interval)
    (t : Fin (n+1)→ℝ) (ht : ∀ i,t i∈Ioo (0:ℝ) 1) :
    (F.epsChart a k L LP).pulled c l eps t =
      pairPhase (n+1) (c:ℂ) * globalWeightedKernel (F.stage eps he) a l (orderedPairs (n+1))
        (fun v=>L (eps,v)) (fun v=>LP (eps,v)) (c:ℂ) (cellTranslate k t) := by
  let C := F.epsChart a k L LP
  let S := F.stage eps he
  have hD : punctureDiff (n+1) (C.x eps) (C.values eps t) =
      globalPunctureDistance S a (cellTranslate k t) := by
    funext i j
    unfold punctureDiff globalPunctureDistance
    change F.epsSlotPath (slotOf F.reference a k i) eps (t i)-F.xPoint j =
      arcPath S (a i) (cellTranslate k t i)-S.puncture j
    rw [←F.epsArcPath_stage eps he,epsChart_position F a k eps t i (ht i),F.xPoint_eq_stage eps he]
  have hT : (∏ i,C.tan i eps (t i)) = ∏ i,arcTangent S (a i) (cellTranslate k t i) := by
    apply Finset.prod_congr rfl
    intro i _
    change F.epsSlotTangent (slotOf F.reference a k i) eps (t i)=_
    rw [F.epsSlotTangent_eq_stage eps he]
    exact (arcTangent_at_cellTranslate S a k t i (ht i)).symm
  change C.pulled c l eps t=_
  rw [MovingCell.pulled,MovingCell.kernel_eq_periodKernel,periodKernel_as_weightedExp,hD,hT]
  change weightedExp _ (periodLogSum (L (eps,cellTranslate k t)) (orderedPairs (n+1))
    (fun q=>LP (eps,cellTranslate k t) q+(Real.pi:ℂ)*Complex.I)) _ * _ = _
  rw [periodLogSum_pair_shift]
  unfold globalWeightedKernel weightedExp pairPhase
  rw [mul_add,Complex.exp_add]
  have H : Complex.exp ((c:ℂ)*(2*((orderedPairs (n+1)).card:ℂ)*((Real.pi:ℂ)*Complex.I))) =
      Complex.exp (2*(c:ℂ)*((orderedPairs (n+1)).card:ℂ)*(Real.pi:ℂ)*Complex.I) := by congr 1; ring
  rw [H]
  ring

def epsilonComplexPeriod (eps : ℝ) (he : eps∈F.interval) (label : Fin (n+1)→StagePuncture E)
    (c : ℂ) : ℂ :=
  globalAveragedCellPeriod (F.stage eps he) a label (orderedPairs (n+1))
    (fun v=>L (eps,v)) (fun v=>LP (eps,v)) c

theorem epsilonComplexPeriod_analytic (src : EpsilonLogSource F a L LP)
    (eps : ℝ) (he : eps∈F.interval) (label : Fin (n+1)→StagePuncture E) :
    AnalyticOnNhd ℂ (epsilonComplexPeriod F a L LP eps he label) rightHalfPlane := by
  let S := F.stage eps he
  let D := globalChamber (fun i=>arcPieces S (a i)) (arcOrder a)
  let f : (Fin (n+1)→ℝ)→ℝ×(Fin (n+1)→ℝ) := fun v=>(eps,v)
  have hp : MapsTo f D (F.epsDomain a) := fun v hv=>⟨he,hv⟩
  have hf : Continuous f := continuous_const.prodMk continuous_id
  unfold epsilonComplexPeriod
  apply actual_globalAveragedCellPeriod_analytic S a label (orderedPairs (n+1))
  · intro q hq; simpa [orderedPairs] using hq
  · intro i j; exact (src.punctureContinuous i j).comp' hf.continuousOn hp
  · intro q hq; exact (src.pairContinuous q hq).comp' hf.continuousOn hp
  · intro t ht i j
    rw [src.punctureExp _ (hp ht)]
    unfold epsGlobalPunctureDistance globalPunctureDistance
    rw [F.epsArcPath_stage eps he,F.xPoint_eq_stage eps he]
  · intro t ht q hq
    rw [src.pairExp _ (hp ht) q hq]
    unfold epsGlobalPairDistance globalPairDistance
    rw [F.epsArcPath_stage eps he,F.epsArcPath_stage eps he]

theorem epsilonCellRow_real (src : EpsilonLogSource F a L LP)
    (eps : ℝ) (he : eps∈F.interval) (label : Fin (n+1)→StagePuncture E)
    (c : ℝ) (hc : 2<c) :
    epsilonCellRow F a L LP c label eps =
      (((n+1).factorial:ℂ)*pairPhase (n+1) (c:ℂ))*epsilonComplexPeriod F a L LP eps he label (c:ℂ) := by
  classical
  let S := F.stage eps he
  obtain ⟨B,V,hB,hV,bounds⟩ := actual_epsilon_upper_bounds F
  have H (k : cellOf F.reference a) : (if admissibleCell (arcOrder a) k then
      ∫ t in unitChamber (mixedCellOrder (slotOf F.reference a k)),
        (F.epsChart a k L LP).sumPulled c label eps t ∂(cubeMeasure (n+1)) else 0) =
      pairPhase (n+1) (c:ℂ) * ∑ q : Equiv.Perm (Fin (n+1)),
        (if admissibleCell (arcOrder a) k then
          ∫ t in unitChamber (mixedCellOrder (slotOf F.reference a k)),
            globalWeightedKernel S a (label∘q) (orderedPairs (n+1))
              (fun v=>L (eps,v)) (fun v=>LP (eps,v)) (c:ℂ) (cellTranslate k t) ∂(cubeMeasure (n+1))
        else 0) := by
    by_cases hk : admissibleCell (arcOrder a) k
    · simp only [hk,if_true]
      let C := unitChamber (mixedCellOrder (slotOf F.reference a k))
      let mu := (cubeMeasure (n+1)).restrict C
      haveI : IsFiniteMeasure (cubeMeasure (n+1)) := by unfold cubeMeasure; infer_instance
      haveI : IsFiniteMeasure mu := by dsimp [mu]; infer_instance
      have hInt (q : Equiv.Perm (Fin (n+1))) : Integrable
          ((F.epsChart a k L LP).pulled c (label∘q) eps) mu := by
        have Hc := jointChart_pulled_continuous
          (epsChart_jointContinuous F a k L LP src.punctureContinuous src.pairContinuous)
          (epsChart_jointDisjoint F a k L LP) c (label∘q)
        let f : (Fin (n+1)→ℝ)→ℝ×(Fin (n+1)→ℝ) := fun t=>(eps,t)
        have hm : MapsTo f C (epsFaceDomain F a k) := fun t ht=>epsFaceDomain_contains_open F a k hk eps he t ht
        have hf : ContinuousOn f C := (continuous_const.prodMk continuous_id).continuousOn
        have hcc := Hc.comp hf hm
        apply (integrable_const (μ:=mu) (pulledBound (n+1) (StagePuncture E) c B V)).mono'
          (hcc.aestronglyMeasurable (unitChamber_measurable _))
        filter_upwards [ae_restrict_mem (μ:=cubeMeasure (n+1)) (unitChamber_measurable _)] with t ht
        exact (F.epsChart a k L LP).pulled_norm_bound c B V hc hB hV _ eps t
          (F.epsChart_regular a k hk L LP src.punctureContinuous src.pairContinuous src.punctureExp src.pairExp eps he t ht)
          (bounds.chart_bounds F hV a k L LP eps ⟨he.1.le,he.2.le⟩ t (fun i=>⟨(ht.1 i).1.le,(ht.1 i).2.le⟩))
      unfold MovingCell.sumPulled
      rw [integral_finset_sum _ (fun q _=>hInt q),Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=cubeMeasure (n+1)) (unitChamber_measurable _)] with t ht
      exact epsChart_pulled_eq_global F a L LP k (label∘q) c eps he t ht.1
    · simp [hk]
  unfold epsilonCellRow epsilonComplexPeriod globalAveragedCellPeriod globalCellPeriod
  simp_rw [H,←Finset.mul_sum]
  have hf : ((n+1).factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (n+1)
  rw [mul_assoc,mul_left_comm ((n+1).factorial:ℂ),←mul_assoc (((n+1).factorial:ℂ)),mul_inv_cancel₀ hf,one_mul]
  congr 1
  exact Finset.sum_comm

/-- Fixed-endpoint epsilon-deformation invariance for the actual
complete periods on the full punctured right-half parameter domain.
This supplies the constant-source premise for the exchange limit. -/
theorem actual_epsilon_period_constant (src : EpsilonLogSource F a L LP)
    (u v : ℝ) (hu : u∈F.interval) (hv : v∈F.interval)
    (label : Fin (n+1)→StagePuncture E) (c : ℂ) (hc : c∈rightHalfPlane) :
    epsilonComplexPeriod F a L LP u hu label c=epsilonComplexPeriod F a L LP v hv label c := by
  have H := horizontal_transport_analytic_continuation
    (epsilonComplexPeriod_analytic F a L LP src u hu label)
    (epsilonComplexPeriod_analytic F a L LP src v hv label) (fun t ht=>?_ )
  · exact H hc
  · have H := actual_epsilonCellRow_constant F a L LP src t ht label u v hu hv
    rw [epsilonCellRow_real F a L LP src u hu label t ht,
      epsilonCellRow_real F a L LP src v hv label t ht] at H
    apply mul_left_cancel₀ _ H
    exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero (n+1)) (pairPhase_ne_zero _ _)

end
end AVCheck.ActualEpsilonEndpoint
