import AVCheck.ActualEpsilonFlux
import AVCheck.ActualMovingGlobalODE

namespace AVCheck.ActualEpsilonGlobal
noncomputable section
open Set Filter MeasureTheory Complex
open scoped BigOperators Topology
open AVCheck.ActualEpsilonMotion AVCheck.ActualEpsilonMotion.EpsilonFamily
open AVCheck.ActualEpsilonBounds AVCheck.ActualEpsilonFlux
open AVCheck.ActualFixedPunctureTransport
open AVCheck.ActualMovingGlobalODE AVCheck.ActualMovingFlux AVCheck.ActualMovingChartBounds
open AVCheck.ActualMovingCells AVCheck.ActualMovingCells.GrowthStage
open AVCheck.ActualMovingContour AVCheck.ActualMovingContour.ExchangeParams
open AVCheck.ActualMovingContour.ExchangeParams.GrowthStage
open AVCheck.ActualMovingHorizontal AVCheck.ActualHorizontalTransport
open AVCheck.ActualBoundaryAssembly AVCheck.ActualContourTransport AVCheck.ActualPeriods TypeAAV.ActualRadial
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
variable (F : EpsilonFamily E) (a : Fin (n+1)→ArcLabel E)
variable (L : (ℝ×(Fin (n+1)→ℝ))→Fin (n+1)→StagePuncture E→ℂ)
variable (LP : (ℝ×(Fin (n+1)→ℝ))→(Fin (n+1)×Fin (n+1))→ℂ)

noncomputable local instance (k : cellOf F.reference a) (i j : Fin (n+1)) :
    Decidable (mixedCellOrder (slotOf F.reference a k) i j) := Classical.propDecidable _

theorem epsCell_pulled_continuous (src : EpsilonLogSource F a L LP)
    (k : cellOf F.reference a) (hk : admissibleCell (arcOrder a) k)
    (c : ℝ) (label : Fin (n+1)→StagePuncture E) (eps : ℝ) (he : eps∈F.interval) :
    ContinuousOn ((F.epsChart a k L LP).sumPulled c label eps)
      (unitChamber (mixedCellOrder (slotOf F.reference a k))) := by
  let C := unitChamber (mixedCellOrder (slotOf F.reference a k))
  let f : (Fin (n+1)→ℝ)→ℝ×(Fin (n+1)→ℝ) := fun t=>(eps,t)
  have H := jointChart_sumPulled_continuous
    (epsChart_jointContinuous F a k L LP src.punctureContinuous src.pairContinuous)
    (epsChart_jointDisjoint F a k L LP) c label
  have hmap : MapsTo f C (epsFaceDomain F a k) :=
    fun t ht=>epsFaceDomain_contains_open F a k hk eps he t ht
  have hf : ContinuousOn f C := (continuous_const.prodMk continuous_id).continuousOn
  change ContinuousOn ((fun z : ℝ×(Fin (n+1)→ℝ)=>(F.epsChart a k L LP).sumPulled c label z.1 z.2) ∘ f) C
  exact H.comp hf hmap

theorem epsCell_fluxD_continuous (src : EpsilonLogSource F a L LP)
    (k : cellOf F.reference a) (hk : admissibleCell (arcOrder a) k)
    (c : ℝ) (label : Fin (n+1)→StagePuncture E) (i : Fin (n+1)) (eps : ℝ) (he : eps∈F.interval) :
    ContinuousOn ((F.epsChart a k L LP).sumFluxD c label i eps)
      (unitChamber (mixedCellOrder (slotOf F.reference a k))) := by
  let C := unitChamber (mixedCellOrder (slotOf F.reference a k))
  let f : (Fin (n+1)→ℝ)→ℝ×(Fin (n+1)→ℝ) := fun t=>(eps,t)
  have H := jointChart_sumFluxD_continuous
    (epsChart_jointContinuous F a k L LP src.punctureContinuous src.pairContinuous)
    (epsChart_jointDisjoint F a k L LP) c label i
  have hmap : MapsTo f C (epsFaceDomain F a k) :=
    fun t ht=>epsFaceDomain_contains_open F a k hk eps he t ht
  have hf : ContinuousOn f C := (continuous_const.prodMk continuous_id).continuousOn
  change ContinuousOn ((fun z : ℝ×(Fin (n+1)→ℝ)=>(F.epsChart a k L LP).sumFluxD c label i z.1 z.2) ∘ f) C
  exact H.comp hf hmap

/-- Genuine fixed-puncture cell derivative with no further
regularity, bounds, or flux-continuity premises. -/
theorem actual_epsilon_cell_derivative (src : EpsilonLogSource F a L LP)
    (k : cellOf F.reference a) (hk : admissibleCell (arcOrder a) k)
    (c : ℝ) (hc : 2<c) (label : Fin (n+1)→StagePuncture E) (eps : ℝ) (he : eps∈F.interval) :
    HasDerivAt (fun s=>∫ t in unitChamber (mixedCellOrder (slotOf F.reference a k)),
      (F.epsChart a k L LP).sumPulled c label s t ∂(cubeMeasure (n+1)))
      (∑ i,cellBoundaryContribution (mixedCellOrder (slotOf F.reference a k)) i
        (epsMovingFluxTrace F a k L LP c label i eps)) eps := by
  let r := min eps (F.δ-eps)/2
  have hr : 0<r := by unfold r; exact half_pos (lt_min he.1 (sub_pos.mpr he.2))
  have hsubset : Metric.ball eps r ⊆ F.interval := by
    intro t ht
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at ht
    have h1 := min_le_left eps (F.δ-eps)
    have h2 := min_le_right eps (F.δ-eps)
    change 0<t ∧ t<F.δ
    constructor <;> dsimp [r] at ht <;> linarith [he.1,he.2,ht.1,ht.2]
  obtain ⟨B,V,hB,hV,bounds⟩ := actual_epsilon_upper_bounds F
  apply MovingCell.integratedFixedCell_hasDerivAt (F.epsChart a k L LP)
    (mixedCellOrder (slotOf F.reference a k)) (fun i h=>(lt_irrefl i h.1))
    c B V hc hB hV label eps r hr
  · intro s hs j; rfl
  · intro s hs t ht
    exact F.epsChart_regular a k hk L LP src.punctureContinuous src.pairContinuous
      src.punctureExp src.pairExp s (hsubset hs) t ht
  · intro s hs t ht
    exact bounds.chart_bounds F hV a k L LP s ⟨(hsubset hs).1.le,(hsubset hs).2.le⟩ t
      (fun i=>⟨(ht.1 i).1.le,(ht.1 i).2.le⟩)
  · intro s hs
    exact epsCell_pulled_continuous F a L LP src k hk c label s (hsubset hs)
  · intro i
    exact epsCell_fluxD_continuous F a L LP src k hk c label i eps he
  · intro i t ht
    exact epsMovingFluxTrace_on F a k L LP c label i eps t
      ((epsFaceDomain_contains_open F a k hk eps he t ht).2)
  · intro i v hv
    exact continuousOn_weak_fiber _ i _ (epsMovingFluxTrace_continuousOn_weakCell F a k L LP src c hc label i eps he) v hv

theorem actual_epsilon_trace_guarded (c : ℝ) (label : Fin (n+1)→StagePuncture E) (eps : ℝ) :
    GuardedTrace (arcOrder a) (fun k i t=>epsMovingFluxTrace F a k L LP c label i eps t) := by
  constructor
  · intro k i t hk ht
    exact epsMovingFluxTrace_off F a k L LP c label i eps t (fun h=>ht h.2)
  · intro k l i v hk hl hstep hother hvalid
    have he := adjacent_fiber_translate_equal i hstep hother v
    have Hclosed (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : ∀ j,fiberPoint i u v j∈Icc (0:ℝ) 1 := by
      intro j
      by_cases h : j=i
      · subst j; simpa using hu
      · rw [fiberPoint_other i u 0 v j h]
        exact ⟨(hvalid.1 j h).1.le,(hvalid.1 j h).2.le⟩
    exact epsMovingFluxTrace_corner_congr F a k L LP l c label i eps
      (fiberPoint i 1 v) (fiberPoint i 0 v) (Hclosed 1 (by norm_num)) (Hclosed 0 (by norm_num))
      he (fun j hj=>⟨hother j hj,fiberPoint_other i 1 0 v j hj⟩)

/-- Actual finite sum of symmetric cell integrals in radial pair
orientation. The sole branch data are the joint actual log lifts. -/
def epsilonCellRow (c : ℝ) (label : Fin (n+1)→StagePuncture E) (eps : ℝ) : ℂ := by
  classical
  exact ∑ k : cellOf F.reference a,
    if admissibleCell (arcOrder a) k then
      ∫ t in unitChamber (mixedCellOrder (slotOf F.reference a k)),
        (F.epsChart a k L LP).sumPulled c label eps t ∂(cubeMeasure (n+1))
    else 0

/-- Complete integrated fixed-puncture deformation identity: all
true internal corners cancel and all puncture/collision faces
vanish, so the derivative of the actual sum is zero. -/
theorem actual_epsilonCellRow_derivative (src : EpsilonLogSource F a L LP)
    (c : ℝ) (hc : 2<c) (label : Fin (n+1)→StagePuncture E) (eps : ℝ) (he : eps∈F.interval) :
    HasDerivAt (epsilonCellRow F a L LP c label) 0 eps := by
  classical
  let P := fun k i t=>epsMovingFluxTrace F a k L LP c label i eps t
  obtain ⟨B,V,hB,hV,bounds⟩ := actual_epsilon_upper_bounds F
  have hInt : ∀ k i b,admissibleCell (arcOrder a) k →
      Integrable (coordinateFace (localOrder (arcOrder a) k) i (P k i) b) (cubeMeasure n) := by
    intro k i b hk
    rw [coordinateFace_actual_order F.reference a k i (P k i) b]
    exact coordinateFace_integrable_of_weak _ i b _
      (epsMovingFluxTrace_continuousOn_weakCell F a k L LP src c hc label i eps he)
      _ (fun t ht=>epsFluxTrace_uniform_weak F a k L LP src c B V hc hB hV bounds label i eps he t ht)
  have H := guarded_finite_boundary_cancel (arcOrder a) (actual_epsilon_trace_guarded F a L LP c label eps)
    (arcOrder_transitive a) (fun i=>arcPieces_pos F.reference (a i)) hInt
  have H0 : ∑ k : cellOf F.reference a, (if admissibleCell (arcOrder a) k then
      ∑ i,cellBoundaryContribution (mixedCellOrder (slotOf F.reference a k)) i (P k i) else 0)=0 := by
    convert H using 1
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : admissibleCell (arcOrder a) k
    · simp only [hk,if_true]
      apply Finset.sum_congr rfl
      intro i _
      exact (cellBoundaryContribution_actual_order F.reference a k i _).symm
    · simp [hk]
  have hd : HasDerivAt (epsilonCellRow F a L LP c label)
      (∑ k : cellOf F.reference a, if admissibleCell (arcOrder a) k then
        ∑ i,cellBoundaryContribution (mixedCellOrder (slotOf F.reference a k)) i (P k i) else 0) eps := by
    unfold epsilonCellRow
    apply HasDerivAt.sum
    intro k _
    by_cases hk : admissibleCell (arcOrder a) k
    · simpa [hk,P] using actual_epsilon_cell_derivative F a L LP src k hk c hc label eps he
    · simpa [hk] using (hasDerivAt_const (x:=eps) (c:=(0:ℂ)))
  simpa only [H0] using hd

theorem actual_epsilonCellRow_constant (src : EpsilonLogSource F a L LP)
    (c : ℝ) (hc : 2<c) (label : Fin (n+1)→StagePuncture E)
    (u v : ℝ) (hu : u∈F.interval) (hv : v∈F.interval) :
    epsilonCellRow F a L LP c label u = epsilonCellRow F a L LP c label v := by
  apply IsOpen.is_const_of_deriv_eq_zero (s:=F.interval)
    (show IsOpen F.interval from isOpen_Ioo)
    ((convex_Ioo (0:ℝ) F.δ).isPreconnected) _ _ hu hv
  · intro t ht
    exact (actual_epsilonCellRow_derivative F a L LP src c hc label t ht).differentiableAt.differentiableWithinAt
  · intro t ht
    exact (actual_epsilonCellRow_derivative F a L LP src c hc label t ht).deriv

end
end AVCheck.ActualEpsilonGlobal
