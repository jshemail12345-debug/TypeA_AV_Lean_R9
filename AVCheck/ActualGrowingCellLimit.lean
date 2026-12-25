import AVCheck.ActualMovingChartIntegral

/-! Actual disappearance of the cells involving the actively growing
piece at its zero-length endpoint. The kernel is uniformly bounded
for c>2; the genuine pulled tangent contributes a factor τ. -/
namespace AVCheck.ActualGrowingCellLimit
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology BigOperators
open AVCheck.ActualMovingHorizontal AVCheck.ActualMovingCells AVCheck.ActualMovingContour
open AVCheck.ActualMovingCells.GrowthStage AVCheck.ActualMovingContour.ExchangeParams
open AVCheck.ActualMovingContour.ExchangeParams.GrowthStage
open AVCheck.ActualContourTransport AVCheck.ActualMovingChartBounds AVCheck.ActualHorizontalTransport
open AVCheck.ActualMovingChartIntegral AVCheck.ActualPeriods TypeAAV.ActualRadial TypeAAV.Radial
set_option maxHeartbeats 1000000

variable {p : ExchangeParams} {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
variable (S : p.GrowthStage E)

theorem growing_tangent_linear_bound :
    ∃ W : ℝ, 0≤W ∧ ∀ tau∈Icc (0:ℝ) 1, ∀ u∈Icc (0:ℝ) 1,
      ‖S.movingTangent (Sum.inl S.active) tau u‖ ≤ tau*W := by
  obtain ⟨W,hW⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).exists_bound_of_continuousOn
    (p.tangent_continuous S.active).continuousOn
  refine ⟨max W 0,le_max_right _ _,?_⟩
  intro tau htau u hu
  have htu : tau*u∈Icc (0:ℝ) 1 :=
    ⟨mul_nonneg htau.1 hu.1,by
      calc
        tau*u ≤ tau*1 := mul_le_mul_of_nonneg_left hu.2 htau.1
        _ ≤ 1 := by simpa using htau.2⟩
  simp only [movingTangent,if_true,growTangent,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg htau.1]
  exact mul_le_mul_of_nonneg_left ((hW _ htu).trans (le_max_left _ _)) htau.1

/-- Each actual pulled kernel on a cell containing the growing piece
has a uniform bound linear in the actual length parameter. No
differentiability or continuity at its collapsing collision points
is presumed. -/
theorem finChart_active_pulled_bound (e : Fin d ≃ StagePuncture E)
    (a : Fin n→ArcLabel E) (k : cellOf S a) (hk : admissibleCell (arcOrder a) k)
    (i : Fin n) (hi : slotOf S a k i=Sum.inl S.active)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
    (hexp : ∀ z∈timeDomain S a, ∀ i j, Complex.exp (L z i j)=movingGlobalPunctureDistance S a z i j)
    (hexpp : ∀ z∈timeDomain S a, ∀ q∈orderedPairs n, Complex.exp (LP z q)=movingGlobalPairDistance S a z q)
    (c : ℝ) (hc : 2<c) :
    ∃ M : ℝ, 0≤M ∧ ∀ tau∈Ioc (0:ℝ) 1, ∀ t∈unitChamber (mixedCellOrder (slotOf S a k)),
      ∀ l : Fin n→Fin d, ‖(finChart S e a k L LP).pulled c l tau t‖≤tau*M := by
  let C := finChart S e a k L LP
  obtain ⟨B,V,hB,hV,hstage⟩ := actual_stage_upper_bounds S
  obtain ⟨W,hW,hwt⟩ := growing_tangent_linear_bound S
  let K := cellKernelBound n (Fin d) c B
  let Q := ∏ j ∈ Finset.univ.erase i, V
  have hK : 0≤K := by unfold K cellKernelBound; positivity
  have hQ : 0≤Q := Finset.prod_nonneg fun _ _ => hV
  refine ⟨K*(Q*W),mul_nonneg hK (mul_nonneg hQ hW),?_⟩
  intro tau htau t ht l
  have ht' : ∀ j, t j∈Icc (0:ℝ) 1 := fun j => ⟨(ht.1 j).1.le,(ht.1 j).2.le⟩
  have hb : C.AtBounds B V tau t :=
    StageUpperBounds.finChart_bounds S hstage e a k L LP tau ⟨htau.1.le,htau.2⟩ t ht'
  have hz : (tau,t)∈finChartDomain S a k :=
    finChartDomain_unitChamber S a k hk ⟨htau,ht⟩
  have hS : ∀ q, Complex.exp (C.sheets tau t q)=phiArg (C.x tau) (C.values tau t) q :=
    finChart_sheet_exp_closed S e a k L LP hexp hexpp (tau,t) hz
  have hkn : ‖C.kernel c l tau t‖≤K :=
    kernel_norm_bound_of_sheet_exp C c B hc hB l tau t hS hb.dist
  have htan : ‖C.tan i tau (t i)‖≤tau*W := by
    change ‖S.movingTangent (slotOf S a k i) tau (t i)‖≤_
    rw [hi]
    exact hwt tau ⟨htau.1.le,htau.2⟩ (t i) (ht' i)
  have hprod : (∏ j ∈ Finset.univ.erase i, ‖C.tan j tau (t j)‖)≤Q :=
    Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hb.tan j)
  change ‖C.pulled c l tau t‖≤_
  unfold MovingCell.pulled
  rw [norm_mul,norm_prod,← Finset.prod_erase_mul Finset.univ
    (fun j => ‖C.tan j tau (t j)‖) (Finset.mem_univ i)]
  calc
    _ ≤ K*(Q*(tau*W)) := mul_le_mul hkn
      (mul_le_mul hprod htan (norm_nonneg _) hQ)
      (mul_nonneg (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (norm_nonneg _)) hK
    _ = _ := by ring

theorem finChart_active_sumPulled_bound (e : Fin d ≃ StagePuncture E)
    (a : Fin n→ArcLabel E) (k : cellOf S a) (hk : admissibleCell (arcOrder a) k)
    (i : Fin n) (hi : slotOf S a k i=Sum.inl S.active)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
    (hexp : ∀ z∈timeDomain S a, ∀ i j, Complex.exp (L z i j)=movingGlobalPunctureDistance S a z i j)
    (hexpp : ∀ z∈timeDomain S a, ∀ q∈orderedPairs n, Complex.exp (LP z q)=movingGlobalPairDistance S a z q)
    (c : ℝ) (hc : 2<c) :
    ∃ M : ℝ, 0≤M ∧ ∀ tau∈Ioc (0:ℝ) 1, ∀ t∈unitChamber (mixedCellOrder (slotOf S a k)),
      ∀ l : Fin n→Fin d, ‖(finChart S e a k L LP).sumPulled c l tau t‖≤tau*M := by
  obtain ⟨M,hM,h⟩ := finChart_active_pulled_bound S e a k hk i hi L LP hexp hexpp c hc
  refine ⟨(Fintype.card (Equiv.Perm (Fin n)):ℝ)*M,by positivity,?_⟩
  intro tau htau t ht l
  unfold MovingCell.sumPulled
  calc
    _ ≤ ∑ q : Equiv.Perm (Fin n), ‖(finChart S e a k L LP).pulled c (l∘q) tau t‖ := norm_sum_le _ _
    _ ≤ ∑ _q : Equiv.Perm (Fin n), tau*M := Finset.sum_le_sum
      (fun q _ => h tau htau t ht (l∘q))
    _ = _ := by simp; ring

/-- Uniform norm bound for the literal integral; the finite volume
factor is independent of τ and of the tuple label. -/
theorem finChart_active_integral_bound (e : Fin d ≃ StagePuncture E)
    (a : Fin n→ArcLabel E) (k : cellOf S a) (hk : admissibleCell (arcOrder a) k)
    (i : Fin n) (hi : slotOf S a k i=Sum.inl S.active)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
    (hexp : ∀ z∈timeDomain S a, ∀ i j, Complex.exp (L z i j)=movingGlobalPunctureDistance S a z i j)
    (hexpp : ∀ z∈timeDomain S a, ∀ q∈orderedPairs n, Complex.exp (LP z q)=movingGlobalPairDistance S a z q)
    (c : ℝ) (hc : 2<c) :
    ∃ N : ℝ, 0≤N ∧ ∀ tau∈Ioc (0:ℝ) 1, ∀ l : Fin n→Fin d,
      ‖∫ t in unitChamber (mixedCellOrder (slotOf S a k)),
        (finChart S e a k L LP).sumPulled c l tau t ∂(cubeMeasure n)‖ ≤ tau*N := by
  obtain ⟨M,hM,h⟩ := finChart_active_sumPulled_bound S e a k hk i hi L LP hexp hexpp c hc
  let T := unitChamber (mixedCellOrder (slotOf S a k))
  let mu := (cubeMeasure n).restrict T
  have hT : MeasurableSet T := unitChamber_measurable _
  haveI : IsFiniteMeasure (cubeMeasure n) := by unfold cubeMeasure; infer_instance
  haveI : IsFiniteMeasure mu := by dsimp [mu]; infer_instance
  refine ⟨M*mu.real univ,mul_nonneg hM (by positivity),?_⟩
  intro tau htau l
  change ‖∫ t, (finChart S e a k L LP).sumPulled c l tau t ∂mu‖ ≤ _
  have hbound : ∀ᵐ t ∂mu, ‖(finChart S e a k L LP).sumPulled c l tau t‖≤tau*M := by
    filter_upwards [ae_restrict_mem (μ:=cubeMeasure n) hT] with t ht
    exact h tau htau t ht l
  exact (norm_integral_le_of_norm_le_const hbound).trans (by rw [mul_assoc])

theorem finChart_active_cell_tendsto_zero (e : Fin d ≃ StagePuncture E)
    (a : Fin n→ArcLabel E) (k : cellOf S a) (hk : admissibleCell (arcOrder a) k)
    (i : Fin n) (hi : slotOf S a k i=Sum.inl S.active)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
    (hexp : ∀ z∈timeDomain S a, ∀ i j, Complex.exp (L z i j)=movingGlobalPunctureDistance S a z i j)
    (hexpp : ∀ z∈timeDomain S a, ∀ q∈orderedPairs n, Complex.exp (LP z q)=movingGlobalPairDistance S a z q)
    (c : ℝ) (hc : 2<c) (l : Fin n→Fin d) :
    Tendsto (fun tau => ∫ t in unitChamber (mixedCellOrder (slotOf S a k)),
      (finChart S e a k L LP).sumPulled c l tau t ∂(cubeMeasure n))
      (𝓝[Ioc (0:ℝ) 1] 0) (𝓝 0) := by
  obtain ⟨N,hN,h⟩ := finChart_active_integral_bound S e a k hk i hi L LP hexp hexpp c hc
  have hbound : ∀ᶠ tau in 𝓝[Ioc (0:ℝ) 1] 0,
      ‖∫ t in unitChamber (mixedCellOrder (slotOf S a k)),
      (finChart S e a k L LP).sumPulled c l tau t ∂(cubeMeasure n)‖≤tau*N := by
    filter_upwards [self_mem_nhdsWithin] with tau htau
    exact h tau htau l
  have ht : Tendsto (fun tau : ℝ => tau) (𝓝[Ioc (0:ℝ) 1] 0) (𝓝 0) :=
    continuous_id.continuousAt.continuousWithinAt
  have hlim : Tendsto (fun tau : ℝ => tau*N) (𝓝[Ioc (0:ℝ) 1] 0) (𝓝 0) := by
    simpa using ht.mul (tendsto_const_nhds (x:=N))
  exact squeeze_zero_norm' hbound hlim

/-- The sum of **all** actual admissible cells containing the actively
growing piece therefore disappears at its zero-length endpoint. -/
theorem finChart_all_active_cells_tendsto_zero (e : Fin d ≃ StagePuncture E)
    (a : Fin n→ArcLabel E)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
    (hexp : ∀ z∈timeDomain S a, ∀ i j, Complex.exp (L z i j)=movingGlobalPunctureDistance S a z i j)
    (hexpp : ∀ z∈timeDomain S a, ∀ q∈orderedPairs n, Complex.exp (LP z q)=movingGlobalPairDistance S a z q)
    (c : ℝ) (hc : 2<c) (l : Fin n→Fin d) :
    Tendsto (fun tau => ∑ k : cellOf S a,
      if admissibleCell (arcOrder a) k ∧ (∃ i, slotOf S a k i=Sum.inl S.active) then
        ∫ t in unitChamber (mixedCellOrder (slotOf S a k)),
          (finChart S e a k L LP).sumPulled c l tau t ∂(cubeMeasure n)
      else 0)
      (𝓝[Ioc (0:ℝ) 1] 0) (𝓝 0) := by
  classical
  have H (k : cellOf S a) : Tendsto (fun tau =>
      if admissibleCell (arcOrder a) k ∧ (∃ i, slotOf S a k i=Sum.inl S.active) then
        ∫ t in unitChamber (mixedCellOrder (slotOf S a k)),
          (finChart S e a k L LP).sumPulled c l tau t ∂(cubeMeasure n)
      else 0) (𝓝[Ioc (0:ℝ) 1] 0) (𝓝 0) := by
    by_cases hk : admissibleCell (arcOrder a) k ∧ (∃ i, slotOf S a k i=Sum.inl S.active)
    · have hk' := hk
      obtain ⟨hki,i,hi⟩ := hk'
      simpa only [if_pos hk] using
        finChart_active_cell_tendsto_zero S e a k hki i hi L LP hexp hexpp c hc l
    · simp only [if_neg hk]
      exact tendsto_const_nhds
  simpa using tendsto_finset_sum Finset.univ (fun k _ => H k)

end
end AVCheck.ActualGrowingCellLimit
