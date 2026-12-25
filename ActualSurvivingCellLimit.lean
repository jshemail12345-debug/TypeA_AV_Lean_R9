import AVCheck.ActualGrowingCellLimit

/-! Surviving-cell dominated convergence under coherent extension
of the actual logarithm sheets to the previous-stage endpoint. The
geometric continuation of the sheets is proved separately. -/
namespace AVCheck.ActualSurvivingCellLimit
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

/-- For an arbitrary actual cell domain, continuity of its finitely
many pulled sheets is enough to derive the whole local joint
continuity datum. This includes a surviving cell at time zero. -/
theorem finChart_jointContinuous_local (e : Fin d ≃ StagePuncture E)
    (a : Fin n→ArcLabel E) (k : cellOf S a)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
    (D : Set (ℝ×(Fin n→ℝ)))
    (hL : ∀ i j, ContinuousOn (fun z => L (z.1,cellTranslate k z.2) i j) D)
    (hLP : ∀ q∈orderedPairs n, ContinuousOn (fun z => LP (z.1,cellTranslate k z.2) q) D) :
    JointChartContinuous (finChart S e a k L LP) D := by
  have hc (i : Fin n) : Continuous (fun z : ℝ×(Fin n→ℝ) => (z.1,z.2 i)) :=
    continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)
  constructor
  · intro j
    exact ((S.movingPuncture_continuous (e j)).comp continuous_fst).continuousOn
  · intro j
    exact ((S.movingPunctureVelocity_continuous (e j)).comp continuous_fst).continuousOn
  · intro i
    exact ((movingPath_joint_continuous S (slotOf S a k i)).comp (hc i)).continuousOn
  · intro i
    exact ((movingVelocity_joint_continuous S (slotOf S a k i)).comp (hc i)).continuousOn
  · intro i
    exact ((movingTangent_joint_continuous S (slotOf S a k i)).comp (hc i)).continuousOn
  · intro i
    exact ((movingMixed_joint_continuous S (slotOf S a k i)).comp (hc i)).continuousOn
  · intro q
    rcases q with ⟨i,j⟩ | ⟨i,j⟩
    · exact hL i (e j)
    · by_cases hij : i<j
      · simpa [finChart,relabelChart,AVCheck.ActualMovingChart.chart,MovingCell.sheets,sheetLogs,hij] using
          (hLP (i,j) (by simp [orderedPairs,hij])).add continuousOn_const
      · simpa [finChart,relabelChart,AVCheck.ActualMovingChart.chart,MovingCell.sheets,sheetLogs,hij] using
          (continuousOn_const : ContinuousOn (fun _ : ℝ×(Fin n→ℝ) => (0:ℂ)) D)

/-- A coherent exponential lift on the extended local domain
automatically certifies every actual noncollision condition. -/
theorem jointChartDisjoint_of_sheet_exp {I : Type*} [Fintype I] [DecidableEq I]
    (C : MovingCell n I) (D : Set (ℝ×(Fin n→ℝ)))
    (hs : ∀ z∈D, ∀ q, Complex.exp (C.sheets z.1 z.2 q)=
      phiArg (C.x z.1) (C.values z.1 z.2) q) :
    JointChartDisjoint C D := by
  constructor
  · intro z hz i j he
    have h := hs z hz (Sum.inl (i,j))
    have H := Complex.exp_ne_zero (C.sheets z.1 z.2 (Sum.inl (i,j)))
    change _ = C.values z.1 z.2 i-C.x z.1 j at h
    rw [he,sub_self] at h
    exact H h
  · intro z hz i j he
    rcases lt_trichotomy i j with hij|hij|hij
    · have h := hs z hz (Sum.inr (i,j))
      have H := Complex.exp_ne_zero (C.sheets z.1 z.2 (Sum.inr (i,j)))
      simp only [phiArg,hij,if_true] at h
      change _ = C.values z.1 z.2 j-C.values z.1 z.2 i at h
      rw [he,sub_self] at h
      exact (H h).elim
    · exact hij
    · have h := hs z hz (Sum.inr (j,i))
      have H := Complex.exp_ne_zero (C.sheets z.1 z.2 (Sum.inr (j,i)))
      simp only [phiArg,hij,if_true] at h
      change _ = C.values z.1 z.2 i-C.values z.1 z.2 j at h
      rw [he,sub_self] at h
      exact (H h).elim

/-- The actual surviving-cell integral converges to the literal
time-zero integral once its sheets have a coherent joint
extension to that endpoint. Uniform domination was proved on the
original positive-time cells, and no derivative at zero is used. -/
theorem finChart_integral_tendsto_at_zero (e : Fin d ≃ StagePuncture E)
    (a : Fin n→ArcLabel E) (k : cellOf S a) (hk : admissibleCell (arcOrder a) k)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
    (hJC : JointChartContinuous (finChart S e a k L LP)
      (Icc (0:ℝ) 1 ×ˢ unitChamber (mixedCellOrder (slotOf S a k))))
    (hJD : JointChartDisjoint (finChart S e a k L LP)
      (Icc (0:ℝ) 1 ×ˢ unitChamber (mixedCellOrder (slotOf S a k))))
    (hexp : ∀ z∈timeDomain S a, ∀ i j, Complex.exp (L z i j)=movingGlobalPunctureDistance S a z i j)
    (hexpp : ∀ z∈timeDomain S a, ∀ q∈orderedPairs n, Complex.exp (LP z q)=movingGlobalPairDistance S a z q)
    (c : ℝ) (hc : 2<c) (l : Fin n→Fin d) :
    Tendsto (fun tau => ∫ t in unitChamber (mixedCellOrder (slotOf S a k)),
      (finChart S e a k L LP).sumPulled c l tau t ∂(cubeMeasure n))
      (𝓝[Ioc (0:ℝ) 1] 0)
      (𝓝 (∫ t in unitChamber (mixedCellOrder (slotOf S a k)),
      (finChart S e a k L LP).sumPulled c l 0 t ∂(cubeMeasure n))) := by
  let C := finChart S e a k L LP
  let T := unitChamber (mixedCellOrder (slotOf S a k))
  let mu := (cubeMeasure n).restrict T
  let D := Icc (0:ℝ) 1 ×ˢ T
  have hT : MeasurableSet T := unitChamber_measurable _
  haveI : IsFiniteMeasure (cubeMeasure n) := by unfold cubeMeasure; infer_instance
  haveI : IsFiniteMeasure mu := by dsimp [mu]; infer_instance
  obtain ⟨B,V,hB,hV,hstage⟩ := actual_stage_upper_bounds S
  let M := (Fintype.card (Equiv.Perm (Fin n)):ℝ)*pulledBound n (Fin d) c B V
  have hcont : ContinuousOn (fun z : ℝ×(Fin n→ℝ) => C.sumPulled c l z.1 z.2) D :=
    jointChart_sumPulled_continuous hJC hJD c l
  change Tendsto (fun tau => ∫ t,C.sumPulled c l tau t ∂mu) _
    (𝓝 (∫ t,C.sumPulled c l 0 t ∂mu))
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hf : MapsTo (fun t : Fin n→ℝ => (s,t)) T D := fun t ht => ⟨⟨hs.1.le,hs.2⟩,ht⟩
    have H : ContinuousOn (C.sumPulled c l s) T :=
      joint_continuous_slice (f:=fun z => C.sumPulled c l z.1 z.2) s hcont hf
    exact H.aestronglyMeasurable hT
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [ae_restrict_mem (μ:=cubeMeasure n) hT] with t ht
    have hz : (s,t)∈finChartDomain S a k := finChartDomain_unitChamber S a k hk ⟨hs,ht⟩
    exact sumPulled_norm_bound_of_sheet_exp C c B V hc hB hV l s t
      (finChart_sheet_exp_closed S e a k L LP hexp hexpp (s,t) hz)
      (StageUpperBounds.finChart_bounds S hstage e a k L LP s ⟨hs.1.le,hs.2⟩ t
        (fun i => ⟨(ht.1 i).1.le,(ht.1 i).2.le⟩))
  · exact integrable_const M
  · filter_upwards [ae_restrict_mem (μ:=cubeMeasure n) hT] with t ht
    have hf : MapsTo (fun s : ℝ => (s,t)) (Icc (0:ℝ) 1) D := fun s hs => ⟨hs,ht⟩
    have H : ContinuousOn (fun s => C.sumPulled c l s t) (Icc (0:ℝ) 1) :=
      joint_continuous_time_slice (f:=fun z => C.sumPulled c l z.1 z.2) t hcont hf
    have H0 := H 0 (show (0:ℝ)∈Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
    exact H0.mono Ioc_subset_Icc_self

/-- A local version of the same endpoint limit; no extension of
the new logarithms outside this particular surviving cell is needed. -/
theorem finChart_integral_tendsto_at_zero_local (e : Fin d ≃ StagePuncture E)
    (a : Fin n→ArcLabel E) (k : cellOf S a) (hk : admissibleCell (arcOrder a) k)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
    (hJC : JointChartContinuous (finChart S e a k L LP)
      (Icc (0:ℝ) 1 ×ˢ unitChamber (mixedCellOrder (slotOf S a k))))
    (hJD : JointChartDisjoint (finChart S e a k L LP)
      (Icc (0:ℝ) 1 ×ˢ unitChamber (mixedCellOrder (slotOf S a k))))
    (hsheet : ∀ z∈Ioc (0:ℝ) 1 ×ˢ unitChamber (mixedCellOrder (slotOf S a k)), ∀ q,
      Complex.exp ((finChart S e a k L LP).sheets z.1 z.2 q)=
        phiArg ((finChart S e a k L LP).x z.1) ((finChart S e a k L LP).values z.1 z.2) q)
    (c : ℝ) (hc : 2<c) (l : Fin n→Fin d) :
    Tendsto (fun tau => ∫ t in unitChamber (mixedCellOrder (slotOf S a k)),
      (finChart S e a k L LP).sumPulled c l tau t ∂(cubeMeasure n))
      (𝓝[Ioc (0:ℝ) 1] 0)
      (𝓝 (∫ t in unitChamber (mixedCellOrder (slotOf S a k)),
      (finChart S e a k L LP).sumPulled c l 0 t ∂(cubeMeasure n))) := by
  let C := finChart S e a k L LP
  let T := unitChamber (mixedCellOrder (slotOf S a k))
  let mu := (cubeMeasure n).restrict T
  let D := Icc (0:ℝ) 1 ×ˢ T
  have hT : MeasurableSet T := unitChamber_measurable _
  haveI : IsFiniteMeasure (cubeMeasure n) := by unfold cubeMeasure; infer_instance
  haveI : IsFiniteMeasure mu := by dsimp [mu]; infer_instance
  obtain ⟨B,V,hB,hV,hstage⟩ := actual_stage_upper_bounds S
  let M := (Fintype.card (Equiv.Perm (Fin n)):ℝ)*pulledBound n (Fin d) c B V
  have hcont : ContinuousOn (fun z : ℝ×(Fin n→ℝ) => C.sumPulled c l z.1 z.2) D :=
    jointChart_sumPulled_continuous hJC hJD c l
  change Tendsto (fun tau => ∫ t,C.sumPulled c l tau t ∂mu) _
    (𝓝 (∫ t,C.sumPulled c l 0 t ∂mu))
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hf : MapsTo (fun t : Fin n→ℝ => (s,t)) T D := fun t ht => ⟨⟨hs.1.le,hs.2⟩,ht⟩
    have H : ContinuousOn (C.sumPulled c l s) T :=
      joint_continuous_slice (f:=fun z => C.sumPulled c l z.1 z.2) s hcont hf
    exact H.aestronglyMeasurable hT
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [ae_restrict_mem (μ:=cubeMeasure n) hT] with t ht
    have hz : (s,t)∈finChartDomain S a k := finChartDomain_unitChamber S a k hk ⟨hs,ht⟩
    exact sumPulled_norm_bound_of_sheet_exp C c B V hc hB hV l s t
      (hsheet (s,t) ⟨hs,ht⟩)
      (StageUpperBounds.finChart_bounds S hstage e a k L LP s ⟨hs.1.le,hs.2⟩ t
        (fun i => ⟨(ht.1 i).1.le,(ht.1 i).2.le⟩))
  · exact integrable_const M
  · filter_upwards [ae_restrict_mem (μ:=cubeMeasure n) hT] with t ht
    have hf : MapsTo (fun s : ℝ => (s,t)) (Icc (0:ℝ) 1) D := fun s hs => ⟨hs,ht⟩
    have H : ContinuousOn (fun s => C.sumPulled c l s t) (Icc (0:ℝ) 1) :=
      joint_continuous_time_slice (f:=fun z => C.sumPulled c l z.1 z.2) t hcont hf
    have H0 := H 0 (show (0:ℝ)∈Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
    exact H0.mono Ioc_subset_Icc_self

/-- Local lifted distances in the global y₁−y₂ convention are
converted to the radial chart's y₂−y₁ convention, by the exact
phase shift +πi. This also applies at the surviving time-zero
points, independently of the positive-time global domain. -/
theorem finChart_sheet_exp_of_local_log_id (e : Fin d ≃ StagePuncture E)
    (a : Fin n→ArcLabel E) (k : cellOf S a)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
    (tau : ℝ) (t : Fin n→ℝ)
    (hl : ∀ i j, Complex.exp (L (tau,cellTranslate k t) i j)=
      S.movingPath (slotOf S a k i) tau (t i)-S.movingPuncture j tau)
    (hp : ∀ q∈orderedPairs n, Complex.exp (LP (tau,cellTranslate k t) q)=
      S.movingPath (slotOf S a k q.1) tau (t q.1)-S.movingPath (slotOf S a k q.2) tau (t q.2)) :
    ∀ q, Complex.exp ((finChart S e a k L LP).sheets tau t q)=
      phiArg ((finChart S e a k L LP).x tau) ((finChart S e a k L LP).values tau t) q := by
  apply sheetLogs_exp
  · intro i j
    exact hl i (e j)
  · intro q hq
    change Complex.exp (LP (tau,cellTranslate k t) q + (Real.pi:ℂ)*Complex.I)=_
    rw [Complex.exp_add,hp q hq,Complex.exp_pi_mul_I]
    change (S.movingPath (slotOf S a k q.1) tau (t q.1)-
      S.movingPath (slotOf S a k q.2) tau (t q.2))*(-1) =
      S.movingPath (slotOf S a k q.2) tau (t q.2)-
      S.movingPath (slotOf S a k q.1) tau (t q.1)
    ring

end
end AVCheck.ActualSurvivingCellLimit
