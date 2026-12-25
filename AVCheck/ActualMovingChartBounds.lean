import AVCheck.ActualMovingChart
import AVCheck.ActualMovingEndpoint
import AVCheck.ActualMovingIntegrable

/-! Actual puncture reindexing and compact bounds for the moving
period charts, on every interior time interval and the closed
coordinate box. -/
namespace AVCheck.ActualMovingChartBounds
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology BigOperators
open AVCheck.ActualMovingHorizontal AVCheck.ActualMovingCells AVCheck.ActualMovingContour
open AVCheck.ActualMovingCells.GrowthStage AVCheck.ActualMovingContour.ExchangeParams
open AVCheck.ActualMovingContour.ExchangeParams.GrowthStage
open AVCheck.ActualContourTransport AVCheck.ActualMovingChart AVCheck.ActualHorizontalTransport
open AVCheck.ActualPeriods AVCheck.ActualMovingEndpoint TypeAAV.ActualRadial TypeAAV.Radial
set_option maxHeartbeats 2000000

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {n : ℕ}

/-- Explicit transport of the puncture labels, retaining exactly
the same physical curve, tangent, mixed derivative, and pair sheets. -/
def relabelChart (C : MovingCell n I) (e : J ≃ I) : MovingCell n J where
  x tau j := C.x tau (e j)
  xVel tau j := C.xVel tau (e j)
  y := C.y
  tan := C.tan
  vel := C.vel
  mixed := C.mixed
  logs tau t i j := C.logs tau t i (e j)
  pairLogs := C.pairLogs

def phiRelabel (e : J ≃ I) : PhiIndex (Fin n) J → PhiIndex (Fin n) I
  | .inl (a,j) => .inl (a,e j)
  | .inr q => .inr q

@[simp] theorem relabelChart_sheet (C : MovingCell n I) (e : J ≃ I)
    (tau : ℝ) (t : Fin n→ℝ) (q : PhiIndex (Fin n) J) :
    (relabelChart C e).sheets tau t q = C.sheets tau t (phiRelabel e q) := by
  rcases q with ⟨i,j⟩ | ⟨i,j⟩ <;> rfl

@[simp] theorem relabelChart_phiArg (C : MovingCell n I) (e : J ≃ I)
    (tau : ℝ) (t : Fin n→ℝ) (q : PhiIndex (Fin n) J) :
    phiArg ((relabelChart C e).x tau) ((relabelChart C e).values tau t) q =
      phiArg (C.x tau) (C.values tau t) (phiRelabel e q) := by
  rcases q with ⟨i,j⟩ | ⟨i,j⟩ <;> rfl

theorem relabelChart_regular (C : MovingCell n I) (e : J ≃ I) (tau : ℝ)
    (t : Fin n→ℝ) (h : C.Regular tau t) : (relabelChart C e).Regular tau t := by
  refine ⟨h.xInjective.comp e.injective,h.yInjective,fun a j => h.disjoint a (e j),
    fun j => h.xTime (e j),h.yTime,h.yParam,h.tanTime,h.velParam,?_,?_,?_,?_⟩
  · intro q; simpa only [relabelChart_sheet] using h.timeSheetCont (phiRelabel e q)
  · intro q; simpa only [relabelChart_sheet,relabelChart_phiArg] using h.timeSheetExp (phiRelabel e q)
  · intro a q; simpa only [relabelChart_sheet] using h.coordSheetCont a (phiRelabel e q)
  · intro a q; simpa only [relabelChart_sheet,relabelChart_phiArg] using h.coordSheetExp a (phiRelabel e q)

variable {p : ExchangeParams} {E : Type*} [Fintype E] [DecidableEq E]
variable (S : p.GrowthStage E)

def finChart {d : ℕ} (e : Fin d ≃ StagePuncture E)
    (a : Fin n→ArcLabel E) (k : cellOf S a)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ) : MovingCell n (Fin d) :=
  relabelChart (chart S a k L LP) e

theorem finChart_regular {d : ℕ} (e : Fin d ≃ StagePuncture E)
    (a : Fin n→ArcLabel E) (k : cellOf S a) (hk : admissibleCell (arcOrder a) k)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
    (hL : ∀ i j, ContinuousOn (fun z => L z i j) (timeDomain S a))
    (hLP : ∀ q∈orderedPairs n, ContinuousOn (fun z => LP z q) (timeDomain S a))
    (hexp : ∀ z∈timeDomain S a, ∀ i j, Complex.exp (L z i j)=movingGlobalPunctureDistance S a z i j)
    (hexpp : ∀ z∈timeDomain S a, ∀ q∈orderedPairs n, Complex.exp (LP z q)=movingGlobalPairDistance S a z q)
    (tau : ℝ) (htau : tau∈Ioo (0:ℝ) 1) (t : Fin n→ℝ)
    (ht : t∈unitChamber (mixedCellOrder (slotOf S a k))) :
    (finChart S e a k L LP).Regular tau t :=
  relabelChart_regular _ e _ _ (chart_regular S a k hk L LP hL hLP hexp hexpp tau htau t ht)

/-- Acceleration of every individual straight or circular piece is
continuous, by its explicit formula. -/
theorem acceleration_continuous (j : Piece) : Continuous (p.acceleration j) := by
  by_cases h : j=.circ
  · simpa [acceleration,h] using (p.tangent_continuous j).mul continuous_const
  · change Continuous (fun u : ℝ => p.acceleration j u)
    simpa [acceleration,h] using (continuous_const : Continuous (fun _ : ℝ => (0:ℂ)))

theorem movingTangent_joint_continuous (j : Slot E) :
    Continuous (fun z : ℝ×ℝ => S.movingTangent j z.1 z.2) := by
  by_cases h : j=Sum.inl S.active
  · simp only [GrowthStage.movingTangent,h,if_true,growTangent]
    exact (Complex.continuous_ofReal.comp continuous_fst).mul
      ((p.tangent_continuous S.active).comp (continuous_fst.mul continuous_snd))
  · simpa [GrowthStage.movingTangent,h] using (S.slotTangent_continuous j).comp continuous_snd

theorem movingVelocity_joint_continuous (j : Slot E) :
    Continuous (fun z : ℝ×ℝ => S.movingVelocity j z.1 z.2) := by
  by_cases h : j=Sum.inl S.active
  · simp only [GrowthStage.movingVelocity,h,if_true,growVelocity]
    exact (Complex.continuous_ofReal.comp continuous_snd).mul
      ((p.tangent_continuous S.active).comp (continuous_fst.mul continuous_snd))
  · simpa [GrowthStage.movingVelocity,h] using (continuous_const : Continuous (fun _ : ℝ×ℝ => (0:ℂ)))

theorem movingMixed_joint_continuous (j : Slot E) :
    Continuous (fun z : ℝ×ℝ => S.movingMixed j z.1 z.2) := by
  by_cases h : j=Sum.inl S.active
  · simp only [GrowthStage.movingMixed,h,if_true,growMixed]
    exact ((p.tangent_continuous S.active).comp (continuous_fst.mul continuous_snd)).add
      ((Complex.continuous_ofReal.comp (continuous_fst.mul continuous_snd)).mul
        ((acceleration_continuous S.active).comp (continuous_fst.mul continuous_snd)))
  · simpa [GrowthStage.movingMixed,h] using (continuous_const : Continuous (fun _ : ℝ×ℝ => (0:ℂ)))

/-- A continuous finite family on a compact domain has one simultaneous
norm bound, chosen at least 1 even for an empty index set. -/
theorem finite_compact_norm_bound {A K : Type*} [TopologicalSpace A] [Fintype K]
    (T : Set A) (hT : IsCompact T) (f : K → A → ℂ)
    (hf : ∀ j, ContinuousOn (f j) T) :
    ∃ B : ℝ, 1≤B ∧ ∀ j z, z∈T → ‖f j z‖≤B := by
  classical
  choose b hb using fun j => hT.exists_bound_of_continuousOn (hf j)
  refine ⟨1+∑ j, |b j|,le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _),?_⟩
  intro j z hz
  have H : |b j| ≤ ∑ i, |b i| :=
    Finset.single_le_sum (f:=fun i => |b i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  linarith [hb j z hz,le_abs_self (b j)]

/-- The closed time-coordinate box carries uniform upper bounds,
including the actual zero-length initial growth endpoint.
Neither collision nor boundary exclusion is needed for these bounds. -/
structure StageUpperBounds (B V : ℝ) : Prop where
  punctureDist : ∀ tau ∈ Icc (0:ℝ) 1, ∀ j q u, u∈Icc (0:ℝ) 1 →
    ‖S.movingPath j tau u-S.movingPuncture q tau‖≤B
  pairDist : ∀ tau ∈ Icc (0:ℝ) 1, ∀ j k u v, u∈Icc (0:ℝ) 1 → v∈Icc (0:ℝ) 1 →
    ‖S.movingPath j tau u-S.movingPath k tau v‖≤B
  punctureVel : ∀ tau ∈ Icc (0:ℝ) 1, ∀ q, ‖S.movingPunctureVelocity q tau‖≤V
  pathVel : ∀ tau ∈ Icc (0:ℝ) 1, ∀ j u, u∈Icc (0:ℝ) 1 → ‖S.movingVelocity j tau u‖≤V
  pathTan : ∀ tau ∈ Icc (0:ℝ) 1, ∀ j u, u∈Icc (0:ℝ) 1 → ‖S.movingTangent j tau u‖≤V
  pathMixed : ∀ tau ∈ Icc (0:ℝ) 1, ∀ j u, u∈Icc (0:ℝ) 1 → ‖S.movingMixed j tau u‖≤V

theorem actual_stage_upper_bounds :
    ∃ B V : ℝ, 1≤B ∧ 0≤V ∧ StageUpperBounds S B V := by
  let T := Icc (0:ℝ) 1
  have hT : IsCompact T := isCompact_Icc
  have hTT : IsCompact (T ×ˢ T) := hT.prod hT
  obtain ⟨X,hX,hx⟩ := finite_compact_norm_bound T hT
    (fun q : StagePuncture E => S.movingPuncture q)
    (fun q => (S.movingPuncture_continuous q).continuousOn)
  obtain ⟨Y,hY,hy⟩ := finite_compact_norm_bound (T ×ˢ T) hTT
    (fun j : Slot E => fun z => S.movingPath j z.1 z.2)
    (fun j => (movingPath_joint_continuous S j).continuousOn)
  obtain ⟨VX,hVX,hvx⟩ := finite_compact_norm_bound T hT
    (fun q : StagePuncture E => S.movingPunctureVelocity q)
    (fun q => (S.movingPunctureVelocity_continuous q).continuousOn)
  obtain ⟨VY,hVY,hvy⟩ := finite_compact_norm_bound (T ×ˢ T) hTT
    (fun j : Slot E => fun z => S.movingVelocity j z.1 z.2)
    (fun j => (movingVelocity_joint_continuous S j).continuousOn)
  obtain ⟨VT,hVT,hvt⟩ := finite_compact_norm_bound (T ×ˢ T) hTT
    (fun j : Slot E => fun z => S.movingTangent j z.1 z.2)
    (fun j => (movingTangent_joint_continuous S j).continuousOn)
  obtain ⟨VM,hVM,hvm⟩ := finite_compact_norm_bound (T ×ˢ T) hTT
    (fun j : Slot E => fun z => S.movingMixed j z.1 z.2)
    (fun j => (movingMixed_joint_continuous S j).continuousOn)
  refine ⟨2*(X+Y),VX+VY+VT+VM,by linarith,by linarith,?_⟩
  constructor
  · intro tau ht j q u hu
    exact (norm_sub_le _ _).trans (by linarith [hy j (tau,u) ⟨ht,hu⟩,hx q tau ht])
  · intro tau ht j k u v hu hv
    exact (norm_sub_le _ _).trans (by linarith [hy j (tau,u) ⟨ht,hu⟩,hy k (tau,v) ⟨ht,hv⟩])
  · intro tau ht q
    linarith [hvx q tau ht]
  · intro tau ht j u hu
    linarith [hvy j (tau,u) ⟨ht,hu⟩]
  · intro tau ht j u hu
    linarith [hvt j (tau,u) ⟨ht,hu⟩]
  · intro tau ht j u hu
    linarith [hvm j (tau,u) ⟨ht,hu⟩]

theorem StageUpperBounds.finChart_bounds {B V : ℝ} (h : StageUpperBounds S B V)
    {d : ℕ} (e : Fin d ≃ StagePuncture E) (a : Fin n→ArcLabel E) (k : cellOf S a)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
    (tau : ℝ) (htau : tau∈Icc (0:ℝ) 1) (t : Fin n→ℝ)
    (ht : ∀ i, t i∈Icc (0:ℝ) 1) : (finChart S e a k L LP).AtBounds B V tau t := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro f
    rcases f with ⟨i,j⟩ | ⟨q,hq⟩
    · exact h.punctureDist tau htau (slotOf S a k i) (e j) (t i) (ht i)
    · exact h.pairDist tau htau (slotOf S a k q.2) (slotOf S a k q.1)
        (t q.2) (t q.1) (ht q.2) (ht q.1)
  · intro j
    exact h.punctureVel tau htau (e j)
  · intro i
    exact h.pathVel tau htau (slotOf S a k i) (t i) (ht i)
  · intro i
    exact h.pathTan tau htau (slotOf S a k i) (t i) (ht i)
  · intro i
    exact h.pathMixed tau htau (slotOf S a k i) (t i) (ht i)

/-- Every interior growth time has a full compact time neighborhood
with uniformly separated actual punctures. We only invert distinct
puncture differences and use proved injectivity of the true moving
punctures on the whole compact interval. -/
theorem actual_local_inverse_bounds (tau : ℝ) (htau : tau∈Ioo (0:ℝ) 1) :
    ∃ eps H : ℝ, 0<eps ∧ 0≤H ∧ Metric.ball tau eps ⊆ Ioo (0:ℝ) 1 ∧
      ∀ s∈Metric.ball tau eps, ∀ q r : StagePuncture E, q≠r →
        ‖(S.movingPuncture q s - S.movingPuncture r s)⁻¹‖≤H := by
  let eps := min tau (1-tau)/2
  have heps : 0<eps := by unfold eps; exact half_pos (lt_min htau.1 (by linarith [htau.2]))
  have he1 : eps < tau := by
    have H := min_le_left tau (1-tau)
    dsimp [eps]
    linarith [htau.1]
  have he2 : eps < 1-tau := by
    have H := min_le_right tau (1-tau)
    dsimp [eps]
    linarith [htau.2]
  let T := Icc (tau-eps) (tau+eps)
  have hT : IsCompact T := isCompact_Icc
  have hT' : T ⊆ Ioo (0:ℝ) 1 := fun s hs => ⟨by linarith [hs.1],by linarith [hs.2]⟩
  let K := {q : StagePuncture E × StagePuncture E // q.1≠q.2}
  let f : K → ℝ → ℂ := fun q s => (S.movingPuncture q.1.1 s - S.movingPuncture q.1.2 s)⁻¹
  have hf : ∀ q, ContinuousOn (f q) T := by
    intro q
    apply ((S.movingPuncture_continuous q.1.1).sub
      (S.movingPuncture_continuous q.1.2)).continuousOn.inv₀
    intro s hs
    have hi := S.movingPuncture_injective
      ⟨(hT' hs).1.le,(hT' hs).2.le⟩ (Or.inr (hT' hs).1)
    exact sub_ne_zero.mpr (fun h => q.2 (hi h))
  obtain ⟨H,hH,hh⟩ := finite_compact_norm_bound T hT f hf
  have hball : Metric.ball tau eps ⊆ T := by
    intro s hs
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hs
    exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  exact ⟨eps,H,heps,by linarith,hball.trans hT',fun s hs q r hne => hh ⟨(q,r),hne⟩ s (hball hs)⟩

/-- The exact B,V,H hypotheses of the integrated moving-cell
derivative are derived uniformly for every actual chart, with one
radius depending only on the interior time, not the cell. -/
theorem finChart_local_bounds {d : ℕ} (e : Fin d ≃ StagePuncture E)
    (a : Fin n→ArcLabel E) (k : cellOf S a)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
    (tau : ℝ) (htau : tau∈Ioo (0:ℝ) 1) :
    ∃ eps B V H : ℝ, 0<eps ∧ 1≤B ∧ 0≤V ∧ 0≤H ∧
      Metric.ball tau eps ⊆ Ioo (0:ℝ) 1 ∧
      (∀ s∈Metric.ball tau eps, ∀ t, (∀ i, t i∈Icc (0:ℝ) 1) →
        (finChart S e a k L LP).AtBounds B V s t) ∧
      (∀ s∈Metric.ball tau eps, ∀ i j : Fin d, i≠j →
        ‖((finChart S e a k L LP).x s i-(finChart S e a k L LP).x s j)⁻¹‖≤H) := by
  obtain ⟨B,V,hB,hV,h⟩ := actual_stage_upper_bounds S
  obtain ⟨eps,H,heps,hH,hball,hinv⟩ := actual_local_inverse_bounds S tau htau
  refine ⟨eps,B,V,H,heps,hB,hV,hH,hball,?_,?_⟩
  · intro s hs t ht
    exact StageUpperBounds.finChart_bounds S h e a k L LP s
      ⟨(hball hs).1.le,(hball hs).2.le⟩ t ht
  · intro s hs i j hij
    exact hinv s hs (e i) (e j) (fun h => hij (e.injective h))

section JointContinuity

/-- Joint continuity data for the actual formulas. This is not an
assumption of the continuity of the kernel or derivative, which
are proved next by finite products, sums and nonzero poles. -/
structure JointChartContinuous (C : MovingCell n I) (D : Set (ℝ×(Fin n→ℝ))) : Prop where
  x : ∀ j, ContinuousOn (fun z => C.x z.1 j) D
  xVel : ∀ j, ContinuousOn (fun z => C.xVel z.1 j) D
  y : ∀ i, ContinuousOn (fun z => C.values z.1 z.2 i) D
  vel : ∀ i, ContinuousOn (fun z => C.vel i z.1 (z.2 i)) D
  tan : ∀ i, ContinuousOn (fun z => C.tan i z.1 (z.2 i)) D
  mixed : ∀ i, ContinuousOn (fun z => C.mixed i z.1 (z.2 i)) D
  sheets : ∀ q, ContinuousOn (fun z => C.sheets z.1 z.2 q) D

structure JointChartDisjoint (C : MovingCell n I) (D : Set (ℝ×(Fin n→ℝ))) : Prop where
  disjoint : ∀ z∈D, ∀ i j, C.values z.1 z.2 i ≠ C.x z.1 j
  yInjective : ∀ z∈D, Function.Injective (C.values z.1 z.2)

theorem jointChart_pole_continuous {C : MovingCell n I} {D : Set (ℝ×(Fin n→ℝ))}
    (h : JointChartContinuous C D) (hd : JointChartDisjoint C D) (i : Fin n) (j : I) :
    ContinuousOn (fun z => P (C.x z.1 j) (C.values z.1 z.2 i)) D :=
  ((h.y i).sub (h.x j)).inv₀ (fun z hz => sub_ne_zero.mpr (hd.disjoint z hz i j))

theorem jointChart_pair_inv_continuous {C : MovingCell n I} {D : Set (ℝ×(Fin n→ℝ))}
    (h : JointChartContinuous C D) (hd : JointChartDisjoint C D) (i j : Fin n) :
    ContinuousOn (fun z => (C.values z.1 z.2 i-C.values z.1 z.2 j)⁻¹) D := by
  by_cases he : i=j
  · subst j
    simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ×(Fin n→ℝ) => (0:ℂ)) D)
  · exact ((h.y i).sub (h.y j)).inv₀
      (fun z hz => sub_ne_zero.mpr (fun hh => he (hd.yInjective z hz hh)))

theorem jointChart_kernel_continuous {C : MovingCell n I} {D : Set (ℝ×(Fin n→ℝ))}
    (h : JointChartContinuous C D) (hd : JointChartDisjoint C D) (c : ℝ) (l : Fin n→I) :
    ContinuousOn (fun z => C.kernel c l z.1 z.2) D := by
  unfold MovingCell.kernel sheetKernel sheetWeight TypeAAV.ActualRadial.kernel
  apply ContinuousOn.mul
  · apply continuousOn_finset_prod
    intro q hq
    exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul (h.sheets q))
  · exact continuousOn_finset_prod _ (fun i _ => jointChart_pole_continuous h hd i (l i))

theorem jointChart_yLog_continuous {C : MovingCell n I} {D : Set (ℝ×(Fin n→ℝ))}
    (h : JointChartContinuous C D) (hd : JointChartDisjoint C D)
    (c : ℝ) (l : Fin n→I) (i : Fin n) :
    ContinuousOn (fun z => yLogKernel n c (C.x z.1) (C.values z.1 z.2) l i) D := by
  unfold yLogKernel
  exact ((continuousOn_const.mul
      (continuousOn_finset_sum _ (fun j _ => jointChart_pole_continuous h hd i j))).add
    (continuousOn_const.mul
      (continuousOn_finset_sum _ (fun j _ => jointChart_pair_inv_continuous h hd i j)))).sub
      (jointChart_pole_continuous h hd i (l i))

theorem jointChart_pulled_continuous {C : MovingCell n I} {D : Set (ℝ×(Fin n→ℝ))}
    (h : JointChartContinuous C D) (hd : JointChartDisjoint C D) (c : ℝ) (l : Fin n→I) :
    ContinuousOn (fun z => C.pulled c l z.1 z.2) D := by
  unfold MovingCell.pulled
  exact (jointChart_kernel_continuous h hd c l).mul (continuousOn_finset_prod _ (fun i _ => h.tan i))

theorem jointChart_flux_continuous {C : MovingCell n I} {D : Set (ℝ×(Fin n→ℝ))}
    (h : JointChartContinuous C D) (hd : JointChartDisjoint C D)
    (c : ℝ) (l : Fin n→I) (i : Fin n) :
    ContinuousOn (fun z => C.flux c l i z.1 z.2) D := by
  unfold MovingCell.flux
  exact ((jointChart_kernel_continuous h hd c l).mul
    ((h.vel i).sub (h.xVel (l i)))).mul (continuousOn_finset_prod _ (fun j _ => h.tan j))

theorem jointChart_fluxD_continuous {C : MovingCell n I} {D : Set (ℝ×(Fin n→ℝ))}
    (h : JointChartContinuous C D) (hd : JointChartDisjoint C D)
    (c : ℝ) (l : Fin n→I) (i : Fin n) :
    ContinuousOn (fun z => C.fluxD c l i z.1 z.2) D := by
  unfold MovingCell.fluxD
  exact ((jointChart_kernel_continuous h hd c l).mul
    ((((h.vel i).sub (h.xVel (l i))).mul (h.tan i)).mul
      (jointChart_yLog_continuous h hd c l i) |>.add (h.mixed i))).mul
    (continuousOn_finset_prod _ (fun j _ => h.tan j))

theorem jointChart_sumPulled_continuous {C : MovingCell n I} {D : Set (ℝ×(Fin n→ℝ))}
    (h : JointChartContinuous C D) (hd : JointChartDisjoint C D) (c : ℝ) (l : Fin n→I) :
    ContinuousOn (fun z => C.sumPulled c l z.1 z.2) D := by
  unfold MovingCell.sumPulled
  exact continuousOn_finset_sum _ (fun q _ => jointChart_pulled_continuous h hd c (l∘q))

theorem jointChart_sumFlux_continuous {C : MovingCell n I} {D : Set (ℝ×(Fin n→ℝ))}
    (h : JointChartContinuous C D) (hd : JointChartDisjoint C D)
    (c : ℝ) (l : Fin n→I) (i : Fin n) :
    ContinuousOn (fun z => C.sumFlux c l i z.1 z.2) D := by
  unfold MovingCell.sumFlux
  exact continuousOn_finset_sum _ (fun q _ => jointChart_flux_continuous h hd c (l∘q) i)

theorem jointChart_sumFluxD_continuous {C : MovingCell n I} {D : Set (ℝ×(Fin n→ℝ))}
    (h : JointChartContinuous C D) (hd : JointChartDisjoint C D)
    (c : ℝ) (l : Fin n→I) (i : Fin n) :
    ContinuousOn (fun z => C.sumFluxD c l i z.1 z.2) D := by
  unfold MovingCell.sumFluxD
  exact continuousOn_finset_sum _ (fun q _ => jointChart_fluxD_continuous h hd c (l∘q) i)

end JointContinuity

/-- Noncolliding actual boundary corners are included: the global
puncture and pair sheets are continuous on this larger domain. -/
def finChartDomain (a : Fin n→ArcLabel E) (k : cellOf S a) :
    Set (ℝ×(Fin n→ℝ)) :=
  Ioc (0:ℝ) 1 ×ˢ cellBoundaryDomain S a k

theorem chart_position_closed (a : Fin n→ArcLabel E) (k : cellOf S a)
    (tau : ℝ) (t : Fin n→ℝ) (i : Fin n) (hi : t i∈Icc (0:ℝ) 1) :
    movingArcPath S (a i) tau (cellTranslate k t i)=
      S.movingPath (slotOf S a k i) tau (t i) := by
  have H : cellTranslate k t i∈Icc ((k i).val:ℝ) ((k i).val+1:ℝ) := by
    rw [cellTranslate_apply]
    exact ⟨by linarith [hi.1],by linarith [hi.2]⟩
  rw [movingArcPath_on_closed_cell S _ (k i).isLt tau H,cellTranslate_apply,add_sub_cancel_right]
  rfl

theorem finChartDomain_translate (a : Fin n→ArcLabel E) (k : cellOf S a) :
    MapsTo (fun z : ℝ×(Fin n→ℝ) => (z.1,cellTranslate k z.2))
      (finChartDomain S a k) (timeDomain S a) :=
  fun _ hz => ⟨hz.1,hz.2.2⟩

theorem finChartDomain_unitChamber (a : Fin n→ArcLabel E) (k : cellOf S a)
    (hk : admissibleCell (arcOrder a) k) :
    Ioc (0:ℝ) 1 ×ˢ unitChamber (mixedCellOrder (slotOf S a k)) ⊆ finChartDomain S a k :=
  fun _ hz => ⟨hz.1,openCell_subset_boundaryDomain S a k hk hz.2⟩

theorem finChart_jointContinuous {d : ℕ} (e : Fin d ≃ StagePuncture E)
    (a : Fin n→ArcLabel E) (k : cellOf S a)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
    (hL : ∀ i j, ContinuousOn (fun z => L z i j) (timeDomain S a))
    (hLP : ∀ q∈orderedPairs n, ContinuousOn (fun z => LP z q) (timeDomain S a)) :
    JointChartContinuous (finChart S e a k L LP) (finChartDomain S a k) := by
  let D := finChartDomain S a k
  let f : ℝ×(Fin n→ℝ) → ℝ×(Fin n→ℝ) := fun z => (z.1,cellTranslate k z.2)
  have hfc : Continuous f := continuous_fst.prodMk ((cellTranslate_continuous k).comp continuous_snd)
  have hmap : MapsTo f D (timeDomain S a) := finChartDomain_translate S a k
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
    · exact (hL i (e j)).comp hfc.continuousOn hmap
    · by_cases hij : i<j
      · simpa [finChart,relabelChart,chart,MovingCell.sheets,sheetLogs,hij] using
          ((hLP (i,j) (by simp [orderedPairs,hij])).comp hfc.continuousOn hmap).add continuousOn_const
      · simpa [finChart,relabelChart,chart,MovingCell.sheets,sheetLogs,hij] using
          (continuousOn_const : ContinuousOn (fun _ : ℝ×(Fin n→ℝ) => (0:ℂ)) D)

/-- The pair reversal is not imposed as an equality of logarithms:
the orientation is corrected by the actual exp(iπ)=-1. -/
theorem finChart_sheet_exp_closed {d : ℕ} (e : Fin d ≃ StagePuncture E)
    (a : Fin n→ArcLabel E) (k : cellOf S a)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
    (hexp : ∀ z∈timeDomain S a, ∀ i j, Complex.exp (L z i j)=movingGlobalPunctureDistance S a z i j)
    (hexpp : ∀ z∈timeDomain S a, ∀ q∈orderedPairs n, Complex.exp (LP z q)=movingGlobalPairDistance S a z q)
    (z : ℝ×(Fin n→ℝ)) (hz : z∈finChartDomain S a k) :
    ∀ q, Complex.exp ((finChart S e a k L LP).sheets z.1 z.2 q)=
      phiArg ((finChart S e a k L LP).x z.1) ((finChart S e a k L LP).values z.1 z.2) q := by
  let C := finChart S e a k L LP
  let f : ℝ×(Fin n→ℝ) → ℝ×(Fin n→ℝ) := fun z => (z.1,cellTranslate k z.2)
  have hmap : f z∈timeDomain S a := finChartDomain_translate S a k hz
  have ht := closure_unitChamber_unitBox _ hz.2.1
  have hp (i : Fin n) : movingArcPath S (a i) z.1 (cellTranslate k z.2 i)=C.values z.1 z.2 i :=
    chart_position_closed S a k z.1 z.2 i (ht i)
  apply sheetLogs_exp
  · intro i j
    change Complex.exp (L (f z) i (e j))=_
    rw [hexp _ hmap]
    unfold movingGlobalPunctureDistance
    rw [hp i]
    rfl
  · intro q hq
    change Complex.exp (LP (f z) q + (Real.pi:ℂ)*Complex.I)=_
    rw [Complex.exp_add,hexpp _ hmap _ hq,Complex.exp_pi_mul_I]
    unfold movingGlobalPairDistance
    change (movingArcPath S (a q.1) z.1 (cellTranslate k z.2 q.1) -
      movingArcPath S (a q.2) z.1 (cellTranslate k z.2 q.2))*(-1)=_
    rw [hp q.1,hp q.2]
    ring

theorem finChart_jointDisjoint {d : ℕ} (e : Fin d ≃ StagePuncture E)
    (a : Fin n→ArcLabel E) (k : cellOf S a)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
    (hexp : ∀ z∈timeDomain S a, ∀ i j, Complex.exp (L z i j)=movingGlobalPunctureDistance S a z i j)
    (hexpp : ∀ z∈timeDomain S a, ∀ q∈orderedPairs n, Complex.exp (LP z q)=movingGlobalPairDistance S a z q) :
    JointChartDisjoint (finChart S e a k L LP) (finChartDomain S a k) := by
  let C := finChart S e a k L LP
  constructor
  · intro z hz i j he
    have h := finChart_sheet_exp_closed S e a k L LP hexp hexpp z hz (Sum.inl (i,j))
    have H := Complex.exp_ne_zero (C.sheets z.1 z.2 (Sum.inl (i,j)))
    change _ = C.values z.1 z.2 i-C.x z.1 j at h
    rw [he,sub_self] at h
    exact H h
  · intro z hz i j he
    rcases lt_trichotomy i j with hij|hij|hij
    · have h := finChart_sheet_exp_closed S e a k L LP hexp hexpp z hz (Sum.inr (i,j))
      have H := Complex.exp_ne_zero (C.sheets z.1 z.2 (Sum.inr (i,j)))
      simp only [phiArg,hij,if_true] at h
      change _ = C.values z.1 z.2 j-C.values z.1 z.2 i at h
      rw [he,sub_self] at h
      exact (H h).elim
    · exact hij
    · have h := finChart_sheet_exp_closed S e a k L LP hexp hexpp z hz (Sum.inr (j,i))
      have H := Complex.exp_ne_zero (C.sheets z.1 z.2 (Sum.inr (j,i)))
      simp only [phiArg,hij,if_true] at h
      change _ = C.values z.1 z.2 i-C.values z.1 z.2 j at h
      rw [he,sub_self] at h
      exact (H h).elim

theorem joint_continuous_slice {f : ℝ×(Fin n→ℝ) → ℂ}
    {D : Set (ℝ×(Fin n→ℝ))} {T : Set (Fin n→ℝ)} (tau : ℝ)
    (h : ContinuousOn f D) (hmap : MapsTo (fun t => (tau,t)) T D) :
    ContinuousOn (fun t => f (tau,t)) T :=
  h.comp (continuous_const.prodMk continuous_id).continuousOn hmap

/-- Both exact continuity inputs of the integrated derivative,
and continuity of the true flux at noncollision corners, follow
from joint chart continuity. -/
theorem finChart_continuity {d : ℕ} (e : Fin d ≃ StagePuncture E)
    (a : Fin n→ArcLabel E) (k : cellOf S a) (hk : admissibleCell (arcOrder a) k)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
    (hL : ∀ i j, ContinuousOn (fun z => L z i j) (timeDomain S a))
    (hLP : ∀ q∈orderedPairs n, ContinuousOn (fun z => LP z q) (timeDomain S a))
    (hexp : ∀ z∈timeDomain S a, ∀ i j, Complex.exp (L z i j)=movingGlobalPunctureDistance S a z i j)
    (hexpp : ∀ z∈timeDomain S a, ∀ q∈orderedPairs n, Complex.exp (LP z q)=movingGlobalPairDistance S a z q)
    (tau : ℝ) (htau : tau∈Ioc (0:ℝ) 1) (c : ℝ) (l : Fin n→Fin d) :
    let C := finChart S e a k L LP
    ContinuousOn (C.sumPulled c l tau) (unitChamber (mixedCellOrder (slotOf S a k))) ∧
    (∀ i, ContinuousOn (C.sumFluxD c l i tau) (unitChamber (mixedCellOrder (slotOf S a k)))) ∧
    (∀ i, ContinuousOn (C.sumFlux c l i tau) (cellBoundaryDomain S a k)) := by
  let C := finChart S e a k L LP
  change ContinuousOn (C.sumPulled c l tau) (unitChamber (mixedCellOrder (slotOf S a k))) ∧
    (∀ i, ContinuousOn (C.sumFluxD c l i tau) (unitChamber (mixedCellOrder (slotOf S a k)))) ∧
    (∀ i, ContinuousOn (C.sumFlux c l i tau) (cellBoundaryDomain S a k))
  have h : JointChartContinuous C (finChartDomain S a k) := finChart_jointContinuous S e a k L LP hL hLP
  have hd : JointChartDisjoint C (finChartDomain S a k) := finChart_jointDisjoint S e a k L LP hexp hexpp
  have hb : MapsTo (fun t : Fin n→ℝ => (tau,t)) (cellBoundaryDomain S a k) (finChartDomain S a k) :=
    fun _ ht => ⟨htau,ht⟩
  have hi : MapsTo (fun t : Fin n→ℝ => (tau,t))
      (unitChamber (mixedCellOrder (slotOf S a k))) (finChartDomain S a k) :=
    fun t ht => hb (openCell_subset_boundaryDomain S a k hk ht)
  constructor
  · exact joint_continuous_slice (f:=fun z => C.sumPulled c l z.1 z.2) tau
      (jointChart_sumPulled_continuous h hd c l) hi
  · constructor
    · intro i
      exact joint_continuous_slice (f:=fun z => C.sumFluxD c l i z.1 z.2) tau
        (jointChart_sumFluxD_continuous h hd c l i) hi
    · intro i
      exact joint_continuous_slice (f:=fun z => C.sumFlux c l i z.1 z.2) tau
        (jointChart_sumFlux_continuous h hd c l i) hb

theorem relabelChart_kernel_eq (C : MovingCell n I) (e : J ≃ I)
    (c : ℝ) (l : Fin n→J) (tau : ℝ) (t : Fin n→ℝ) :
    (relabelChart C e).kernel c l tau t = C.kernel c (e ∘ l) tau t := by
  rw [MovingCell.kernel_eq_periodKernel,MovingCell.kernel_eq_periodKernel,
      periodKernel_as_weightedExp,periodKernel_as_weightedExp]
  have H : periodLogSum ((relabelChart C e).logs tau t) (orderedPairs n)
      ((relabelChart C e).pairLogs tau t) =
      periodLogSum (C.logs tau t) (orderedPairs n) (C.pairLogs tau t) := by
    unfold periodLogSum
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    exact e.sum_comp (C.logs tau t i)
  rw [H]
  rfl

theorem relabelChart_pulled_eq (C : MovingCell n I) (e : J ≃ I)
    (c : ℝ) (l : Fin n→J) (tau : ℝ) (t : Fin n→ℝ) :
    (relabelChart C e).pulled c l tau t = C.pulled c (e ∘ l) tau t := by
  unfold MovingCell.pulled
  rw [relabelChart_kernel_eq]
  rfl

/-- Explicit global orientation correction, independent of row and
of all contour coordinates. -/
def pairPhase (n : ℕ) (c : ℂ) : ℂ :=
  Complex.exp (2*c*((orderedPairs n).card:ℂ)*(Real.pi:ℂ)*Complex.I)

theorem pairPhase_ne_zero (n : ℕ) (c : ℂ) : pairPhase n c ≠ 0 :=
  Complex.exp_ne_zero _

theorem pairPhase_analytic (n : ℕ) : AnalyticOnNhd ℂ (pairPhase n) univ := by
  intro c hc
  have hd : Differentiable ℂ (pairPhase n) := by unfold pairPhase; fun_prop
  exact hd.analyticAt c

theorem periodLogSum_pair_shift (logs : Fin n→I→ℂ)
    (LP : (Fin n×Fin n)→ℂ) (b : ℂ) :
    periodLogSum logs (orderedPairs n) (fun q => LP q + b) =
       periodLogSum logs (orderedPairs n) LP + 2*((orderedPairs n).card:ℂ)*b := by
  unfold periodLogSum
  rw [Finset.sum_add_distrib,Finset.sum_const]
  simp [nsmul_eq_mul]
  ring

def movingGlobalWeightedKernel (a : Fin n→ArcLabel E)
    (l : Fin n→StagePuncture E)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
    (c : ℂ) (tau : ℝ) (t : Fin n→ℝ) : ℂ :=
  weightedExp ((∏ i, movingArcTangent S (a i) tau (t i)) *
    rationalPoleProduct l (movingGlobalPunctureDistance S a (tau,t)))
    (periodLogSum (L (tau,t)) (orderedPairs n) (LP (tau,t))) c

theorem movingArcTangent_translate (a : Fin n→ArcLabel E) (k : cellOf S a)
    (tau : ℝ) (t : Fin n→ℝ) (i : Fin n) (ht : t i∈Ioo (0:ℝ) 1) :
    movingArcTangent S (a i) tau (cellTranslate k t i)=S.movingTangent (slotOf S a k i) tau (t i) := by
  have H : cellTranslate k t i ∈ Ico ((k i).val:ℝ) ((k i).val+1:ℝ) := by
    rw [cellTranslate_apply]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  rw [movingArcTangent,arcLocal,arcIndex_on_cell S _ (k i).isLt H,cellTranslate_apply,add_sub_cancel_right]
  rfl

theorem chart_pulled_eq_movingGlobalWeightedKernel
    (a : Fin n→ArcLabel E) (k : cellOf S a)
    (l : Fin n→StagePuncture E)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
    (c : ℝ) (tau : ℝ) (t : Fin n→ℝ)
    (ht : ∀ i, t i∈Ioo (0:ℝ) 1) :
    (chart S a k L LP).pulled c l tau t =
      pairPhase n (c:ℂ) * movingGlobalWeightedKernel S a l L LP (c:ℂ) tau (cellTranslate k t) := by
  let C := chart S a k L LP
  have hD : punctureDiff n (C.x tau) (C.values tau t) =
      movingGlobalPunctureDistance S a (tau,cellTranslate k t) := by
    funext i j
    unfold punctureDiff movingGlobalPunctureDistance
    change C.values tau t i-C.x tau j =
      movingArcPath S (a i) tau (cellTranslate k t i)-S.movingPuncture j tau
    rw [chart_position S a k tau t i (ht i)]
    rfl
  have hT : (∏ i, C.tan i tau (t i)) =
      ∏ i, movingArcTangent S (a i) tau (cellTranslate k t i) := by
    apply Finset.prod_congr rfl
    intro i hi
    exact (movingArcTangent_translate S a k tau t i (ht i)).symm
  change C.pulled c l tau t = _
  rw [MovingCell.pulled,MovingCell.kernel_eq_periodKernel,periodKernel_as_weightedExp,hD,hT]
  change weightedExp _ (periodLogSum (L (tau,cellTranslate k t)) (orderedPairs n)
    (fun q => LP (tau,cellTranslate k t) q + (Real.pi:ℂ)*Complex.I)) _ * _ = _
  rw [periodLogSum_pair_shift]
  unfold movingGlobalWeightedKernel weightedExp pairPhase
  rw [mul_add,Complex.exp_add]
  have H : Complex.exp ((c:ℂ)*(2*((orderedPairs n).card:ℂ)*((Real.pi:ℂ)*Complex.I))) =
      Complex.exp (2*(c:ℂ)*((orderedPairs n).card:ℂ)*(Real.pi:ℂ)*Complex.I) := by congr 1; ring
  rw [H]
  ring

theorem finChart_pulled_eq_movingGlobalWeightedKernel {d : ℕ} (e : Fin d ≃ StagePuncture E)
    (a : Fin n→ArcLabel E) (k : cellOf S a)
    (l : Fin n→Fin d)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
    (c : ℝ) (tau : ℝ) (t : Fin n→ℝ)
    (ht : ∀ i, t i∈Ioo (0:ℝ) 1) :
    (finChart S e a k L LP).pulled c l tau t =
      pairPhase n (c:ℂ) * movingGlobalWeightedKernel S a (e∘l) L LP (c:ℂ) tau (cellTranslate k t) := by
  rw [finChart,relabelChart_pulled_eq]
  exact chart_pulled_eq_movingGlobalWeightedKernel S a k (e∘l) L LP c tau t ht

theorem slotTangent_stageAtTime (j : Slot E) (tau u : ℝ) (htau : tau∈Ioc (0:ℝ) 1) :
    (stageAtTime S tau htau).slotTangent j u=S.movingTangent j tau u := by
  cases j with
  | inl j =>
    by_cases h : j=S.active <;>
      simp [stageAtTime,slotTangent,GrowthStage.tangent,scale,movingTangent,h,growTangent]
  | inr o => simp [slotTangent,stageAtTime,movingTangent,straightSlope,straightLength]

theorem movingArcTangent_stageAtTime (a : ArcLabel E) (tau u : ℝ) (htau : tau∈Ioc (0:ℝ) 1) :
    movingArcTangent S a tau u=arcTangent (stageAtTime S tau htau) a u := by
  have H : arcIndex (stageAtTime S tau htau) a u=arcIndex S a u := rfl
  simp only [movingArcTangent,arcTangent,arcLocal,H]
  rw [← slotTangent_stageAtTime S _ tau _ htau]
  rfl

/-- Literal identification with the StageAtTime integral used in
the analytic endpoint theorem: the only row-independent extra
factor in the radial charts is the proved phase above. -/
theorem movingGlobalWeightedKernel_stageAtTime
    (a : Fin n→ArcLabel E) (l : Fin n→StagePuncture E)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
    (c : ℂ) (tau : ℝ) (htau : tau∈Ioc (0:ℝ) 1) (t : Fin n→ℝ) :
    movingGlobalWeightedKernel S a l L LP c tau t =
      globalWeightedKernel (stageAtTime S tau htau) a l (orderedPairs n)
        (fun v => L (tau,v)) (fun v => LP (tau,v)) c t := by
  unfold movingGlobalWeightedKernel globalWeightedKernel
  have ht : (∏ i, movingArcTangent S (a i) tau (t i)) =
      ∏ i, arcTangent (stageAtTime S tau htau) (a i) (t i) := by
    apply Finset.prod_congr rfl
    intro i hi
    exact movingArcTangent_stageAtTime S _ _ _ htau
  have hD : movingGlobalPunctureDistance S a (tau,t) = globalPunctureDistance (stageAtTime S tau htau) a t := by
    funext i j
    unfold movingGlobalPunctureDistance globalPunctureDistance
    rw [movingArcPath_stageAtTime S _ _ _ htau,← puncture_stageAtTime S _ _ htau]
  rw [ht,hD]

theorem finChart_pulled_eq_globalWeightedKernel {d : ℕ} (e : Fin d ≃ StagePuncture E)
    (a : Fin n→ArcLabel E) (k : cellOf S a)
    (l : Fin n→Fin d)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
    (c : ℝ) (tau : ℝ) (htau : tau∈Ioc (0:ℝ) 1) (t : Fin n→ℝ)
    (ht : ∀ i, t i∈Ioo (0:ℝ) 1) :
    (finChart S e a k L LP).pulled c l tau t =
      pairPhase n (c:ℂ) *
        globalWeightedKernel (stageAtTime S tau htau) a (e∘l) (orderedPairs n)
          (fun v => L (tau,v)) (fun v => LP (tau,v)) (c:ℂ) (cellTranslate k t) := by
  rw [finChart_pulled_eq_movingGlobalWeightedKernel S e a k l L LP c tau t ht,
    movingGlobalWeightedKernel_stageAtTime S a (e∘l) L LP (c:ℂ) tau htau]

/-- Uniform kernel upper bound requires only the literal branch
identities, and does not use differentiability of the sheets.
Consequently it remains valid at time endpoints, in particular τ=1. -/
theorem kernel_norm_bound_of_sheet_exp (C : MovingCell n I)
    (c B : ℝ) (hc : 2<c) (hB : 1≤B) (l : Fin n→I) (tau : ℝ) (t : Fin n→ℝ)
    (hs : ∀ q, Complex.exp (C.sheets tau t q)=phiArg (C.x tau) (C.values tau t) q)
    (hb : ∀ q : CellFactor I n, ‖factorDistance (punctureDiff n (C.x tau) (C.values tau t))
      (pairDiff n (C.values tau t)) q‖≤B) :
    ‖C.kernel c l tau t‖≤cellKernelBound n I c B := by
  have hpunct : ∀ i j, Complex.exp (C.logs tau t i j)=punctureDiff n (C.x tau) (C.values tau t) i j :=
    fun i j => hs (Sum.inl (i,j))
  have hfac : ∀ q : CellFactor I n, Complex.exp (factorDistance (C.logs tau t) (C.pairLogs tau t) q)=
      factorDistance (punctureDiff n (C.x tau) (C.values tau t)) (pairDiff n (C.values tau t)) q := by
    intro q
    rcases q with ⟨i,j⟩ | ⟨q,hq⟩
    · exact hpunct i j
    · have H := hs (Sum.inr q)
      have hq' : q.1<q.2 := by simpa [orderedPairs] using hq
      simpa only [MovingCell.sheets,sheetLogs,phiArg,hq',if_true] using H
  rw [MovingCell.kernel_eq_periodKernel,periodKernel_as_factor_exp_product _ _ _ _ _ _ hpunct,norm_prod]
  calc
    _ ≤ ∏ _q : CellFactor I n, B^(2*c) :=
      Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun q _ =>
        (branch_factor_bounds hc (factorExponent_gt_one l hc q)
          (factorExponent_le_double l c hc q) hB (hfac q) (hb q)).1)
    _ = _ := by simp [cellKernelBound]

theorem pulled_norm_bound_of_sheet_exp (C : MovingCell n I)
    (c B V : ℝ) (hc : 2<c) (hB : 1≤B) (hV : 0≤V)
    (l : Fin n→I) (tau : ℝ) (t : Fin n→ℝ)
    (hs : ∀ q, Complex.exp (C.sheets tau t q)=phiArg (C.x tau) (C.values tau t) q)
    (hb : C.AtBounds B V tau t) :
    ‖C.pulled c l tau t‖≤pulledBound n I c B V := by
  unfold MovingCell.pulled pulledBound
  rw [norm_mul,norm_prod]
  apply mul_le_mul (kernel_norm_bound_of_sheet_exp C c B hc hB l tau t hs hb.dist) _
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by unfold cellKernelBound; positivity)
  calc
    _ ≤ ∏ _i : Fin n, V := Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hb.tan i)
    _ = _ := by simp

theorem sumPulled_norm_bound_of_sheet_exp (C : MovingCell n I)
    (c B V : ℝ) (hc : 2<c) (hB : 1≤B) (hV : 0≤V)
    (l : Fin n→I) (tau : ℝ) (t : Fin n→ℝ)
    (hs : ∀ q, Complex.exp (C.sheets tau t q)=phiArg (C.x tau) (C.values tau t) q)
    (hb : C.AtBounds B V tau t) :
    ‖C.sumPulled c l tau t‖≤(Fintype.card (Equiv.Perm (Fin n)):ℝ)*pulledBound n I c B V := by
  unfold MovingCell.sumPulled
  calc
    _ ≤ ∑ q : Equiv.Perm (Fin n), ‖C.pulled c (l∘q) tau t‖ := norm_sum_le _ _
    _ ≤ ∑ _q : Equiv.Perm (Fin n), pulledBound n I c B V := Finset.sum_le_sum
      (fun q _ => pulled_norm_bound_of_sheet_exp C c B V hc hB hV (l∘q) tau t hs hb)
    _ = _ := by simp

end
end AVCheck.ActualMovingChartBounds
