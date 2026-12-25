import AVCheck.ActualContourTransport
import AVCheck.Uniqueness
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Appendix: ordered-ray period independence

The actual ordered chamber has positive measure. The inner block with
all labels at the shrinking endpoint is a fixed nonzero complex phase
times a strictly positive integrable real density. We also derive the
finite simultaneous nonvanishing selection for nonidentically-zero real
analytic determinants on the common positive-radius domain.
-/

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology BigOperators Real Matrix
namespace AVCheck.ActualPeriodIndependence
open AVCheck.ActualPeriods AVCheck.ActualContourTransport
set_option maxHeartbeats 1000000

/-- No nonzero analytic function on a connected open domain vanishes
on a relatively open subset. Its nonzero locus is dense in that domain.
This works for functions with more than one real radius parameter. -/
theorem analytic_nonzero_denseWithin {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set E} (hU : IsOpen U) (hconn : IsPreconnected U)
    {f : E → F} (hf : AnalyticOnNhd ℝ f U)
    (hnz : ∃ x ∈ U, f x ≠ 0) :
    U ⊆ closure (U ∩ {x | f x ≠ 0}) := by
  intro x hx
  by_contra hn
  have hmem : (closure (U ∩ {x | f x ≠ 0}))ᶜ ∈ 𝓝 x :=
    isClosed_closure.isOpen_compl.mem_nhds hn
  have hUmem : U ∈ 𝓝 x := hU.mem_nhds hx
  have hzero : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [hmem,hUmem] with y hy hUy
    change f y = 0
    by_contra hh
    exact hy (subset_closure ⟨hUy,hh⟩)
  have H := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hx hzero
  obtain ⟨z,hz,hfz⟩ := hnz
  exact hfz (H hz)

/-- Simultaneous nonvanishing can be achieved inside every nonempty
open subset of the common domain for finitely many analytic functions. -/
theorem finite_analytic_nonzero_selection {I E F : Type*}
    [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set E} (hU : IsOpen U) (hconn : IsPreconnected U)
    (f : I → E → F) (hf : ∀ i, AnalyticOnNhd ℝ (f i) U)
    (hnz : ∀ i, ∃ x ∈ U, f i x ≠ 0)
    {V : Set E} (hV : IsOpen V) (hVU : V ⊆ U) (hne : V.Nonempty) :
    ∃ x ∈ V, ∀ i, f i x ≠ 0 := by
  classical
  have H : ∀ s : Finset I, ∃ W : Set E, IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧
      ∀ i ∈ s, ∀ x ∈ W, f i x ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨V,hV,hne,Subset.rfl,by simp⟩
    | insert i s hi ih =>
      obtain ⟨W,hWo,hWn,hWV,hW⟩ := ih
      have hWU : W ⊆ U := hWV.trans hVU
      let Z := U ∩ {x | f i x ≠ 0}
      have hZo : IsOpen Z :=
        (hf i).continuousOn.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
      have hcl := analytic_nonzero_denseWithin hU hconn (hf i) (hnz i)
      obtain ⟨x,hx⟩ := hWn
      have hxn : x ∈ closure Z := hcl (hWU hx)
      have hnon : (W ∩ Z).Nonempty := (mem_closure_iff_nhds.mp hxn) W (hWo.mem_nhds hx)
      refine ⟨W ∩ Z,hWo.inter hZo,hnon,fun y hy => hWV hy.1,?_⟩
      intro a ha y hy
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hy.2.2
      · exact hW a ha y hy.1
  obtain ⟨W,hWo,hWn,hWV,hW⟩ := H Finset.univ
  obtain ⟨x,hx⟩ := hWn
  exact ⟨x,hWV hx,fun i => hW i (Finset.mem_univ i) x hx⟩

/-- The actual common domain of radii for all the smaller matrices. -/
def positiveRadii (L : ℕ) : Set (Fin L → ℝ) := {x | ∀ i, 0 < x i}

theorem positiveRadii_open (L : ℕ) : IsOpen (positiveRadii L) := by
  have E : positiveRadii L = ⋂ i : Fin L, {x | 0 < x i} := by
    ext x
    simp [positiveRadii]
  rw [E]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_lt continuous_const (continuous_apply i)

theorem positiveRadii_convex (L : ℕ) : Convex ℝ (positiveRadii L) := by
  intro x hx y hy a b ha hb hab
  intro i
  change 0 < a * x i + b * y i
  exact strict_positive_combo ha hb hab (hx i) (hy i)

theorem smaller_determinants_simultaneously_nonzero {I : Type*} [Fintype I] {L : ℕ}
    (A : I → (Fin L → ℝ) → ℂ)
    (ha : ∀ i, AnalyticOnNhd ℝ (A i) (positiveRadii L))
    (hnz : ∀ i, ∃ x ∈ positiveRadii L, A i x ≠ 0) :
    ∃ x ∈ positiveRadii L, ∀ i, A i x ≠ 0 := by
  exact finite_analytic_nonzero_selection (positiveRadii_open L)
    (positiveRadii_convex L).isPreconnected A ha hnz
    (positiveRadii_open L) Subset.rfl ⟨fun _ => 1,fun _ => by norm_num⟩

section SingleRay

/-- The literal ordered chamber inside the open parameter cube. -/
def rayChamber (k : ℕ) : Set (Fin k → ℝ) :=
  unitChamber (fun i j : Fin k => i < j)

theorem rayChamber_open (k : ℕ) : IsOpen (rayChamber k) := by
  classical
  have E : rayChamber k =
      (⋂ i : Fin k, (fun t : Fin k → ℝ => t i) ⁻¹' Ioo (0:ℝ) 1) ∩
      (⋂ i : Fin k, ⋂ j : Fin k, if i<j then {t | t i < t j} else univ) := by
    ext t
    simp only [rayChamber,unitChamber,mem_setOf_eq,mem_inter_iff,mem_iInter,mem_preimage]
    constructor
    · rintro ⟨h,hord⟩
      exact ⟨h,fun i j => by by_cases hij : i<j; simpa [hij] using hord i j hij; simp [hij]⟩
    · rintro ⟨h,hord⟩
      exact ⟨h,fun i j hij => by simpa [hij] using hord i j⟩
  rw [E]
  apply IsOpen.inter
  · exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
  · apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    split_ifs
    · exact isOpen_lt (continuous_apply i) (continuous_apply j)
    · exact isOpen_univ

/-- A product of disjoint ordered intervals contained in the chamber,
    giving a constructive positive-measure subset even at k=0. -/
def orderedBoxIntervals (k : ℕ) (i : Fin k) : Set ℝ :=
  Ioo (((i.val:ℝ)+1)/(k+2)) (((i.val:ℝ)+2)/(k+2))

def orderedBox (k : ℕ) : Set (Fin k → ℝ) :=
  Set.pi univ (orderedBoxIntervals k)

theorem orderedBoxIntervals_subset (k : ℕ) (i : Fin k) :
    orderedBoxIntervals k i ⊆ Ioo (0:ℝ) 1 := by
  intro x hx
  have hden : (0:ℝ) < (k:ℝ)+2 := by positivity
  have hi : (i.val:ℝ) < (k:ℝ) := by exact_mod_cast i.isLt
  constructor
  · exact (div_pos (by positivity) hden).trans hx.1
  · apply hx.2.trans
    exact (div_lt_one hden).2 (by linarith)

theorem orderedBox_subset_chamber (k : ℕ) : orderedBox k ⊆ rayChamber k := by
  intro t ht
  have H (i : Fin k) : t i ∈ orderedBoxIntervals k i := ht i (mem_univ i)
  constructor
  · exact fun i => orderedBoxIntervals_subset k i (H i)
  · intro i j hij
    have hd : (0:ℝ) ≤ (k:ℝ)+2 := by positivity
    have hij' : (i.val:ℝ)+2 ≤ (j.val:ℝ)+1 := by
      have Hn : i.val+1 ≤ j.val := hij
      exact_mod_cast (show i.val+2 ≤ j.val+1 by omega)
    exact (H i).2.trans_le ((div_le_div_of_nonneg_right hij' hd).trans (H j).1.le)

theorem orderedBox_measure_pos (k : ℕ) : 0 < cubeMeasure k (orderedBox k) := by
  unfold cubeMeasure orderedBox
  rw [Measure.pi_pi]
  apply pos_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  rw [Measure.restrict_apply (show MeasurableSet (orderedBoxIntervals k i) from measurableSet_Ioo),
    inter_eq_left.mpr (orderedBoxIntervals_subset k i), orderedBoxIntervals, Real.volume_Ioo]
  apply ne_of_gt
  apply ENNReal.ofReal_pos.mpr
  apply sub_pos.mpr
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

theorem rayChamber_measure_pos (k : ℕ) :
    0 < cubeMeasure k (rayChamber k) :=
  (orderedBox_measure_pos k).trans_le (measure_mono (orderedBox_subset_chamber k))

/-- The appendix groups ordered integration variables by their ray
    assignments. Each same-ray increasing pair is constrained, and
    cross-ray pairs are not ordered. This is a genuine product of
    ordered-simplex chambers in the common cube. -/
def orderedRayChamber {k L : ℕ} (a : Fin k → Fin L) : Set (Fin k → ℝ) :=
  unitChamber (fun i j => a i = a j ∧ i<j)

theorem orderedRayChamber_convex {k L : ℕ} (a : Fin k → Fin L) :
    Convex ℝ (orderedRayChamber a) := unitChamber_convex _

theorem rayChamber_subset_orderedRayChamber {k L : ℕ} (a : Fin k → Fin L) :
    rayChamber k ⊆ orderedRayChamber a :=
  fun _ ht => ⟨ht.1,fun i j h => ht.2 i j h.2⟩

theorem orderedRayChamber_measure_pos {k L : ℕ} (a : Fin k → Fin L) :
    0 < cubeMeasure k (orderedRayChamber a) :=
  (rayChamber_measure_pos k).trans_le (measure_mono (rayChamber_subset_orderedRayChamber a))

/-- Actual positive absolute-value density of the inner integral, with
    the simple pole at the far puncture combined into γ₁−1. -/
def innerDensity (k : ℕ) (γ0 γ1 c : ℝ) (t : Fin k → ℝ) : ℝ :=
  (∏ i, (t i)^γ0 * (1-t i)^(γ1-1)) *
    ∏ ab ∈ innerPairs k, (t ab.2 - t ab.1)^(2*c)

theorem innerDensity_pos (k : ℕ) (γ0 γ1 c : ℝ) {t : Fin k → ℝ}
    (ht : t ∈ rayChamber k) : 0 < innerDensity k γ0 γ1 c t := by
  unfold innerDensity
  apply mul_pos
  · apply Finset.prod_pos
    intro i hi
    exact mul_pos (Real.rpow_pos_of_pos (ht.1 i).1 _)
      (Real.rpow_pos_of_pos (sub_pos.mpr (ht.1 i).2) _)
  · apply Finset.prod_pos
    intro ab hab
    have hlt : ab.1 < ab.2 := (Finset.mem_filter.mp hab).2
    exact Real.rpow_pos_of_pos (sub_pos.mpr (ht.2 _ _ hlt)) _

theorem innerDensity_continuousOn (k : ℕ) (γ0 γ1 c : ℝ) :
    ContinuousOn (innerDensity k γ0 γ1 c) (rayChamber k) := by
  unfold innerDensity
  apply ContinuousOn.mul
  · apply continuousOn_finset_prod
    intro i hi
    apply ContinuousOn.mul
    · apply (continuous_apply i).continuousOn.rpow_const
      exact fun t ht => Or.inl (ht.1 i).1.ne'
    · apply (continuous_const.sub (continuous_apply i)).continuousOn.rpow_const
      exact fun t ht => Or.inl (sub_pos.mpr (ht.1 i).2).ne'
  · apply continuousOn_finset_prod
    intro ab hab
    have hlt : ab.1 < ab.2 := (Finset.mem_filter.mp hab).2
    apply ((continuous_apply ab.2).sub (continuous_apply ab.1)).continuousOn.rpow_const
    exact fun t ht => Or.inl (sub_pos.mpr (ht.2 _ _ hlt)).ne'

theorem innerDensity_majorant (k : ℕ) {γ0 c : ℝ} (hγ0 : 0 ≤ γ0) (hc : 0 ≤ c)
    (γ1 : ℝ) {t : Fin k → ℝ} (ht : t ∈ rayChamber k) :
    innerDensity k γ0 γ1 c t ≤ ∏ i, (t i*(1-t i))^min 0 (γ1-1) := by
  have H (i : Fin k) : (t i)^γ0 * (1-t i)^(γ1-1) ≤
      (t i*(1-t i))^min 0 (γ1-1) := by
    have hx := (ht.1 i).1
    have hx1 := (ht.1 i).2
    have hy := sub_pos.mpr hx1
    have hxy : t i*(1-t i) ≤ 1-t i := mul_le_of_le_one_left hy.le hx1.le
    calc
      _ ≤ (1-t i)^(γ1-1) :=
        mul_le_of_le_one_left (Real.rpow_nonneg hy.le _) (Real.rpow_le_one hx.le hx1.le hγ0)
      _ ≤ (1-t i)^min 0 (γ1-1) :=
        Real.rpow_le_rpow_of_exponent_ge hy (by linarith) (min_le_right _ _)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_nonpos (mul_pos hx hy) hxy (min_le_left _ _)
  have HP : (∏ i, (t i)^γ0 * (1-t i)^(γ1-1)) ≤
      ∏ i, (t i*(1-t i))^min 0 (γ1-1) := by
    apply Finset.prod_le_prod
    · intro i hi
      exact mul_nonneg (Real.rpow_nonneg (ht.1 i).1.le _)
        (Real.rpow_nonneg (sub_pos.mpr (ht.1 i).2).le _)
    · exact fun i hi => H i
  have HQ : (∏ ab ∈ innerPairs k, (t ab.2 - t ab.1)^(2*c)) ≤ 1 := by
    apply Finset.prod_le_one
    · intro ab hab
      exact Real.rpow_nonneg (sub_pos.mpr (ht.2 _ _ ((Finset.mem_filter.mp hab).2))).le _
    · intro ab hab
      exact Real.rpow_le_one (sub_pos.mpr (ht.2 _ _ ((Finset.mem_filter.mp hab).2))).le
        (by linarith [(ht.1 ab.1).1,(ht.1 ab.2).2]) (by linarith)
  unfold innerDensity
  exact (mul_le_of_le_one_right (Finset.prod_nonneg (fun i hi =>
    mul_nonneg (Real.rpow_nonneg (ht.1 i).1.le _) (Real.rpow_nonneg (sub_pos.mpr (ht.1 i).2).le _)))
    HQ).trans HP

theorem innerDensity_integrable (k : ℕ) {γ0 γ1 c : ℝ}
    (hγ0 : 0 ≤ γ0) (hγ1 : 0 < γ1) (hc : 0 ≤ c) :
    IntegrableOn (innerDensity k γ0 γ1 c) (rayChamber k) (cubeMeasure k) := by
  have H := endpoint_product_chamber_integrable (n:=k) (fun _ => γ1) (fun _ => hγ1) (rayChamber k)
  refine H.mono' ((innerDensity_continuousOn k γ0 γ1 c).aestronglyMeasurable
    (rayChamber_open k).measurableSet) ?_
  filter_upwards [ae_restrict_mem (μ:=cubeMeasure k) (rayChamber_open k).measurableSet] with t ht
  rw [Real.norm_of_nonneg (innerDensity_pos k γ0 γ1 c ht).le]
  exact innerDensity_majorant k hγ0 hc γ1 ht

/-- Genuine positive integral: the density is positive throughout the
    chamber and that chamber has positive measure. -/
theorem innerDensity_integral_pos (k : ℕ) {γ0 γ1 c : ℝ}
    (hγ0 : 0 ≤ γ0) (hγ1 : 0 < γ1) (hc : 0 ≤ c) :
    0 < ∫ t in rayChamber k, innerDensity k γ0 γ1 c t ∂(cubeMeasure k) := by
  have hInt := innerDensity_integrable k hγ0 hγ1 hc
  have hNonneg : 0 ≤ᵐ[(cubeMeasure k).restrict (rayChamber k)] innerDensity k γ0 γ1 c := by
    filter_upwards [ae_restrict_mem (μ:=cubeMeasure k) (rayChamber_open k).measurableSet] with t ht
    exact (innerDensity_pos k γ0 γ1 c ht).le
  apply (integral_pos_iff_support_of_nonneg_ae hNonneg hInt).mpr
  have hb : rayChamber k ⊆ Function.support (innerDensity k γ0 γ1 c) :=
    fun t ht => (innerDensity_pos k γ0 γ1 c ht).ne'
  have hpos := rayChamber_measure_pos k
  have hpos' : 0 < ((cubeMeasure k).restrict (rayChamber k)) (rayChamber k) := by
    simpa [Measure.restrict_apply (rayChamber_open k).measurableSet] using hpos
  exact hpos'.trans_le (measure_mono hb)

/-- A literal direction on the unit ray and a chosen logarithm of
    a positive radius on that direction. -/
def rayDirection (θ : ℝ) : ℂ := Complex.exp ((θ:ℂ)*Complex.I)
def rayLog (θ r : ℝ) : ℂ := (Real.log r:ℂ)+(θ:ℂ)*Complex.I
def rayPowerPhase (θ γ : ℝ) : ℂ := Complex.exp ((γ:ℂ)*((θ:ℂ)*Complex.I))

theorem rayLog_exp (θ r : ℝ) (hr : 0 < r) :
    Complex.exp (rayLog θ r) = (r:ℂ)*rayDirection θ := by
  rw [rayLog, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr, rayDirection]

theorem rayDirection_pi (θ : ℝ) : rayDirection (θ+Real.pi) = -rayDirection θ := by
  unfold rayDirection
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- The logarithm chosen for the negative difference at the far
    puncture really exponentiates to the actual complex difference. -/
theorem rayLog_far_exp (θ t : ℝ) (ht : t < 1) :
    Complex.exp (rayLog (θ+Real.pi) (1-t)) =
      ((t-1:ℝ):ℂ)*rayDirection θ := by
  rw [rayLog_exp _ _ (sub_pos.mpr ht), rayDirection_pi]
  push_cast
  ring

theorem rayPower_factor (θ γ r : ℝ) (hr : 0 < r) :
    Complex.exp ((γ:ℂ)*rayLog θ r) = (r^γ:ℝ)*rayPowerPhase θ γ :=
  log_branch_scale r γ hr ((θ:ℂ)*Complex.I)

theorem rayPower_product {I : Type*} (s : Finset I) (θ γ : ℝ)
    (r : I → ℝ) (hr : ∀ i ∈ s, 0 < r i) :
    (∏ i ∈ s, Complex.exp ((γ:ℂ)*rayLog θ (r i))) =
      ((∏ i ∈ s, (r i)^γ : ℝ):ℂ)*(rayPowerPhase θ γ)^s.card := by
  calc
    _ = ∏ i ∈ s, ((r i)^γ:ℝ)*rayPowerPhase θ γ := by
      apply Finset.prod_congr rfl
      intro i hi
      exact rayPower_factor θ γ (r i) (hr i hi)
    _ = _ := by rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, Finset.prod_const]

theorem farPole_factor (θ t : ℝ) :
    (((t-1:ℝ):ℂ)*rayDirection θ)⁻¹ =
      ((1-t)⁻¹:ℝ)*(-(rayDirection θ)⁻¹) := by
  push_cast
  rw [mul_inv_rev, show (t:ℂ)-1 = -(1-(t:ℂ)) by ring, inv_neg]
  ring

/-- Fixed nonzero complex factor of the inner ordered-ray integrand.
The path differential, two endpoint powers, inner pair powers and
simple poles each contribute their literal phase. -/
def singleRayPhase (k : ℕ) (θ γ0 γ1 c : ℝ) : ℂ :=
  rayDirection θ^k *
    rayPowerPhase θ γ0^k * rayPowerPhase (θ+Real.pi) γ1^k *
    rayPowerPhase θ (2*c)^(innerPairs k).card *
    (-(rayDirection θ)⁻¹)^k

theorem singleRayPhase_ne_zero (k : ℕ) (θ γ0 γ1 c : ℝ) :
    singleRayPhase k θ γ0 γ1 c ≠ 0 := by
  simp [singleRayPhase, rayDirection, rayPowerPhase, Complex.exp_ne_zero]

/-- The inner factor in the actual R3 collapse formula, with all k
    marked labels at the shrinking endpoint and the unit-ray
    logarithms. We include the literal path differentials. -/
def singleRayIntegrand (k : ℕ) (θ γ0 γ1 c : ℝ) (t : Fin k → ℝ) : ℂ :=
  rayDirection θ^k *
    normalizedInnerBlock k γ0 γ1 c
      (fun i => rayLog θ (t i))
      (fun i => rayLog (θ+Real.pi) (1-t i))
      (fun ab => rayLog θ (t ab.2-t ab.1))
      Finset.univ (fun i => ((t i-1:ℝ):ℂ)*rayDirection θ) 1

/-- Real-density separation of the two endpoint powers and the far
    endpoint reciprocal. -/
theorem innerDensity_factor (k : ℕ) (γ0 γ1 c : ℝ) {t : Fin k → ℝ}
    (ht : t ∈ rayChamber k) :
    innerDensity k γ0 γ1 c t =
      (∏ i, (t i)^γ0)*(∏ i, (1-t i)^γ1)*
        (∏ ab ∈ innerPairs k, (t ab.2-t ab.1)^(2*c))*(∏ i, (1-t i)⁻¹) := by
  have H : (∏ i, (t i)^γ0 * (1-t i)^(γ1-1)) =
      ((∏ i, (t i)^γ0)*(∏ i, (1-t i)^γ1))*(∏ i, (1-t i)⁻¹) := by
    calc
      _ = ∏ i : Fin k, ((t i)^γ0*(1-t i)^γ1)*(1-t i)⁻¹ := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [Real.rpow_sub_one (sub_pos.mpr (ht.1 i).2).ne', div_eq_mul_inv, mul_assoc]
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  rw [innerDensity,H]
  ring

/-- On the entire ordered chamber, the literal inner-integrand complex
    product is a fixed nonzero phase times the positive real density. -/
theorem singleRayIntegrand_factor (k : ℕ) (θ γ0 γ1 c : ℝ) {t : Fin k → ℝ}
    (ht : t ∈ rayChamber k) :
    singleRayIntegrand k θ γ0 γ1 c t =
      singleRayPhase k θ γ0 γ1 c * (innerDensity k γ0 γ1 c t:ℂ) := by
  have H0 := rayPower_product (Finset.univ : Finset (Fin k)) θ γ0
    (fun i => t i) (fun i _ => (ht.1 i).1)
  have H1 := rayPower_product (Finset.univ : Finset (Fin k)) (θ+Real.pi) γ1
    (fun i => 1-t i) (fun i _ => sub_pos.mpr (ht.1 i).2)
  have HP := rayPower_product (innerPairs k) θ (2*c)
    (fun ab => t ab.2-t ab.1)
    (fun ab hab => sub_pos.mpr (ht.2 _ _ (Finset.mem_filter.mp hab).2))
  simp only [Finset.card_univ, Fintype.card_fin] at H0 H1
  unfold singleRayIntegrand normalizedInnerBlock
  rw [H0,H1,HP]
  simp_rw [farPole_factor θ]
  rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
  rw [innerDensity_factor k γ0 γ1 c ht]
  unfold singleRayPhase
  push_cast
  ring

/-- The literal normalized inner integral cannot be zero, since its
    strictly positive integral of absolute density is multiplied by
    one fixed nonzero complex phase. -/
theorem singleRayIntegral_nonzero (k : ℕ) (θ : ℝ) {γ0 γ1 c : ℝ}
    (hγ0 : 0 ≤ γ0) (hγ1 : 0 < γ1) (hc : 0 ≤ c) :
    (∫ t in rayChamber k, singleRayIntegrand k θ γ0 γ1 c t ∂(cubeMeasure k)) ≠ 0 := by
  have H : (∫ t in rayChamber k, singleRayIntegrand k θ γ0 γ1 c t ∂(cubeMeasure k)) =
      singleRayPhase k θ γ0 γ1 c *
        Complex.ofReal (∫ t in rayChamber k, innerDensity k γ0 γ1 c t ∂(cubeMeasure k)) := by
    calc
      _ = ∫ t in rayChamber k, singleRayPhase k θ γ0 γ1 c *
          (innerDensity k γ0 γ1 c t:ℂ) ∂(cubeMeasure k) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ:=cubeMeasure k)
          (rayChamber_open k).measurableSet] with t ht
        exact singleRayIntegrand_factor k θ γ0 γ1 c ht
      _ = _ := by rw [integral_const_mul, integral_complex_ofReal]
  rw [H]
  exact mul_ne_zero (singleRayPhase_ne_zero k θ γ0 γ1 c)
    (Complex.ofReal_ne_zero.mpr (innerDensity_integral_pos k hγ0 hγ1 hc).ne')

/-- All chosen logarithms may be arbitrary continuous lifts of the
    actual puncture and inner-pair differences on the ordered chamber. -/
structure RayBranchSheet (k : ℕ) (θ : ℝ) where
  log0 : (Fin k → ℝ) → Fin k → ℂ
  log1 : (Fin k → ℝ) → Fin k → ℂ
  logPair : (Fin k → ℝ) → (Fin k × Fin k) → ℂ
  cont0 : ∀ i, ContinuousOn (fun t => log0 t i) (rayChamber k)
  cont1 : ∀ i, ContinuousOn (fun t => log1 t i) (rayChamber k)
  contPair : ∀ ab ∈ innerPairs k, ContinuousOn (fun t => logPair t ab) (rayChamber k)
  exp0 : ∀ i t, t ∈ rayChamber k →
    Complex.exp (log0 t i) = (t i:ℂ)*rayDirection θ
  exp1 : ∀ i t, t ∈ rayChamber k →
    Complex.exp (log1 t i) = ((t i-1:ℝ):ℂ)*rayDirection θ
  expPair : ∀ ab ∈ innerPairs k, ∀ t, t ∈ rayChamber k →
    Complex.exp (logPair t ab) = ((t ab.2-t ab.1:ℝ):ℂ)*rayDirection θ

/-- The actual normalized inner block with any legitimate log sheet. -/
def branchInnerIntegrand (k : ℕ) (θ γ0 γ1 c : ℝ)
    (L : RayBranchSheet k θ) (t : Fin k → ℝ) : ℂ :=
  rayDirection θ^k * normalizedInnerBlock k γ0 γ1 c
    (L.log0 t) (L.log1 t) (L.logPair t)
    Finset.univ (fun i => ((t i-1:ℝ):ℂ)*rayDirection θ) 1

theorem rayLog_continuousOn {k : ℕ} (θ : ℝ) (r : (Fin k → ℝ) → ℝ)
    (hr : ContinuousOn r (rayChamber k)) (hp : ∀ t ∈ rayChamber k, 0 < r t) :
    ContinuousOn (fun t => rayLog θ (r t)) (rayChamber k) := by
  unfold rayLog
  exact (Complex.continuous_ofReal.comp_continuousOn
    (hr.log (fun t ht => (hp t ht).ne'))).add continuousOn_const

/-- The relative multiplier between two continuous logarithm sheets
    is constant on the entire convex ordered chamber. -/
theorem log_sheet_phase_factor {k : ℕ} (γ : ℝ)
    (L M : (Fin k → ℝ) → ℂ)
    (hL : ContinuousOn L (rayChamber k)) (hM : ContinuousOn M (rayChamber k))
    (he : ∀ t ∈ rayChamber k, Complex.exp (L t) = Complex.exp (M t))
    {u v : Fin k → ℝ} (hu : u ∈ rayChamber k) (hv : v ∈ rayChamber k) :
    Complex.exp ((γ:ℂ)*L v) =
      Complex.exp ((γ:ℂ)*(L u-M u))*Complex.exp ((γ:ℂ)*M v) := by
  have H := log_branch_difference_convex (unitChamber_convex (fun i j : Fin k => i<j))
    L M hL hM he hu hv
  have E : L v = (L u-M u)+M v := by
    linear_combination -H
  rw [E,mul_add,Complex.exp_add]

/-- All branch choices give one fixed nonzero multiplier of the
    canonical inner integrand. This is a consequence of convex-chamber
    log-lift constancy, not a branch-independence assumption. -/
theorem branchInnerIntegrand_factor (k : ℕ) (θ γ0 γ1 c : ℝ)
    (L : RayBranchSheet k θ) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ t ∈ rayChamber k,
      branchInnerIntegrand k θ γ0 γ1 c L t =
        C*singleRayIntegrand k θ γ0 γ1 c t := by
  have hn : (rayChamber k).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have H := rayChamber_measure_pos k
    rw [h,measure_empty] at H
    exact (lt_irrefl 0) H
  obtain ⟨u,hu⟩ := hn
  let C0 (i : Fin k) : ℂ :=
    Complex.exp ((γ0:ℂ)*(L.log0 u i-rayLog θ (u i)))
  let C1 (i : Fin k) : ℂ :=
    Complex.exp ((γ1:ℂ)*(L.log1 u i-rayLog (θ+Real.pi) (1-u i)))
  let CP (ab : Fin k × Fin k) : ℂ :=
    Complex.exp (((2*c:ℝ):ℂ)*(L.logPair u ab-rayLog θ (u ab.2-u ab.1)))
  refine ⟨(∏ i,C0 i)*(∏ i,C1 i)*(∏ ab ∈ innerPairs k,CP ab),?_,?_⟩
  · simp [C0,C1,CP,Finset.prod_ne_zero_iff,Complex.exp_ne_zero]
  · intro t ht
    have H0 (i : Fin k) :
        Complex.exp ((γ0:ℂ)*L.log0 t i) =
          C0 i * Complex.exp ((γ0:ℂ)*rayLog θ (t i)) := by
      apply log_sheet_phase_factor γ0 (fun t => L.log0 t i) (fun t => rayLog θ (t i))
        (L.cont0 i) (rayLog_continuousOn θ _ (continuous_apply i).continuousOn
          (fun t ht => (ht.1 i).1)) _ hu ht
      intro v hv
      rw [L.exp0 i v hv,rayLog_exp _ _ (hv.1 i).1]
    have H1 (i : Fin k) :
        Complex.exp ((γ1:ℂ)*L.log1 t i) =
          C1 i * Complex.exp ((γ1:ℂ)*rayLog (θ+Real.pi) (1-t i)) := by
      apply log_sheet_phase_factor γ1 (fun t => L.log1 t i)
        (fun t => rayLog (θ+Real.pi) (1-t i)) (L.cont1 i)
        (rayLog_continuousOn _ _ (continuous_const.sub (continuous_apply i)).continuousOn
          (fun t ht => sub_pos.mpr (ht.1 i).2)) _ hu ht
      intro v hv
      rw [L.exp1 i v hv,rayLog_far_exp _ _ (hv.1 i).2]
    have HP (ab : Fin k × Fin k) (hab : ab ∈ innerPairs k) :
        Complex.exp (((2*c:ℝ):ℂ)*L.logPair t ab) =
          CP ab*Complex.exp (((2*c:ℝ):ℂ)*rayLog θ (t ab.2-t ab.1)) := by
      have hj : ab.1 < ab.2 := (Finset.mem_filter.mp hab).2
      apply log_sheet_phase_factor (2*c) (fun t => L.logPair t ab)
        (fun t => rayLog θ (t ab.2-t ab.1)) (L.contPair ab hab)
        (rayLog_continuousOn _ _ ((continuous_apply ab.2).sub (continuous_apply ab.1)).continuousOn
          (fun t ht => sub_pos.mpr (ht.2 _ _ hj))) _ hu ht
      intro v hv
      rw [L.expPair ab hab v hv,rayLog_exp _ _ (sub_pos.mpr (hv.2 _ _ hj))]
    unfold branchInnerIntegrand singleRayIntegrand normalizedInnerBlock
    simp_rw [H0,H1]
    have Hpair : (∏ ab ∈ innerPairs k, Complex.exp (((2*c:ℝ):ℂ)*L.logPair t ab)) =
        ∏ ab ∈ innerPairs k, CP ab *
          Complex.exp (((2*c:ℝ):ℂ)*rayLog θ (t ab.2-t ab.1)) :=
      Finset.prod_congr rfl HP
    rw [Hpair]
    simp only [Finset.prod_mul_distrib]
    ring

/-- Nonvanishing for every continuous branch sheet on the actual
    single-ray ordered chamber. -/
theorem branchInnerIntegral_nonzero (k : ℕ) (θ : ℝ) {γ0 γ1 c : ℝ}
    (hγ0 : 0 ≤ γ0) (hγ1 : 0 < γ1) (hc : 0 ≤ c)
    (L : RayBranchSheet k θ) :
    (∫ t in rayChamber k, branchInnerIntegrand k θ γ0 γ1 c L t ∂(cubeMeasure k)) ≠ 0 := by
  obtain ⟨C,hC,H⟩ := branchInnerIntegrand_factor k θ γ0 γ1 c L
  have E : (∫ t in rayChamber k, branchInnerIntegrand k θ γ0 γ1 c L t ∂(cubeMeasure k)) =
      C*(∫ t in rayChamber k, singleRayIntegrand k θ γ0 γ1 c t ∂(cubeMeasure k)) := by
    calc
      _ = ∫ t in rayChamber k, C*singleRayIntegrand k θ γ0 γ1 c t ∂(cubeMeasure k) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ:=cubeMeasure k)
          (rayChamber_open k).measurableSet] with t ht
        exact H t ht
      _ = _ := integral_const_mul _ _
  rw [E]
  exact mul_ne_zero hC (singleRayIntegral_nonzero k θ hγ0 hγ1 hc)

end SingleRay
section PeriodMatrix

open AVCheck.Uniqueness

local instance compositionDecidableEq (L s : ℕ) : DecidableEq (Composition L s) := Classical.decEq _

/-- The actual first occupancy (number on the shrinking ray) of a valid
composition. Its tail indexes the reduced problem. -/
def headGrade {L s : ℕ} (a : Composition (L+1) s) : ℕ :=
  a.val.headD 0

theorem composition_head_tail {L s : ℕ} (a : Composition (L+1) s) :
    headGrade a :: a.val.tail = a.val := by
  cases h : a.val with
  | nil =>
    have H := a.property.1
    rw [h] at H
    simp at H
  | cons b l => simp [headGrade,h]

theorem headGrade_le {L s : ℕ} (a : Composition (L+1) s) :
    headGrade a ≤ s := by
  have H := congrArg List.sum (composition_head_tail a)
  simp only [List.sum_cons] at H
  rw [a.property.2] at H
  omega

/-- Deleting the first occupancy identifies the actual grade-k fiber
    with the indexing set of the smaller period matrix. -/
def tailCompositionEquiv (L s k : ℕ) (hk : k ≤ s) :
    {a : Composition (L+1) s // headGrade a = k} ≃ Composition L (s-k) where
  toFun a := ⟨a.val.val.tail,by
    have Hl := congrArg List.length (composition_head_tail a.val)
    have Hs := congrArg List.sum (composition_head_tail a.val)
    simp only [List.length_cons,List.sum_cons] at Hl Hs
    rw [a.val.property.1] at Hl
    rw [a.val.property.2,a.property] at Hs
    exact ⟨by omega,by omega⟩⟩
  invFun b := ⟨⟨k :: b.val,by
    constructor
    · simp [b.property.1]
    · simp only [List.sum_cons,b.property.2]
      omega⟩,rfl⟩
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    change k::a.val.val.tail = a.val.val
    calc
      _ = headGrade a.val :: a.val.val.tail :=
        congrArg (fun h => h :: a.val.val.tail) a.property.symm
      _ = _ := composition_head_tail a.val
  right_inv b := by
    apply Subtype.ext
    rfl

/-- Nonsingular matrices have no nonzero kernel vector, proved here
    using the actual matrix inverse on the coefficient vector. -/
theorem matrix_kernel_eq_zero {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hdet : A.det ≠ 0) (v : I → ℂ)
    (hz : A *ᵥ v = 0) : v = 0 := by
  have E := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet)
  have H := congrArg (fun B : Matrix I I ℂ => B *ᵥ v) E
  change (A⁻¹ * A) *ᵥ v = 1 *ᵥ v at H
  rw [← Matrix.mulVec_mulVec,hz,Matrix.mulVec_zero,Matrix.one_mulVec] at H
  exact H.symm

/-- Actual submatrix indexed by a fixed block grade. -/
def gradeBlock {I : Type*} (B : Matrix I I ℂ) (grade : I → ℕ) (k : ℕ) :
    Matrix {i : I // grade i = k} {i : I // grade i = k} ℂ :=
  Matrix.of fun i j => B i.val j.val

/-- A block triangular matrix with nonsingular diagonal blocks has
    nonzero determinant. The grade-local vector of the R1 triangular
    argument is explicitly restricted to the actual subtype matrix. -/
theorem block_triangular_det_ne_zero {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℂ) (grade : I → ℕ)
    (htri : ∀ i j, grade i < grade j → B i j = 0)
    (hblocks : ∀ k, (gradeBlock B grade k).det ≠ 0) :
    B.det ≠ 0 := by
  classical
  intro hz
  have hker : LinearMap.ker (Matrix.toLin' B) ≠ ⊥ := ne_of_gt
    (LinearMap.bot_lt_ker_of_det_eq_zero (by simpa only [LinearMap.det_toLin'] using hz))
  obtain ⟨x,hxx,hxz⟩ := (Submodule.ne_bot_iff _).mp hker
  rw [LinearMap.mem_ker] at hxx
  have hrows : ∀ i, ∑ j, B i j * x j = 0 := fun i => congrFun hxx i
  have hx0 := triangular_injective B grade htri
    (fun k y hy hrow => by
      let v : {i : I // grade i = k} → ℂ := fun i => y i.val
      have H : gradeBlock B grade k *ᵥ v = 0 := by
        funext i
        change (∑ j : {j : I // grade j = k}, B i.val j.val * y j.val) = 0
        have Hs := Fintype.sum_subtype_add_sum_subtype (fun j : I => grade j=k)
          (fun j => B i.val j*y j)
        have Hz : (∑ j : {j : I // ¬ grade j=k}, B i.val j.val*y j.val) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          rw [hy j.val j.property,mul_zero]
        rw [Hz,add_zero,hrow i.val i.property] at Hs
        exact Hs
      have Hv := matrix_kernel_eq_zero (gradeBlock B grade k) (hblocks k) v H
      intro j
      by_cases hj : grade j=k
      · exact congrFun Hv ⟨j,hj⟩
      · exact hy j hj) x hrows
  exact hxz (funext hx0)

/-- A diagonal block copied from a smaller matrix via an actual index
    equivalence and multiplied by nonzero column scalars is nonsingular. -/
theorem reindexed_scaled_det_ne_zero {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I ℂ) (B : Matrix J J ℂ) (e : I ≃ J) (c : I → ℂ)
    (hB : B.det ≠ 0) (hc : ∀ i, c i ≠ 0)
    (h : ∀ i j, A i j = B (e i) (e j) * c j) : A.det ≠ 0 := by
  have E : A = Matrix.reindex e.symm e.symm B * Matrix.diagonal c := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.reindex_apply]
    simpa using h i j
  rw [E,Matrix.det_mul,Matrix.det_reindex_self,Matrix.det_diagonal]
  exact mul_ne_zero hB (Finset.prod_ne_zero_iff.mpr (fun i hi => hc i))

/-- The concrete reduced matrices are indexed by weak compositions
    on the remaining rays; their nonzero determinants can be selected
    at common radii and then control all diagonal blocks. -/
theorem choose_nonsingular_limiting_period_matrix (L s : ℕ)
    (smaller : ∀ k : Fin (s+1), (Fin L → ℝ) →
      Matrix (Composition L (s-k.val)) (Composition L (s-k.val)) ℂ)
    (ha : ∀ k, AnalyticOnNhd ℝ (fun r => (smaller k r).det) (positiveRadii L))
    (hnz : ∀ k, ∃ r ∈ positiveRadii L, (smaller k r).det ≠ 0)
    (B : (Fin L → ℝ) → Matrix (Composition (L+1) s) (Composition (L+1) s) ℂ)
    (scale : (Fin L → ℝ) → Composition (L+1) s → ℂ)
    (hscale : ∀ r ∈ positiveRadii L, ∀ a, scale r a ≠ 0)
    (htri : ∀ r ∈ positiveRadii L, ∀ a b, headGrade a < headGrade b → B r a b = 0)
    (hdiag : ∀ r ∈ positiveRadii L, ∀ (k : Fin (s+1))
      (a b : {a : Composition (L+1) s // headGrade a = k.val}),
      B r a.val b.val =
        smaller k r (tailCompositionEquiv L s k.val (by omega) a)
          (tailCompositionEquiv L s k.val (by omega) b) * scale r b.val) :
    ∃ r ∈ positiveRadii L, (B r).det ≠ 0 := by
  classical
  obtain ⟨r,hr,hdet⟩ := smaller_determinants_simultaneously_nonzero
    (fun k r => (smaller k r).det) ha hnz
  refine ⟨r,hr,block_triangular_det_ne_zero (B r) headGrade (htri r hr) ?_⟩
  intro k
  by_cases hk : k ≤ s
  · let K : Fin (s+1) := ⟨k,by omega⟩
    apply reindexed_scaled_det_ne_zero _ (smaller K r)
      (tailCompositionEquiv L s k hk) (fun a => scale r a.val) (hdet K)
      (fun a => hscale r hr a.val)
    intro a b
    exact hdiag r hr K a b
  · haveI : IsEmpty {i : Composition (L+1) s // headGrade i = k} := ⟨fun a =>
      hk (a.property ▸ headGrade_le a.val)⟩
    simp [gradeBlock]

/-- Entrywise convergence to a nonsingular matrix guarantees a
    nonsingular finite matrix, without assuming determinant convergence. -/
theorem eventual_det_ne_zero_of_entrywise_limit {I : Type*}
    [Fintype I] [DecidableEq I]
    (A : ℕ → Matrix I I ℂ) (B : Matrix I I ℂ)
    (hlim : ∀ i j, Tendsto (fun m => A m i j) atTop (𝓝 (B i j)))
    (hdet : B.det ≠ 0) : ∀ᶠ m in atTop, (A m).det ≠ 0 := by
  have hlim' : Tendsto A atTop (𝓝 B) := by
    exact tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (hlim i))
  have hcont : Continuous (fun C : Matrix I I ℂ => C.det) := continuous_id.matrix_det
  have hd := hcont.continuousAt.tendsto.comp hlim'
  exact hd.eventually (isClosed_singleton.isOpen_compl.mem_nhds hdet)

/-- The actual normalization of the shrinking-ray period columns by
    the baseline epsilon exponent. The normalization is invertible
    for every positive epsilon. -/
def normalizedPeriodMatrix {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (eps : ℝ) (exponent : I → ℝ) : Matrix I I ℂ :=
  A * Matrix.diagonal (fun j => ((eps^exponent j:ℝ):ℂ)⁻¹)

theorem normalizedPeriodMatrix_det_ne_zero_iff {I : Type*}
    [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    (eps : ℝ) (he : 0 < eps) (exponent : I → ℝ) :
    (normalizedPeriodMatrix A eps exponent).det ≠ 0 ↔ A.det ≠ 0 := by
  unfold normalizedPeriodMatrix
  rw [Matrix.det_mul,Matrix.det_diagonal]
  constructor
  · intro H h
    exact H (by rw [h,zero_mul])
  · intro H
    apply mul_ne_zero H
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact inv_ne_zero (by exact_mod_cast (Real.rpow_pos_of_pos he (exponent j)).ne')

theorem nonsingular_period_of_normalized_limit {I : Type*}
    [Fintype I] [DecidableEq I] (A : ℕ → Matrix I I ℂ) (B : Matrix I I ℂ)
    (eps : ℕ → ℝ) (he : ∀ m, 0 < eps m) (exponent : I → ℝ)
    (hlim : ∀ i j, Tendsto (fun m => normalizedPeriodMatrix (A m) (eps m) exponent i j)
      atTop (𝓝 (B i j))) (hdet : B.det ≠ 0) :
    ∃ m, (A m).det ≠ 0 := by
  have H := eventual_det_ne_zero_of_entrywise_limit _ B hlim hdet
  obtain ⟨m,hm⟩ := H.exists
  exact ⟨m,(normalizedPeriodMatrix_det_ne_zero_iff (A m) (eps m) (he m) exponent).mp hm⟩

/-- Induction step of the manuscript's collapsing-ray independence
    proof, with actual composition reindexing, actual normalized
    columns, and strictly nonzero inner integrals proved above.

    The remaining analytic inputs are the analyticity/nonidentical-zero
    of the smaller determinants, the row-count vanishing and diagonal
    Fubini readouts of the actual limiting kernel, and entrywise
    convergence of the normalized period matrices. The limiting
    matrix's nonsingularity and the existence of a finite nonsingular
    period matrix are conclusions. -/
theorem recursive_period_independence_step (L s : ℕ)
    (θ : ℝ) {γ0 γ1 c : ℝ} (hγ0 : 0 ≤ γ0) (hγ1 : 0 < γ1) (hc : 0 ≤ c)
    (smaller : ∀ k : Fin (s+1), (Fin L → ℝ) →
      Matrix (Composition L (s-k.val)) (Composition L (s-k.val)) ℂ)
    (ha : ∀ k, AnalyticOnNhd ℝ (fun r => (smaller k r).det) (positiveRadii L))
    (hnz : ∀ k, ∃ r ∈ positiveRadii L, (smaller k r).det ≠ 0)
    (B : (Fin L → ℝ) → Matrix (Composition (L+1) s) (Composition (L+1) s) ℂ)
    (extra : (Fin L → ℝ) → Composition (L+1) s → ℂ)
    (hextra : ∀ r ∈ positiveRadii L, ∀ a, extra r a ≠ 0)
    (sheet : (r : Fin L → ℝ) → (a : Composition (L+1) s) →
      RayBranchSheet (headGrade a) θ)
    (htri : ∀ r ∈ positiveRadii L, ∀ a b, headGrade a < headGrade b → B r a b = 0)
    (hdiag : ∀ r ∈ positiveRadii L, ∀ (k : Fin (s+1))
      (a b : {a : Composition (L+1) s // headGrade a = k.val}),
      B r a.val b.val =
        smaller k r (tailCompositionEquiv L s k.val (by omega) a)
          (tailCompositionEquiv L s k.val (by omega) b) *
        (extra r b.val * (∫ t in rayChamber (headGrade b.val),
          branchInnerIntegrand (headGrade b.val) θ γ0 γ1 c (sheet r b.val) t
          ∂(cubeMeasure (headGrade b.val)))))
    (P : (Fin L → ℝ) → ℕ → Matrix (Composition (L+1) s) (Composition (L+1) s) ℂ)
    (eps : ℕ → ℝ) (he : ∀ m, 0 < eps m)
    (hlim : ∀ r ∈ positiveRadii L, ∀ a b,
      Tendsto (fun m => normalizedPeriodMatrix (P r m) (eps m)
        (fun a => innerScaleExponent (headGrade a) γ0 γ1 c) a b)
        atTop (𝓝 (B r a b))) :
    ∃ r ∈ positiveRadii L, ∃ m, (P r m).det ≠ 0 := by
  let scale (r : Fin L → ℝ) (a : Composition (L+1) s) : ℂ :=
    extra r a * (∫ t in rayChamber (headGrade a),
      branchInnerIntegrand (headGrade a) θ γ0 γ1 c (sheet r a) t
      ∂(cubeMeasure (headGrade a)))
  have Hscale : ∀ r ∈ positiveRadii L, ∀ a, scale r a ≠ 0 := by
    intro r hr a
    exact mul_ne_zero (hextra r hr a)
      (branchInnerIntegral_nonzero (headGrade a) θ hγ0 hγ1 hc (sheet r a))
  obtain ⟨r,hr,hdet⟩ := choose_nonsingular_limiting_period_matrix L s smaller ha hnz
    B scale Hscale htri hdiag
  exact ⟨r,hr,nonsingular_period_of_normalized_limit (P r) (B r) eps he
    (fun a => innerScaleExponent (headGrade a) γ0 γ1 c) (hlim r hr) hdet⟩

end PeriodMatrix

end AVCheck.ActualPeriodIndependence
