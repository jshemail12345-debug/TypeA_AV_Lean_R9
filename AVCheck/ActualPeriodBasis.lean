import AVCheck.ActualPeriodIndependence
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Local analytic dependence of the actual ray integrals

Affine changes of the positive radii admit a common disc of complex
parameters on which every difference ratio stays close to one. A finite
product of the corresponding corrected branch factors, multiplied by the
fixed integrable chamber kernel, is holomorphic under the integral sign.
-/

noncomputable section
open Complex Filter Set MeasureTheory Metric
open scoped Topology BigOperators Real
namespace AVCheck.ActualPeriodBasis
open AVCheck.ActualPeriods AVCheck.ActualContourTransport AVCheck.ActualPeriodIndependence
set_option maxHeartbeats 1000000

theorem ratio_norm_bounds (v : ℂ) (hv : ‖v‖ < 1/2) :
    1/2 ≤ ‖1+v‖ ∧ ‖1+v‖ ≤ 2 := by
  have H := norm_sub_norm_le (1:ℂ) (1+v)
  have H' := norm_add_le (1:ℂ) v
  have E : (1:ℂ)-(1+v) = -v := by ring
  rw [E,norm_neg,norm_one] at H
  rw [norm_one] at H'
  constructor <;> linarith

theorem ratio_factor_bound (g : ℝ) (v : ℂ) (hv : ‖v‖ < 1/2) :
    ‖Complex.exp ((g:ℂ)*Complex.log (1+v))‖ ≤
      max ((1/2:ℝ)^g) (2^g) := by
  have hs : 1+v ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_of_norm_lt_one (by linarith)
  rw [branch_power_norm _ _ (Complex.exp_log (Complex.slitPlane_ne_zero hs)) _]
  obtain ⟨hl,hu⟩ := ratio_norm_bounds v hv
  by_cases h : 0 ≤ g
  · exact (Real.rpow_le_rpow (norm_nonneg _) hu h).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_exponent_nonpos (by norm_num) hl
      (le_of_not_ge h)).trans (le_max_left _ _)

section Kernel
variable {I T : Type*} [Fintype I] [MeasurableSpace T]

/-- Normalized branch expression; all exponents are real, including
the exponent -1 from a labelled simple pole and +1 from the ray tangent. -/
def correction (g : I → ℝ) (u : I → T → ℂ) (z : ℂ) (t : T) : ℂ :=
  Complex.exp (∑ i, ((g i : ℝ) : ℂ)*Complex.log (1+z*u i t))

def localKernel (base : T → ℂ) (g : I → ℝ) (u : I → T → ℂ)
    (z : ℂ) (t : T) : ℂ := base t * correction g u z t

def logDerivative (g : I → ℝ) (u : I → T → ℂ) (z : ℂ) (t : T) : ℂ :=
  ∑ i, ((g i : ℝ) : ℂ)*(u i t/(1+z*u i t))

def localKernelDerivative (base : T → ℂ) (g : I → ℝ) (u : I → T → ℂ)
    (z : ℂ) (t : T) : ℂ := localKernel base g u z t * logDerivative g u z t

def correctionBound (g : I → ℝ) : ℝ :=
  ∏ i, max ((1/2:ℝ)^g i) (2^g i)

theorem correctionBound_nonneg (g : I → ℝ) : 0 ≤ correctionBound g := by
  apply Finset.prod_nonneg
  intro i hi
  exact (Real.rpow_nonneg (by norm_num) _).trans (le_max_right _ _)

theorem correction_norm_bound (g : I → ℝ) (u : I → T → ℂ)
    (z : ℂ) (t : T) (h : ∀ i, ‖z*u i t‖ < 1/2) :
    ‖correction g u z t‖ ≤ correctionBound g := by
  rw [correction,Complex.exp_sum,norm_prod]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    (fun i _ => ratio_factor_bound (g i) (z*u i t) (h i))

theorem localKernel_hasDerivAt (base : T → ℂ) (g : I → ℝ)
    (u : I → T → ℂ) (z : ℂ) (t : T)
    (h : ∀ i, ‖z*u i t‖ < 1/2) :
    HasDerivAt (fun w => localKernel base g u w t)
      (localKernelDerivative base g u z t) z := by
  have H (i : I) : HasDerivAt (fun w : ℂ => (g i : ℂ)*Complex.log (1+w*u i t))
      ((g i : ℂ)*(u i t/(1+z*u i t))) z := by
    have J : HasDerivAt (fun w : ℂ => 1+w*u i t) (u i t) z := by
      simpa using ((hasDerivAt_id z).mul_const (u i t)).const_add (1:ℂ)
    exact (J.clog (Complex.mem_slitPlane_of_norm_lt_one (by linarith [h i]))).const_mul _
  have J := (HasDerivAt.sum (u:=Finset.univ) (fun i _ => H i)).cexp.const_mul (base t)
  simpa [localKernelDerivative,localKernel,correction,logDerivative,mul_assoc] using J

theorem logDerivative_norm_bound (g : I → ℝ) (u : I → T → ℂ)
    (z : ℂ) (t : T) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ i, ‖u i t‖ ≤ M) (h : ∀ i, ‖z*u i t‖ < 1/2) :
    ‖logDerivative g u z t‖ ≤ ∑ i, |g i| *(2*M) := by
  unfold logDerivative
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  obtain ⟨hl,_⟩ := ratio_norm_bounds (z*u i t) (h i)
  apply (div_le_iff₀ (by linarith : 0 < ‖1+z*u i t‖)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hl hM,hu i]

theorem localKernelDerivative_norm_bound (base : T → ℂ) (g : I → ℝ)
    (u : I → T → ℂ) (z : ℂ) (t : T) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ i, ‖u i t‖ ≤ M) (h : ∀ i, ‖z*u i t‖ < 1/2) :
    ‖localKernelDerivative base g u z t‖ ≤
      (correctionBound g * (∑ i, |g i| *(2*M)))*‖base t‖ := by
  rw [localKernelDerivative,localKernel,norm_mul,norm_mul]
  have A := mul_le_mul_of_nonneg_left (correction_norm_bound g u z t h) (norm_nonneg (base t))
  have B := mul_le_mul A (logDerivative_norm_bound g u z t hM hu h)
    (norm_nonneg _) (mul_nonneg (norm_nonneg _) (correctionBound_nonneg g))
  exact B.trans_eq (by ring)

theorem correction_measurable (g : I → ℝ) (u : I → T → ℂ)
    (hu : ∀ i, Measurable (u i)) (z : ℂ) :
    Measurable (correction g u z) := by
  unfold correction
  apply Complex.measurable_exp.comp
  exact Finset.measurable_sum _ (fun i _ =>
    measurable_const.mul (Complex.measurable_log.comp (measurable_const.add (measurable_const.mul (hu i)))))

theorem logDerivative_measurable (g : I → ℝ) (u : I → T → ℂ)
    (hu : ∀ i, Measurable (u i)) (z : ℂ) :
    Measurable (logDerivative g u z) := by
  unfold logDerivative
  exact Finset.measurable_sum _ (fun i _ =>
    measurable_const.mul ((hu i).div (measurable_const.add (measurable_const.mul (hu i)))))

/-- The base integrand can have integrable endpoint poles. Bounded ratio
coefficients, not uniform absolute lower bounds on distances, are sufficient
to differentiate the actual integral and obtain a holomorphic germ. -/
theorem corrected_integral_analytic
    (μ : Measure T) (base : T → ℂ) (hb : Integrable base μ)
    (g : I → ℝ) (u : I → T → ℂ) (hu : ∀ i, Measurable (u i))
    {M R : ℝ} (hM : 0 ≤ M) (hR : 0 < R) (hRM : R*M ≤ 1/2)
    (hbound : ∀ᵐ t ∂μ, ∀ i, ‖u i t‖ ≤ M) :
    AnalyticOnNhd ℂ (fun z => ∫ t, localKernel base g u z t ∂μ)
      (ball 0 R) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro z hz
  rw [mem_ball,dist_zero_right] at hz
  let e := R-‖z‖
  have he : 0 < e := sub_pos.mpr hz
  have hsmall : ∀ w ∈ ball z e, ‖w‖ < R := by
    intro w hw
    rw [mem_ball,dist_eq_norm] at hw
    have H := norm_add_le (w-z) z
    rw [sub_add_cancel] at H
    dsimp [e] at hw
    linarith
  have H (t : T) (Ht : ∀ i, ‖u i t‖ ≤ M) (w : ℂ) (hw : ‖w‖ < R) :
      ∀ i, ‖w*u i t‖ < 1/2 := by
    intro i
    rw [norm_mul]
    by_cases hm : M = 0
    · have E : ‖u i t‖ = 0 := le_antisymm (hm ▸ Ht i) (norm_nonneg _)
      rw [E,mul_zero]
      norm_num
    · exact (mul_le_mul_of_nonneg_left (Ht i) (norm_nonneg _)).trans_lt
        ((mul_lt_mul_of_pos_right hw (lt_of_le_of_ne hM (Ne.symm hm))).trans_le hRM)
  have hi : ∀ w, AEStronglyMeasurable (localKernel base g u w) μ :=
    fun w => hb.aestronglyMeasurable.mul (correction_measurable g u hu w).aestronglyMeasurable
  have hiz : Integrable (localKernel base g u z) μ := by
    refine ((hb.norm.const_mul (correctionBound g))).mono' (hi z) ?_
    filter_upwards [hbound] with t Ht
    rw [localKernel,norm_mul]
    exact (mul_le_mul_of_nonneg_left (correction_norm_bound g u z t (H t Ht z hz))
      (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hid : AEStronglyMeasurable (localKernelDerivative base g u z) μ :=
    (hi z).mul (logDerivative_measurable g u hu z).aestronglyMeasurable
  let C := correctionBound g * ∑ i, |g i| *(2*M)
  have hc : Integrable (fun t => C*‖base t‖) μ := hb.norm.const_mul C
  have hb' : ∀ᵐ t ∂μ, ∀ w ∈ ball z e,
      ‖localKernelDerivative base g u w t‖ ≤ C*‖base t‖ := by
    filter_upwards [hbound] with t Ht w hw
    exact localKernelDerivative_norm_bound base g u w t hM Ht (H t Ht w (hsmall w hw))
  have hd : ∀ᵐ t ∂μ, ∀ w ∈ ball z e,
      HasDerivAt (fun v => localKernel base g u v t) (localKernelDerivative base g u w t) w := by
    filter_upwards [hbound] with t Ht w hw
    exact localKernel_hasDerivAt base g u w t (H t Ht w (hsmall w hw))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le he
    (Filter.Eventually.of_forall hi) hiz hid hb' hc hd).2.differentiableAt.differentiableWithinAt

theorem corrected_integral_real_analyticAt
    (μ : Measure T) (base : T → ℂ) (hb : Integrable base μ)
    (g : I → ℝ) (u : I → T → ℂ) (hu : ∀ i, Measurable (u i))
    {M R : ℝ} (hM : 0 ≤ M) (hR : 0 < R) (hRM : R*M ≤ 1/2)
    (hbound : ∀ᵐ t ∂μ, ∀ i, ‖u i t‖ ≤ M) :
    AnalyticAt ℝ (fun x : ℝ => ∫ t, localKernel base g u (x:ℂ) t ∂μ) 0 := by
  have h := corrected_integral_analytic μ base hb g u hu hM hR hRM hbound
    (0:ℂ) (mem_ball_self hR)
  have h0 : AnalyticAt ℝ (fun z : ℂ => ∫ t, localKernel base g u z t ∂μ)
      (Complex.ofRealCLM 0) := by
    simpa using h.restrictScalars (𝕜:=ℝ)
  have H := h0.comp (Complex.ofRealCLM.analyticAt 0)
  simpa [Function.comp_def] using H

end Kernel

section RayGeometry

/-- Literal differences of points on parameterized straight rays. The
puncture at the common origin is obtained by taking an amount zero. -/
def rayDifference {L : ℕ} (a : Fin L → ℂ) (r : Fin L → ℝ)
    (i j : Fin L) (s t : ℝ) : ℂ :=
  ((r i*s : ℝ) : ℂ)*a i - ((r j*t : ℝ) : ℂ)*a j

theorem rayDifference_nonzero {L : ℕ} (a : Fin L → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a)
    (r : Fin L → ℝ) (hr : ∀ i, 0 < r i) (i j : Fin L)
    {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hd : i = j → s ≠ t) :
    rayDifference a r i j s t ≠ 0 := by
  by_cases h : i = j
  · subst j
    unfold rayDifference
    rw [← sub_mul,← Complex.ofReal_sub]
    apply mul_ne_zero
    · exact_mod_cast (show r i*s-r i*t ≠ 0 by
        intro H
        exact hd rfl (sub_eq_zero.mp ((mul_eq_zero.mp (show r i*(s-t)=0 by linarith)).resolve_left (hr i).ne')))
    · exact norm_ne_zero_iff.mp (by rw [ha]; norm_num)
  · exact norm_pos_iff.mp (ray_distance_pos (a i) (a j) (ha i) (ha j)
      (hinj.ne h) (mul_pos (hr i) hs) (mul_nonneg (hr j).le ht))

theorem rayDifference_norm_same {L : ℕ} (a : Fin L → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (r : Fin L → ℝ) (i : Fin L) (s t : ℝ) :
    ‖rayDifference a r i i s t‖ = |r i| * |s-t| := by
  unfold rayDifference
  rw [← sub_mul,← Complex.ofReal_sub,norm_mul,ha,mul_one,Complex.norm_real,Real.norm_eq_abs]
  rw [show r i*s-r i*t = r i*(s-t) by ring,abs_mul]

/-- The uniform relative estimate follows directly from the earlier
angular-separation bound. For nearly colliding same-ray variables both
differences contain exactly the same small factor s−t. -/
theorem ray_relative_bound {L : ℕ} (a : Fin L → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a)
    (r d : Fin L → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i j : Fin L, ∀ s t : ℝ,
      0 ≤ s → 0 ≤ t →
      ‖rayDifference a d i j s t‖ ≤ M*‖rayDifference a r i j s t‖ := by
  classical
  let b (i : Fin L) := |d i| / r i
  let K (i j : Fin L) := if i = j then b i else
    (max (b i) (b j))/raySeparation (a i) (a j)
  have hb (i : Fin L) : 0 ≤ b i := div_nonneg (abs_nonneg _) (hr i).le
  have hK (i j : Fin L) : 0 ≤ K i j := by
    unfold K
    split
    · exact hb i
    · exact div_nonneg ((hb i).trans (le_max_left _ _))
        (raySeparation_pos (hinj.ne ‹i ≠ j›)).le
  let M := ∑ i, ∑ j, K i j
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hK i j
  refine ⟨M,hM,?_⟩
  intro i j s t hs ht
  have hKM : K i j ≤ M :=
    (Finset.single_le_sum (f:=fun j => K i j) (fun j _ => hK i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f:=fun i => ∑ j, K i j)
        (fun i _ => Finset.sum_nonneg fun j _ => hK i j) (Finset.mem_univ i))
  apply le_trans _ (mul_le_mul_of_nonneg_right hKM (norm_nonneg _))
  by_cases h : i = j
  · subst j
    rw [rayDifference_norm_same a ha,rayDifference_norm_same a ha,abs_of_pos (hr i)]
    unfold K b
    rw [if_pos rfl,← mul_assoc,div_mul_cancel₀ _ (hr i).ne']
  · have H := norm_sub_le (((d i*s:ℝ):ℂ)*a i) (((d j*t:ℝ):ℂ)*a j)
    simp only [norm_mul,ha,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg hs,abs_of_nonneg ht] at H
    have A : |d i| ≤ max (b i) (b j)*r i := (div_le_iff₀ (hr i)).mp (le_max_left _ _)
    have B : |d j| ≤ max (b i) (b j)*r j := (div_le_iff₀ (hr j)).mp (le_max_right _ _)
    have H' : ‖rayDifference a d i j s t‖ ≤ max (b i) (b j)*(r i*s+r j*t) := by
      unfold rayDifference
      exact H.trans (by nlinarith [mul_le_mul_of_nonneg_right A hs,mul_le_mul_of_nonneg_right B ht])
    have hc := raySeparation_pos (hinj.ne h)
    have hl := ray_separation_bound (a i) (a j) (ha i) (ha j)
      (mul_nonneg (hr i).le hs) (mul_nonneg (hr j).le ht)
    unfold K
    rw [if_neg h,div_mul_eq_mul_div]
    apply H'.trans
    apply (le_div_iff₀ hc).mpr
    have H'' := mul_le_mul_of_nonneg_left hl ((hb i).trans (le_max_left (b i) (b j)))
    unfold rayDifference
    nlinarith

theorem ray_ratio_uniform {L : ℕ} (a : Fin L → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a)
    (r d : Fin L → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i j : Fin L, ∀ s t : ℝ,
      0 ≤ s → 0 ≤ t →
      ‖rayDifference a d i j s t / rayDifference a r i j s t‖ ≤ M := by
  obtain ⟨M,hM,H⟩ := ray_relative_bound a ha hinj r d hr
  refine ⟨M,hM,?_⟩
  intro i j s t hs ht
  by_cases hz : rayDifference a r i j s t = 0
  · simp [hz,hM]
  · rw [norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr hz)).mpr (H i j s t hs ht)

theorem rayDifference_affine {L : ℕ} (a : Fin L → ℂ)
    (r d : Fin L → ℝ) (i j : Fin L) (s t x : ℝ) :
    rayDifference a (fun i => r i+x*d i) i j s t =
       rayDifference a r i j s t + (x:ℂ)*rayDifference a d i j s t := by
  simp only [rayDifference,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_add]
  ring

theorem rayRatio_affine {L : ℕ} (a : Fin L → ℂ)
    (r d : Fin L → ℝ) (i j : Fin L) (s t x : ℝ)
    (hnz : rayDifference a r i j s t ≠ 0) :
    rayDifference a (fun i => r i+x*d i) i j s t =
      rayDifference a r i j s t *
        (1+(x:ℂ)*(rayDifference a d i j s t/rayDifference a r i j s t)) := by
  rw [rayDifference_affine]
  field_simp
  <;> ring

end RayGeometry


section RayLogIntegral

variable {L : ℕ} {I T : Type*} [Fintype I] [MeasurableSpace T]

/-- Every branch of the product can be described by its legitimate
continuous log sheets. The list of exponents includes the negative
integer pole exponents and positive integer tangent exponents. -/
def rayProductKernel (g : I → ℝ) (logs : (Fin L → ℝ) → T → I → ℂ)
    (r : Fin L → ℝ) (t : T) : ℂ :=
  Complex.exp (∑ i, ((g i : ℝ):ℂ)*logs r t i)

def rayProductIntegral (μ : Measure T) (g : I → ℝ)
    (logs : (Fin L → ℝ) → T → I → ℂ) (r : Fin L → ℝ) : ℂ :=
  ∫ t, rayProductKernel g logs r t ∂μ

theorem continuous_radiusLine (r d : Fin L → ℝ) :
    Continuous (fun x : ℝ => fun i => r i+x*d i) := by
  apply continuous_pi
  intro i
  exact continuous_const.add (continuous_id.mul continuous_const)

theorem radiusLine_small_positive (r d : Fin L → ℝ) (hr : r ∈ positiveRadii L) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ ball (0:ℝ) R,
      (fun i => r i+x*d i) ∈ positiveRadii L := by
  have H := (continuous_radiusLine r d).continuousAt (x:=0)
  have h0 : (fun i => r i+(0:ℝ)*d i) ∈ positiveRadii L := by simpa using hr
  have h := H (positiveRadii_open L |>.mem_nhds h0)
  exact Metric.mem_nhds_iff.mp h

theorem ray_log_local_formula
    (a : Fin L → ℂ) (r d : Fin L → ℝ) (i j : Fin L) (s t : ℝ)
    {R : ℝ} (hR : 0 < R) (Lx : ℝ → ℂ)
    (hnz : rayDifference a r i j s t ≠ 0)
    (he : ∀ x ∈ ball (0:ℝ) R,
      Complex.exp (Lx x) = rayDifference a (fun i => r i+x*d i) i j s t)
    (hc : ContinuousOn Lx (ball (0:ℝ) R))
    (hsmall : ∀ x ∈ ball (0:ℝ) R,
      ‖(x:ℂ)*(rayDifference a d i j s t / rayDifference a r i j s t)‖ < 1/2) :
    ∀ x ∈ ball (0:ℝ) R,
      Lx x = Lx 0 + Complex.log
        (1+(x:ℂ)*(rayDifference a d i j s t/rayDifference a r i j s t)) := by
  let u := rayDifference a d i j s t/rayDifference a r i j s t
  let M := fun x : ℝ => Lx 0+Complex.log (1+(x:ℂ)*u)
  have hM : ContinuousOn M (ball (0:ℝ) R) := by
    apply continuousOn_const.add
    apply (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn.clog
    intro x hx
    exact Complex.mem_slitPlane_of_norm_lt_one (by linarith [hsmall x hx])
  have he' : ∀ x ∈ ball (0:ℝ) R, Complex.exp (Lx x) = Complex.exp (M x) := by
    intro x hx
    have hh := Complex.mem_slitPlane_of_norm_lt_one
      (show ‖(x:ℂ)*u‖ < 1 by linarith [hsmall x hx])
    have h0 := he 0 (mem_ball_self hR)
    simp only [zero_mul,add_zero] at h0
    rw [he x hx,show M x = Lx 0+Complex.log (1+(x:ℂ)*u) from rfl,
      Complex.exp_add,Complex.exp_log (Complex.slitPlane_ne_zero hh),h0]
    exact rayRatio_affine a r d i j s t x hnz
  intro x hx
  have H := log_branch_difference_convex (convex_ball (0:ℝ) R) Lx M hc hM he'
    hx (mem_ball_self hR)
  have E : M 0 = Lx 0 := by simp [M]
  rw [E,sub_self,sub_eq_zero] at H
  exact H

theorem rayRatio_measurable (a : Fin L → ℂ) (r d : Fin L → ℝ)
    (i j : Fin L) {s t : T → ℝ} (hs : Measurable s) (ht : Measurable t) :
    Measurable (fun x => rayDifference a d i j (s x) (t x) /
                          rayDifference a r i j (s x) (t x)) := by
  have H (v : Fin L → ℝ) : Measurable (fun x => rayDifference a v i j (s x) (t x)) := by
    unfold rayDifference
    exact ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul hs)).mul
      measurable_const).sub
      ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul ht)).mul measurable_const)
  exact (H d).div (H r)

/-- Actual positive-radius line analyticity of the product integral.
The only assumptions on the logarithms are their defining lift identity
and continuity on the positive-radius domain. Endpoint integrability of
the base follows from the chamber bounds (and is supplied here for
generality, allowing arbitrary products or additional fixed factors). -/
theorem ray_product_integral_line_analytic
    (μ : Measure T) (a : Fin L → ℂ) (ha : ∀ i, ‖a i‖ = 1)
    (hinj : Function.Injective a)
    (r d : Fin L → ℝ) (hr : r ∈ positiveRadii L)
    (g : I → ℝ) (logs : (Fin L → ℝ) → T → I → ℂ)
    (j k : I → Fin L) (s t : I → T → ℝ)
    (hs : ∀ i, Measurable (s i)) (ht : ∀ i, Measurable (t i))
    (hgeom : ∀ᵐ v ∂μ, ∀ i, 0 ≤ s i v ∧ 0 ≤ t i v ∧
      rayDifference a r (j i) (k i) (s i v) (t i v) ≠ 0)
    (hlog : ∀ᵐ v ∂μ, ∀ i, ∀ b ∈ positiveRadii L,
      Complex.exp (logs b v i) =
        rayDifference a b (j i) (k i) (s i v) (t i v))
    (hcont : ∀ᵐ v ∂μ, ∀ i, ContinuousOn (fun b => logs b v i) (positiveRadii L))
    (hbase : Integrable (rayProductKernel g logs r) μ) :
    AnalyticAt ℝ (fun x : ℝ => rayProductIntegral μ g logs (fun i => r i+x*d i)) 0 := by
  obtain ⟨M,hM,hbound⟩ := ray_ratio_uniform a ha hinj r d hr
  obtain ⟨R0,hR0,hpos⟩ := radiusLine_small_positive r d hr
  let R := min R0 (1/(2*(M+1)))
  have hR : 0 < R := lt_min hR0 (by positivity)
  have hR0' : R ≤ R0 := min_le_left _ _
  have hRM : R*M ≤ 1/2 := by
    have H := mul_le_mul_of_nonneg_right (min_le_right R0 (1/(2*(M+1)))) hM
    apply H.trans
    rw [div_mul_eq_mul_div,one_mul]
    exact (div_le_iff₀ (by positivity : 0 < 2*(M+1))).mpr (by nlinarith)
  let u (i : I) (v : T) :=
    rayDifference a d (j i) (k i) (s i v) (t i v) /
      rayDifference a r (j i) (k i) (s i v) (t i v)
  have hu : ∀ i, Measurable (u i) :=
    fun i => rayRatio_measurable a r d (j i) (k i) (hs i) (ht i)
  have Hbound : ∀ᵐ v ∂μ, ∀ i, ‖u i v‖ ≤ M := by
    filter_upwards [hgeom] with v hv i
    exact hbound (j i) (k i) (s i v) (t i v) (hv i).1 (hv i).2.1
  have H := corrected_integral_real_analyticAt μ (rayProductKernel g logs r) hbase
    g u hu hM hR hRM Hbound
  apply H.congr
  filter_upwards [ball_mem_nhds (0:ℝ) hR] with x hx
  unfold rayProductIntegral
  apply integral_congr_ae
  filter_upwards [hgeom,hlog,hcont,Hbound] with v hv hl hc hB
  have hp : ∀ y ∈ ball (0:ℝ) R, (fun i => r i+y*d i) ∈ positiveRadii L :=
    fun y hy => hpos y (ball_subset_ball hR0' hy)
  have hsmall (i : I) (y : ℝ) (hy : y ∈ ball (0:ℝ) R) :
      ‖(y:ℂ)*u i v‖ < 1/2 := by
    rw [mem_ball,dist_zero_right] at hy
    rw [norm_mul,Complex.norm_real]
    by_cases hm : M = 0
    · have hh : ‖u i v‖ = 0 := le_antisymm (hm ▸ hB i) (norm_nonneg _)
      rw [hh,mul_zero]
      norm_num
    · exact (mul_le_mul_of_nonneg_left (hB i) (norm_nonneg _)).trans_lt
        ((mul_lt_mul_of_pos_right hy (lt_of_le_of_ne hM (Ne.symm hm))).trans_le hRM)
  have hformula (i : I) : logs (fun i => r i+x*d i) v i =
      logs r v i + Complex.log (1+(x:ℂ)*u i v) := by
    have F := ray_log_local_formula a r d (j i) (k i) (s i v) (t i v) hR
      (fun y => logs (fun i => r i+y*d i) v i) (hv i).2.2
      (fun y hy => hl i _ (hp y hy))
      ((hc i).comp (continuous_radiusLine r d).continuousOn hp)
      (hsmall i) x hx
    simpa only [zero_mul,add_zero] using F
  rw [localKernel,rayProductKernel,correction,← Complex.exp_add,rayProductKernel]
  congr 1
  simp_rw [hformula,mul_add,Finset.sum_add_distrib]

end RayLogIntegral


section ActualKernel

/-- A literal enumeration of all factors: one per integration
variable/puncture, one per ordered pair of variables, and one tangent
per integration variable. -/
abbrev RayFactor (n L : ℕ) :=
  (Fin n × Fin (L+1)) ⊕ ({p : Fin n × Fin n // p ∈ innerPairs n} ⊕ Fin n)

def factorExponent {n L : ℕ} (γ : Fin (L+1) → ℝ)
    (label : Fin n → Fin (L+1)) (c : ℝ) : RayFactor n L → ℝ
  | Sum.inl p => γ p.2 - if p.2 = label p.1 then 1 else 0
  | Sum.inr (Sum.inl _) => 2*c
  | Sum.inr (Sum.inr _) => 1

def factorLeftRay {n L : ℕ} (b : Fin n → Fin L) : RayFactor n L → Fin L
  | Sum.inl p => b p.1
  | Sum.inr (Sum.inl p) => b p.val.2
  | Sum.inr (Sum.inr i) => b i

def factorRightRay {n L : ℕ} (b : Fin n → Fin L) : RayFactor n L → Fin L
  | Sum.inl p => Fin.cases (b p.1) id p.2
  | Sum.inr (Sum.inl p) => b p.val.1
  | Sum.inr (Sum.inr i) => b i

def factorLeftAmount {n L : ℕ} : RayFactor n L → (Fin n → ℝ) → ℝ
  | Sum.inl p => fun t => t p.1
  | Sum.inr (Sum.inl p) => fun t => t p.val.2
  | Sum.inr (Sum.inr _) => fun _ => 1

def factorRightAmount {n L : ℕ} : RayFactor n L → (Fin n → ℝ) → ℝ
  | Sum.inl p => fun _ => Fin.cases 0 (fun _ => 1) p.2
  | Sum.inr (Sum.inl p) => fun t => t p.val.1
  | Sum.inr (Sum.inr _) => fun _ => 0

def factorDifference {n L : ℕ} (a : Fin L → ℂ) (b : Fin n → Fin L)
    (r : Fin L → ℝ) (t : Fin n → ℝ) (f : RayFactor n L) : ℂ :=
  rayDifference a r (factorLeftRay b f) (factorRightRay b f)
    (factorLeftAmount f t) (factorRightAmount f t)

theorem factorAmounts_measurable {n L : ℕ} (f : RayFactor n L) :
    Measurable (factorLeftAmount f) ∧ Measurable (factorRightAmount f) := by
  rcases f with p | p
  · exact ⟨measurable_pi_apply _,measurable_const⟩
  · rcases p with p | i
    · exact ⟨measurable_pi_apply _,measurable_pi_apply _⟩
    · exact ⟨measurable_const,measurable_const⟩

theorem orderedRayChamber_open {n L : ℕ} (b : Fin n → Fin L) :
    IsOpen (orderedRayChamber b) := by
  classical
  let U : Fin n → Set (Fin n → ℝ) := fun i => {t | t i ∈ Ioo (0:ℝ) 1}
  let V : Fin n → Fin n → Set (Fin n → ℝ) :=
    fun i j => if b i = b j ∧ i<j then {t | t i<t j} else univ
  have E : orderedRayChamber b = (⋂ i, U i) ∩ (⋂ i, ⋂ j, V i j) := by
    ext t
    simp only [orderedRayChamber,unitChamber,mem_setOf_eq,mem_inter_iff,mem_iInter,U,V]
    constructor
    · rintro ⟨h1,h2⟩
      refine ⟨h1,?_⟩
      intro i j
      split
      · exact h2 i j ‹_›
      · exact mem_univ _
    · rintro ⟨h1,h2⟩
      refine ⟨h1,?_⟩
      intro i j hij
      simpa [hij] using h2 i j
  rw [E]
  apply IsOpen.inter
  · exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
  · apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    unfold V
    split
    · exact isOpen_lt (continuous_apply i) (continuous_apply j)
    · exact isOpen_univ

theorem actual_factor_geometry {n L : ℕ} (a : Fin L → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a)
    (b : Fin n → Fin L) (r : Fin L → ℝ) (hr : r ∈ positiveRadii L)
    {t : Fin n → ℝ} (ht : t ∈ orderedRayChamber b) (f : RayFactor n L) :
    0 ≤ factorLeftAmount f t ∧ 0 ≤ factorRightAmount f t ∧
      factorDifference a b r t f ≠ 0 := by
  rcases f with p | p
  · obtain ⟨i,j⟩ := p
    refine Fin.cases ?_ (fun j => ?_) j
    · refine ⟨(ht.1 i).1.le,by change (0:ℝ) ≤ 0; norm_num,?_⟩
      exact rayDifference_nonzero a ha hinj r hr _ _ (ht.1 i).1 (by change (0:ℝ) ≤ 0; norm_num)
        (fun _ => (ht.1 i).1.ne')
    · refine ⟨(ht.1 i).1.le,by norm_num [factorRightAmount],?_⟩
      exact rayDifference_nonzero a ha hinj r hr _ _ (ht.1 i).1 zero_le_one
        (fun _ => (ht.1 i).2.ne)
  · rcases p with p | i
    · refine ⟨(ht.1 p.val.2).1.le,(ht.1 p.val.1).1.le,?_⟩
      apply rayDifference_nonzero a ha hinj r hr _ _ (ht.1 p.val.2).1 (ht.1 p.val.1).1.le
      intro h
      have H := ht.2 p.val.1 p.val.2 ⟨h.symm,(Finset.mem_filter.mp p.property).2⟩
      exact H.ne'
    · refine ⟨by norm_num [factorLeftAmount],by norm_num [factorRightAmount],?_⟩
      exact rayDifference_nonzero a ha hinj r hr _ _ zero_lt_one le_rfl
        (fun _ => by change (1:ℝ) ≠ 0; norm_num)

/-- A transported log sheet is legitimate on the genuine ordered-ray
chamber; no holomorphy or period-equation assumptions are included. -/
structure ActualRaySheet {n L : ℕ} (a : Fin L → ℂ) (b : Fin n → Fin L) where
  logs : (Fin L → ℝ) → (Fin n → ℝ) → RayFactor n L → ℂ
  lift : ∀ r ∈ positiveRadii L, ∀ t ∈ orderedRayChamber b, ∀ f,
    Complex.exp (logs r t f) = factorDifference a b r t f
  radiusContinuous : ∀ t ∈ orderedRayChamber b, ∀ f,
    ContinuousOn (fun r => logs r t f) (positiveRadii L)
  variableContinuous : ∀ r ∈ positiveRadii L, ∀ f,
    ContinuousOn (fun t => logs r t f) (orderedRayChamber b)

/-- Literal kernel of a single label assignment, with the simple poles
absorbed into exponent shifts and the ray differentials included. -/
def actualRayKernel {n L : ℕ} {a : Fin L → ℂ} {b : Fin n → Fin L}
    (S : ActualRaySheet a b) (γ : Fin (L+1) → ℝ)
    (label : Fin n → Fin (L+1)) (c : ℝ)
    (r : Fin L → ℝ) (t : Fin n → ℝ) : ℂ :=
  rayProductKernel (factorExponent γ label c) S.logs r t

def actualRayIntegral {n L : ℕ} {a : Fin L → ℂ} {b : Fin n → Fin L}
    (S : ActualRaySheet a b) (γ : Fin (L+1) → ℝ)
    (label : Fin n → Fin (L+1)) (c : ℝ) (r : Fin L → ℝ) : ℂ :=
  ∫ t in orderedRayChamber b, actualRayKernel S γ label c r t ∂(cubeMeasure n)

theorem exp_shift_pole (γ : ℝ) (L z : ℂ) (h : Complex.exp L = z) :
    Complex.exp (((γ-1:ℝ):ℂ)*L) = Complex.exp ((γ:ℂ)*L)/z := by
  rw [Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul,Complex.exp_sub,h]

/-- The indexed product expression is exactly R2's puncture and pair
kernel, multiplied by the path differentials, not an abstract substitute. -/
theorem actualRayKernel_eq_periodKernel {n L : ℕ} {a : Fin L → ℂ} {b : Fin n → Fin L}
    (S : ActualRaySheet a b) (γ : Fin (L+1) → ℝ)
    (label : Fin n → Fin (L+1)) (c : ℝ)
    {r : Fin L → ℝ} (hr : r ∈ positiveRadii L)
    {t : Fin n → ℝ} (ht : t ∈ orderedRayChamber b) :
    actualRayKernel S γ label c r t =
      periodKernel γ label (fun i j => factorDifference a b r t (Sum.inl (i,j)))
        (fun i j => S.logs r t (Sum.inl (i,j))) c (innerPairs n)
        (fun p => if hp : p ∈ innerPairs n then S.logs r t (Sum.inr (Sum.inl ⟨p,hp⟩)) else 0) *
      ∏ i, (r (b i):ℂ)*a (b i) := by
  classical
  unfold actualRayKernel rayProductKernel periodKernel
  rw [Complex.exp_sum,Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_prod_type]
  have H (i : Fin n) : (∏ j : Fin (L+1), Complex.exp
      ((factorExponent γ label c (Sum.inl (i,j)) : ℂ)*S.logs r t (Sum.inl (i,j)))) =
      punctureKernel γ (label i) (fun j => factorDifference a b r t (Sum.inl (i,j)))
        (fun j => S.logs r t (Sum.inl (i,j))) := by
    unfold punctureKernel
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (label i)),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (label i))]
    have J : (∏ j ∈ Finset.univ.erase (label i), Complex.exp
         ((factorExponent γ label c (Sum.inl (i,j)) : ℂ)*S.logs r t (Sum.inl (i,j)))) =
         ∏ j ∈ Finset.univ.erase (label i), Complex.exp ((γ j:ℂ)*S.logs r t (Sum.inl (i,j))) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [factorExponent,(Finset.mem_erase.mp hj).1]
    rw [J]
    simp only [factorExponent,if_true]
    rw [exp_shift_pole _ _ _ (S.lift r hr t ht _)]
    ring
  simp_rw [H]
  have Hp : (∏ f : {p : Fin n × Fin n // p ∈ innerPairs n},
      Complex.exp ((factorExponent γ label c (Sum.inr (Sum.inl f)) : ℂ)*
        S.logs r t (Sum.inr (Sum.inl f)))) =
      ∏ p ∈ innerPairs n, Complex.exp (((2*c:ℝ):ℂ)*
        (if hp : p ∈ innerPairs n then S.logs r t (Sum.inr (Sum.inl ⟨p,hp⟩)) else 0)) := by
    rw [Finset.prod_subtype (innerPairs n) (fun _ => Iff.rfl)]
    apply Finset.prod_congr rfl
    intro p _
    simp [factorExponent,p.property]
  rw [Hp]
  have Hd (i : Fin n) : Complex.exp
      ((factorExponent γ label c (Sum.inr (Sum.inr i)) : ℂ)*S.logs r t (Sum.inr (Sum.inr i))) =
      (r (b i):ℂ)*a (b i) := by
    simp only [factorExponent,Complex.ofReal_one,one_mul]
    rw [S.lift r hr t ht]
    simp [factorDifference,rayDifference,factorLeftRay,factorRightRay,
      factorLeftAmount,factorRightAmount]
  simp_rw [Hd]
  ring


theorem actualRayKernel_continuousOn {n L : ℕ} {a : Fin L → ℂ} {b : Fin n → Fin L}
    (S : ActualRaySheet a b) (γ : Fin (L+1) → ℝ)
    (label : Fin n → Fin (L+1)) (c : ℝ)
    {r : Fin L → ℝ} (hr : r ∈ positiveRadii L) :
    ContinuousOn (actualRayKernel S γ label c r) (orderedRayChamber b) := by
  unfold actualRayKernel rayProductKernel
  apply Complex.continuous_exp.comp_continuousOn
  apply continuousOn_finset_sum
  intro f _
  exact continuousOn_const.mul (S.variableContinuous r hr f)

theorem factor_amount_le_one {n L : ℕ} (b : Fin n → Fin L)
    {t : Fin n → ℝ} (ht : t ∈ orderedRayChamber b)
    (f : RayFactor n L) : factorLeftAmount f t ≤ 1 ∧ factorRightAmount f t ≤ 1 := by
  rcases f with ⟨i,j⟩ | ⟨p|i⟩
  · refine ⟨(ht.1 i).2.le,?_⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · change (0:ℝ) ≤ 1; norm_num
    · change (1:ℝ) ≤ 1; norm_num
  · exact ⟨(ht.1 p.val.2).2.le,(ht.1 p.val.1).2.le⟩
  · exact ⟨by norm_num [factorLeftAmount],by norm_num [factorRightAmount]⟩

theorem ray_factor_upper {n L : ℕ} (a : Fin L → ℂ) (ha : ∀ i, ‖a i‖ = 1)
    (hinj : Function.Injective a) (b : Fin n → Fin L)
    (r : Fin L → ℝ) (hr : r ∈ positiveRadii L)
    {t : Fin n → ℝ} (ht : t ∈ orderedRayChamber b)
    (f : RayFactor n L) : ‖factorDifference a b r t f‖ ≤ 2*(1+∑ i, r i) := by
  have H (i : Fin L) : r i ≤ ∑ j, r j :=
    Finset.single_le_sum (fun j _ => (hr j).le) (Finset.mem_univ i)
  obtain ⟨h0,h1,_⟩ := actual_factor_geometry a ha hinj b r hr ht f
  obtain ⟨h2,h3⟩ := factor_amount_le_one b ht f
  let i := factorLeftRay b f
  let j := factorRightRay b f
  let x := factorLeftAmount f t
  let y := factorRightAmount f t
  have hx : r i*x ≤ r i := mul_le_of_le_one_right (hr i).le h2
  have hy : r j*y ≤ r j := mul_le_of_le_one_right (hr j).le h3
  change ‖rayDifference a r i j x y‖ ≤ _
  exact (ray_upper_bound (a i) (a j) (ha i) (ha j)
    (mul_nonneg (hr i).le h0) (mul_nonneg (hr j).le h1)).trans
      (by linarith [H i,H j])

theorem ray_labelled_lower {n L : ℕ} (a : Fin L → ℂ) (ha : ∀ i, ‖a i‖ = 1)
    (hinj : Function.Injective a) (b : Fin n → Fin L)
    (r : Fin L → ℝ) (hr : r ∈ positiveRadii L) (i : Fin n)
    (j : Fin (L+1)) :
    ∃ A : ℝ, 0 < A ∧ ∀ t ∈ orderedRayChamber b,
      A*(t i*(1-t i)) ≤ ‖factorDifference a b r t (Sum.inl (i,j))‖ := by
  refine Fin.cases ?_ (fun j => ?_) j
  · refine ⟨r (b i),hr _,?_⟩
    intro t ht
    simpa [factorDifference,rayDifference,factorLeftRay,factorRightRay,
      factorLeftAmount,factorRightAmount] using
      common_endpoint_lower (a (b i)) (ha _) (hr _).le ⟨(ht.1 i).1.le,(ht.1 i).2.le⟩
  · by_cases h : b i = j
    · refine ⟨r (b i),hr _,?_⟩
      intro t ht
      simpa [factorDifference,rayDifference,factorLeftRay,factorRightRay,
        factorLeftAmount,factorRightAmount,h] using
        own_endpoint_lower (a (b i)) (ha _) (hr _).le ⟨(ht.1 i).1.le,(ht.1 i).2.le⟩
    · refine ⟨raySeparation (a (b i)) (a j)*r (b i),
        mul_pos (raySeparation_pos (hinj.ne h)) (hr _),?_⟩
      intro t ht
      simpa [factorDifference,rayDifference,factorLeftRay,factorRightRay,
        factorLeftAmount,factorRightAmount] using
        other_endpoint_lower (a (b i)) (a j) (ha _) (ha _) (hr _).le (hr j).le
          ⟨(ht.1 i).1.le,(ht.1 i).2.le⟩

/-- Endpoint integrability of the actual ray integral, with no
additional chart/majorant assumptions. Positivity of the puncture
exponents and angular separation give the original R2 majorant. -/
theorem actualRayKernel_integrable {n L : ℕ} {a : Fin L → ℂ} {b : Fin n → Fin L}
    (S : ActualRaySheet a b) (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a)
    (γ : Fin (L+1) → ℝ) (hγ : ∀ i, 0 < γ i)
    (label : Fin n → Fin (L+1)) {c : ℝ} (hc : 0 < c)
    {r : Fin L → ℝ} (hr : r ∈ positiveRadii L) :
    IntegrableOn (actualRayKernel S γ label c r) (orderedRayChamber b) (cubeMeasure n) := by
  classical
  choose A hA hlow using fun i => ray_labelled_lower a ha hinj b r hr i (label i)
  let B := 2*(1+∑ i, r i)
  have hB : 0 < B := by
    have H : 0 ≤ ∑ i, r i := Finset.sum_nonneg fun i _ => (hr i).le
    dsimp [B]
    linarith
  let D := ∏ i : Fin n, (r (b i):ℂ)*a (b i)
  let K := periodKernelBound γ label A B B c (innerPairs n)
  have H := (endpoint_product_chamber_integrable (γ ∘ label)
    (fun i => hγ (label i)) (orderedRayChamber b)).const_mul (K*‖D‖)
  refine H.mono' ((actualRayKernel_continuousOn S γ label c hr).aestronglyMeasurable
    (orderedRayChamber_open b).measurableSet) ?_
  filter_upwards [ae_restrict_mem (μ:=cubeMeasure n) (orderedRayChamber_open b).measurableSet] with t ht
  let z (i : Fin n) (j : Fin (L+1)) := factorDifference a b r t (Sum.inl (i,j))
  let logs (i : Fin n) (j : Fin (L+1)) := S.logs r t (Sum.inl (i,j))
  let w (p : Fin n × Fin n) := if h : p ∈ innerPairs n then
    factorDifference a b r t (Sum.inr (Sum.inl ⟨p,h⟩)) else 0
  let lp (p : Fin n × Fin n) := if h : p ∈ innerPairs n then
    S.logs r t (Sum.inr (Sum.inl ⟨p,h⟩)) else 0
  have he : ∀ i j, Complex.exp (logs i j) = z i j :=
    fun i j => S.lift r hr t ht _
  have hep : ∀ p ∈ innerPairs n, Complex.exp (lp p) = w p := by
    intro p hp
    simp only [lp,w,dif_pos hp]
    exact S.lift r hr t ht _
  have hupper : ∀ i j, ‖z i j‖ ≤ B := fun i j =>
    ray_factor_upper a ha hinj b r hr ht _
  have hpupper : ∀ p ∈ innerPairs n, ‖w p‖ ≤ B := by
    intro p hp
    rw [show w p = factorDifference a b r t (Sum.inr (Sum.inl ⟨p,hp⟩)) by simp [w,hp]]
    exact ray_factor_upper a ha hinj b r hr ht _
  have hmaj := periodKernel_majorant γ hγ label z logs he c hc (innerPairs n) w lp hep
    t A B B ht.1 hA hB hB hupper (fun i => hlow i t ht) hpupper
  rw [actualRayKernel_eq_periodKernel S γ label c hr ht,norm_mul]
  change ‖periodKernel γ label z logs c (innerPairs n) lp‖ * ‖D‖ ≤ _
  exact (mul_le_mul_of_nonneg_right hmaj (norm_nonneg D)).trans_eq (by
    dsimp [K]
    ring)

/-- Thus each literal label-assignment chamber integral is real-analytic
along every radius line, a consequence of the actual branch geometry
and integrability rather than an assumed analyticity readout. -/
theorem actualRayIntegral_line_analytic {n L : ℕ} {a : Fin L → ℂ} {b : Fin n → Fin L}
    (S : ActualRaySheet a b) (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a)
    (γ : Fin (L+1) → ℝ) (hγ : ∀ i, 0 < γ i)
    (label : Fin n → Fin (L+1)) {c : ℝ} (hc : 0 < c)
    (r d : Fin L → ℝ) (hr : r ∈ positiveRadii L) :
    AnalyticAt ℝ (fun x : ℝ => actualRayIntegral S γ label c (fun i => r i+x*d i)) 0 := by
  let μ := (cubeMeasure n).restrict (orderedRayChamber b)
  have H : ∀ᵐ t ∂μ, t ∈ orderedRayChamber b :=
    ae_restrict_mem (orderedRayChamber_open b).measurableSet
  exact ray_product_integral_line_analytic μ a ha hinj r d hr
    (factorExponent γ label c) S.logs (factorLeftRay b) (factorRightRay b)
    factorLeftAmount factorRightAmount (fun i => (factorAmounts_measurable i).1)
    (fun i => (factorAmounts_measurable i).2)
    (H.mono fun t ht f => actual_factor_geometry a ha hinj b r hr ht f)
    (H.mono fun t ht f p hp => S.lift p hp t ht f)
    (H.mono fun t ht f => S.radiusContinuous t ht f)
    (actualRayKernel_integrable S ha hinj γ hγ label hc hr)


/-- Distinct unit ray directions have an especially useful fixed
rotated half-plane: (s a − t b)/(a−b) has real part (s+t)/2. -/
theorem ray_difference_rotated_re (a b : ℂ) (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hne : a ≠ b) (r t : ℝ) :
    (((r:ℂ)*a-(t:ℂ)*b)/(a-b)).re = (r+t)/2 := by
  have H := norm_unit_coords ha
  have K := norm_unit_coords hb
  have hz := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
  rw [Complex.div_re]
  field_simp
  simp only [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,zero_add] at *
  nlinarith [congrArg (fun x : ℝ => (r-t)*x) H,
    congrArg (fun x : ℝ => (r-t)*x) K]

/-- On a single ray the only negative signed difference is with the
far endpoint. Pair order and the common endpoint give positive signs. -/
def factorSign {n L : ℕ} : RayFactor n L → ℝ
  | Sum.inl p => if p.2 = 0 then 1 else -1
  | Sum.inr _ => 1

theorem factorSign_sq {n L : ℕ} (f : RayFactor n L) :
    (factorSign f)^2 = 1 := by
  rcases f with p | p
  · simp only [factorSign]
    split <;> norm_num
  · simp [factorSign]

theorem factorSign_ne_zero {n L : ℕ} (f : RayFactor n L) : factorSign f ≠ 0 := by
  intro h
  have H := factorSign_sq f
  rw [h] at H
  norm_num at H

theorem factorSameSign_pos {n L : ℕ} (b : Fin n → Fin L)
    {t : Fin n → ℝ} (ht : t ∈ orderedRayChamber b)
    (f : RayFactor n L) (h : factorLeftRay b f = factorRightRay b f) :
    0 < factorSign f * (factorLeftAmount f t-factorRightAmount f t) := by
  rcases f with ⟨i,j⟩ | ⟨p|i⟩
  · refine Fin.cases ?_ (fun j => ?_) j
    · simpa [factorSign,factorLeftAmount,factorRightAmount] using (ht.1 i).1
    · simpa [factorSign,factorLeftAmount,factorRightAmount,Fin.succ_ne_zero] using
        (sub_pos.mpr (ht.1 i).2)
  · have H := ht.2 p.val.1 p.val.2 ⟨h.symm,(Finset.mem_filter.mp p.property).2⟩
    simpa [factorSign,factorLeftAmount,factorRightAmount] using sub_pos.mpr H
  · norm_num [factorSign,factorLeftAmount,factorRightAmount]

/-- A fixed rotation for each actual factor, independent of every
radius and integration variable. -/
def factorRotation {n L : ℕ} (a : Fin L → ℂ) (b : Fin n → Fin L)
    (f : RayFactor n L) : ℂ :=
  if factorLeftRay b f = factorRightRay b f then
    (factorSign f:ℂ)*a (factorLeftRay b f)
  else a (factorLeftRay b f)-a (factorRightRay b f)

theorem factorRotation_ne_zero {n L : ℕ} (a : Fin L → ℂ) (ha : ∀ i, ‖a i‖ = 1)
    (hinj : Function.Injective a) (b : Fin n → Fin L) (f : RayFactor n L) :
    factorRotation a b f ≠ 0 := by
  unfold factorRotation
  split
  · exact mul_ne_zero (by exact_mod_cast factorSign_ne_zero f)
      (norm_ne_zero_iff.mp (by rw [ha]; norm_num))
  · exact sub_ne_zero.mpr (hinj.ne ‹_›)

theorem actual_factor_rotated_slit {n L : ℕ} (a : Fin L → ℂ) (ha : ∀ i, ‖a i‖ = 1)
    (hinj : Function.Injective a) (b : Fin n → Fin L)
    {r : Fin L → ℝ} (hr : r ∈ positiveRadii L)
    {t : Fin n → ℝ} (ht : t ∈ orderedRayChamber b) (f : RayFactor n L) :
    factorDifference a b r t f / factorRotation a b f ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  let i := factorLeftRay b f
  let j := factorRightRay b f
  let x := factorLeftAmount f t
  let y := factorRightAmount f t
  have hx : 0 < x := by
    rcases f with ⟨p,q⟩ | ⟨p|p⟩
    · exact (ht.1 p).1
    · exact (ht.1 p.val.2).1
    · exact zero_lt_one
  have hy : 0 ≤ y := (actual_factor_geometry a ha hinj b r hr ht f).2.1
  change 0 < (rayDifference a r i j x y / factorRotation a b f).re
  by_cases hij : i=j
  · have H := factorSameSign_pos b ht f hij
    have H' : ‖a i‖ ≠ 0 := by rw [ha]; norm_num
    have E : factorRotation a b f = (factorSign f:ℂ)*a i := by
      exact if_pos hij
    rw [E]
    unfold rayDifference
    rw [← hij,← sub_mul,← Complex.ofReal_sub,mul_div_mul_right _ _ (norm_ne_zero_iff.mp H')]
    rw [← Complex.ofReal_div,Complex.ofReal_re]
    have hsq := factorSign_sq f
    have hne := factorSign_ne_zero f
    have H'' : (r i*x-r i*y)/factorSign f = r i*(factorSign f*(x-y)) := by
      apply (div_eq_iff hne).mpr
      calc
        _ = r i*(x-y) := by ring
        _ = r i*(x-y)*(factorSign f)^2 := by rw [hsq,mul_one]
        _ = _ := by ring
    rw [H'']
    exact mul_pos (hr i) H
  · have E : factorRotation a b f = a i-a j := if_neg hij
    rw [E]
    rw [rayDifference,ray_difference_rotated_re _ _ (ha i) (ha j) (hinj.ne hij)]
    exact div_pos (add_pos_of_pos_of_nonneg (mul_pos (hr i) hx) (mul_nonneg (hr j).le hy)) (by norm_num)

theorem factorDifference_continuous_radii {n L : ℕ} (a : Fin L → ℂ) (b : Fin n → Fin L)
    (t : Fin n → ℝ) (f : RayFactor n L) :
    Continuous (fun r : Fin L → ℝ => factorDifference a b r t f) := by
  unfold factorDifference rayDifference
  exact ((Complex.continuous_ofReal.comp ((continuous_apply _).mul continuous_const)).mul
    continuous_const).sub
    ((Complex.continuous_ofReal.comp ((continuous_apply _).mul continuous_const)).mul continuous_const)

theorem factorDifference_continuous_variables {n L : ℕ} (a : Fin L → ℂ) (b : Fin n → Fin L)
    (r : Fin L → ℝ) (f : RayFactor n L) :
    Continuous (fun t : Fin n → ℝ => factorDifference a b r t f) := by
  have h1 : Continuous (factorLeftAmount f) := by
    rcases f with ⟨i,j⟩ | ⟨p|i⟩
    · exact continuous_apply _
    · exact continuous_apply _
    · exact continuous_const
  have h2 : Continuous (factorRightAmount f) := by
    rcases f with ⟨i,j⟩ | ⟨p|i⟩
    · exact continuous_const
    · exact continuous_apply _
    · exact continuous_const
  unfold factorDifference rayDifference
  exact ((Complex.continuous_ofReal.comp (continuous_const.mul h1)).mul
    continuous_const).sub ((Complex.continuous_ofReal.comp (continuous_const.mul h2)).mul continuous_const)

/-- The required global branch sheet exists on the actual positive-ray
domain, with no analytic continuation theorem assumed. -/
def canonicalRaySheet {n L : ℕ} (a : Fin L → ℂ) (ha : ∀ i, ‖a i‖ = 1)
    (hinj : Function.Injective a) (b : Fin n → Fin L) : ActualRaySheet a b where
  logs r t f := Complex.log (factorRotation a b f) +
    Complex.log (factorDifference a b r t f / factorRotation a b f)
  lift r hr t ht f := by
    have hz := factorRotation_ne_zero a ha hinj b f
    have hs := actual_factor_rotated_slit a ha hinj b hr ht f
    rw [Complex.exp_add,Complex.exp_log hz,Complex.exp_log (Complex.slitPlane_ne_zero hs)]
    field_simp
  radiusContinuous t ht f := by
    apply continuousOn_const.add
    apply ((factorDifference_continuous_radii a b t f).div_const _).continuousOn.clog
    exact fun r hr => actual_factor_rotated_slit a ha hinj b hr ht f
  variableContinuous r hr f := by
    apply continuousOn_const.add
    apply ((factorDifference_continuous_variables a b r f).div_const _).continuousOn.clog
    exact fun t ht => actual_factor_rotated_slit a ha hinj b hr ht f

end ActualKernel


section LineAnalytic

/-- Analyticity on every real affine line is sufficient for the
nonzero-determinant selection in the Appendix. This avoids invoking
a separate theorem about joint complex analyticity in several variables. -/
def RadiusLineAnalytic {L : ℕ} (F : (Fin L → ℝ) → ℂ) : Prop :=
  ∀ r ∈ positiveRadii L, ∀ d : Fin L → ℝ,
    AnalyticAt ℝ (fun x : ℝ => F (fun i => r i+x*d i)) 0

theorem radiusLineAnalytic_on_line {L : ℕ}
    {F : (Fin L → ℝ) → ℂ} (hF : RadiusLineAnalytic F)
    (r d : Fin L → ℝ) :
    AnalyticOnNhd ℝ (fun x : ℝ => F (fun i => r i+x*d i))
      {x : ℝ | (fun i => r i+x*d i) ∈ positiveRadii L} := by
  intro x hx
  have A := hF (fun i => r i+x*d i) hx d
  have B : AnalyticAt ℝ (fun z : ℝ => z-x) x := analyticAt_id.sub analyticAt_const
  have C : AnalyticAt ℝ (fun z : ℝ => F (fun i => (r i+x*d i)+z*d i))
      ((fun z : ℝ => z-x) x) := by simpa using A
  have D := AnalyticAt.comp (g:=fun z : ℝ => F (fun i => (r i+x*d i)+z*d i))
    (f:=fun z : ℝ => z-x) (x:=x) C B
  convert D using 1
  funext z
  apply congrArg F
  funext i
  simp only [Function.comp_def]
  ring

/-- The actual symmetrized rational kernel is the factorial-normalized
average over label assignments. The log sheet is fixed for the column,
independently of the row and of the permutations in the average. -/
def averagedRayIntegral {n L : ℕ} {a : Fin L → ℂ} {b : Fin n → Fin L}
    (S : ActualRaySheet a b) (γ : Fin (L+1) → ℝ)
    (label : Fin n → Fin (L+1)) (c : ℝ) (r : Fin L → ℝ) : ℂ :=
  ((n.factorial:ℂ)⁻¹)*∑ perm : Equiv.Perm (Fin n), actualRayIntegral S γ (label ∘ perm) c r

theorem averagedRayIntegral_eq_integral_average
    {n L : ℕ} {a : Fin L → ℂ} {b : Fin n → Fin L}
    (S : ActualRaySheet a b) (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a)
    (γ : Fin (L+1) → ℝ) (hγ : ∀ i, 0 < γ i)
    (label : Fin n → Fin (L+1)) {c : ℝ} (hc : 0 < c)
    (r : Fin L → ℝ) (hr : r ∈ positiveRadii L) :
    averagedRayIntegral S γ label c r =
      ∫ t in orderedRayChamber b, ((n.factorial:ℂ)⁻¹)*
        ∑ perm : Equiv.Perm (Fin n), actualRayKernel S γ (label ∘ perm) c r t
        ∂(cubeMeasure n) := by
  rw [integral_const_mul,integral_finset_sum]
  · rfl
  · intro perm hperm
    exact actualRayKernel_integrable S ha hinj γ hγ (label ∘ perm) hc hr

theorem averagedRayIntegral_lineAnalytic {n L : ℕ} {a : Fin L → ℂ} {b : Fin n → Fin L}
    (S : ActualRaySheet a b) (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a)
    (γ : Fin (L+1) → ℝ) (hγ : ∀ i, 0 < γ i)
    (label : Fin n → Fin (L+1)) {c : ℝ} (hc : 0 < c) :
    RadiusLineAnalytic (averagedRayIntegral S γ label c) := by
  intro r hr d
  unfold averagedRayIntegral
  exact analyticAt_const.mul (Finset.analyticAt_sum _ fun perm _ =>
    actualRayIntegral_line_analytic S ha hinj γ hγ (label ∘ perm) hc r d hr)

theorem determinant_radiusLineAnalytic {L : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (P : (Fin L → ℝ) → Matrix I I ℂ)
    (hP : ∀ i j, RadiusLineAnalytic (fun r => P r i j)) :
    RadiusLineAnalytic (fun r => (P r).det) := by
  intro r hr d
  simp_rw [Matrix.det_apply']
  apply Finset.analyticAt_sum
  intro perm _
  exact analyticAt_const.mul (Finset.analyticAt_prod _ (fun i _ => hP (perm i) i r hr d))

/-- A square matrix of actual averaged period entries has an analytic
determinant along every real radius line; in particular no hypothesis
of analytic determinants is needed for the following nonzero selection. -/
theorem actual_period_determinant_lineAnalytic
    {n L : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (a : Fin L → ℂ) (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a)
    (assign : I → Fin n → Fin L) (label : I → Fin n → Fin (L+1))
    (S : ∀ j : I, ActualRaySheet a (assign j))
    (γ : Fin (L+1) → ℝ) (hγ : ∀ i, 0 < γ i) {c : ℝ} (hc : 0 < c) :
    RadiusLineAnalytic (fun r =>
      (show Matrix I I ℂ from fun i j => averagedRayIntegral (S j) γ (label i) c r).det) :=
  determinant_radiusLineAnalytic _ (fun i j => averagedRayIntegral_lineAnalytic (S j) ha hinj γ hγ (label i) hc)

theorem radiusLine_domain_convex {L : ℕ} (r d : Fin L → ℝ) :
    Convex ℝ {x : ℝ | (fun i => r i+x*d i) ∈ positiveRadii L} := by
  intro x hx y hy α β hα hβ hab
  change ∀ i, 0 < r i+(α*x+β*y)*d i
  intro i
  have H := strict_positive_combo hα hβ hab (hx i) (hy i)
  change 0 < α*(r i+x*d i)+β*(r i+y*d i) at H
  have E : r i+(α*x+β*y)*d i = α*(r i+x*d i)+β*(r i+y*d i) := by
    linear_combination -r i*hab
  rwa [E]

/-- Finite simultaneous nonvanishing needs only analyticity on actual
affine lines. For each additional determinant, join a witness for the
previous finite set to a witness for the new determinant, and apply
the one-dimensional analytic identity theorem on that line. -/
theorem lineAnalytic_simultaneous_nonzero {L : ℕ} {I : Type*} [Fintype I]
    (F : I → (Fin L → ℝ) → ℂ) (hF : ∀ i, RadiusLineAnalytic (F i))
    (hnz : ∀ i, ∃ r ∈ positiveRadii L, F i r ≠ 0) :
    ∃ r ∈ positiveRadii L, ∀ i, F i r ≠ 0 := by
  classical
  have H : ∀ s : Finset I, ∃ r ∈ positiveRadii L, ∀ i ∈ s, F i r ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 1,fun _=>by norm_num,by simp⟩
    | insert i s hi ih =>
      obtain ⟨r,hr,hs⟩ := ih
      obtain ⟨q,hq,hn⟩ := hnz i
      let d : Fin L → ℝ := fun j => q j-r j
      let line : ℝ → (Fin L → ℝ) := fun x j => r j+x*d j
      let U := {x : ℝ | line x ∈ positiveRadii L}
      have hU : IsOpen U := (positiveRadii_open L).preimage (continuous_radiusLine r d)
      have hC : IsPreconnected U := (radiusLine_domain_convex r d).isPreconnected
      have h0 : line 0 = r := by funext j; simp [line]
      have h1 : line 1 = q := by funext j; simp [line,d]
      have hz : (0:ℝ) ∈ U := by change line 0 ∈ positiveRadii L; rwa [h0]
      have ho : (1:ℝ) ∈ U := by change line 1 ∈ positiveRadii L; rwa [h1]
      let f (j : ↥(insert i s)) (x : ℝ) := F j.val (line x)
      have haf : ∀ j, AnalyticOnNhd ℝ (f j) U :=
        fun j => radiusLineAnalytic_on_line (hF j) r d
      have hnf : ∀ j : ↥(insert i s), ∃ x ∈ U, f j x ≠ 0 := by
        intro j
        rcases Finset.mem_insert.mp j.property with hj | hj
        · exact ⟨1,ho,by simpa [f,hj,h1] using hn⟩
        · exact ⟨0,hz,by simpa [f,h0] using hs j.val hj⟩
      obtain ⟨x,hx,hfx⟩ := finite_analytic_nonzero_selection hU hC f haf hnf hU
        Subset.rfl ⟨0,hz⟩
      exact ⟨line x,hx,fun j hj => hfx ⟨j,hj⟩⟩
  obtain ⟨r,hr,hn⟩ := H Finset.univ
  exact ⟨r,hr,fun i => hn i (Finset.mem_univ i)⟩

end LineAnalytic

section RecursivePeriodMatrix
open AVCheck.Uniqueness
local instance compositionEq (L s : ℕ) : DecidableEq (Composition L s) := Classical.decEq _

/-- R4's exact block-triangular limiting determinant argument, with the
analytic selection supplied by the checked line analyticity theorem. -/
theorem choose_nonsingular_limiting_period_matrix_line (L s : ℕ)
    (smaller : ∀ k : Fin (s+1), (Fin L → ℝ) →
      Matrix (Composition L (s-k.val)) (Composition L (s-k.val)) ℂ)
    (ha : ∀ k, RadiusLineAnalytic (fun r => (smaller k r).det))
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
  obtain ⟨r,hr,hdet⟩ := lineAnalytic_simultaneous_nonzero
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

/-- Recursion using the literal normalization, inner branch integrals
and actual analytic radius-line selection. The collapse's entrywise
limits and diagonal/vanishing readouts remain explicit premises. -/
theorem recursive_period_independence_step_line (L s : ℕ)
    (θ : ℝ) {γ0 γ1 c : ℝ} (hγ0 : 0 ≤ γ0) (hγ1 : 0 < γ1) (hc : 0 ≤ c)
    (smaller : ∀ k : Fin (s+1), (Fin L → ℝ) →
      Matrix (Composition L (s-k.val)) (Composition L (s-k.val)) ℂ)
    (ha : ∀ k, RadiusLineAnalytic (fun r => (smaller k r).det))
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
  obtain ⟨r,hr,hdet⟩ := choose_nonsingular_limiting_period_matrix_line L s smaller ha hnz
    B scale Hscale htri hdiag
  exact ⟨r,hr,nonsingular_period_of_normalized_limit (P r) (B r) eps he
    (fun a => innerScaleExponent (headGrade a) γ0 γ1 c) (hlim r hr) hdet⟩

end RecursivePeriodMatrix

end AVCheck.ActualPeriodBasis
