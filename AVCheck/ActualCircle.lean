import AVCheck.ActualRadial
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.Pi

namespace TypeAAV.ActualCircle

open TypeAAV.Radial TypeAAV.ActualRadial
open Complex MeasureTheory Set
open scoped Real Interval BigOperators ComplexConjugate

/-!
Actual circle weight. Rather than postulate a global choice of complex
power branches, we differentiate the single-valued periodic
absolute-value expression used in the manuscript. The logarithmic
derivative can then be compared with the local hypergeometric
derivative, with the cancellation of the angular correction explicit.
-/

/-- Orientation and normalization of the unit circle. -/
noncomputable def point (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ)*I)

@[simp] theorem norm_point (θ : ℝ) : ‖point θ‖ = 1 := by simp [point]

theorem point_ne_zero (θ : ℝ) : point θ ≠ 0 := by
  intro h
  have := norm_point θ
  simp [h] at this

theorem point_periodic : Function.Periodic point (2*Real.pi) := by
  simpa [point,circleMap] using periodic_circleMap 0 1

theorem point_hasDerivAt (θ : ℝ) :
    HasDerivAt point (point θ * Complex.I) θ := by
  have he : point = circleMap 0 1 := by funext t; simp [point,circleMap]
  rw [he]
  exact hasDerivAt_circleMap 0 1 θ

theorem point_continuous : Continuous point :=
  continuous_iff_continuousAt.mpr fun θ => (point_hasDerivAt θ).continuousAt

/-- The exact circle factor identity used to relate the two branches:
(z-w)^2 = -z w |z-w|². -/
theorem unit_pair_square (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    (z-w)^2 = -(z*w) * (Complex.normSq (z-w) : ℂ) := by
  have hz' : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    simp
  have hw' : w * conj w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    simp
  have hh : -(z*w) * (conj z-conj w) = z-w := by
    calc
      -(z*w) * (conj z-conj w) = z*(w*conj w)-w*(z*conj z) := by ring
      _ = _ := by rw [hz',hw']; ring
  rw [← Complex.mul_conj, map_sub, ← mul_assoc]
  calc
    (z-w)^2 = (z-w)*(z-w) := by ring
    _ = (z-w)* (-(z*w)*(conj z-conj w)) := by rw [hh]
    _ = _ := by ring

/-- Avoid square roots in the actual absolute-value weight. -/
noncomputable def pairBase (θ : ℝ) (w : ℂ) : ℂ :=
  (Complex.normSq (point θ-w) : ℂ)

theorem pairBase_as_rational (θ : ℝ) (w : ℂ) (hw : ‖w‖ = 1) :
    pairBase θ w = -(point θ-w)^2 / (point θ*w) := by
  have hw' : w ≠ 0 := by intro h; simp [h] at hw
  apply (eq_div_iff (mul_ne_zero (point_ne_zero θ) hw')).2
  rw [unit_pair_square (point θ) w (norm_point θ) hw]
  unfold pairBase
  ring

/-- Differentiating the exact rational expression for the positive
real squared distance, while θ is a real parameter. -/
theorem pairBase_hasDerivAt (θ : ℝ) (w : ℂ) (hw : ‖w‖ = 1)
    (hneq : point θ ≠ w) :
    HasDerivAt (fun t => pairBase t w)
      (pairBase θ w * (Complex.I * (2*point θ/(point θ-w)-1))) θ := by
  have hw' : w ≠ 0 := by intro h; simp [h] at hw
  have hz : HasDerivAt (fun z : ℂ => Complex.exp (z*I)) (point θ * I) (θ : ℂ) := by
    simpa [point] using ((hasDerivAt_id (θ : ℂ)).mul_const I).cexp
  have hd := (hz.sub_const w).pow 2
  have hquotC := hd.neg.div (hz.mul_const w)
    (show Complex.exp ((θ:ℂ)*I)*w ≠ 0 from mul_ne_zero (point_ne_zero θ) hw')
  have hquot := hquotC.comp_ofReal
  change HasDerivAt (fun t : ℝ => -(point t-w)^2/(point t*w)) _ θ at hquot
  have hqfun : (fun t : ℝ => -(point t-w)^2 / (point t*w)) =
      (fun t => pairBase t w) := by
    funext t
    exact (pairBase_as_rational t w hw).symm
  rw [hqfun] at hquot
  convert hquot using 1
  rw [pairBase_as_rational θ w hw]
  change _ = ((-(↑(2:ℕ) * (point θ-w)^(2-1) * (point θ*I))*(point θ*w) -
    -(point θ-w)^2*(point θ*I*w))/(point θ*w)^2)
  field_simp [point_ne_zero θ, hw', sub_ne_zero.mpr hneq]
  ring

/-- The actual positive-base weight |e^(iθ)-w|^(2c), represented
as a complex value of a real power of the squared distance. -/
noncomputable def pairWeight (c θ : ℝ) (w : ℂ) : ℂ :=
  pairBase θ w ^ (c : ℂ)

theorem pairWeight_real (c θ : ℝ) (w : ℂ) :
    pairWeight c θ w = ((Complex.normSq (point θ-w) ^ c : ℝ) : ℂ) := by
  unfold pairWeight pairBase
  exact (Complex.ofReal_cpow (Complex.normSq_nonneg _) _).symm

theorem pairWeight_continuous (c : ℝ) (hc : 0 < c) (w : ℂ) :
    Continuous (fun θ => pairWeight c θ w) := by
  simp_rw [pairWeight_real]
  apply Complex.continuous_ofReal.comp
  have h : Continuous (fun t : ℝ => ‖point t-w‖) := (point_continuous.sub continuous_const).norm
  simp_rw [Complex.normSq_eq_norm_sq]
  exact (Real.continuous_rpow_const hc.le).comp (h.pow 2)

theorem pairWeight_periodic (c : ℝ) (w : ℂ) :
    Function.Periodic (fun θ => pairWeight c θ w) (2*Real.pi) := by
  intro θ
  simp [pairWeight, pairBase, point_periodic θ]

theorem pairWeight_zero (c θ : ℝ) (hc : 0 < c) (w : ℂ) (h : point θ = w) :
    pairWeight c θ w = 0 := by
  rw [pairWeight_real, h, sub_self, Complex.normSq_zero, Real.zero_rpow (ne_of_gt hc)]
  simp

/-- Local logarithmic derivative of the real positive circle pair
weight, with explicit angular correction -i c. -/
theorem pairWeight_hasDerivAt (c θ : ℝ) (w : ℂ) (hw : ‖w‖ = 1)
    (hneq : point θ ≠ w) :
    HasDerivAt (fun t => pairWeight c t w)
      (pairWeight c θ w * ((c : ℂ) * Complex.I * (2*point θ/(point θ-w)-1))) θ := by
  have hslit : pairBase θ w ∈ Complex.slitPlane := by
    unfold pairBase
    exact Complex.ofReal_mem_slitPlane.mpr (Complex.normSq_pos.mpr (sub_ne_zero.mpr hneq))
  have hbase := pairBase_hasDerivAt θ w hw hneq
  have hcomplex := hasDerivAt_cpow_log (c : ℂ) (hasDerivAt_id (pairBase θ w)) hslit
  have h := hcomplex.scomp θ hbase
  unfold pairWeight
  convert h using 1
  simp only [id_eq, smul_eq_mul]
  have hb : pairBase θ w ≠ 0 := Complex.slitPlane_ne_zero hslit
  field_simp [hb]
  ring

/-- The binomial branch for 1-z x on the unit circle has its argument
in the slit plane as soon as |x|<1. This is precisely the domain on
which the manuscript performs its analytic calculation. -/
noncomputable def binomialFactor (c θ : ℝ) (x : ℂ) : ℂ :=
  (1-x/point θ) ^ (c : ℂ)

theorem binomialArg_slit (θ : ℝ) (x : ℂ) (hx : ‖x‖ < 1) :
    1-x/point θ ∈ Complex.slitPlane := by
  have hn : ‖-(x/point θ)‖ < 1 := by simpa [norm_div] using hx
  rw [sub_eq_add_neg]
  exact Complex.mem_slitPlane_of_norm_lt_one hn

theorem x_ne_point (θ : ℝ) (x : ℂ) (hx : ‖x‖ < 1) : x ≠ point θ := by
  intro h
  rw [h,norm_point] at hx
  exact (lt_irrefl _ hx)

/-- Actual complex x derivative of the binomial branch. -/
theorem binomialFactor_hasDerivAt_x (c θ : ℝ) (x : ℂ) (hx : ‖x‖ < 1) :
    HasDerivAt (fun z => binomialFactor c θ z)
      (binomialFactor c θ x * (-(c:ℂ)*P x (point θ))) x := by
  have ha : HasDerivAt (fun z : ℂ => 1-z/point θ) (-1 /point θ) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).div_const (point θ)).const_sub (1:ℂ)
  have hh := hasDerivAt_cpow_log (c : ℂ) ha (binomialArg_slit θ x hx)
  unfold binomialFactor P
  convert hh using 1
  field_simp [point_ne_zero θ, sub_ne_zero.mpr (Ne.symm (x_ne_point θ x hx))]
  ring

/-- Actual angular derivative of (1-x/y)^c. -/
theorem binomialFactor_hasDerivAt_angle (c θ : ℝ) (x : ℂ) (hx : ‖x‖ < 1) :
    HasDerivAt (fun t => binomialFactor c t x)
      (binomialFactor c θ x * ((c:ℂ)*I*x/(point θ-x))) θ := by
  have hz : HasDerivAt (fun z : ℂ => Complex.exp (z*I)) (point θ * I) (θ : ℂ) := by
    simpa [point] using ((hasDerivAt_id (θ : ℂ)).mul_const I).cexp
  have ha := ((hasDerivAt_const (θ:ℂ) x).div hz
      (show Complex.exp ((θ:ℂ)*I) ≠ 0 from point_ne_zero θ)).const_sub (1:ℂ)
  have hs : 1-x/Complex.exp ((θ:ℂ)*I) ∈ Complex.slitPlane := binomialArg_slit θ x hx
  have h := (hasDerivAt_cpow_log (c : ℂ) ha hs).comp_ofReal
  change HasDerivAt (fun t => binomialFactor c t x) _ θ at h
  convert h using 1
  unfold binomialFactor
  change _ = (1-x/point θ)^(c:ℂ) * ((c:ℂ) *
    (-(((0:ℂ)*point θ-x*(point θ*I))/(point θ)^2)) / (1-x/point θ))
  field_simp [point_ne_zero θ, sub_ne_zero.mpr (Ne.symm (x_ne_point θ x hx))]
  ring

theorem binomialFactor_continuous_angle (c : ℝ) (x : ℂ) (hx : ‖x‖ < 1) :
    Continuous (fun θ => binomialFactor c θ x) :=
  continuous_iff_continuousAt.mpr fun θ => (binomialFactor_hasDerivAt_angle c θ x hx).continuousAt

theorem binomialFactor_periodic (c : ℝ) (x : ℂ) :
    Function.Periodic (fun θ => binomialFactor c θ x) (2*Real.pi) := by
  intro θ
  simp [binomialFactor,point_periodic θ]

theorem point_pow_hasDerivAt (D : ℕ) (θ : ℝ) :
    HasDerivAt (fun t => point t^D) ((point θ)^D * (I*(D:ℂ))) θ := by
  have hz : HasDerivAt (fun z : ℂ => Complex.exp (z*I)) (point θ * I) (θ : ℂ) := by
    simpa [point] using ((hasDerivAt_id (θ : ℂ)).mul_const I).cexp
  have h := (hz.pow D).comp_ofReal
  change HasDerivAt (fun t => point t^D) _ θ at h
  convert h using 1
  change _ = (D:ℂ)*(point θ)^(D-1)*(point θ*I)
  cases D with
  | zero => simp
  | succ D => simp [pow_succ]; ring

/-- Symmetry of the pair weight, including the coincident case. -/
theorem pairWeight_symm (c θ φ : ℝ) :
    pairWeight c θ (point φ) = pairWeight c φ (point θ) := by
  unfold pairWeight pairBase
  rw [← neg_sub (point θ) (point φ), Complex.normSq_neg]

/-- Product logarithmic rule for a real parameter and complex
values, used to multiply the genuine angular factors. -/
theorem hasDerivAt_product_log_real {A : Type*} [Fintype A] [DecidableEq A]
    (f : A → ℝ → ℂ) (g : A → ℂ) (z : ℝ)
    (h : ∀ a, HasDerivAt (f a) (f a z * g a) z) :
    HasDerivAt (fun w => ∏ a, f a w) ((∏ a, f a z)*(∑ a, g a)) z := by
  convert HasDerivAt.finset_prod (u := Finset.univ) (fun a _ => h a) using 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.prod_erase_mul Finset.univ (fun b => f b z) ha, smul_eq_mul]
  ring

section CircleBounds

theorem point_add (t u : ℝ) : point (t+u) = point t*point u := by
  unfold point
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]

theorem point_difference_norm (t u : ℝ) :
    ‖point t-point u‖ = 2*|Real.sin ((t-u)/2)| := by
  let m := (t+u)/2
  let z := (t-u)/2
  have h1 : m+z=t := by dsimp [m,z]; ring
  have h2 : m+(-z)=u := by dsimp [m,z]; ring
  have hd : point t-point u = point m*(point z-point (-z)) := by
    rw [mul_sub, ← point_add, ← point_add, h1,h2]
  have hs : point z-point (-z) = (2:ℂ)*(Real.sin z:ℂ)*I := by
    unfold point
    simp only [Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos]
    ring
  rw [hd,hs]
  rw [norm_mul, norm_point, one_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  norm_num [z]

/-- The chord is comparable to angular distance on the centered
period, using the actual circle and Jordan's inequality. -/
theorem point_difference_bounds (t u : ℝ) (h : |t-u| ≤ Real.pi) :
    (2/Real.pi)*|t-u| ≤ ‖point t-point u‖ ∧
      ‖point t-point u‖ ≤ |t-u| := by
  have hh : |(t-u)/2| ≤ Real.pi/2 := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  rw [point_difference_norm]
  constructor
  · calc
      (2/Real.pi)*|t-u| = 2*((2/Real.pi)*|(t-u)/2|) := by
        rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin hh) zero_le_two
  · calc
      2*|Real.sin ((t-u)/2)| ≤ 2*|(t-u)/2| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two
      _ = _ := by rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; ring

theorem norm_pairWeight (c θ : ℝ) (w : ℂ) :
    ‖pairWeight c θ w‖ = ‖point θ-w‖ ^ (2*c) := by
  rw [pairWeight_real, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Complex.normSq_nonneg _) _),
    Complex.normSq_eq_norm_sq, ← Real.rpow_natCast_mul (norm_nonneg _) 2, Nat.cast_ofNat]

/-- The actual derivative magnitude has a singularity of exponent
2c−1, plus the continuous term of exponent 2c. -/
theorem norm_pairWeight_deriv_le (c t u : ℝ) (hc : 0 < c)
    (hneq : point t ≠ point u) :
    ‖deriv (fun θ => pairWeight c θ (point u)) t‖ ≤
      c*(2*‖point t-point u‖^(2*c-1) + ‖point t-point u‖^(2*c)) := by
  rw [(pairWeight_hasDerivAt c t (point u) (norm_point u) hneq).deriv]
  let r := ‖point t-point u‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hneq)
  have h1 : ‖2*point t/(point t-point u)-1‖ ≤ 2/r+1 := by
    calc
      _ ≤ ‖2*point t/(point t-point u)‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = _ := by simp [norm_div,norm_mul,r]
  simp only [norm_mul,norm_pairWeight,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hc]
  rw [← mul_assoc]
  change r^(2*c)*c*‖2*point t/(point t-point u)-1‖ ≤ _
  calc
    _ ≤ r^(2*c)*c*(2/r+1) := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (Real.rpow_nonneg hr.le _) hc.le)
    _ = _ := by
      change _ = c*(2*r^(2*c-1)+r^(2*c))
      rw [Real.rpow_sub_one hr.ne' (2*c)]
      ring

/-- Uniform collision majorant on a centered period. This is the
actual estimate claimed in the original proof, with a concrete
constant depending on c (not on the fixed angle u). -/
noncomputable def pairBound (c : ℝ) : ℝ :=
  c*(2*(max 1 ((2/Real.pi)^(2*c-1)))+Real.pi)

theorem pairDerivative_centered_bound (c t u : ℝ) (hc : 0 < c)
    (h0 : t≠u) (hπ : |t-u| ≤ Real.pi) :
    ‖deriv (fun θ => pairWeight c θ (point u)) t‖ ≤
      pairBound c * |t-u|^(2*c-1) := by
  let δ := |t-u|
  let r := ‖point t-point u‖
  let e := 2*c-1
  have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr h0)
  obtain ⟨hl,hu⟩ := point_difference_bounds t u hπ
  have h2pi : 0 < 2/Real.pi := by positivity
  have hr : 0 < r := (mul_pos h2pi hδ).trans_le hl
  have hn : point t ≠ point u := by
    intro he
    simp [r,he] at hr
  have hE : r^e ≤ (max 1 ((2/Real.pi)^e))*δ^e := by
    by_cases he : 0 ≤ e
    · calc
        _ ≤ δ^e := Real.rpow_le_rpow hr.le hu he
        _ = 1*δ^e := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hδ.le _)
    · calc
        _ ≤ ((2/Real.pi)*δ)^e := Real.rpow_le_rpow_of_nonpos (mul_pos h2pi hδ) hl (le_of_not_ge he)
        _ = ((2/Real.pi)^e)*δ^e := Real.mul_rpow h2pi.le hδ.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hδ.le _)
  have hC : r^(2*c) ≤ Real.pi*δ^e := by
    calc
      _ ≤ δ^(2*c) := Real.rpow_le_rpow hr.le hu (by positivity)
      _ = δ^(e+1) := by congr 1; dsimp [e]; ring
      _ = δ^e*δ := by rw [Real.rpow_add hδ, Real.rpow_one]
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hπ (Real.rpow_nonneg hδ.le _)
  calc
    _ ≤ c*(2*r^e+r^(2*c)) := norm_pairWeight_deriv_le c t u hc hn
    _ ≤ c*(2*(max 1 ((2/Real.pi)^e))*δ^e + Real.pi*δ^e) := by
      apply mul_le_mul_of_nonneg_left _ hc.le
      rw [mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left hE zero_le_two) hC
    _ = _ := by unfold pairBound; dsimp [δ,e]; ring

/-- Differentiation commutes with a real translation even at points
where the derivative is defined by zero; therefore the derivative of
a periodic function is periodic. -/
theorem periodic_deriv (f : ℝ → ℂ) (T : ℝ) (h : Function.Periodic f T) :
    Function.Periodic (deriv f) T := by
  intro t
  rw [← deriv_comp_add_const]
  exact congrArg (fun g : ℝ → ℂ => deriv g t) (funext h)

theorem pairDerivative_intervalIntegrable (c u : ℝ) (hc : 0 < c)
    (a b : ℝ) :
    IntervalIntegrable (deriv (fun θ => pairWeight c θ (point u))) volume a b := by
  have hh : IntervalIntegrable (deriv (fun θ => pairWeight c θ (point u)))
      volume (u-Real.pi) (u+Real.pi) := by
    apply collision_dominated_integrable _ c u Real.pi (pairBound c) hc Real.pi_pos.le
    · exact aestronglyMeasurable_deriv _ _
    · filter_upwards [ae_restrict_mem measurableSet_uIoc,
        ae_mono Measure.restrict_le_self (show ∀ᵐ t ∂volume, t ≠ u by rw [ae_iff]; simp)] with t ht hne
      have hle : u-Real.pi ≤ u+Real.pi := by linarith [Real.pi_pos]
      rw [uIoc_of_le hle] at ht
      apply pairDerivative_centered_bound c t u hc hne
      rw [abs_le]
      constructor <;> linarith [ht.1,ht.2]
  have hperiod := periodic_deriv (fun θ => pairWeight c θ (point u)) _ (pairWeight_periodic c _)
  have hh' : IntervalIntegrable (deriv (fun θ => pairWeight c θ (point u)))
      volume (u-Real.pi) ((u-Real.pi)+2*Real.pi) := by
    convert hh using 1 <;> ring
  exact hperiod.intervalIntegrable Real.two_pi_pos hh' a b

/-- The period-centered singular-distance power itself is integrable
for exponent e>-1. The comparison is explicit and uniform in the
fixed angle. -/
theorem distancePower_intervalIntegrable (e u : ℝ) (he : -1 < e) (a b : ℝ) :
    IntervalIntegrable (fun t => ‖point t-point u‖^e) volume a b := by
  have hbase : IntervalIntegrable (fun t : ℝ => |t-u|^e) volume (u-Real.pi) (u+Real.pi) := by
    have hc : 0 < (e+1)/2 := by linarith
    have hh := collision_majorant_integrable ((e+1)/2) u Real.pi hc Real.pi_pos.le
    rw [show 2*((e+1)/2)-1=e by ring] at hh
    exact hh
  let M := max 1 ((2/Real.pi)^e)
  have hint : IntervalIntegrable (fun t => ‖point t-point u‖^e) volume (u-Real.pi) (u+Real.pi) := by
    apply (hbase.const_mul M).mono_fun'
    · exact ((point_continuous.sub continuous_const).norm.measurable.pow_const e).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_uIoc,
        ae_mono Measure.restrict_le_self (show ∀ᵐ t ∂volume, t ≠ u by rw [ae_iff]; simp)] with t ht hne
      have hle : u-Real.pi ≤ u+Real.pi := by linarith [Real.pi_pos]
      rw [uIoc_of_le hle] at ht
      have hπ : |t-u| ≤ Real.pi := by rw [abs_le]; constructor <;> linarith [ht.1,ht.2]
      obtain ⟨hl,hu⟩ := point_difference_bounds t u hπ
      have hδ : 0 < |t-u| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have h2pi : 0 < 2/Real.pi := by positivity
      have hr : 0 < ‖point t-point u‖ := (mul_pos h2pi hδ).trans_le hl
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr.le _)]
      by_cases he' : 0 ≤ e
      · calc
          _ ≤ |t-u|^e := Real.rpow_le_rpow hr.le hu he'
          _ = 1*|t-u|^e := (one_mul _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hδ.le _)
      · calc
          _ ≤ ((2/Real.pi)*|t-u|)^e :=
            Real.rpow_le_rpow_of_nonpos (mul_pos h2pi hδ) hl (le_of_not_ge he')
          _ = ((2/Real.pi)^e)*|t-u|^e := Real.mul_rpow h2pi.le hδ.le
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hδ.le _)
  have hp : Function.Periodic (fun t => ‖point t-point u‖^e) (2*Real.pi) := by
    intro t; simp [point_periodic t]
  have hint' : IntervalIntegrable (fun t => ‖point t-point u‖^e)
      volume (u-Real.pi) ((u-Real.pi)+2*Real.pi) := by
    convert hint using 1 <;> ring
  exact hp.intervalIntegrable Real.two_pi_pos hint' a b

end CircleBounds

section CircleWeight

variable {A I : Type*} [Fintype A] [LinearOrder A] [Fintype I] [DecidableEq I]

/-- Three kinds of factors in the actual periodic weight: y_a^D,
binomial factors (1-x_j/y_a)^c, and positive collision factors.
Unordered pairs are counted once by the finite linear order. -/
abbrev CircleIndex (A I : Type*) := A ⊕ ((A × I) ⊕ (A × A))

noncomputable def circleFactor (c : ℝ) (D : ℕ) (x : I → ℂ) (θ : A → ℝ) :
    CircleIndex A I → ℂ
  | .inl a => point (θ a)^D
  | .inr (.inl (a,j)) => binomialFactor c (θ a) (x j)
  | .inr (.inr (a,b)) =>
      if a<b then pairWeight c (θ a) (point (θ b)) else 1

noncomputable def circlePhi (c : ℝ) (D : ℕ) (x : I → ℂ) (θ : A → ℝ) : ℂ :=
  ∏ p : CircleIndex A I, circleFactor c D x θ p

/-- Literal factorization into the three products used in the
original circular integral. -/
theorem circlePhi_factorization (c : ℝ) (D : ℕ) (x : I → ℂ) (θ : A → ℝ) :
    circlePhi c D x θ =
      (∏ a, point (θ a)^D) *
      (∏ a, ∏ j, binomialFactor c (θ a) (x j)) *
      (∏ a, ∏ b ∈ Finset.univ.filter (fun b => a<b), pairWeight c (θ a) (point (θ b))) := by
  unfold circlePhi
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, circleFactor, Finset.prod_filter]
  ring

theorem circleFactor_continuous (c : ℝ) (hc : 0 < c) (D : ℕ) (x : I → ℂ)
    (hx : ∀ j, ‖x j‖ < 1) (p : CircleIndex A I) :
    Continuous (fun θ : A → ℝ => circleFactor c D x θ p) := by
  rcases p with a | ⟨a,j⟩ | ⟨a,b⟩
  · exact (point_continuous.comp (continuous_apply a)).pow D
  · exact (binomialFactor_continuous_angle c (x j) (hx j)).comp (continuous_apply a)
  · by_cases h : a < b
    · simp only [circleFactor, h, if_pos, pairWeight_real]
      apply Complex.continuous_ofReal.comp
      simp_rw [Complex.normSq_eq_norm_sq]
      exact (Real.continuous_rpow_const hc.le).comp
        (((point_continuous.comp (continuous_apply a)).sub
        (point_continuous.comp (continuous_apply b))).norm.pow 2)
    · simpa [circleFactor,h] using (continuous_const : Continuous (fun _ : A → ℝ => (1:ℂ)))

theorem circlePhi_continuous (c : ℝ) (hc : 0 < c) (D : ℕ) (x : I → ℂ)
    (hx : ∀ j, ‖x j‖ < 1) :
    Continuous (fun θ : A → ℝ => circlePhi c D x θ) := by
  exact continuous_finset_prod _ (fun p _ => circleFactor_continuous c hc D x hx p)

theorem circlePhi_periodic_update (c : ℝ) (D : ℕ) (x : I → ℂ) (θ : A → ℝ) (a : A) :
    Function.Periodic (fun t => circlePhi c D x (Function.update θ a t)) (2*Real.pi) := by
  intro t
  have hpoint : ∀ b, point (Function.update θ a (t+2*Real.pi) b) =
      point (Function.update θ a t b) := by
    intro b
    by_cases h : b=a
    · subst b
      rw [Function.update_self, Function.update_self]
      exact point_periodic t
    · rw [Function.update_of_ne h, Function.update_of_ne h]
  unfold circlePhi
  apply Finset.prod_congr rfl
  intro p hp
  rcases p with b | ⟨b,j⟩ | ⟨b,d⟩ <;>
    simp only [circleFactor,binomialFactor,pairWeight,pairBase,hpoint]

/-- The ordinary logarithmic derivative of an individual factor under
variation of the angular coordinate a. -/
noncomputable def pairAngleLog (c : ℝ) (θ : A → ℝ) (a b : A) : ℂ :=
  (c:ℂ)*Complex.I*(2*point (θ a)/(point (θ a)-point (θ b))-1)

noncomputable def angleLog (c : ℝ) (D : ℕ) (x : I → ℂ) (θ : A → ℝ) (a : A) :
    CircleIndex A I → ℂ
  | .inl b => if b=a then Complex.I*(D:ℂ) else 0
  | .inr (.inl (b,j)) => if b=a then (c:ℂ)*Complex.I*x j/(point (θ a)-x j) else 0
  | .inr (.inr (b,d)) =>
      if b<d then
        if b=a then pairAngleLog c θ a d
        else if d=a then pairAngleLog c θ a b else 0
      else 0

/-- The derivative of every factor in the actual periodic expression,
with no appeal to a multivalued continuation. -/
theorem circleFactor_hasDerivAt_angle (c : ℝ) (D : ℕ) (x : I → ℂ)
    (θ : A → ℝ) (a : A) (p : CircleIndex A I)
    (hx : ∀ j, ‖x j‖ < 1)
    (hθ : ∀ b ≠ a, point (θ a) ≠ point (θ b)) :
    HasDerivAt (fun t => circleFactor c D x (Function.update θ a t) p)
      (circleFactor c D x θ p * angleLog c D x θ a p) (θ a) := by
  rcases p with b | ⟨b,j⟩ | ⟨b,d⟩
  · by_cases h : b=a
    · subst b
      simpa [circleFactor,angleLog] using point_pow_hasDerivAt D (θ a)
    · simpa [circleFactor,angleLog,h] using hasDerivAt_const (θ a) (point (θ b)^D)
  · by_cases h : b=a
    · subst b
      simpa [circleFactor,angleLog] using binomialFactor_hasDerivAt_angle c (θ a) (x j) (hx j)
    · simpa [circleFactor,angleLog,h] using hasDerivAt_const (θ a) (binomialFactor c (θ b) (x j))
  · by_cases hbd : b<d
    · by_cases hb : b=a
      · subst b
        have hd : d≠a := ne_of_gt hbd
        simpa [circleFactor,angleLog,hbd,hd,pairAngleLog] using
          pairWeight_hasDerivAt c (θ a) (point (θ d)) (norm_point _) (hθ d hd)
      · by_cases hd : d=a
        · subst d
          have hh := pairWeight_hasDerivAt c (θ a) (point (θ b)) (norm_point _) (hθ b hb)
          simp only [circleFactor,angleLog,hbd,if_pos,hb,if_false,Function.update_of_ne,
            Function.update_self,pairAngleLog]
          have hu : ∀ t, Function.update θ a t b = θ b := fun t => Function.update_of_ne hb _ _
          simp_rw [hu, pairWeight_symm c (θ b)]
          exact hh
        · simpa [circleFactor,angleLog,hbd,hb,hd] using
            hasDerivAt_const (θ a) (pairWeight c (θ b) (point (θ d)))
    · simpa [circleFactor,angleLog,hbd] using hasDerivAt_const (θ a) (1:ℂ)

theorem circlePhi_hasDerivAt_angle_raw (c : ℝ) (D : ℕ) (x : I → ℂ)
    (θ : A → ℝ) (a : A) (hx : ∀ j, ‖x j‖ < 1)
    (hθ : ∀ b ≠ a, point (θ a) ≠ point (θ b)) :
    HasDerivAt (fun t => circlePhi c D x (Function.update θ a t))
      (circlePhi c D x θ * ∑ p, angleLog c D x θ a p) (θ a) := by
  let f : CircleIndex A I → ℝ → ℂ := fun p t => circleFactor c D x (Function.update θ a t) p
  let g : CircleIndex A I → ℂ := angleLog c D x θ a
  have he : Function.update θ a (θ a) = θ := by
    funext b
    by_cases h:b=a <;> simp [h]
  have h := hasDerivAt_product_log_real f g (θ a) (by
    intro p
    simpa [f,g,he] using circleFactor_hasDerivAt_angle c D x θ a p hx hθ)
  simpa [f,g,he,circlePhi] using h

/-- Only the binomial factors contribute under x_i differentiation. -/
noncomputable def xLog (c : ℝ) (x : I → ℂ) (θ : A → ℝ) (i : I) :
    CircleIndex A I → ℂ
  | .inr (.inl (b,j)) => if j=i then -(c:ℂ)*P (x i) (point (θ b)) else 0
  | _ => 0

theorem circleFactor_hasDerivAt_x (c : ℝ) (D : ℕ) (x : I → ℂ)
    (θ : A → ℝ) (i : I) (p : CircleIndex A I) (hx : ‖x i‖ < 1) :
    HasDerivAt (fun z => circleFactor c D (Function.update x i z) θ p)
      (circleFactor c D x θ p * xLog c x θ i p) (x i) := by
  rcases p with b | ⟨b,j⟩ | ⟨b,d⟩
  · simpa [circleFactor,xLog] using hasDerivAt_const (x i) (point (θ b)^D)
  · by_cases h:j=i
    · subst j
      simpa [circleFactor,xLog] using binomialFactor_hasDerivAt_x c (θ b) (x i) hx
    · simpa [circleFactor,xLog,h] using hasDerivAt_const (x i) (binomialFactor c (θ b) (x j))
  · simpa [circleFactor,xLog] using hasDerivAt_const (x i)
      (if b<d then pairWeight c (θ b) (point (θ d)) else 1)

theorem sum_xLog (c : ℝ) (x : I → ℂ) (θ : A → ℝ) (i : I) :
    (∑ p : CircleIndex A I, xLog c x θ i p) = -(c:ℂ)*∑ a, P (x i) (point (θ a)) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, xLog, Finset.sum_const_zero, zero_add, add_zero]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hne; simp [hne]
  · simp

theorem circlePhi_hasDerivAt_x (c : ℝ) (D : ℕ) (x : I → ℂ)
    (θ : A → ℝ) (i : I) (hx : ‖x i‖ < 1) :
    HasDerivAt (fun z => circlePhi c D (Function.update x i z) θ)
      (circlePhi c D x θ * (-(c:ℂ)*∑ a, P (x i) (point (θ a)))) (x i) := by
  let f : CircleIndex A I → ℂ → ℂ := fun p z => circleFactor c D (Function.update x i z) θ p
  let g : CircleIndex A I → ℂ := xLog c x θ i
  have he : Function.update x i (x i) = x := by
    funext j
    by_cases h:j=i <;> simp [h]
  have h := hasDerivAt_product_log f g (x i) (by
    intro p
    simpa [f,g,he] using circleFactor_hasDerivAt_x c D x θ i p hx)
  simp only [f,g,he] at h
  rw [sum_xLog] at h
  exact h

/-- Each ordered pair contributes to the varying angular argument
exactly once, irrespective of its order. -/
theorem anglePair_entry (c : ℝ) (D : ℕ) (x : I → ℂ) (θ : A → ℝ) (a b d : A) :
    angleLog c D x θ a (.inr (.inr (b,d))) =
      (if d=a then (if b<a then pairAngleLog c θ a b else 0) else 0) +
      (if b=a then (if a<d then pairAngleLog c θ a d else 0) else 0) := by
  by_cases hb:b=a
  · subst b
    by_cases hd:d=a
    · subst d; simp [angleLog]
    · by_cases hlt : a<d <;> simp [angleLog,hd,hlt]
  · by_cases hd:d=a
    · subst d
      by_cases hlt:b<a <;> simp [angleLog,hb,hlt]
    · by_cases hlt:b<d <;> simp [angleLog,hb,hd,hlt]

theorem anglePair_sum (c : ℝ) (D : ℕ) (x : I → ℂ) (θ : A → ℝ) (a : A) :
    (∑ p : A × A, angleLog c D x θ a (.inr (.inr p))) =
      ∑ b ∈ Finset.univ.erase a, pairAngleLog c θ a b := by
  rw [Fintype.sum_prod_type]
  simp_rw [anglePair_entry, Finset.sum_add_distrib]
  have h1 : (∑ b : A, ∑ d : A, if d=a then
      (if b<a then pairAngleLog c θ a b else 0) else 0) =
      ∑ b, if b<a then pairAngleLog c θ a b else 0 := by
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.sum_eq_single a]
    · simp
    · intro d hd hne; simp [hne]
    · simp
  have h2 : (∑ b : A, ∑ d : A, if b=a then
      (if a<d then pairAngleLog c θ a d else 0) else 0) =
      ∑ d, if a<d then pairAngleLog c θ a d else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.sum_eq_single a]
    · simp
    · intro b hb hne; simp [hne]
    · simp
  rw [h1,h2, ← Finset.sum_add_distrib]
  have hf : Finset.univ.erase a = Finset.univ.filter (fun b => b≠a) := by
    ext b; simp
  rw [hf,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b hb
  rcases lt_trichotomy b a with h | h | h
  · simp [h,ne_of_lt h, not_lt_of_gt h]
  · subst b; simp
  · simp [h,ne_of_gt h, not_lt_of_gt h]

/-- Collect the literal logarithmic derivatives of each of the three
groups of factors. -/
theorem sum_angleLog_raw (c : ℝ) (D : ℕ) (x : I → ℂ) (θ : A → ℝ) (a : A) :
    (∑ p : CircleIndex A I, angleLog c D x θ a p) =
      Complex.I*(D:ℂ) +
      (∑ j, (c:ℂ)*Complex.I*x j/(point (θ a)-x j)) +
      (∑ b ∈ Finset.univ.erase a, pairAngleLog c θ a b) := by
  simp only [Fintype.sum_sum_type]
  rw [anglePair_sum]
  have hpow : (∑ b : A, angleLog c D x θ a (.inl b)) = Complex.I*(D:ℂ) := by
    rw [Finset.sum_eq_single a]
    · simp [angleLog]
    · intro b hb hne; simp [angleLog,hne]
    · simp
  have hbin : (∑ p : A × I, angleLog c D x θ a (.inr (.inl p))) =
      ∑ j, (c:ℂ)*Complex.I*x j/(point (θ a)-x j) := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_eq_single a]
    · simp [angleLog]
    · intro b hb hne; simp [angleLog,hne]
    · simp
  rw [hpow,hbin]
  ring

/-- The essential D=c(n+s-1) identity cancels the entire angular
correction. This yields the same logarithmic derivative as the
local hypergeometric weight, now for the actual periodic expression. -/
theorem sum_angleLog_exact (c : ℝ) (D : ℕ) (x : I → ℂ) (θ : A → ℝ) (a : A)
    (hD : (D:ℝ) = c*((Fintype.card I : ℝ)+(Fintype.card A : ℝ)-1))
    (hx : ∀ j, ‖x j‖ < 1) :
    (∑ p : CircleIndex A I, angleLog c D x θ a p) =
      point (θ a)*Complex.I*
        ((c:ℂ)*(∑ j, P (x j) (point (θ a))) +
          2*(c:ℂ)*(∑ b ∈ Finset.univ.erase a, (point (θ a)-point (θ b))⁻¹)) := by
  rw [sum_angleLog_raw]
  let z := point (θ a)
  have hbin : (∑ j, (c:ℂ)*Complex.I*x j/(z-x j)) =
       (c:ℂ)*Complex.I*(z*(∑ j, P (x j) z) - (Fintype.card I : ℂ)) := by
    calc
      _ = ∑ j, (c:ℂ)*Complex.I*(z*P (x j) z-1) := by
        apply Finset.sum_congr rfl
        intro j hj
        unfold P
        have hne : z-x j ≠ 0 := sub_ne_zero.mpr (Ne.symm (x_ne_point (θ a) (x j) (hx j)))
        field_simp [hne] <;> ring
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp
  have hpair : (∑ b ∈ Finset.univ.erase a, pairAngleLog c θ a b) =
      (c:ℂ)*Complex.I*(2*z*(∑ b ∈ Finset.univ.erase a, (z-point (θ b))⁻¹) -
        ((Finset.univ.erase a).card : ℂ)) := by
    unfold pairAngleLog
    simp only [div_eq_mul_inv]
    change (∑ b ∈ Finset.univ.erase a,
      (c:ℂ)*Complex.I*(2*z*(z-point (θ b))⁻¹-1)) = _
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    simp
  have hcard : ((Finset.univ.erase a).card : ℂ) = (Fintype.card A : ℂ)-1 := by
    have hA : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨a⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Nat.cast_sub (Nat.succ_le_iff.mpr hA)]
    simp
  have hDc : (D:ℂ) = (c:ℂ)*((Fintype.card I:ℂ)+(Fintype.card A:ℂ)-1) := by
    exact_mod_cast hD
  change Complex.I*(D:ℂ) + (∑ j, (c:ℂ)*Complex.I*x j/(z-x j)) + _ = _
  rw [hbin,hpair,hcard,hDc]
  change _ = z*Complex.I*((c:ℂ)*(∑ j, P (x j) z) +
    2*(c:ℂ)*(∑ b ∈ Finset.univ.erase a, (z-point (θ b))⁻¹))
  ring

/-- Exact angular derivative of the actual periodic weight. -/
theorem circlePhi_hasDerivAt_angle (c : ℝ) (D : ℕ) (x : I → ℂ)
    (θ : A → ℝ) (a : A)
    (hD : (D:ℝ) = c*((Fintype.card I : ℝ)+(Fintype.card A : ℝ)-1))
    (hx : ∀ j, ‖x j‖ < 1)
    (hθ : ∀ b ≠ a, point (θ a) ≠ point (θ b)) :
    HasDerivAt (fun t => circlePhi c D x (Function.update θ a t))
      (circlePhi c D x θ * (point (θ a)*Complex.I*
        ((c:ℂ)*(∑ j, P (x j) (point (θ a))) +
          2*(c:ℂ)*(∑ b ∈ Finset.univ.erase a, (point (θ a)-point (θ b))⁻¹))))
        (θ a) := by
  have h := circlePhi_hasDerivAt_angle_raw c D x θ a hx hθ
  rw [sum_angleLog_exact c D x θ a hD hx] at h
  exact h

/-- Actual circle values of a vector of angles. -/
noncomputable def circleValues (θ : A → ℝ) : A → ℂ := point ∘ θ

/-- The literal rational kernel on the circles. -/
noncomputable def circleKernel (x : I → ℂ) (θ : A → ℝ) (l : A → I) : ℂ :=
  kernel x (circleValues θ) l

/-- The product Phi-hat K before multiplying the angular density
of the differential dy/(2πi). -/
noncomputable def weightedKernel (c : ℝ) (D : ℕ) (x : I → ℂ)
    (θ : A → ℝ) (l : A → I) : ℂ :=
  circlePhi c D x θ * circleKernel x θ l

theorem circleKernel_continuous (x : I → ℂ) (l : A → I) (hx : ∀ j, ‖x j‖ < 1) :
    Continuous (fun θ : A → ℝ => circleKernel x θ l) := by
  unfold circleKernel kernel
  apply continuous_finset_prod _ _
  intro a ha
  unfold P circleValues
  apply Continuous.inv₀
  · exact (point_continuous.comp (continuous_apply a)).sub continuous_const
  · intro θ
    exact sub_ne_zero.mpr (Ne.symm (x_ne_point (θ a) (x (l a)) (hx _)))

theorem circleKernel_periodic_update (x : I → ℂ) (θ : A → ℝ) (l : A → I) (a : A) :
    Function.Periodic (fun t => circleKernel x (Function.update θ a t) l) (2*Real.pi) := by
  intro t
  unfold circleKernel kernel circleValues
  apply Finset.prod_congr rfl
  intro b hb
  by_cases he : b=a
  · subst b
    simp [point_periodic t]
  · simp [he]

theorem weightedKernel_continuous (c : ℝ) (hc : 0 < c) (D : ℕ) (x : I → ℂ)
    (l : A → I) (hx : ∀ j, ‖x j‖ < 1) :
    Continuous (fun θ => weightedKernel c D x θ l) :=
  (circlePhi_continuous c hc D x hx).mul (circleKernel_continuous x l hx)

theorem weightedKernel_periodic_update (c : ℝ) (D : ℕ) (x : I → ℂ)
    (θ : A → ℝ) (l : A → I) (a : A) :
    Function.Periodic (fun t => weightedKernel c D x (Function.update θ a t) l) (2*Real.pi) := by
  intro t
  exact congrArg₂ (·*·) (circlePhi_periodic_update c D x θ a t)
    (circleKernel_periodic_update x θ l a t)

theorem circleValues_update (θ : A → ℝ) (a : A) (t : ℝ) :
    circleValues (Function.update θ a t) = Function.update (circleValues θ) a (point t) := by
  funext b
  by_cases h:b=a
  · subst b; simp [circleValues]
  · simp [circleValues,h]

/-- The exact derivative of K along a single angular coordinate;
the extra factor i y_a comes from actual differentiation of point. -/
theorem circleKernel_hasDerivAt_angle (x : I → ℂ) (θ : A → ℝ) (l : A → I) (a : A)
    (hx : ∀ j, ‖x j‖ < 1) :
    HasDerivAt (fun t => circleKernel x (Function.update θ a t) l)
      (point (θ a)*Complex.I*(-(circleKernel x θ l * P (x (l a)) (point (θ a))))) (θ a) := by
  have hxy : ∀ b j, circleValues θ b ≠ x j := fun b j =>
    Ne.symm (x_ne_point (θ b) (x j) (hx j))
  have hk := kernel_hasDerivAt_y x (circleValues θ) l a hxy
  have h := hk.scomp (θ a) (point_hasDerivAt (θ a))
  convert h using 1
  · funext t
    unfold circleKernel
    rw [circleValues_update]
    rfl

theorem circleKernel_hasDerivAt_x (x : I → ℂ) (θ : A → ℝ) (l : A → I) (i : I)
    (hx : ∀ j, ‖x j‖ < 1) :
    HasDerivAt (fun z => circleKernel (Function.update x i z) θ l)
      (circleKernel x θ l * ∑ a ∈ occurrences l i, P (x i) (point (θ a))) (x i) := by
  have hxy : ∀ b j, circleValues θ b ≠ x j := fun b j =>
    Ne.symm (x_ne_point (θ b) (x j) (hx j))
  exact kernel_hasDerivAt_x x (circleValues θ) l i hxy

/-- Actual x derivative of Phi-hat K. -/
theorem weightedKernel_hasDerivAt_x (c : ℝ) (D : ℕ) (x : I → ℂ)
    (θ : A → ℝ) (l : A → I) (i : I) (hx : ∀ j, ‖x j‖ < 1) :
    HasDerivAt (fun z => weightedKernel c D (Function.update x i z) θ l)
      (weightedKernel c D x θ l *
        (-(c:ℂ)*(∑ a, P (x i) (point (θ a))) +
          ∑ a ∈ occurrences l i, P (x i) (point (θ a)))) (x i) := by
  have he : Function.update x i (x i) = x := by
    funext j; by_cases h:j=i <;> simp [h]
  have h := (circlePhi_hasDerivAt_x c D x θ i (hx i)).mul
    (circleKernel_hasDerivAt_x x θ l i hx)
  convert h using 1
  rw [he]
  unfold weightedKernel
  ring

/-- Actual angular derivative of Phi-hat K. -/
theorem weightedKernel_hasDerivAt_angle (c : ℝ) (D : ℕ) (x : I → ℂ)
    (θ : A → ℝ) (l : A → I) (a : A)
    (hD : (D:ℝ) = c*((Fintype.card I : ℝ)+(Fintype.card A : ℝ)-1))
    (hx : ∀ j, ‖x j‖ < 1)
    (hθ : ∀ b ≠ a, point (θ a) ≠ point (θ b)) :
    HasDerivAt (fun t => weightedKernel c D x (Function.update θ a t) l)
      (point (θ a)*Complex.I * weightedKernel c D x θ l *
        ((c:ℂ)*(∑ j, P (x j) (point (θ a))) +
          2*(c:ℂ)*(∑ b ∈ Finset.univ.erase a, (point (θ a)-point (θ b))⁻¹)
          - P (x (l a)) (point (θ a)))) (θ a) := by
  have he : Function.update θ a (θ a) = θ := by
    funext b; by_cases h:b=a <;> simp [h]
  have h := (circlePhi_hasDerivAt_angle c D x θ a hD hx hθ).mul
    (circleKernel_hasDerivAt_angle x θ l a hx)
  convert h using 1
  rw [he]
  unfold weightedKernel
  ring

/-- The complete unsymmetrized differential identity on the circles.
Each angular derivative is divided by i y_a, the exact complex
coordinate Jacobian. The identity uses actual Mathlib derivatives. -/
theorem weightedKernel_differential (c : ℝ) (D : ℕ) (x : I → ℂ)
    (θ : A → ℝ) (l : A → I) (i : I)
    (hD : (D:ℝ) = c*((Fintype.card I : ℝ)+(Fintype.card A : ℝ)-1))
    (hx : ∀ j, ‖x j‖ < 1) (hθ : Function.Injective (circleValues θ)) :
    deriv (fun z => weightedKernel c D (Function.update x i z) θ l) (x i) +
      ∑ a ∈ occurrences l i,
        deriv (fun t => weightedKernel c D x (Function.update θ a t) l) (θ a) /
          (point (θ a)*Complex.I) =
      (c:ℂ)*weightedKernel c D x θ l *
        (singleLog x (circleValues θ) l i + 2*pairLog (circleValues θ) l i) := by
  rw [(weightedKernel_hasDerivAt_x c D x θ l i hx).deriv]
  have ha : ∀ a ∈ occurrences l i,
      deriv (fun t => weightedKernel c D x (Function.update θ a t) l) (θ a) /
          (point (θ a)*Complex.I) =
      weightedKernel c D x θ l *
        ((c:ℂ)*(∑ j, P (x j) (point (θ a))) +
          2*(c:ℂ)*(∑ b ∈ Finset.univ.erase a, (point (θ a)-point (θ b))⁻¹)
          - P (x i) (point (θ a))) := by
    intro a ha
    rw [(weightedKernel_hasDerivAt_angle c D x θ l a hD hx (fun b hb => hθ.ne (Ne.symm hb))).deriv,
      (mem_occurrences l i a).mp ha]
    field_simp [point_ne_zero (θ a), Complex.I_ne_zero] <;> ring
  rw [Finset.sum_congr rfl ha, ← Finset.mul_sum]
  unfold singleLog pairLog circleValues
  simp only [Function.comp_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  rw [← Finset.sum_filter]
  simp only [occurrences]
  -- Add the erased diagonal (zero) in the ordered pair sum.
  have hpair (a : A) : (∑ b ∈ Finset.univ.erase a, (point (θ a)-point (θ b))⁻¹) =
      ∑ b, (point (θ a)-point (θ b))⁻¹ := by
    rw [← Finset.sum_erase_add Finset.univ (fun b => (point (θ a)-point (θ b))⁻¹) (Finset.mem_univ a)]
    simp
  simp_rw [hpair, ← Finset.mul_sum]
  ring

/-- The exact primitive for the other variables fixed in the
y_a-derivative term, with the differential factors for the other
circle variables already included. -/
noncomputable def angularPrimitive (c : ℝ) (D : ℕ) (x : I → ℂ)
    (θ : A → ℝ) (l : A → I) (a : A) (t : ℝ) : ℂ :=
  weightedKernel c D x (Function.update θ a t) l *
    ∏ b ∈ Finset.univ.erase a, point (θ b)

theorem angularPrimitive_continuous (c : ℝ) (hc : 0 < c) (D : ℕ) (x : I → ℂ)
    (θ : A → ℝ) (l : A → I) (a : A) (hx : ∀ j, ‖x j‖ < 1) :
    Continuous (angularPrimitive c D x θ l a) := by
  have hu : Continuous (fun t => Function.update θ a t) := by
    apply continuous_pi
    intro b
    by_cases h:b=a
    · subst b
      have he : (fun t => Function.update θ a t a) = id := by funext t; simp
      rw [he]
      exact continuous_id
    · have he : (fun t => Function.update θ a t b) = fun _ => θ b := by
        funext t
        exact Function.update_of_ne h _ _
      rw [he]
      exact continuous_const
  exact ((weightedKernel_continuous c hc D x l hx).comp hu).mul continuous_const

theorem angularPrimitive_periodic (c : ℝ) (D : ℕ) (x : I → ℂ)
    (θ : A → ℝ) (l : A → I) (a : A) :
    Function.Periodic (angularPrimitive c D x θ l a) (2*Real.pi) := by
  intro t
  exact congrArg (fun v => v * ∏ b ∈ Finset.univ.erase a, point (θ b))
    (weightedKernel_periodic_update c D x θ l a t)

/-- A circle point has only countably many inverse angles, so those
angles form a null set for Lebesgue measure. -/
theorem ae_point_ne (u : ℝ) : ∀ᵐ t ∂volume, point t ≠ point u := by
  rw [ae_iff]
  simp only [not_not]
  have hc : Set.Countable ((circleMap 0 1) ⁻¹' {point u}) :=
    Set.Countable.preimage_circleMap (R := 1) (Set.countable_singleton _) 0 one_ne_zero
  have he : {t | point t = point u} = (circleMap 0 1) ⁻¹' {point u} := by
    ext t
    simp [point,circleMap]
  rw [he]
  exact hc.measure_zero volume

theorem ae_variable_noncollision (θ : A → ℝ) (a : A) :
    ∀ᵐ t ∂volume, ∀ b ≠ a, point t ≠ point (θ b) := by
  rw [ae_all_iff]
  intro b
  exact (ae_point_ne (θ b)).mono (fun t h _ => h)

/-- Finite products of continuous functions with integrable
derivatives and a.e. differentiability have integrable derivative.
The integrable sum is the actual product rule, valid almost
everywhere even when factors fail to be differentiable at collisions. -/
theorem intervalIntegrable_deriv_product {B : Type*} [Fintype B] [DecidableEq B]
    (f : B → ℝ → ℂ) (u v : ℝ)
    (hcont : ∀ b, Continuous (f b))
    (hint : ∀ b, IntervalIntegrable (deriv (f b)) volume u v)
    (hdiff : ∀ᵐ t ∂volume.restrict (Set.uIoc u v), ∀ b, DifferentiableAt ℝ (f b) t) :
    IntervalIntegrable (deriv (fun t => ∏ b, f b t)) volume u v := by
  let G : ℝ → ℂ := fun t =>
    ∑ b : B, (∏ d ∈ Finset.univ.erase b, f d t) * deriv (f b) t
  have hG : IntervalIntegrable G volume u v := by
    have hs := IntervalIntegrable.sum (μ := volume) (a := u) (b := v) Finset.univ
      (f := fun b t => (∏ d ∈ Finset.univ.erase b, f d t) * deriv (f b) t)
      (fun b hb => (hint b).continuousOn_mul
        ((continuous_finset_prod _ (fun d _ => hcont d)).continuousOn))
    have he : (∑ b : B, fun t => (∏ d ∈ Finset.univ.erase b, f d t) * deriv (f b) t) = G := by
      funext t
      rw [Finset.sum_apply]
    rwa [he] at hs
  apply hG.congr
  filter_upwards [hdiff] with t ht
  have h := HasDerivAt.finset_prod (u := Finset.univ)
    (fun b _ => (ht b).hasDerivAt)
  exact (by simpa [G,smul_eq_mul] using h.deriv.symm)

theorem intervalIntegrable_deriv_mul (f g : ℝ → ℂ) (u v : ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hfi : IntervalIntegrable (deriv f) volume u v)
    (hgi : IntervalIntegrable (deriv g) volume u v)
    (hdiff : ∀ᵐ t ∂volume.restrict (Set.uIoc u v),
      DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ g t) :
    IntervalIntegrable (deriv (fun t => f t*g t)) volume u v := by
  have hi := (hfi.mul_continuousOn hg.continuousOn).add (hgi.continuousOn_mul hf.continuousOn)
  apply hi.congr
  filter_upwards [hdiff] with t ht
  exact ((ht.1.hasDerivAt).mul (ht.2.hasDerivAt)).deriv.symm

/-- Continuity of a specified derivative implies interval integrability
of the actual derivative. -/
theorem intervalIntegrable_deriv_of_continuous (f g : ℝ → ℂ)
    (u v : ℝ) (h : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g) :
    IntervalIntegrable (deriv f) volume u v := by
  rw [show deriv f = g from funext fun t => (h t).deriv]
  exact hg.intervalIntegrable _ _

theorem circleFactor_deriv_intervalIntegrable (c : ℝ) (hc : 0 < c) (D : ℕ)
    (x : I → ℂ) (θ : A → ℝ) (a : A) (p : CircleIndex A I)
    (hx : ∀ j, ‖x j‖ < 1) (u v : ℝ) :
    IntervalIntegrable (deriv (fun t => circleFactor c D x (Function.update θ a t) p))
      volume u v := by
  rcases p with b | ⟨b,j⟩ | ⟨b,d⟩
  · by_cases h:b=a
    · subst b
      have hf : (fun t => circleFactor c D x (Function.update θ a t) (.inl a)) =
          (fun t => point t^D) := by funext t; simp [circleFactor]
      rw [hf]
      apply intervalIntegrable_deriv_of_continuous _ _ u v (fun t => point_pow_hasDerivAt D t)
      exact (point_continuous.pow D).mul continuous_const
    · simp only [circleFactor,Function.update_of_ne h,deriv_const']
      exact (continuous_const : Continuous (fun _ : ℝ => (0:ℂ))).intervalIntegrable (μ := volume) u v
  · by_cases h:b=a
    · subst b
      have hf : (fun t => circleFactor c D x (Function.update θ a t) (.inr (.inl (a,j)))) =
          (fun t => binomialFactor c t (x j)) := by funext t; simp [circleFactor]
      rw [hf]
      apply intervalIntegrable_deriv_of_continuous _ _ u v
        (fun t => binomialFactor_hasDerivAt_angle c t (x j) (hx j))
      exact (binomialFactor_continuous_angle c (x j) (hx j)).mul
        (continuous_const.div (point_continuous.sub continuous_const)
          (fun t => sub_ne_zero.mpr (Ne.symm (x_ne_point t (x j) (hx j)))))
    · simp only [circleFactor,Function.update_of_ne h,deriv_const']
      exact (continuous_const : Continuous (fun _ : ℝ => (0:ℂ))).intervalIntegrable (μ := volume) u v
  · by_cases hbd:b<d
    · by_cases hb:b=a
      · subst b
        have hd : d≠a := ne_of_gt hbd
        simp only [circleFactor,hbd,if_pos,Function.update_self,Function.update_of_ne hd]
        exact pairDerivative_intervalIntegrable c (θ d) hc u v
      · by_cases hd:d=a
        · subst d
          have hf : (fun t => circleFactor c D x (Function.update θ a t) (.inr (.inr (b,a)))) =
              (fun t => pairWeight c t (point (θ b))) := by
            funext t
            simp [circleFactor,hbd,hb,pairWeight_symm c (θ b) t]
          rw [hf]
          exact pairDerivative_intervalIntegrable c (θ b) hc u v
        · simp only [circleFactor,hbd,if_pos,Function.update_of_ne hb,Function.update_of_ne hd,deriv_const']
          exact (continuous_const : Continuous (fun _ : ℝ => (0:ℂ))).intervalIntegrable (μ := volume) u v
    · simp only [circleFactor,hbd,if_false,deriv_const']
      exact (continuous_const : Continuous (fun _ : ℝ => (0:ℂ))).intervalIntegrable (μ := volume) u v

theorem circlePhi_deriv_intervalIntegrable (c : ℝ) (hc : 0 < c) (D : ℕ)
    (x : I → ℂ) (θ : A → ℝ) (a : A) (hx : ∀ j, ‖x j‖ < 1) (u v : ℝ) :
    IntervalIntegrable (deriv (fun t => circlePhi c D x (Function.update θ a t))) volume u v := by
  have hu : Continuous (fun t => Function.update θ a t) := by
    apply continuous_pi
    intro b
    by_cases h:b=a
    · subst b
      have he : (fun t => Function.update θ a t a) = id := by funext t; simp
      rw [he]; exact continuous_id
    · have he : (fun t => Function.update θ a t b) = fun _ => θ b := by
        funext t; exact Function.update_of_ne h _ _
      rw [he]; exact continuous_const
  apply intervalIntegrable_deriv_product (fun p t => circleFactor c D x (Function.update θ a t) p)
  · intro p
    exact (circleFactor_continuous c hc D x hx p).comp hu
  · intro p; exact circleFactor_deriv_intervalIntegrable c hc D x θ a p hx u v
  · filter_upwards [ae_mono Measure.restrict_le_self (ae_variable_noncollision θ a)] with t ht p
    have hh : ∀ b ≠ a, point ((Function.update θ a t) a) ≠ point ((Function.update θ a t) b) := by
      intro b hb; simpa [hb] using ht b hb
    have he : ∀ z, Function.update (Function.update θ a t) a z = Function.update θ a z := by
      intro z; funext b; by_cases hb:b=a <;> simp [hb]
    have h := circleFactor_hasDerivAt_angle c D x (Function.update θ a t) a p hx hh
    simpa [he] using h.differentiableAt

theorem continuous_update_coord (θ : A → ℝ) (a : A) :
    Continuous (fun t => Function.update θ a t) := by
  apply continuous_pi
  intro b
  by_cases h:b=a
  · subst b
    have he : (fun t => Function.update θ a t a) = id := by funext t; simp
    rw [he]; exact continuous_id
  · have he : (fun t => Function.update θ a t b) = fun _ => θ b := by
      funext t; exact Function.update_of_ne h _ _
    rw [he]; exact continuous_const

theorem circleKernel_deriv_intervalIntegrable (x : I → ℂ) (θ : A → ℝ)
    (l : A → I) (a : A) (hx : ∀ j, ‖x j‖ < 1) (u v : ℝ) :
    IntervalIntegrable (deriv (fun t => circleKernel x (Function.update θ a t) l)) volume u v := by
  let g := fun t : ℝ => point t*Complex.I *
    (-(circleKernel x (Function.update θ a t) l * P (x (l a)) (point t)))
  apply intervalIntegrable_deriv_of_continuous _ g u v
  · intro t
    have he : ∀ z, Function.update (Function.update θ a t) a z = Function.update θ a z := by
      intro z; funext b; by_cases hb:b=a <;> simp [hb]
    have h := circleKernel_hasDerivAt_angle x (Function.update θ a t) l a hx
    simpa [he,g] using h
  · unfold g P
    apply (point_continuous.mul continuous_const).mul
    apply Continuous.neg
    apply ((circleKernel_continuous x l hx).comp (continuous_update_coord θ a)).mul
    exact (point_continuous.sub continuous_const).inv₀
      (fun t => sub_ne_zero.mpr (Ne.symm (x_ne_point t (x (l a)) (hx _))))

theorem weightedKernel_deriv_intervalIntegrable (c : ℝ) (hc : 0 < c) (D : ℕ)
    (x : I → ℂ) (θ : A → ℝ) (l : A → I) (a : A)
    (hx : ∀ j, ‖x j‖ < 1) (u v : ℝ) :
    IntervalIntegrable (deriv (fun t => weightedKernel c D x (Function.update θ a t) l)) volume u v := by
  unfold weightedKernel
  apply intervalIntegrable_deriv_mul
  · exact (circlePhi_continuous c hc D x hx).comp (continuous_update_coord θ a)
  · exact (circleKernel_continuous x l hx).comp (continuous_update_coord θ a)
  · exact circlePhi_deriv_intervalIntegrable c hc D x θ a hx u v
  · exact circleKernel_deriv_intervalIntegrable x θ l a hx u v
  · filter_upwards [ae_mono Measure.restrict_le_self (ae_variable_noncollision θ a)] with t ht
    have hh : ∀ b ≠ a, point ((Function.update θ a t) a) ≠ point ((Function.update θ a t) b) := by
      intro b hb; simpa [hb] using ht b hb
    have he : ∀ z, Function.update (Function.update θ a t) a z = Function.update θ a z := by
      intro z; funext b; by_cases hb:b=a <;> simp [hb]
    exact ⟨by simpa [he] using
      (circlePhi_hasDerivAt_angle_raw c D x (Function.update θ a t) a hx hh).differentiableAt,
      by simpa [he] using (circleKernel_hasDerivAt_angle x (Function.update θ a t) l a hx).differentiableAt⟩

theorem angularPrimitive_deriv_intervalIntegrable (c : ℝ) (hc : 0 < c) (D : ℕ)
    (x : I → ℂ) (θ : A → ℝ) (l : A → I) (a : A)
    (hx : ∀ j, ‖x j‖ < 1) (u v : ℝ) :
    IntervalIntegrable (deriv (angularPrimitive c D x θ l a)) volume u v := by
  unfold angularPrimitive
  have h := (weightedKernel_deriv_intervalIntegrable c hc D x θ l a hx u v).mul_const
    (∏ b ∈ Finset.univ.erase a, point (θ b))
  convert h using 1
  funext t
  exact deriv_mul_const_field _

/-- Integrable derivatives suffice for the fundamental theorem off a
finite exceptional set. Subdivision at each exceptional point is
proved by finite induction, not assumed as an analytic gluing axiom. -/
theorem integral_eq_sub_off_finset (f f' : ℝ → ℂ) (S : Finset ℝ) (u v : ℝ)
    (huv : u ≤ v) (hc : Continuous f)
    (hd : ∀ t ∈ Ioo u v, t∉S → HasDerivAt f (f' t) t)
    (hi : IntervalIntegrable f' volume u v) :
    (∫ t in u..v, f' t) = f v-f u := by
  classical
  induction S using Finset.induction_on generalizing u v with
  | empty =>
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hc.continuousOn
      (fun t ht => hd t ht (Finset.not_mem_empty t)) hi
  | insert a S ha ih =>
    by_cases h : a ∈ Ioo u v
    · have h1 : IntervalIntegrable f' volume u a :=
        hi.mono_set (by rw [uIcc_of_le h.1.le, uIcc_of_le huv]; exact Icc_subset_Icc_right h.2.le)
      have h2 : IntervalIntegrable f' volume a v :=
        hi.mono_set (by rw [uIcc_of_le h.2.le, uIcc_of_le huv]; exact Icc_subset_Icc_left h.1.le)
      have e1 := ih u a h.1.le
        (fun t ht hS => hd t ⟨ht.1,ht.2.trans h.2⟩
          (by simp [ne_of_lt ht.2,hS])) h1
      have e2 := ih a v h.2.le
        (fun t ht hS => hd t ⟨h.1.trans ht.1,ht.2⟩
          (by simp [ne_of_gt ht.1,hS])) h2
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, e1,e2]
      abel
    · exact ih u v huv (fun t ht hS =>
        hd t ht (by simp [show t≠a from fun he => h (he ▸ ht),hS])) hi

/-- Injectivity of the circle map on any open interval of length
one period, in particular (0,2π). -/
theorem point_injOn_open_period : Set.InjOn point (Ioo 0 (2*Real.pi)) := by
  intro t ht u hu h
  have hh : |t-u| < 2*Real.pi := by rw [abs_lt]; constructor <;> linarith [ht.1,ht.2,hu.1,hu.2]
  apply eq_of_circleMap_eq (c := 0) (R := 1) one_ne_zero hh
  simpa [point,circleMap] using h

/-- There are finitely many exceptions on the open period for any
fixed configuration of the other angles. -/
theorem finite_collision_angles (θ : A → ℝ) :
    Set.Finite {t | t ∈ Ioo 0 (2*Real.pi) ∧ ∃ b, point t = point (θ b)} := by
  have he : {t | t ∈ Ioo 0 (2*Real.pi) ∧ ∃ b, point t = point (θ b)} =
      ⋃ b : A, {t | t ∈ Ioo 0 (2*Real.pi) ∧ point t = point (θ b)} := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    exact ⟨fun h => ⟨Classical.choose h.2,h.1,Classical.choose_spec h.2⟩,
      fun ⟨b,ht,hb⟩ => ⟨ht,⟨b,hb⟩⟩⟩
  rw [he]
  apply Set.finite_iUnion
  intro b
  apply Set.Subsingleton.finite
  intro t ht u hu
  exact point_injOn_open_period ht.1 hu.1 (ht.2.trans hu.2.symm)

/-- Slice integration-by-parts for the actual primitive on a complete
circle, with no a priori integrability or differentiability at
collision points assumed. This is the analytic step for the
y_a-derivative term of the manuscript. -/
theorem angularPrimitive_integral_deriv_zero (c : ℝ) (hc : 0 < c) (D : ℕ)
    (x : I → ℂ) (θ : A → ℝ) (l : A → I) (a : A)
    (hD : (D:ℝ) = c*((Fintype.card I : ℝ)+(Fintype.card A : ℝ)-1))
    (hx : ∀ j, ‖x j‖ < 1) :
    (∫ t in (0:ℝ)..(2*Real.pi), deriv (angularPrimitive c D x θ l a) t) = 0 := by
  let S := (finite_collision_angles θ).toFinset
  have hdiff : ∀ t ∈ Ioo 0 (2*Real.pi), t∉S →
      HasDerivAt (angularPrimitive c D x θ l a) (deriv (angularPrimitive c D x θ l a) t) t := by
    intro t ht hn
    have hne : ∀ b, point t ≠ point (θ b) := by
      intro b he
      apply hn
      exact (Set.Finite.mem_toFinset (finite_collision_angles θ)).mpr ⟨ht,⟨b,he⟩⟩
    have hh : ∀ b ≠ a, point ((Function.update θ a t) a) ≠ point ((Function.update θ a t) b) := by
      intro b hb; simpa [hb] using hne b
    have he : ∀ z, Function.update (Function.update θ a t) a z = Function.update θ a z := by
      intro z; funext b; by_cases hb:b=a <;> simp [hb]
    have h := (weightedKernel_hasDerivAt_angle c D x (Function.update θ a t) l a hD hx hh).mul_const
      (∏ b ∈ Finset.univ.erase a, point (θ b))
    have hd : DifferentiableAt ℝ (angularPrimitive c D x θ l a) t := by
      simpa [angularPrimitive,he] using h.differentiableAt
    exact hd.hasDerivAt
  rw [integral_eq_sub_off_finset _ _ S 0 (2*Real.pi) Real.two_pi_pos.le
    (angularPrimitive_continuous c hc D x θ l a hx) hdiff
    (angularPrimitive_deriv_intervalIntegrable c hc D x θ l a hx _ _)]
  have hp := angularPrimitive_periodic c D x θ l a 0
  simp only [zero_add] at hp
  rw [hp,sub_self]

end CircleWeight

section ProductMeasure

/-- Measure on one complete angular period. The factor (2π)⁻¹ per
variable cancels when taking a normalized circular average. -/
noncomputable def angularMeasure : Measure ℝ :=
  volume.restrict (Ioc 0 (2*Real.pi))

noncomputable def angularProductMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => angularMeasure)

instance : IsFiniteMeasure angularMeasure := by unfold angularMeasure; infer_instance

instance (n : ℕ) : IsFiniteMeasure (angularProductMeasure n) := by
  unfold angularProductMeasure
  infer_instance

/-- Inserting a coordinate then changing it is exactly replacing the
inserted coordinate. This is the concrete Fubini parametrization. -/
theorem insertNth_update (n : ℕ) (a : Fin (n+1)) (r : Fin n → ℝ) (t : ℝ) :
    a.insertNth (α := fun _ : Fin (n+1) => ℝ) t r = Function.update (a.insertNth (α := fun _ : Fin (n+1) => ℝ) (0:ℝ) r) a t := by
  funext b
  refine a.succAboveCases ?_ (fun j => ?_) b
  · simp
  · simp [Fin.succAbove_ne]

/-- Fubini in one selected coordinate, expressed with a genuine
measure-preserving product equivalence, not by exchanging sums
symbolically. -/
theorem integral_angular_coordinate_zero (n : ℕ) (a : Fin (n+1))
    (f : (Fin (n+1) → ℝ) → ℂ)
    (hint : Integrable f (angularProductMeasure (n+1)))
    (hslice : ∀ θ : Fin (n+1) → ℝ,
      (∫ t, f (Function.update θ a t) ∂angularMeasure) = 0) :
    (∫ θ, f θ ∂angularProductMeasure (n+1)) = 0 := by
  let E : (ℝ × (Fin n → ℝ)) ≃ᵐ (Fin (n+1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) a).symm
  have hE : MeasurePreserving E (angularMeasure.prod (angularProductMeasure n))
      (angularProductMeasure (n+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => angularMeasure) a).symm _
  have hi := (hE.integrable_comp_emb E.measurableEmbedding).mpr hint
  rw [← hE.integral_comp']
  change (∫ z, (f ∘ E) z ∂angularMeasure.prod (angularProductMeasure n)) = 0
  rw [integral_prod_symm _ hi]
  suffices hzero : (fun r : Fin n → ℝ => ∫ t : ℝ, f (E (t,r)) ∂angularMeasure) = fun _ => 0 by
    simp only [Function.comp_apply]
    rw [hzero]
    simp
  funext r
  change (∫ t, f (a.insertNth t r) ∂angularMeasure) = 0
  have hfun : (fun t : ℝ => f (a.insertNth t r)) =
      (fun t => f (Function.update (a.insertNth (0:ℝ) r) a t)) := by
    funext t
    exact congrArg f (insertNth_update n a r t)
  rw [hfun]
  exact hslice _

/-- Translation of both angles by the fixed second angle preserves
the chord; this gives an exact uniform inner integral. -/
theorem point_distance_shift (t u : ℝ) :
    ‖point t-point u‖ = ‖point (t-u)-point 0‖ := by
  have h := point_add (t-u) u
  rw [sub_add_cancel] at h
  calc
    ‖point t-point u‖ = ‖(point (t-u)-1)*point u‖ := by rw [h,sub_mul,one_mul]
    _ = _ := by simp [norm_mul,point]

theorem distancePower_integral_constant (e u : ℝ) :
    (∫ t, ‖point t-point u‖^e ∂angularMeasure) =
      ∫ t, ‖point t-point 0‖^e ∂angularMeasure := by
  unfold angularMeasure
  rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simp_rw [point_distance_shift _ u]
  rw [intervalIntegral.integral_comp_sub_right (f := fun s => ‖point s-point 0‖^e) u]
  have hp : Function.Periodic (fun t => ‖point t-point 0‖^e) (2*Real.pi) := by
    intro t
    simp [point_periodic t]
  simpa [sub_eq_add_neg,add_comm] using hp.intervalIntegral_add_eq (-u) 0

theorem distancePower_integrable_angle (e u : ℝ) (he : -1 < e) :
    Integrable (fun t => ‖point t-point u‖^e) angularMeasure := by
  have h := distancePower_intervalIntegrable e u he 0 (2*Real.pi)
  rwa [intervalIntegrable_iff, uIoc_of_le Real.two_pi_pos.le] at h

/-- Joint (not just sliced) integrability of a pair collision
singularity on the actual product of angular intervals. The norm
of the inner integral is a finite constant, independently of the
other angles, by the periodic translation identity. -/
theorem distancePower_integrable_product (n : ℕ) (a b : Fin (n+1)) (hab : b≠a)
    (e : ℝ) (he : -1 < e) :
    Integrable (fun θ : Fin (n+1) → ℝ => ‖point (θ a)-point (θ b)‖^e)
      (angularProductMeasure (n+1)) := by
  obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hab
  let E : (ℝ × (Fin n → ℝ)) ≃ᵐ (Fin (n+1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) a).symm
  have hE : MeasurePreserving E (angularMeasure.prod (angularProductMeasure n))
      (angularProductMeasure (n+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => angularMeasure) a).symm _
  apply (hE.integrable_comp_emb E.measurableEmbedding).mp
  have heq : (fun θ : Fin (n+1) → ℝ => ‖point (θ a)-point (θ b)‖^e) ∘ E =
      (fun p : ℝ × (Fin n → ℝ) => ‖point p.1-point (p.2 j)‖^e) := by
    funext p
    simp [Function.comp_def,E,MeasurableEquiv.piFinSuccAbove_symm_apply,← hj]
  rw [heq]
  have hm : AEStronglyMeasurable (fun p : ℝ × (Fin n → ℝ) =>
      ‖point p.1-point (p.2 j)‖^e) (angularMeasure.prod (angularProductMeasure n)) := by
    have hc : Continuous (fun p : ℝ × (Fin n → ℝ) => ‖point p.1-point (p.2 j)‖) :=
      ((point_continuous.comp continuous_fst).sub
        (point_continuous.comp ((continuous_apply j).comp continuous_snd))).norm
    exact (hc.measurable.pow_const e).aestronglyMeasurable
  apply (integrable_prod_iff' hm).mpr
  refine ⟨ae_of_all _ (fun r => distancePower_integrable_angle e (r j) he), ?_⟩
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    distancePower_integral_constant]
  exact integrable_const _

end ProductMeasure

end TypeAAV.ActualCircle
