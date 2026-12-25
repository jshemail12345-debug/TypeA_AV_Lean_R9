import AVCheck.ActualContourTransport
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Moving-contour differentiation and analytic parameter continuation

The appendix's contour-motion term is the divergence of actual pulled-back
one-coordinate primitives.  We verify this chain-rule calculation for
arbitrary finite products of path tangent factors, not just for a scalar
path.  Further results deal with boundary estimates, FTC on the ordered
parameter fibers and holomorphic dependence on the exponent.
-/

noncomputable section
open Complex MeasureTheory Filter Set
open scoped Topology BigOperators

namespace AVCheck.ActualHorizontalTransport
open AVCheck.ActualPeriods
open AVCheck.ActualContourTransport
set_option maxHeartbeats 1000000

section TotalDerivative

variable {n : ℕ}

/-- The coordinate direction in the true complex vector of integration
variables. -/
def axis (i : Fin n) (z : ℂ) : Fin n → ℂ := Pi.single i z

theorem axis_apply_same (i : Fin n) (z : ℂ) : axis i z i = z := by simp [axis]

theorem axis_apply_ne {i j : Fin n} (h : j ≠ i) (z : ℂ) : axis i z j = 0 := by
  simp [axis,Pi.single_eq_of_ne h]

theorem axis_scale (i : Fin n) (z : ℂ) : axis i z = z • axis i 1 := by
  funext j
  by_cases h : j=i
  · subst j
    simp [axis]
  · simp [axis,Pi.single_eq_of_ne h]

theorem sum_axis (v : Fin n → ℂ) : (∑ i, axis i (v i)) = v := by
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · simp [axis]
  · intro i hi h
    exact axis_apply_ne (Ne.symm h) _
  · intro h
    exact (h (Finset.mem_univ j)).elim

theorem linearMap_axis (D : (Fin n → ℂ) →L[ℂ] ℂ) (i : Fin n) (z : ℂ) :
    D (axis i z) = z * D (axis i 1) := by rw [axis_scale,map_smul,smul_eq_mul]

theorem linearMap_sum_axis (D : (Fin n → ℂ) →L[ℂ] ℂ) (v : Fin n → ℂ) :
    D v = ∑ i, v i * D (axis i 1) := by
  calc
    D v = D (∑ i, axis i (v i)) := congrArg D (sum_axis v).symm
    _ = _ := by
      rw [map_sum]
      exact Finset.sum_congr rfl (fun i _ => linearMap_axis D i (v i))

/-- The algebraic key: the chain-rule derivative of a holomorphic scalar
integrand times all tangents equals the sum of coordinate flux derivatives,
assuming the mixed path partial derivatives agree. -/
theorem total_flux_algebra (D : (Fin n → ℂ) →L[ℂ] ℂ)
    (H : ℂ) (tangent velocity mixed : Fin n → ℂ) :
    D velocity * (∏ i, tangent i) +
        H * (∑ i, (∏ j ∈ Finset.univ.erase i, tangent j)*mixed i) =
      ∑ i, (D (axis i (tangent i))*velocity i+H*mixed i)*
        (∏ j ∈ Finset.univ.erase i, tangent j) := by
  rw [linearMap_sum_axis,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [linearMap_axis D i (tangent i),← Finset.mul_prod_erase Finset.univ tangent (Finset.mem_univ i)]
  -- Only the un-erased full product above is affected by the preceding rewriting.
  ring

/-- Literal pullback of the holomorphic kernel with ordinary ordered
simplex product measure: each integration variable contributes its
actual path tangent. -/
def pulledKernel (H : (Fin n → ℂ) → ℂ) (y tangent : Fin n → ℝ → ℝ → ℂ)
    (tau : ℝ) (t : Fin n → ℝ) : ℂ :=
  H (fun i => y i tau (t i)) * (∏ i, tangent i tau (t i))

/-- The primitive for the moving-path term in coordinate a. One tangent
is replaced by the path velocity; the other coordinates stay fixed. -/
def coordinatePrimitive (H : (Fin n → ℂ) → ℂ)
    (y tangent velocity : Fin n → ℝ → ℝ → ℂ)
    (tau : ℝ) (t : Fin n → ℝ) (a : Fin n) (u : ℝ) : ℂ :=
  H (Function.update (fun i => y i tau (t i)) a (y a tau u)) *
    velocity a tau u *
    (∏ j ∈ Finset.univ.erase a, tangent j tau (t j))

/-- The derivative of the primitive at one coordinate. -/
def fluxDerivative (D : (Fin n → ℂ) →L[ℂ] ℂ)
    (H : ℂ) (tangent velocity mixed : Fin n → ℂ) (a : Fin n) : ℂ :=
  (D (axis a (tangent a))*velocity a + H*mixed a) *
    (∏ j ∈ Finset.univ.erase a, tangent j)

/-- Composition of a complex-holomorphic Fréchet derivative with a real
parameter curve, explicitly restricting scalars and retaining the same
complex-linear derivative applied to the curve velocity. -/
theorem holomorphic_along_real_curve (H : (Fin n → ℂ) → ℂ)
    (D : (Fin n → ℂ) →L[ℂ] ℂ) (z : Fin n → ℂ)
    (f : ℝ → Fin n → ℂ) (v : Fin n → ℂ) (x : ℝ)
    (hH : HasFDerivAt H D z) (hf : HasDerivAt f v x) (hz : f x = z) :
    HasDerivAt (fun t => H (f t)) (D v) x :=
  (hH.restrictScalars ℝ).comp_hasDerivAt_of_eq x hf hz.symm

/-- Vary a single real path parameter: every other component has
zero derivative, exactly the coordinate direction needed by the flux. -/
theorem coordinate_curve_derivative
    (y : Fin n → ℝ → ℝ → ℂ) (tau : ℝ) (t : Fin n → ℝ)
    (a : Fin n) (d : ℂ)
    (hy : HasDerivAt (fun u : ℝ => y a tau u) d (t a)) :
    HasDerivAt
      (fun u : ℝ => Function.update (fun i => y i tau (t i)) a (y a tau u))
      (axis a d) (t a) := by
  apply hasDerivAt_pi.mpr
  intro j
  by_cases hj : j=a
  · subst j
    simpa [axis] using hy
  · simpa [axis,Function.update_of_ne hj,Pi.single_eq_of_ne hj] using
      (hasDerivAt_const (t a) (y j tau (t j)))

/-- Exact differential identity for the moving-path-dependent part of the
pulled-back period kernel.  Mixed path derivatives are supplied as a
common derivative, as is justified for C² paths.  The theorem supplies
both the derivative of the moving product and every coordinate flux,
whose sum is that moving derivative. -/
theorem moving_contour_total_derivative
    (H : (Fin n → ℂ) → ℂ)
    (D : (Fin n → ℂ) →L[ℂ] ℂ)
    (y tangent velocity : Fin n → ℝ → ℝ → ℂ)
    (tau : ℝ) (t : Fin n → ℝ) (mixed : Fin n → ℂ)
    (hH : HasFDerivAt H D (fun i => y i tau (t i)))
    (hvel : ∀ i, HasDerivAt (fun a => y i a (t i)) (velocity i tau (t i)) tau)
    (htan : ∀ i, HasDerivAt (fun u => y i tau u) (tangent i tau (t i)) (t i))
    (hmixedTau : ∀ i, HasDerivAt (fun a => tangent i a (t i)) (mixed i) tau)
    (hmixedT : ∀ i, HasDerivAt (fun u => velocity i tau u) (mixed i) (t i)) :
    HasDerivAt (fun a => pulledKernel H y tangent a t)
      (∑ i, fluxDerivative D (H (fun j => y j tau (t j)))
        (fun j => tangent j tau (t j)) (fun j => velocity j tau (t j)) mixed i) tau ∧
    (∀ i, HasDerivAt (coordinatePrimitive H y tangent velocity tau t i)
      (fluxDerivative D (H (fun j => y j tau (t j)))
        (fun j => tangent j tau (t j)) (fun j => velocity j tau (t j)) mixed i) (t i)) := by
  constructor
  · have HY : HasDerivAt (fun a : ℝ => fun i => y i a (t i))
        (fun i => velocity i tau (t i)) tau := hasDerivAt_pi.mpr hvel
    have HH := holomorphic_along_real_curve H D _ _ _ _ hH HY rfl
    have HP : HasDerivAt (fun a : ℝ => ∏ i, tangent i a (t i))
        (∑ i, (∏ j ∈ Finset.univ.erase i, tangent j tau (t j))*mixed i) tau := by
      simpa [smul_eq_mul] using
        HasDerivAt.finset_prod (u:=Finset.univ)
          (f:=fun i (a:ℝ) => tangent i a (t i)) (f':=mixed)
          (fun i _ => hmixedTau i)
    have E := HH.mul HP
    unfold pulledKernel fluxDerivative
    convert E using 1
    exact (total_flux_algebra D (H (fun j => y j tau (t j)))
      (fun j => tangent j tau (t j)) (fun j => velocity j tau (t j)) mixed).symm
  · intro i
    have HY := coordinate_curve_derivative y tau t i _ (htan i)
    have HH := holomorphic_along_real_curve H D _ _ _ _ hH HY (by simp)
    have HH' := (HH.mul (hmixedT i)).mul_const
      (∏ j ∈ Finset.univ.erase i, tangent j tau (t j))
    unfold coordinatePrimitive fluxDerivative
    convert HH' using 1
    simp

end TotalDerivative


section ParameterContinuation

/-- The actual dependence on the common exponent c of one integrand:
the c-independent rational factor K and the sum L of all the logarithms
(with the pair logarithms counted twice). -/
def weightedExp (K L c : ℂ) : ℂ := K*Complex.exp (c*L)

def weightedExpDerivative (K L c : ℂ) : ℂ := K*L*Complex.exp (c*L)

theorem weightedExp_hasDeriv (K L c : ℂ) :
    HasDerivAt (fun z => weightedExp K L z) (weightedExpDerivative K L c) c := by
  have H := (((hasDerivAt_id c).mul_const L).cexp).const_mul K
  simpa [weightedExp,weightedExpDerivative,mul_assoc,mul_comm,mul_left_comm] using H

/-- Compare the actual modulus at complex c with its modulus at a
positive real exponent d. -/
theorem weightedExp_norm_ratio (K L c : ℂ) (d : ℝ) :
    ‖weightedExp K L c‖ = ‖weightedExp K L (d:ℂ)‖ *
      Real.exp ((c.re-d)*L.re-c.im*L.im) := by
  unfold weightedExp
  simp only [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  rw [mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem weightedExpDerivative_norm (K L c : ℂ) :
    ‖weightedExpDerivative K L c‖ = ‖L‖*‖weightedExp K L c‖ := by
  unfold weightedExp weightedExpDerivative
  simp only [norm_mul]
  ring

/-- Local bound for the exponential and its parameter derivative.  Since
Re L is bounded above and Im L is bounded on a chosen arc chart, the
extra logarithm L in the derivative is absorbed by a positive slack d
in the real exponent. There is no assumption of an exponential derivative
majorant: both bounds are derived from the actual real-exponent kernel. -/
theorem exponential_slack_bound
    (L c : ℂ) (d M U V W : ℝ)
    (hd : 0 < d) (hcL : 2*d ≤ c.re) (hcU : c.re ≤ M)
    (hM : 0 ≤ M) (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hA : L.re ≤ U) (hB : |L.im| ≤ V) (hcB : |c.im| ≤ W) :
    Real.exp ((c.re-d)*L.re-c.im*L.im) ≤ Real.exp (M*U+W*V) ∧
    ‖L‖*Real.exp ((c.re-d)*L.re-c.im*L.im) ≤
      Real.exp (M*U+W*V)*(U+V+d⁻¹+1) := by
  have Him : -(c.im*L.im) ≤ W*V := by
    calc
      -(c.im*L.im) ≤ |c.im*L.im| := neg_le_abs _
      _ = |c.im| * |L.im| := abs_mul _ _
      _ ≤ W*V := mul_le_mul hcB hB (abs_nonneg _) hW
  have hE : 0 ≤ Real.exp (M*U+W*V) := (Real.exp_pos _).le
  have hdInv : 0 < d⁻¹ := inv_pos.mpr hd
  by_cases hpos : 0 ≤ L.re
  · have Hreal : (c.re-d)*L.re ≤ M*U := by
      apply mul_le_mul
      · linarith
      · exact hA
      · exact hpos
      · exact hM
    have Hexp : Real.exp ((c.re-d)*L.re-c.im*L.im) ≤ Real.exp (M*U+W*V) :=
      Real.exp_le_exp.mpr (by linarith)
    have Hnorm : ‖L‖ ≤ U+V := by
      have H := Complex.norm_le_abs_re_add_abs_im L
      rw [abs_of_nonneg hpos] at H
      linarith
    refine ⟨Hexp,?_⟩
    calc
      _ ≤ (U+V)*Real.exp (M*U+W*V) :=
        mul_le_mul Hnorm Hexp (Real.exp_pos _).le (add_nonneg hU hV)
      _ ≤ _ := by nlinarith [mul_nonneg hE hdInv.le]
  · have hneg : L.re < 0 := lt_of_not_ge hpos
    have Hreal : (c.re-d)*L.re ≤ d*L.re := by
      exact mul_le_mul_of_nonpos_right (by linarith : d ≤ c.re-d) hneg.le
    have Hexp : Real.exp ((c.re-d)*L.re-c.im*L.im) ≤
        Real.exp (d*L.re)*Real.exp (W*V) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have Hdexp : Real.exp (d*L.re) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos hd.le hneg.le)
    have Hconst : Real.exp (W*V) ≤ Real.exp (M*U+W*V) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hM hU])
    refine ⟨Hexp.trans ((mul_le_mul_of_nonneg_right Hdexp (Real.exp_pos _).le).trans
      (by simpa using Hconst)),?_⟩
    have Hnorm : ‖L‖ ≤ -L.re+V := by
      have H := Complex.norm_le_abs_re_add_abs_im L
      rw [abs_of_neg hneg] at H
      linarith
    have Hdecay : (-L.re)*Real.exp (d*L.re) ≤ d⁻¹ := by
      have H1 : d*(-L.re) ≤ Real.exp (d*(-L.re)) := by
        linarith [Real.add_one_le_exp (d*(-L.re))]
      have H2 := mul_le_mul_of_nonneg_right H1 (Real.exp_pos (d*L.re)).le
      rw [← Real.exp_add,show d*(-L.re)+d*L.re=0 by ring,Real.exp_zero] at H2
      rw [← one_div]
      exact (le_div_iff₀ hd).mpr (by nlinarith)
    have Hsum : (-L.re+V)*Real.exp (d*L.re) ≤ d⁻¹+V := by
      have HV := mul_le_mul_of_nonneg_left Hdexp hV
      nlinarith
    calc
      _ ≤ (-L.re+V)*(Real.exp (d*L.re)*Real.exp (W*V)) :=
        mul_le_mul Hnorm Hexp (Real.exp_pos _).le (by linarith)
      _ = ((-L.re+V)*Real.exp (d*L.re))*Real.exp (W*V) := by ring
      _ ≤ (d⁻¹+V)*Real.exp (M*U+W*V) :=
        mul_le_mul Hsum Hconst (Real.exp_pos _).le (add_nonneg hdInv.le hV)
      _ ≤ _ := by nlinarith [mul_nonneg hE hU]

theorem weightedExp_slack_bound (K L c : ℂ) (d M U V W : ℝ)
    (hd : 0 < d) (hcL : 2*d ≤ c.re) (hcU : c.re ≤ M)
    (hM : 0 ≤ M) (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hA : L.re ≤ U) (hB : |L.im| ≤ V) (hcB : |c.im| ≤ W) :
    ‖weightedExp K L c‖ ≤ Real.exp (M*U+W*V)*‖weightedExp K L (d:ℂ)‖ ∧
    ‖weightedExpDerivative K L c‖ ≤
      (Real.exp (M*U+W*V)*(U+V+d⁻¹+1))*‖weightedExp K L (d:ℂ)‖ := by
  obtain ⟨H1,H2⟩ := exponential_slack_bound L c d M U V W hd hcL hcU hM hU hV hW hA hB hcB
  constructor
  · rw [weightedExp_norm_ratio K L c d,mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left H1 (norm_nonneg _)
  · rw [weightedExpDerivative_norm,weightedExp_norm_ratio K L c d]
    calc
      _ = ‖weightedExp K L (d:ℂ)‖ *
          (‖L‖*Real.exp ((c.re-d)*L.re-c.im*L.im)) := by ring
      _ ≤ ‖weightedExp K L (d:ℂ)‖ *
          (Real.exp (M*U+W*V)*(U+V+d⁻¹+1)) :=
        mul_le_mul_of_nonneg_left H2 (norm_nonneg _)
      _ = _ := by ring

/-- Explicit holomorphy of a parameter integral in the right half-plane.
The data needed from the arc chart are a bounded logarithm argument,
an upper bound for real logarithm sums, and real-positive integrability
(which was proved for the actual period kernel in ActualPeriods).
The weighted exponential derivative bound above supplies domination. -/
theorem weighted_integral_hasDerivAt {X : Type*} [MeasurableSpace X] (mu : Measure X)
    (K L : X → ℂ) (hK : AEStronglyMeasurable K mu)
    (hL : AEStronglyMeasurable L mu)
    (U V : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hchart : ∀ᵐ x ∂mu, (L x).re ≤ U ∧ |(L x).im| ≤ V)
    (hReal : ∀ r : ℝ, 0 < r →
      Integrable (fun x => weightedExp (K x) (L x) (r:ℂ)) mu)
    (c0 : ℂ) (hc0 : 0 < c0.re) :
    HasDerivAt (fun c => ∫ x, weightedExp (K x) (L x) c ∂mu)
      (∫ x, weightedExpDerivative (K x) (L x) c0 ∂mu) c0 := by
  let d : ℝ := c0.re/4
  let M : ℝ := c0.re+d
  let W : ℝ := |c0.im| + d
  let E : ℝ := Real.exp (M*U+W*V)
  let C : ℝ := E*(U+V+d⁻¹+1)
  have hd : 0 < d := by dsimp [d]; positivity
  have hM : 0 ≤ M := by dsimp [M]; linarith
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hball (c : ℂ) (hc : c ∈ Metric.ball c0 d) :
      2*d ≤ c.re ∧ c.re ≤ M ∧ |c.im| ≤ W := by
    have Hd := Metric.mem_ball.mp hc
    rw [dist_eq_norm] at Hd
    have Hr := (Complex.abs_re_le_norm (c-c0)).trans_lt Hd
    have Hi := (Complex.abs_im_le_norm (c-c0)).trans_lt Hd
    simp only [Complex.sub_re] at Hr
    simp only [Complex.sub_im] at Hi
    have Hrr := abs_lt.mp Hr
    have Hbound : |c.im| ≤ |c.im-c0.im|+|c0.im| := by
      calc
        |c.im| = |(c.im-c0.im)+c0.im| := by rw [sub_add_cancel]
        _ ≤ _ := abs_add_le _ _
    refine ⟨?_,?_,?_⟩
    · dsimp [d] at *
      linarith [Hrr.1]
    · dsimp [M]; linarith [Hrr.2]
    · dsimp [W]; linarith
  have hbase : Integrable (fun x => ‖weightedExp (K x) (L x) (d:ℂ)‖) mu :=
    (hReal d hd).norm
  have hweightedMeas (c : ℂ) :
      AEStronglyMeasurable (fun x => weightedExp (K x) (L x) c) mu := by
    exact hK.mul (Complex.continuous_exp.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.mul hL))
  have hderMeas (c : ℂ) :
      AEStronglyMeasurable (fun x => weightedExpDerivative (K x) (L x) c) mu := by
    exact (hK.mul hL).mul (Complex.continuous_exp.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.mul hL))
  have hinit : Integrable (fun x => weightedExp (K x) (L x) c0) mu := by
    refine (hbase.const_mul E).mono' (hweightedMeas c0) ?_
    filter_upwards [hchart] with x hx
    obtain ⟨hl,hu,hB⟩ := hball c0 (Metric.mem_ball_self hd)
    exact (weightedExp_slack_bound (K x) (L x) c0 d M U V W hd hl hu hM hU hV hW
      hx.1 hx.2 hB).1
  have Hderivative_bound : ∀ᵐ x ∂mu, ∀ c ∈ Metric.ball c0 d,
      ‖weightedExpDerivative (K x) (L x) c‖ ≤ C*‖weightedExp (K x) (L x) (d:ℂ)‖ := by
    filter_upwards [hchart] with x hx
    intro c hc
    obtain ⟨hl,hu,hB⟩ := hball c hc
    exact (weightedExp_slack_bound (K x) (L x) c d M U V W hd hl hu hM hU hV hW
      hx.1 hx.2 hB).2
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=mu)
    (F:=fun c x => weightedExp (K x) (L x) c)
    (F':=fun c x => weightedExpDerivative (K x) (L x) c)
    (bound:=fun x => C*‖weightedExp (K x) (L x) (d:ℂ)‖)
    hd (Eventually.of_forall hweightedMeas) hinit (hderMeas c0)
    Hderivative_bound (hbase.const_mul C)
    (Eventually.of_forall (fun x c hc => weightedExp_hasDeriv (K x) (L x) c))).2

/-- The open half-plane of analyticity for the appendix parameter. -/
def rightHalfPlane : Set ℂ := {c | 0 < c.re}

theorem rightHalfPlane_open : IsOpen rightHalfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

theorem rightHalfPlane_convex : Convex ℝ rightHalfPlane := by
  intro u hu v hv a b ha hb hab
  change 0 < (a • u+b • v).re
  rw [Complex.add_re,Complex.smul_re,Complex.smul_re]
  exact strict_positive_combo ha hb hab hu hv

theorem weighted_integral_holomorphic {X : Type*} [MeasurableSpace X] (mu : Measure X)
    (K L : X → ℂ) (hK : AEStronglyMeasurable K mu)
    (hL : AEStronglyMeasurable L mu)
    (U V : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hchart : ∀ᵐ x ∂mu, (L x).re ≤ U ∧ |(L x).im| ≤ V)
    (hReal : ∀ r : ℝ, 0 < r →
      Integrable (fun x => weightedExp (K x) (L x) (r:ℂ)) mu) :
    AnalyticOnNhd ℂ (fun c => ∫ x, weightedExp (K x) (L x) c ∂mu) rightHalfPlane := by
  apply DifferentiableOn.analyticOnNhd _ rightHalfPlane_open
  intro c hc
  exact (weighted_integral_hasDerivAt mu K L hK hL U V hU hV
    hchart hReal c hc).differentiableAt.differentiableWithinAt

/-- Actual identity theorem on Re c>0 from equality for real c>2:
uses an explicit sequence of real parameters tending to 3, rather than
assuming equality on an open complex neighborhood. -/
theorem horizontal_transport_analytic_continuation {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f rightHalfPlane)
    (hg : AnalyticOnNhd ℂ g rightHalfPlane)
    (he : ∀ r : ℝ, 2 < r → f (r:ℂ) = g (r:ℂ)) : EqOn f g rightHalfPlane := by
  apply hf.eqOn_of_preconnected_of_mem_closure hg
    rightHalfPlane_convex.isPreconnected
    (show (3:ℂ) ∈ rightHalfPlane by norm_num [rightHalfPlane])
  let z (n : ℕ) : ℂ := ((3 + 1/((n:ℝ)+1) : ℝ):ℂ)
  have Hr : Tendsto (fun n : ℕ => 3+(1/((n:ℝ)+1))) atTop (𝓝 (3:ℝ)) := by
    simpa using (tendsto_const_nhds (x:=(3:ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have Hz : Tendsto z atTop (𝓝 (3:ℂ)) := by
    simpa only [z,Function.comp_apply,Complex.ofReal_natCast] using
      (Complex.continuous_ofReal.continuousAt (x:=3)).tendsto.comp Hr
  refine mem_closure_of_tendsto Hz (Eventually.of_forall (fun n => ?_))
  have Hpos : 0 < 1/((n:ℝ)+1) := by positivity
  change f (z n) = g (z n) ∧ z n ≠ (3:ℂ)
  constructor
  · exact he _ (by linarith)
  · intro E
    have E' := congrArg Complex.re E
    change (3:ℝ)+1/((n:ℝ)+1)=3 at E'
    linarith


/-- The c-independent logarithm sum of the actual period kernel. -/
def periodLogSum {I : Type*} [Fintype I] {n : ℕ}
    (logs : Fin n → I → ℂ) (pairs : Finset (Fin n × Fin n))
    (pairLogs : (Fin n × Fin n) → ℂ) : ℂ :=
  (∑ i, ∑ j, logs i j) + 2*(∑ p ∈ pairs, pairLogs p)

/-- Its c-independent rational denominator, one labelled pole per variable. -/
def rationalPoleProduct {I : Type*} {n : ℕ}
    (label : Fin n → I) (z : Fin n → I → ℂ) : ℂ :=
  ∏ i, (z i (label i))⁻¹

/-- The real-exponent kernel verified in R2 is exactly the restriction of
the holomorphic weighted exponential in the complex parameter. -/
theorem periodKernel_as_weightedExp {I : Type*} [Fintype I] {n : ℕ}
    (label : Fin n → I) (z logs : Fin n → I → ℂ) (c : ℝ)
    (pairs : Finset (Fin n × Fin n)) (pairLogs : (Fin n × Fin n) → ℂ) :
    periodKernel (fun _ : I => c) label z logs c pairs pairLogs =
      weightedExp (rationalPoleProduct label z) (periodLogSum logs pairs pairLogs) (c:ℂ) := by
  unfold periodKernel punctureKernel rationalPoleProduct weightedExp periodLogSum
  simp only [div_eq_mul_inv]
  rw [Finset.prod_mul_distrib]
  simp_rw [← Complex.exp_sum,← Finset.mul_sum]
  rw [mul_add,Complex.exp_add]
  push_cast
  ring_nf

theorem log_real_of_exp_eq {L z : ℂ} (h : Complex.exp L = z) :
    L.re = Real.log ‖z‖ := by rw [← h,Complex.norm_exp,Real.log_exp]

/-- Bounds on the sum of puncture and doubled pair logarithms, derived
directly from the chart's absolute distance estimates and bounded
arguments. They are independent of the row's rational pole labels. -/
theorem periodLogSum_bounds {I : Type*} [Fintype I] {n : ℕ}
    (z logs : Fin n → I → ℂ)
    (pairs : Finset (Fin n × Fin n)) (w pairLogs : (Fin n × Fin n) → ℂ)
    (B C P Q : ℝ) (_hB : 0 < B) (_hC : 0 < C)
    (hlogs : ∀ i j, Complex.exp (logs i j) = z i j)
    (hpair : ∀ p ∈ pairs, Complex.exp (pairLogs p) = w p)
    (hu : ∀ i j, ‖z i j‖ ≤ B)
    (hw : ∀ p ∈ pairs, ‖w p‖ ≤ C)
    (harg : ∀ i j, |(logs i j).im| ≤ P)
    (hpairarg : ∀ p ∈ pairs, |(pairLogs p).im| ≤ Q) :
    (periodLogSum logs pairs pairLogs).re ≤
        n*Fintype.card I*max 0 (Real.log B) + 2*pairs.card*max 0 (Real.log C) ∧
    |(periodLogSum logs pairs pairLogs).im| ≤
        n*Fintype.card I*P + 2*pairs.card*Q := by
  have Hre (i : Fin n) (j : I) : (logs i j).re ≤ max 0 (Real.log B) := by
    rw [log_real_of_exp_eq (hlogs i j)]
    have Hpos : 0 < ‖z i j‖ := norm_pos_iff.mpr
      (hlogs i j ▸ Complex.exp_ne_zero _)
    exact (Real.log_le_log Hpos (hu i j)).trans (le_max_right _ _)
  have Hpre : ∀ p ∈ pairs, (pairLogs p).re ≤ max 0 (Real.log C) := by
    intro p hp
    rw [log_real_of_exp_eq (hpair p hp)]
    have Hpos : 0 < ‖w p‖ := norm_pos_iff.mpr (hpair p hp ▸ Complex.exp_ne_zero _)
    exact (Real.log_le_log Hpos (hw p hp)).trans (le_max_right _ _)
  have H1 : ∑ i, ∑ j, (logs i j).re ≤ n*Fintype.card I*max 0 (Real.log B) := by
    calc
      _ ≤ ∑ i : Fin n, ∑ _j : I, max 0 (Real.log B) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => Hre i j))
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring
  have H2 : ∑ p ∈ pairs, (pairLogs p).re ≤ pairs.card*max 0 (Real.log C) := by
    calc
      _ ≤ ∑ _p ∈ pairs, max 0 (Real.log C) := Finset.sum_le_sum Hpre
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]
  have H3 : |∑ i, ∑ j, (logs i j).im| ≤ n*Fintype.card I*P := by
    calc
      _ ≤ ∑ i, |∑ j, (logs i j).im| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |(logs i j).im| :=
        Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin n, ∑ _j : I, P :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => harg i j))
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring
  have H4 : |∑ p ∈ pairs, (pairLogs p).im| ≤ pairs.card*Q := by
    calc
      _ ≤ ∑ p ∈ pairs, |(pairLogs p).im| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ pairs, Q := Finset.sum_le_sum hpairarg
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]
  have h2re : (2:ℂ).re = 2 := by norm_num
  have h2im : (2:ℂ).im = 0 := by norm_num
  constructor
  · unfold periodLogSum
    simp only [Complex.add_re,Complex.re_sum,Complex.mul_re,h2re,
      h2im,zero_mul,sub_zero]
    linarith
  · unfold periodLogSum
    simp only [Complex.add_im,Complex.im_sum,Complex.mul_im,h2re,
      h2im,zero_mul,add_zero]
    calc
      _ ≤ |∑ i, ∑ j, (logs i j).im| + |2*(∑ p ∈ pairs, (pairLogs p).im)| :=
        abs_add_le _ _
      _ = |∑ i, ∑ j, (logs i j).im| + 2*|∑ p ∈ pairs, (pairLogs p).im| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      _ ≤ _ := by linarith

/-- Analyticity on Re c>0 for the actual finite-product period kernel
with a bounded c-independent amplitude (the product of path tangents).
The integrability at real positive parameters is a theorem of the
geometric chart bounds, not an additional premise. -/
theorem actual_period_kernel_holomorphic
    {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (label : Fin n → I) (pairs : Finset (Fin n × Fin n))
    (chamber : Set (Fin n → ℝ))
    (A : Fin n → ℝ) (B C P Q T : ℝ)
    (hA : ∀ i, 0 < A i) (hB : 0 < B) (hC : 0 < C)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (_hT : 0 ≤ T)
    (z logs : (Fin n → ℝ) → Fin n → I → ℂ)
    (w pairLogs : (Fin n → ℝ) → (Fin n × Fin n) → ℂ)
    (amplitude : (Fin n → ℝ) → ℂ)
    (hchart : ∀ᵐ t ∂((cubeMeasure n).restrict chamber),
      KernelChart label pairs (z t) (logs t) (w t) (pairLogs t) t A B C ∧
      (∀ i j, |(logs t i j).im| ≤ P) ∧
      (∀ p ∈ pairs, |(pairLogs t p).im| ≤ Q) ∧ ‖amplitude t‖ ≤ T)
    (hK : AEStronglyMeasurable
      (fun t => rationalPoleProduct label (z t)) ((cubeMeasure n).restrict chamber))
    (hL : AEStronglyMeasurable
      (fun t => periodLogSum (logs t) pairs (pairLogs t)) ((cubeMeasure n).restrict chamber))
    (hamp : AEStronglyMeasurable amplitude ((cubeMeasure n).restrict chamber)) :
    AnalyticOnNhd ℂ (fun c => ∫ t in chamber,
        weightedExp (amplitude t * rationalPoleProduct label (z t))
          (periodLogSum (logs t) pairs (pairLogs t)) c
        ∂(cubeMeasure n)) rightHalfPlane := by
  let mu := (cubeMeasure n).restrict chamber
  let K (t : Fin n → ℝ) := rationalPoleProduct label (z t)
  let L (t : Fin n → ℝ) := periodLogSum (logs t) pairs (pairLogs t)
  let U : ℝ := n*Fintype.card I*max 0 (Real.log B) + 2*pairs.card*max 0 (Real.log C)
  let V : ℝ := n*Fintype.card I*P + 2*pairs.card*Q
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hlogBound : ∀ᵐ t ∂mu, (L t).re ≤ U ∧ |(L t).im| ≤ V := by
    filter_upwards [hchart] with t H
    exact periodLogSum_bounds (z t) (logs t) pairs (w t) (pairLogs t)
      B C P Q hB hC H.1.punctureLogs H.1.pairLogs_eq H.1.upper H.1.pairUpper H.2.1 H.2.2.1
  apply weighted_integral_holomorphic mu (fun t => amplitude t*K t) L
    (hamp.mul hK) hL U V hU hV hlogBound
  intro r hr
  have Hmeas : AEStronglyMeasurable (fun t => weightedExp (K t) (L t) (r:ℂ)) mu :=
    hK.mul (Complex.continuous_exp.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.mul hL))
  have Hreal : Integrable (fun t => weightedExp (K t) (L t) (r:ℂ)) mu := by
    have E : (fun t => weightedExp (K t) (L t) (r:ℂ)) =
        (fun t => periodKernel (fun _ : I => r) label (z t) (logs t) r pairs (pairLogs t)) := by
      funext t
      exact (periodKernel_as_weightedExp label (z t) (logs t) r pairs (pairLogs t)).symm
    rw [E]
    apply periodKernel_integrable_chamber (fun _ : I => r) (fun _ => hr) label r hr
      pairs A B C hA hB hC chamber z logs w pairLogs
    · exact hchart.mono (fun t H => H.1)
    · rw [← E]
      exact Hmeas
  refine (Hreal.norm.const_mul T).mono'
    ((hamp.mul hK).mul (Complex.continuous_exp.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.mul hL))) ?_
  filter_upwards [hchart] with t H
  unfold weightedExp
  rw [mul_assoc,norm_mul]
  exact mul_le_mul_of_nonneg_right H.2.2.2 (norm_nonneg _)

end ParameterContinuation


section BoundaryVanishing

/-- The derivative of the actual locally continued logarithm is the reciprocal
of the complex distance, even when its sheet is not principal. -/
theorem nearLog_hasDerivAt {z0 L z : ℂ} (hz0 : z0 ≠ 0) (hz : z/z0 ∈ Complex.slitPlane) :
    HasDerivAt (nearLog z0 L) z⁻¹ z := by
  have h := (Complex.hasDerivAt_log hz).comp z ((hasDerivAt_id z).div_const z0)
  have hzz : z ≠ 0 := by
    intro e
    subst z
    simp [Complex.slitPlane] at hz
  have e : (z / z0)⁻¹ * (1 / z0) = z⁻¹ := by field_simp; ring
  rw [e] at h
  exact h.const_add L

/-- Differentiating the actual pole-bearing branch leaves exponent c-2. -/
theorem poleBranch_hasDerivAt {ell : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (hell : HasDerivAt ell z⁻¹ z) (c : ℝ) :
    HasDerivAt (fun w => Complex.exp ((c:ℂ)*ell w) / w)
      (((c:ℂ)-1)*Complex.exp ((c:ℂ)*ell z)/z^2) z := by
  have h := ((Complex.hasDerivAt_exp ((c:ℂ)*ell z)).comp z (hell.const_mul (c:ℂ))).div
    (hasDerivAt_id z) hz
  convert h using 1 <;> simp [Function.comp_def] <;> field_simp <;> ring

theorem poleBranch_derivative_norm {z L : ℂ} (hL : Complex.exp L = z) (c : ℝ) :
    ‖((c:ℂ)-1)*Complex.exp ((c:ℂ)*L)/z^2‖ = |c-1| * ‖z‖^(c-2) := by
  have hz : z ≠ 0 := hL ▸ Complex.exp_ne_zero L
  rw [norm_div,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    branch_power_norm _ _ hL,norm_pow,Real.rpow_sub (norm_pos_iff.mpr hz)]
  rw [Real.norm_eq_abs]
  simp [div_eq_mul_inv,inv_pow,mul_assoc]

/-- Actual pair-distance branch derivative has exponent 2c-1. -/
theorem pairBranch_hasDerivAt {ell : ℂ → ℂ} {z : ℂ}
    (hell : HasDerivAt ell z⁻¹ z) (c : ℝ) :
    HasDerivAt (fun w => Complex.exp (((2*c:ℝ):ℂ)*ell w))
      ((((2*c:ℝ):ℂ)*Complex.exp (((2*c:ℝ):ℂ)*ell z))/z) z := by
  have h := (Complex.hasDerivAt_exp (((2*c:ℝ):ℂ)*ell z)).comp z
    (hell.const_mul (((2*c:ℝ):ℂ)))
  convert h using 1 <;> simp [Function.comp_def,div_eq_mul_inv] <;> ring

theorem pairBranch_derivative_norm {z L : ℂ} (hL : Complex.exp L = z) (c : ℝ) :
    ‖(((2*c:ℝ):ℂ)*Complex.exp (((2*c:ℝ):ℂ)*L))/z‖ =
      |2*c| * ‖z‖^(2*c-1) := by
  have hz : z ≠ 0 := hL ▸ Complex.exp_ne_zero L
  rw [norm_div,norm_mul,Complex.norm_real,branch_power_norm _ _ hL,
    Real.rpow_sub_one (norm_pos_iff.mpr hz).ne',Real.norm_eq_abs]
  ring

theorem norm_rpow_tendsto_zero {α : Type*} {l : Filter α} {z : α → ℂ}
    (hz : Tendsto z l (𝓝 0)) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => ‖z t‖^a) l (𝓝 0) := by
  have H : Tendsto (fun t => ‖z t‖) l (𝓝 0) := by simpa using hz.norm
  have E := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.comp H
  simpa [Function.comp_def, Real.zero_rpow ha.ne'] using E

/-- At a puncture the actual pole-bearing integrand factor and its first
derivative both vanish for c>2, independently of logarithm sheets. -/
theorem puncture_boundary_vanishing {α : Type*} {l : Filter α} {z L : α → ℂ}
    (hz : Tendsto z l (𝓝 0)) (hL : ∀ t, Complex.exp (L t)=z t)
    {c : ℝ} (hc : 2<c) :
    Tendsto (fun t => Complex.exp ((c:ℂ)*L t)/z t) l (𝓝 0) ∧
    Tendsto (fun t => (((c:ℂ)-1)*Complex.exp ((c:ℂ)*L t))/z t^2) l (𝓝 0) := by
  constructor
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [branch_power_pole_norm _ _ (hL _)]
    exact norm_rpow_tendsto_zero hz (by linarith)
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [poleBranch_derivative_norm (hL _)]
    simpa using (tendsto_const_nhds (x:=|c-1|)).mul
      (norm_rpow_tendsto_zero hz (show 0<c-2 by linarith))

/-- At a same-arc coincidence the pair branch and its derivative vanish. -/
theorem collision_boundary_vanishing {α : Type*} {l : Filter α} {z L : α → ℂ}
    (hz : Tendsto z l (𝓝 0)) (hL : ∀ t, Complex.exp (L t)=z t)
    {c : ℝ} (hc : 2<c) :
    Tendsto (fun t => Complex.exp (((2*c:ℝ):ℂ)*L t)) l (𝓝 0) ∧
    Tendsto (fun t => (((2*c:ℝ):ℂ)*Complex.exp (((2*c:ℝ):ℂ)*L t))/z t) l (𝓝 0) := by
  constructor
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [branch_power_norm _ _ (hL _)]
    exact norm_rpow_tendsto_zero hz (by linarith)
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [pairBranch_derivative_norm (hL _)]
    simpa using (tendsto_const_nhds (x:=|2*c|)).mul
      (norm_rpow_tendsto_zero hz (show 0<2*c-1 by linarith))

end BoundaryVanishing



section FullBoundary
variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}

/-- Absorb the unique pole into the corresponding puncture factor. -/
def punctureFactor (label j : I) (c : ℝ) (z L : ℂ) : ℂ :=
  if j = label then Complex.exp ((c:ℂ)*L)/z else Complex.exp ((c:ℂ)*L)

def punctureExponent (label j : I) (c : ℝ) : ℝ :=
  if j = label then c-1 else c

theorem punctureFactor_norm (label j : I) (c : ℝ) {z L : ℂ}
    (hL : Complex.exp L = z) :
    ‖punctureFactor label j c z L‖ = ‖z‖^(punctureExponent label j c) := by
  by_cases h : j=label
  · simpa [punctureFactor,punctureExponent,h] using branch_power_pole_norm z L hL c
  · simpa [punctureFactor,punctureExponent,h] using branch_power_norm z L hL c

theorem punctureExponent_pos (label j : I) {c : ℝ} (hc : 2 < c) :
    0 < punctureExponent label j c := by
  unfold punctureExponent
  split <;> linarith

theorem punctureKernel_eq_prod_factor (label : I) (c : ℝ)
    (z L : I → ℂ) :
    punctureKernel (fun _ => c) label z L = ∏ j, punctureFactor label j c (z j) (L j) := by
  rw [punctureKernel,← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ label),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ label)]
  have He : (∏ j ∈ Finset.univ.erase label, punctureFactor label j c (z j) (L j)) =
      ∏ j ∈ Finset.univ.erase label, Complex.exp ((c:ℂ)*L j) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [punctureFactor,(Finset.mem_erase.mp hj).1]
  rw [He]
  simp [punctureFactor]
  ring

/-- For bounded factors a single vanishing factor forces the entire product
to vanish, with no need for the other factors to have limits or branch sheets. -/
theorem finite_product_boundary_zero {A α : Type*} [DecidableEq A]
    {l : Filter α} (S : Finset A) (i : A) (hi : i ∈ S)
    (F : A → α → ℂ) (M : A → ℝ)
    (_hm : ∀ j ∈ S, 0 ≤ M j)
    (hbound : ∀ x j, j ∈ S → ‖F j x‖ ≤ M j)
    (hzero : Tendsto (F i) l (𝓝 0)) :
    Tendsto (fun x => ∏ j ∈ S, F j x) l (𝓝 0) := by
  let K := ∏ j ∈ S.erase i, M j
  have H := hzero.norm
  have H' : Tendsto (fun x => ‖F i x‖*K) l (𝓝 0) := by
    simpa [K] using H.mul (tendsto_const_nhds (x:=K))
  apply squeeze_zero_norm (a:=fun x => ‖F i x‖*K) _ H'
  intro x
  rw [norm_prod,← Finset.mul_prod_erase S (fun j => ‖F j x‖) hi]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact Finset.prod_le_prod (fun j _ => norm_nonneg _)
    (fun j hj => hbound x j (Finset.mem_of_mem_erase hj))

theorem bounded_mul_boundary_zero {α : Type*} {l : Filter α} {F G : α → ℂ}
    (hzero : Tendsto F l (𝓝 0)) {M : ℝ} (hbound : ∀ x, ‖G x‖ ≤ M) :
    Tendsto (fun x => F x*G x) l (𝓝 0) := by
  have H : Tendsto (fun x => ‖F x‖*M) l (𝓝 0) := by
    simpa using hzero.norm.mul (tendsto_const_nhds (x:=M))
  apply squeeze_zero_norm (a:=fun x => ‖F x‖*M) _ H
  intro x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hbound x) (norm_nonneg _)

/-- All actual puncture factors are bounded for c>2 and bounded distances. -/
theorem punctureKernel_uniform_bound (label : I) {c B : ℝ} (hc : 2 < c)
    (z L : I → ℂ) (hl : ∀ j, Complex.exp (L j) = z j)
    (hz : ∀ j, ‖z j‖ ≤ B) :
    ‖punctureKernel (fun _ => c) label z L‖ ≤
      ∏ j, B^(punctureExponent label j c) := by
  rw [punctureKernel_eq_prod_factor,norm_prod]
  apply Finset.prod_le_prod (fun j _ => norm_nonneg _)
  intro j _
  rw [punctureFactor_norm _ _ _ (hl j)]
  exact Real.rpow_le_rpow (norm_nonneg _) (hz j) (punctureExponent_pos label j hc).le

theorem punctureKernel_boundary_zero {α : Type*} {l : Filter α} (label j : I)
    {c B : ℝ} (hc : 2 < c) (hB : 0 ≤ B)
    (z L : α → I → ℂ) (hl : ∀ x j, Complex.exp (L x j) = z x j)
    (hz : ∀ x j, ‖z x j‖ ≤ B) (hzero : Tendsto (fun x => z x j) l (𝓝 0)) :
    Tendsto (fun x => punctureKernel (fun _ => c) label (z x) (L x)) l (𝓝 0) := by
  simp_rw [punctureKernel_eq_prod_factor]
  refine finite_product_boundary_zero Finset.univ j (Finset.mem_univ j)
    (fun j x => punctureFactor label j c (z x j) (L x j))
    (fun j => B^(punctureExponent label j c))
    (fun j _ => Real.rpow_nonneg hB _) ?_ ?_
  · intro x j _
    rw [punctureFactor_norm _ _ _ (hl x j)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hz x j) (punctureExponent_pos label j hc).le
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [punctureFactor_norm _ _ _ (hl _ _)]
    exact norm_rpow_tendsto_zero hzero (punctureExponent_pos label j hc)

/-- Uniform pair-product bound. -/
theorem pairProduct_uniform_bound {c C : ℝ} (hc : 2<c)
    (pairs : Finset (Fin n × Fin n)) (w L : Fin n × Fin n → ℂ)
    (hl : ∀ p ∈ pairs, Complex.exp (L p)=w p)
    (hw : ∀ p ∈ pairs, ‖w p‖ ≤ C) :
    ‖∏ p ∈ pairs, Complex.exp (((2*c:ℝ):ℂ)*L p)‖ ≤ ∏ _ ∈ pairs, C^(2*c) := by
  rw [norm_prod]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro p hp
  rw [branch_power_norm _ _ (hl p hp)]
  exact Real.rpow_le_rpow (norm_nonneg _) (hw p hp) (by linarith)

/-- Actual finite-product period integrand vanishes at every puncture
boundary, even if other distances tend simultaneously to zero. -/
theorem periodKernel_puncture_boundary {α : Type*} {l : Filter α}
    {c B C : ℝ} (hc : 2<c) (hB : 0 ≤ B)
    (label : Fin n → I) (a : Fin n) (j : I)
    (z logs : α → Fin n → I → ℂ) (pairs : Finset (Fin n × Fin n))
    (w pairLogs : α → Fin n × Fin n → ℂ)
    (hl : ∀ x i j, Complex.exp (logs x i j)=z x i j)
    (hp : ∀ x p, p ∈ pairs → Complex.exp (pairLogs x p)=w x p)
    (hz : ∀ x i j, ‖z x i j‖ ≤ B)
    (hw : ∀ x p, p ∈ pairs → ‖w x p‖ ≤ C)
    (hzero : Tendsto (fun x => z x a j) l (𝓝 0)) :
    Tendsto (fun x => periodKernel (fun _ => c) label (z x) (logs x) c pairs (pairLogs x))
      l (𝓝 0) := by
  unfold periodKernel
  apply bounded_mul_boundary_zero (M:=∏ _ ∈ pairs, C^(2*c))
  · refine finite_product_boundary_zero Finset.univ a (Finset.mem_univ a)
      (fun i x => punctureKernel (fun _ => c) (label i) (z x i) (logs x i))
      (fun i => ∏ j, B^(punctureExponent (label i) j c))
      (fun i _ => Finset.prod_nonneg (fun j _ => Real.rpow_nonneg hB _)) ?_ ?_
    · intro x i _
      exact punctureKernel_uniform_bound (label i) hc _ _ (hl x i) (hz x i)
    · exact punctureKernel_boundary_zero (label a) j hc hB _ _ (fun x => hl x a)
        (fun x => hz x a) hzero
  · intro x
    exact pairProduct_uniform_bound hc pairs _ _ (hp x) (hw x)

/-- Actual finite-product period integrand vanishes on a pair collision face. -/
theorem periodKernel_collision_boundary {α : Type*} {l : Filter α}
    {c B C : ℝ} (hc : 2<c) (hC : 0 ≤ C)
    (label : Fin n → I) (p : Fin n × Fin n)
    (z logs : α → Fin n → I → ℂ) (pairs : Finset (Fin n × Fin n)) (hmem : p∈pairs)
    (w pairLogs : α → Fin n × Fin n → ℂ)
    (hl : ∀ x i j, Complex.exp (logs x i j)=z x i j)
    (hp : ∀ x p, p ∈ pairs → Complex.exp (pairLogs x p)=w x p)
    (hz : ∀ x i j, ‖z x i j‖ ≤ B)
    (hw : ∀ x p, p ∈ pairs → ‖w x p‖ ≤ C)
    (hzero : Tendsto (fun x => w x p) l (𝓝 0)) :
    Tendsto (fun x => periodKernel (fun _ => c) label (z x) (logs x) c pairs (pairLogs x))
      l (𝓝 0) := by
  unfold periodKernel
  simp_rw [mul_comm (∏ i, punctureKernel _ _ _ _)]
  apply bounded_mul_boundary_zero (M:=∏ i : Fin n, ∏ j, B^(punctureExponent (label i) j c))
  · refine finite_product_boundary_zero pairs p hmem
      (fun p x => Complex.exp (((2*c:ℝ):ℂ)*pairLogs x p)) (fun _ => C^(2*c))
      (fun _ _ => Real.rpow_nonneg hC _) ?_ ?_
    · intro x q hq
      rw [branch_power_norm _ _ (hp x q hq)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hw x q hq) (by linarith)
    · apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simp_rw [branch_power_norm _ _ (hp _ p hmem)]
      exact norm_rpow_tendsto_zero hzero (by linarith)
  · intro x
    rw [norm_prod]
    exact Finset.prod_le_prod (fun i _ => norm_nonneg _)
      (fun i _ => punctureKernel_uniform_bound (label i) hc _ _ (hl x i) (hz x i))

end FullBoundary

section OrderedFiber

/-- All constraints not involving the moving coordinate. -/
def otherValid {n : ℕ} (ord : Fin n → Fin n → Prop)
    (a : Fin n) (t : Fin n → ℝ) : Prop :=
  (∀ i, i ≠ a → t i ∈ Ioo (0:ℝ) 1) ∧
  ∀ i j, i ≠ a → j ≠ a → ord i j → t i < t j

def lowerEndpoints {n : ℕ} (ord : Fin n → Fin n → Prop)
    [∀ i j, Decidable (ord i j)] (a : Fin n) (t : Fin n → ℝ) : Finset ℝ :=
  insert 0 ((Finset.univ.filter (fun j => j ≠ a ∧ ord j a)).image t)

def upperEndpoints {n : ℕ} (ord : Fin n → Fin n → Prop)
    [∀ i j, Decidable (ord i j)] (a : Fin n) (t : Fin n → ℝ) : Finset ℝ :=
  insert 1 ((Finset.univ.filter (fun j => j ≠ a ∧ ord a j)).image t)

def lowerEndpoint {n : ℕ} (ord : Fin n → Fin n → Prop)
    [∀ i j, Decidable (ord i j)] (a : Fin n) (t : Fin n → ℝ) : ℝ :=
  (lowerEndpoints ord a t).max' (by simp [lowerEndpoints])

def upperEndpoint {n : ℕ} (ord : Fin n → Fin n → Prop)
    [∀ i j, Decidable (ord i j)] (a : Fin n) (t : Fin n → ℝ) : ℝ :=
  (upperEndpoints ord a t).min' (by simp [upperEndpoints])

/-- Every coordinate fiber of the actual order chamber is precisely the open
interval between its nearest predecessor and successor or the arc endpoints. -/
theorem chamber_fiber_iff {n : ℕ} (ord : Fin n → Fin n → Prop)
    [∀ i j, Decidable (ord i j)] (a : Fin n) (t : Fin n → ℝ)
    (ha : ¬ ord a a) (u : ℝ) :
    Function.update t a u ∈ unitChamber ord ↔
      otherValid ord a t ∧ u ∈ Ioo (lowerEndpoint ord a t) (upperEndpoint ord a t) := by
  have low : lowerEndpoint ord a t < u ↔ 0 < u ∧
      ∀ j, j ≠ a → ord j a → t j < u := by
    rw [lowerEndpoint,Finset.max'_lt_iff]
    simp only [lowerEndpoints,Finset.mem_insert,Finset.mem_image,Finset.mem_filter,
      Finset.mem_univ,true_and]
    constructor
    · intro h
      exact ⟨h 0 (Or.inl rfl),fun j hj he => h (t j) (Or.inr ⟨j,⟨hj,he⟩,rfl⟩)⟩
    · rintro ⟨h,hj⟩ y (rfl|⟨j,⟨hn,he⟩,rfl⟩)
      · exact h
      · exact hj j hn he
  have high : u < upperEndpoint ord a t ↔ u < 1 ∧
      ∀ j, j ≠ a → ord a j → u < t j := by
    rw [upperEndpoint,Finset.lt_min'_iff]
    simp only [upperEndpoints,Finset.mem_insert,Finset.mem_image,Finset.mem_filter,
      Finset.mem_univ,true_and]
    constructor
    · intro h
      exact ⟨h 1 (Or.inl rfl),fun j hj he => h (t j) (Or.inr ⟨j,⟨hj,he⟩,rfl⟩)⟩
    · rintro ⟨h,hj⟩ y (rfl|⟨j,⟨hn,he⟩,rfl⟩)
      · exact h
      · exact hj j hn he
  rw [mem_Ioo,low,high]
  constructor
  · rintro ⟨hunit,hord⟩
    have hu := hunit a
    rw [Function.update_self] at hu
    refine ⟨⟨fun i hi => ?_,fun i j hi hj hij => ?_⟩,
      ⟨hu.1,fun j hj he => ?_⟩,⟨hu.2,fun j hj he => ?_⟩⟩
    · simpa [Function.update_of_ne hi] using hunit i
    · simpa [Function.update_of_ne hi,Function.update_of_ne hj] using hord i j hij
    · simpa [Function.update_of_ne hj] using hord j a he
    · simpa [Function.update_of_ne hj] using hord a j he
  · rintro ⟨⟨hunit,hord⟩,⟨hu,hlo⟩,⟨hv,hhi⟩⟩
    constructor
    · intro i
      by_cases hi : i = a
      · subst i
        simpa using And.intro hu hv
      · simpa [Function.update_of_ne hi] using hunit i hi
    · intro i j he
      by_cases hi : i = a
      · subst i
        by_cases hj : j = a
        · subst j
          exact (ha he).elim
        · simpa [Function.update_of_ne hj] using hhi j hj he
      · by_cases hj : j = a
        · subst j
          simpa [Function.update_of_ne hi] using hlo i hi he
        · simpa [Function.update_of_ne hi,Function.update_of_ne hj] using hord i j hi hj he

/-- Each actual fiber interval is contained in the unit interval. -/
theorem chamber_fiber_subset {n : ℕ} (ord : Fin n → Fin n → Prop)
    [∀ i j, Decidable (ord i j)] (a : Fin n) (t : Fin n → ℝ) :
    Ioo (lowerEndpoint ord a t) (upperEndpoint ord a t) ⊆ Ioo (0:ℝ) 1 := by
  have h0 : 0 ≤ lowerEndpoint ord a t := Finset.le_max' _ _
    (by simp [lowerEndpoints])
  have h1 : upperEndpoint ord a t ≤ 1 := Finset.min'_le _ _
    (by simp [upperEndpoints])
  intro u hu
  exact ⟨h0.trans_lt hu.1,hu.2.trans_le h1⟩

/-- The one-dimensional divergence integral is zero once the actual primitive
has the boundary extensions supplied at punctures and coincidence faces. -/
theorem fiber_integral_zero (P D : ℝ → ℂ) (a b : ℝ)
    (hcont : ContinuousOn P (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt P (D x) x)
    (hInt : IntegrableOn D (Ioo a b))
    (hends : P a=P b) :
    ∫ x in Ioo a b, D x = 0 := by
  by_cases h : a ≤ b
  · have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h hcont hderiv
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le h).mpr hInt)
    rw [intervalIntegral.integral_of_le h,integral_Ioc_eq_integral_Ioo] at H
    simpa [hends] using H
  · rw [Ioo_eq_empty (not_lt_of_ge (le_of_not_ge h)),Measure.restrict_empty,integral_zero_measure]


/-- The actual chamber is a measurable finite-inequality region. -/
theorem unitChamber_measurable {n : ℕ} (ord : Fin n → Fin n → Prop) :
    MeasurableSet (unitChamber ord) := by
  classical
  have E : unitChamber ord =
      (⋂ i, {t | t i ∈ Ioo (0:ℝ) 1}) ∩
      (⋂ i, ⋂ j, if ord i j then {t | t i < t j} else Set.univ) := by
    ext t
    simp only [unitChamber,mem_setOf_eq,mem_inter_iff,mem_iInter]
    constructor
    · rintro ⟨hu,h⟩
      refine ⟨hu,fun i j => ?_⟩
      by_cases he : ord i j
      · simpa [he] using h i j he
      · simp [he]
    · rintro ⟨hu,h⟩
      exact ⟨hu,fun i j he => by simpa [he] using h i j⟩
  rw [E]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun i => (continuous_apply i).measurable measurableSet_Ioo
  · refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    split_ifs
    · exact measurableSet_lt (continuous_apply i).measurable (continuous_apply j).measurable
    · exact MeasurableSet.univ

theorem insertNth_update {n : ℕ} (i : Fin (n+1)) (u : ℝ) (v : Fin n → ℝ) :
    i.insertNth (α:=fun _ => ℝ) u v = Function.update (i.insertNth (α:=fun _ => ℝ) (0:ℝ) v) i u := by
  ext j
  rcases i.eq_self_or_eq_succAbove j with rfl|⟨k,rfl⟩
  · simp
  · rw [Function.update_of_ne (i.succAbove_ne k)]
    simp

/-- Fubini on the actual parameter cube, with all chambers restrictions
present, reduces the integral of the coordinate motion derivative to its true
one-dimensional ordered fibers. -/
noncomputable instance otherValidDecidable {n : ℕ} (ord : Fin n → Fin n → Prop)
    (i : Fin n) (t : Fin n → ℝ) : Decidable (otherValid ord i t) := Classical.propDecidable _

theorem chamber_coordinate_fubini {n : ℕ} (ord : Fin (n+1) → Fin (n+1) → Prop)
    [∀ i j, Decidable (ord i j)] (i : Fin (n+1)) (hi : ¬ ord i i)
    (D : (Fin (n+1) → ℝ) → ℂ)
    (hInt : IntegrableOn D (unitChamber ord) (cubeMeasure (n+1))) :
    ∫ t in unitChamber ord, D t ∂(cubeMeasure (n+1)) =
      ∫ v, if otherValid ord i (i.insertNth (α:=fun _ => ℝ) (0:ℝ) v) then
        ∫ u in Ioo (lowerEndpoint ord i (i.insertNth (α:=fun _ => ℝ) (0:ℝ) v))
          (upperEndpoint ord i (i.insertNth (α:=fun _ => ℝ) (0:ℝ) v)), D (i.insertNth (α:=fun _ => ℝ) u v)
        else 0 ∂(cubeMeasure n) := by
  classical
  let mu : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)
  let G := (unitChamber ord).indicator D
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  haveI : IsFiniteMeasure mu := ⟨by simp [mu]⟩
  haveI : IsFiniteMeasure (cubeMeasure n) := by unfold cubeMeasure; infer_instance
  have MP : MeasurePreserving e.symm (mu.prod (cubeMeasure n)) (cubeMeasure (n+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ => mu) i).symm
  have HG : Integrable G (cubeMeasure (n+1)) :=
    hInt.integrable_indicator (unitChamber_measurable ord)
  have HGe := (MP.integrable_comp_emb e.symm.measurableEmbedding).mpr HG
  have Fub := integral_prod_symm (fun p => G (e.symm p)) HGe
  calc
    _ = ∫ t, G t ∂(cubeMeasure (n+1)) := (integral_indicator (unitChamber_measurable ord)).symm
    _ = ∫ p, G (e.symm p) ∂(mu.prod (cubeMeasure n)) := (MP.integral_comp' G).symm
    _ = ∫ v, ∫ u, G (e.symm (u,v)) ∂mu ∂(cubeMeasure n) := Fub
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro v
      dsimp only
      let t := i.insertNth (α:=fun _ => ℝ) (0:ℝ) v
      have HE : ∀ u, e.symm (u,v) = i.insertNth (α:=fun _ => ℝ) u v := fun _ => rfl
      by_cases H : otherValid ord i t
      · rw [if_pos H]
        have EQ : (fun u => G (e.symm (u,v))) =
            (Ioo (lowerEndpoint ord i t) (upperEndpoint ord i t)).indicator
               (fun u => D (i.insertNth (α:=fun _ => ℝ) u v)) := by
          funext u
          rw [HE]
          have S := chamber_fiber_iff ord i t hi u
          rw [← insertNth_update] at S
          change (unitChamber ord).indicator D _ = _
          by_cases hu : u ∈ Ioo (lowerEndpoint ord i t) (upperEndpoint ord i t)
          · rw [Set.indicator_of_mem (S.mpr ⟨H,hu⟩), Set.indicator_of_mem hu]
          · rw [Set.indicator_of_not_mem (fun h => hu (S.mp h).2), Set.indicator_of_not_mem hu]
        rw [EQ,integral_indicator measurableSet_Ioo]
        change ∫ u, D (i.insertNth (α:=fun _ => ℝ) u v) ∂(mu.restrict (Ioo _ _)) = _
        dsimp [mu]
        rw [Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_self_of_subset_left (chamber_fiber_subset ord i t)]
      · rw [if_neg H]
        have E : (fun u => G (e.symm (u,v))) = 0 := by
          funext u
          rw [HE]
          have S := chamber_fiber_iff ord i t hi u
          rw [← insertNth_update] at S
          simp [G,S,H]
        rw [E]
        simp

/-- Fubini and the fundamental theorem of calculus now give zero integrated
coordinate flux, with exact interval bounds for every ordered chamber. -/
theorem integrated_coordinate_flux_zero {n : ℕ}
    (ord : Fin (n+1) → Fin (n+1) → Prop) [∀ i j, Decidable (ord i j)]
    (i : Fin (n+1)) (hi : ¬ ord i i)
    (P D : (Fin (n+1) → ℝ) → ℂ)
    (hInt : IntegrableOn D (unitChamber ord) (cubeMeasure (n+1)))
    (hboundary : ∀ v : Fin n → ℝ, otherValid ord i (i.insertNth (α:=fun _ => ℝ) (0:ℝ) v) →
      let a := lowerEndpoint ord i (i.insertNth (α:=fun _ => ℝ) (0:ℝ) v)
      let b := upperEndpoint ord i (i.insertNth (α:=fun _ => ℝ) (0:ℝ) v)
      ContinuousOn (fun u => P (i.insertNth (α:=fun _ => ℝ) u v)) (Icc a b) ∧
      (∀ u ∈ Ioo a b, HasDerivAt (fun u => P (i.insertNth (α:=fun _ => ℝ) u v)) (D (i.insertNth (α:=fun _ => ℝ) u v)) u) ∧
      IntegrableOn (fun u => D (i.insertNth (α:=fun _ => ℝ) u v)) (Ioo a b) ∧
      P (i.insertNth (α:=fun _ => ℝ) a v) = P (i.insertNth (α:=fun _ => ℝ) b v)) :
    ∫ t in unitChamber ord, D t ∂(cubeMeasure (n+1)) = 0 := by
  classical
  rw [chamber_coordinate_fubini ord i hi D hInt]
  apply integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro v
  dsimp only [Pi.zero_apply]
  by_cases H : otherValid ord i (i.insertNth (α:=fun _ => ℝ) (0:ℝ) v)
  · rw [if_pos H]
    obtain ⟨hc,hd,hint,he⟩ := hboundary v H
    exact fiber_integral_zero _ _ _ _ hc hd hint he
  · rw [if_neg H]

end OrderedFiber


section IntegratedTransport

/-- Internal piece boundaries cancel exactly when their coordinate-primitive
values agree (same point, branch, and velocity, as required at corners).
The proof telescopes arbitrary finite ordered collections of smooth pieces. -/
theorem corner_boundary_cancellation (m : ℕ) (left right : ℕ → ℂ)
    (hjoin : ∀ k < m, right k = left (k+1)) :
    ∑ k ∈ Finset.range m, (right k-left k) = left m-left 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ,ih (fun k hk => hjoin k (Nat.lt_succ_of_lt hk)),
        hjoin m (Nat.lt_succ_self m)]
      ring

/-- An integral over a disappearing smooth piece tends to zero as its length
tends to zero when the pulled-back kernel and unscaled tangent are bounded.
The bound here is the actual factor of interval length introduced by rescaling. -/
theorem disappearing_piece_zero {α : Type*} [MeasurableSpace α] (mu : Measure α)
    [IsFiniteMeasure mu] (eps : ℕ → ℝ) (F : ℕ → α → ℂ) (M : ℝ)
    (heps : Tendsto eps atTop (𝓝 0))
    (_hInt : ∀ k, Integrable (F k) mu)
    (hbound : ∀ k, ∀ᵐ x ∂mu, ‖F k x‖ ≤ M) :
    Tendsto (fun k => ∫ x, (eps k:ℂ)*F k x ∂mu) atTop (𝓝 0) := by
  have HB : ∀ k, ‖∫ x, F k x ∂mu‖ ≤ M * (mu Set.univ).toReal := by
    intro k
    exact norm_integral_le_of_norm_le_const (hbound k)
  have H : Tendsto (fun k => (eps k:ℂ)) atTop (𝓝 0) := by
    simpa using Complex.continuous_ofReal.continuousAt.tendsto.comp heps
  have H' := bounded_mul_boundary_zero (l:=atTop)
    (F:=fun k => (eps k:ℂ)) (G:=fun k => ∫ x, F k x ∂mu) H HB
  simpa only [integral_const_mul] using H'

/-- After the pointwise total derivative identity, differentiating the
actual chamber integral leaves exactly its explicit puncture-derivative
integral. The contour terms cancel by verified ordered-fiber FTC and Fubini,
not by assuming their integrals vanish. This applies to an arbitrary finite
family of coordinate primitives, including the contour velocity primitive
and the exact-differential primitive from the radial computation. -/
theorem integrated_horizontal_derivative {n m : ℕ}
    (ord : Fin (n+1) → Fin (n+1) → Prop) [∀ i j, Decidable (ord i j)]
    (hi : ∀ i, ¬ ord i i)
    (which : Fin m → Fin (n+1))
    (F G : ℝ → (Fin (n+1) → ℝ) → ℂ)
    (P D : Fin m → ℝ → (Fin (n+1) → ℝ) → ℂ)
    (tau eps : ℝ) (heps : 0 < eps) (bound : (Fin (n+1) → ℝ) → ℝ)
    (hFmeas : ∀ᶠ a in 𝓝 tau, AEStronglyMeasurable (F a)
      ((cubeMeasure (n+1)).restrict (unitChamber ord)))
    (hFint : IntegrableOn (F tau) (unitChamber ord) (cubeMeasure (n+1)))
    (hGint : IntegrableOn (G tau) (unitChamber ord) (cubeMeasure (n+1)))
    (hDint : ∀ k, IntegrableOn (D k tau) (unitChamber ord) (cubeMeasure (n+1)))
    (hbound : ∀ᵐ t ∂((cubeMeasure (n+1)).restrict (unitChamber ord)),
      ∀ a ∈ Metric.ball tau eps, ‖G a t+∑ k, D k a t‖ ≤ bound t)
    (hboundint : IntegrableOn bound (unitChamber ord) (cubeMeasure (n+1)))
    (hDiff : ∀ᵐ t ∂((cubeMeasure (n+1)).restrict (unitChamber ord)),
      ∀ a ∈ Metric.ball tau eps, HasDerivAt (fun a => F a t) (G a t+∑ k, D k a t) a)
    (hboundary : ∀ k (v : Fin n → ℝ),
      let i := which k
      let t := i.insertNth (α:=fun _ => ℝ) (0:ℝ) v
      otherValid ord i t →
      let a := lowerEndpoint ord i t
      let b := upperEndpoint ord i t
      ContinuousOn (fun u => P k tau (i.insertNth (α:=fun _ => ℝ) u v)) (Icc a b) ∧
      (∀ u ∈ Ioo a b, HasDerivAt (fun u => P k tau (i.insertNth (α:=fun _ => ℝ) u v))
        (D k tau (i.insertNth (α:=fun _ => ℝ) u v)) u) ∧
      IntegrableOn (fun u => D k tau (i.insertNth (α:=fun _ => ℝ) u v)) (Ioo a b) ∧
      P k tau (i.insertNth (α:=fun _ => ℝ) a v) = P k tau (i.insertNth (α:=fun _ => ℝ) b v)) :
    HasDerivAt (fun a => ∫ t in unitChamber ord, F a t ∂(cubeMeasure (n+1)))
      (∫ t in unitChamber ord, G tau t ∂(cubeMeasure (n+1))) tau := by
  classical
  let mu := (cubeMeasure (n+1)).restrict (unitChamber ord)
  have Hsum : Integrable (fun t => ∑ k, D k tau t) mu :=
    integrable_finset_sum _ (fun k _ => hDint k)
  have Hcomb : Integrable (fun t => G tau t+∑ k, D k tau t) mu := hGint.add Hsum
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=mu) (F:=F)
    (F':=fun a t => G a t+∑ k, D k a t) heps hFmeas hFint
    Hcomb.aestronglyMeasurable hbound hboundint hDiff
  have Hzero : ∀ k, ∫ t, D k tau t ∂mu = 0 := by
    intro k
    exact integrated_coordinate_flux_zero ord (which k) (hi _) (P k tau) (D k tau)
      (hDint k) (hboundary k)
  have HE : ∫ t, G tau t+∑ k, D k tau t ∂mu = ∫ t, G tau t ∂mu := by
    rw [integral_add hGint Hsum,integral_finset_sum _ (fun k _ => hDint k)]
    change (∫ t, G tau t ∂mu) + (∑ k, ∫ t, D k tau t ∂mu) = _
    simp only [Hzero,Finset.sum_const_zero,add_zero]
  rw [HE] at H
  exact H.2

end IntegratedTransport


section UniformDerivative

/-- The pole is exactly absorbed by reducing the branch exponent by one.
This identity is valid for arbitrary logarithm sheets, not merely real rays. -/
theorem punctureFactor_as_exp {I : Type*} [DecidableEq I] (label j : I) (c : ℝ)
    {z L : ℂ} (hL : Complex.exp L=z) :
    punctureFactor label j c z L =
      Complex.exp ((punctureExponent label j c : ℂ)*L) := by
  by_cases h : j=label
  · subst j
    simp [punctureFactor,punctureExponent,Complex.ofReal_sub,sub_mul,Complex.exp_sub,hL]
  · simp [punctureFactor,punctureExponent,h]

/-- Actual branch-power parameter derivative, with the distance velocity
retained in the estimate. The entire logarithm sheet drops out of the norm. -/
theorem branchPower_real_hasDerivAt (L z : ℝ → ℂ) (a : ℝ) (v : ℂ) (g : ℝ)
    (hL : HasDerivAt L (v/z a) a) :
    HasDerivAt (fun t => Complex.exp ((g:ℂ)*L t))
      (Complex.exp ((g:ℂ)*L a)*((g:ℂ)*(v/z a))) a := by
  have H := (Complex.hasDerivAt_exp ((g:ℂ)*L a)).hasFDerivAt.restrictScalars ℝ
  simpa [Function.comp_def,mul_comm] using H.comp_hasDerivAt a (hL.const_mul (g:ℂ))

theorem branchPower_real_derivative_bound {z L v : ℂ} (hL : Complex.exp L=z)
    {g B V : ℝ} (hg : 1 < g) (hz : ‖z‖ ≤ B) (hv : ‖v‖ ≤ V) :
    ‖Complex.exp ((g:ℂ)*L)*((g:ℂ)*(v/z))‖ ≤ g * B^(g-1) * V := by
  have hzz : z≠0 := hL ▸ Complex.exp_ne_zero L
  have hnorm : ‖Complex.exp ((g:ℂ)*L)*((g:ℂ)*(v/z))‖ = g * ‖z‖^(g-1) * ‖v‖ := by
    rw [norm_mul,norm_mul,norm_div,branch_power_norm _ _ hL,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (by linarith : 0<g),Real.rpow_sub_one (norm_pos_iff.mpr hzz).ne']
    ring
  rw [hnorm]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hz (by linarith))
      (by linarith)) hv (norm_nonneg _) (mul_nonneg (by linarith) (Real.rpow_nonneg
        ((norm_nonneg z).trans hz) _))

/-- Uniform product derivative estimate (actual derivative, not formal
symbol). This handles every finite collection of puncture, pair, and
tangent factors, including the pulled-back kernel at c>2. -/
theorem finite_product_real_derivative_bound {A : Type*} [DecidableEq A]
    (S : Finset A) (F : A → ℝ → ℂ) (F' : A → ℂ) (a : ℝ)
    (M N : A → ℝ)
    (hderiv : ∀ i ∈ S, HasDerivAt (F i) (F' i) a)
    (hF : ∀ i ∈ S, ‖F i a‖ ≤ M i)
    (hF' : ∀ i ∈ S, ‖F' i‖ ≤ N i) :
    HasDerivAt (fun t => ∏ i ∈ S, F i t)
      (∑ i ∈ S, (∏ j ∈ S.erase i, F j a)*F' i) a ∧
    ‖∑ i ∈ S, (∏ j ∈ S.erase i, F j a)*F' i‖ ≤
      ∑ i ∈ S, (∏ j ∈ S.erase i, M j)*N i := by
  constructor
  · simpa [smul_eq_mul] using HasDerivAt.finset_prod hderiv
  · apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    rw [norm_mul,norm_prod]
    refine mul_le_mul
      (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        (fun j hj => hF j (Finset.mem_of_mem_erase hj)))
      (hF' i hi) (norm_nonneg _) ?_
    exact Finset.prod_nonneg fun j hj => (norm_nonneg _).trans (hF j (Finset.mem_of_mem_erase hj))

/-- Actual list of product factors, using puncture labels and the
literal finite set of pair differences. -/
abbrev PeriodFactorIndex (I : Type*) (n : ℕ) (pairs : Finset (Fin n × Fin n)) :=
  (Fin n × I) ⊕ {p // p ∈ pairs}

def factorExponent {I : Type*} [DecidableEq I] {n : ℕ} {pairs : Finset (Fin n × Fin n)}
    (label : Fin n → I) (c : ℝ) : PeriodFactorIndex I n pairs → ℝ
  | Sum.inl (i,j) => punctureExponent (label i) j c
  | Sum.inr _ => 2*c

def factorDistance {I : Type*} {n : ℕ} {pairs : Finset (Fin n × Fin n)}
    (z : Fin n → I → ℂ) (w : Fin n × Fin n → ℂ) : PeriodFactorIndex I n pairs → ℂ
  | Sum.inl (i,j) => z i j
  | Sum.inr p => w p.1

theorem factorExponent_gt_one {I : Type*} [DecidableEq I] {n : ℕ}
    {pairs : Finset (Fin n × Fin n)} (label : Fin n → I)
    {c : ℝ} (hc : 2<c) (p : PeriodFactorIndex I n pairs) :
    1 < factorExponent label c p := by
  cases p with
  | inl p => rcases p with ⟨i,j⟩; simp [factorExponent,punctureExponent]; split <;> linarith
  | inr p => simp [factorExponent]; linarith

theorem periodKernel_as_factor_exp_product {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (label : Fin n → I) (c : ℝ) (z logs : Fin n → I → ℂ)
    (pairs : Finset (Fin n × Fin n)) (pairLogs : Fin n × Fin n → ℂ)
    (hl : ∀ i j, Complex.exp (logs i j)=z i j) :
    periodKernel (fun _ => c) label z logs c pairs pairLogs =
      ∏ p : PeriodFactorIndex I n pairs,
        Complex.exp ((factorExponent label c p:ℂ)*factorDistance logs pairLogs p) := by
  unfold PeriodFactorIndex
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type,periodKernel]
  simp only [factorExponent,factorDistance]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    rw [punctureKernel_eq_prod_factor]
    exact Finset.prod_congr rfl (fun j _ => punctureFactor_as_exp _ _ _ (hl i j))
  · exact Finset.prod_subtype pairs (fun _ => Iff.rfl) _

/-- Literal period kernel differentiates along any actual smooth motion with
the explicit, locally sheet-independent uniform derivative bound. All
exponents exceed one for c>2; no lower distance bound is needed. -/
theorem actual_period_uniform_derivative {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (label : Fin n → I) (c a B V : ℝ) (hc : 2<c)
    (z logs : ℝ → Fin n → I → ℂ) (pairs : Finset (Fin n × Fin n))
    (w pairLogs : ℝ → Fin n × Fin n → ℂ)
    (velocity : PeriodFactorIndex I n pairs → ℂ)
    (hl : ∀ t i j, Complex.exp (logs t i j)=z t i j)
    (hp : ∀ t p, p ∈ pairs → Complex.exp (pairLogs t p)=w t p)
    (hder : ∀ p, HasDerivAt (fun t => factorDistance (logs t) (pairLogs t) p)
      (velocity p/factorDistance (z a) (w a) p) a)
    (hdist : ∀ p : PeriodFactorIndex I n pairs, ‖factorDistance (z a) (w a) p‖ ≤ B)
    (hvel : ∀ p, ‖velocity p‖ ≤ V) :
    let F := fun (p : PeriodFactorIndex I n pairs) t =>
      Complex.exp ((factorExponent label c p:ℂ)*factorDistance (logs t) (pairLogs t) p)
    let D := fun p => F p a*((factorExponent label c p:ℂ)*
      (velocity p/factorDistance (z a) (w a) p))
    let M := fun (p : PeriodFactorIndex I n pairs) => B^(factorExponent label c p)
    let N := fun (p : PeriodFactorIndex I n pairs) => factorExponent label c p * B^(factorExponent label c p-1)*V
    HasDerivAt (fun t => periodKernel (fun _ => c) label (z t) (logs t) c pairs (pairLogs t))
      (∑ p, (∏ q ∈ Finset.univ.erase p, F q a)*D p) a ∧
    ‖∑ p, (∏ q ∈ Finset.univ.erase p, F q a)*D p‖ ≤
      ∑ p, (∏ q ∈ Finset.univ.erase p, M q)*N p := by
  dsimp only
  simp_rw [periodKernel_as_factor_exp_product label c _ _ pairs _ (hl _)]
  apply finite_product_real_derivative_bound
  · intro p _
    exact branchPower_real_hasDerivAt (fun t => factorDistance (logs t) (pairLogs t) p)
      (fun t => factorDistance (z t) (w t) p) a (velocity p) (factorExponent label c p) (hder p)
  · intro p _
    have e : Complex.exp (factorDistance (logs a) (pairLogs a) p) =
        factorDistance (z a) (w a) p := by
      cases p with
      | inl p => exact hl a p.1 p.2
      | inr p => exact hp a p.1 p.2
    rw [branch_power_norm _ _ e]
    exact Real.rpow_le_rpow (norm_nonneg _) (hdist p) (by linarith [factorExponent_gt_one label hc p])
  · intro p _
    have e : Complex.exp (factorDistance (logs a) (pairLogs a) p) =
        factorDistance (z a) (w a) p := by
      cases p with
      | inl p => exact hl a p.1 p.2
      | inr p => exact hp a p.1 p.2
    exact branchPower_real_derivative_bound e (factorExponent_gt_one label hc p) (hdist p) (hvel p)


/-- A continuous choice of logarithms along a smooth nonzero distance
automatically has the expected logarithmic derivative. The local sheet
identification follows from the explicit principal-log strip, not a
separate differentiability assumption on the chosen branch. -/
theorem continuous_branch_real_derivative (z L : ℝ → ℂ) (a : ℝ) (v : ℂ)
    (hL : ∀ t, Complex.exp (L t)=z t) (hc : ContinuousAt L a)
    (hz : HasDerivAt z v a) : HasDerivAt L (v/z a) a := by
  have hza : z a ≠ 0 := hL a ▸ Complex.exp_ne_zero (L a)
  have hi : ContinuousAt (fun t => (L t-L a).im) a :=
    Complex.continuous_im.continuousAt.comp (hc.sub continuousAt_const)
  have Hrange : ∀ᶠ t in 𝓝 a, -Real.pi < (L t-L a).im ∧ (L t-L a).im < Real.pi := by
    have Hopen : IsOpen (Ioo (-Real.pi) Real.pi) := isOpen_Ioo
    have Hmem : (L a-L a).im ∈ Ioo (-Real.pi) Real.pi := by
      simp [Real.pi_pos]
    exact hi (Hopen.mem_nhds Hmem)
  have Heq : L =ᶠ[𝓝 a] (fun t => nearLog (z a) (L a) (z t)) := by
    filter_upwards [Hrange] with t ht
    have H := Complex.log_exp ht.1 ht.2.le
    rw [Complex.exp_sub,hL t,hL a] at H
    rw [nearLog,H]
    ring
  have hslit : z a/z a ∈ Complex.slitPlane := by simp [hza]
  have HD := (nearLog_hasDerivAt (L:=L a) hza hslit).hasFDerivAt.restrictScalars ℝ
  have H : HasDerivAt (fun t => nearLog (z a) (L a) (z t)) (v/z a) a := by
    simpa [Function.comp_def,div_eq_mul_inv,mul_comm] using HD.comp_hasDerivAt a hz
  exact H.congr_of_eventuallyEq Heq

end UniformDerivative

end AVCheck.ActualHorizontalTransport
