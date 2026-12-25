import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Analytic estimates for the arc period construction

Concrete norm estimates for separated rays, actual branch factors with
puncture poles, endpoint integrability and a dominated-convergence
application for collapse of one puncture. These lemmas are analytic parts
of the appendix proof, independent of any assumed period exchange matrix.
-/

noncomputable section
open Complex Filter Set MeasureTheory
open scoped Topology BigOperators Real

namespace AVCheck.ActualPeriods
set_option maxHeartbeats 1000000

theorem norm_unit_coords {a : ℂ} (ha : ‖a‖ = 1) :
    a.re * a.re + a.im * a.im = 1 := by
  rw [← Complex.normSq_apply, ← Complex.sq_norm, ha]
  norm_num

/-- Euclidean identity for the actual ray coordinates. -/
theorem ray_norm_sq (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (r t : ℝ) :
    ‖(r : ℂ) * a - (t : ℂ) * b‖ ^ 2 =
      (r-t)^2 + r*t*‖a-b‖^2 := by
  have Ha := congrArg (fun x : ℝ => (r*r-r*t)*x) (norm_unit_coords ha)
  have Hb := congrArg (fun x : ℝ => (t*t-r*t)*x) (norm_unit_coords hb)
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,zero_add] at *
  nlinarith [Ha,Hb]

/-- The exact lower-bound constant for two distinct unit rays. -/
def raySeparation (a b : ℂ) : ℝ := ‖a-b‖/2

theorem raySeparation_pos {a b : ℂ} (hab : a ≠ b) : 0 < raySeparation a b := by
  unfold raySeparation
  exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab)) (by norm_num)

theorem raySeparation_le_one {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    raySeparation a b ≤ 1 := by
  have H := norm_sub_le a b
  rw [ha,hb] at H
  unfold raySeparation
  linarith

/-- Angular separation gives a uniform estimate even when one radius
shrinks to zero: no dependence on the ratio of the two radii. -/
theorem ray_separation_bound (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    raySeparation a b * (r+t) ≤ ‖(r : ℂ)*a - (t : ℂ)*b‖ := by
  have hc0 : 0 ≤ raySeparation a b := by
    unfold raySeparation
    positivity
  have hc1 := raySeparation_le_one ha hb
  have HC : 0 ≤ 1 - (raySeparation a b)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (show 0 ≤ 1+raySeparation a b by linarith)]
  have E := mul_nonneg HC (sq_nonneg (r-t))
  apply (sq_le_sq₀ (mul_nonneg hc0 (add_nonneg hr ht))
    (norm_nonneg _)).mp
  rw [ray_norm_sq a b ha hb r t]
  unfold raySeparation at E ⊢
  linarith [show ((‖a-b‖/2)*(r+t))^2 =
    (r-t)^2 + r*t*‖a-b‖^2 - (1-(‖a-b‖/2)^2)*(r-t)^2 by ring]

theorem ray_upper_bound (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    ‖(r : ℂ)*a - (t : ℂ)*b‖ ≤ r+t := by
  calc
    ‖(r : ℂ)*a - (t : ℂ)*b‖ ≤ ‖(r : ℂ)*a‖+‖(t : ℂ)*b‖ := norm_sub_le _ _
    _ = r+t := by simp [norm_mul,ha,hb,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,abs_of_nonneg ht]

theorem ray_distance_pos (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : a ≠ b) {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    0 < ‖(r : ℂ)*a - (t : ℂ)*b‖ :=
  (mul_pos (raySeparation_pos hab) (add_pos_of_pos_of_nonneg hr ht)).trans_le
    (ray_separation_bound a b ha hb hr.le ht)

/-- Real exponents of complex branch differences have a modulus completely
independent of the chosen branch of the logarithm. -/
theorem branch_power_norm (z L : ℂ) (hL : Complex.exp L = z) (gamma : ℝ) :
    ‖Complex.exp ((gamma : ℂ)*L)‖ = ‖z‖^gamma := by
  have hz : z ≠ 0 := hL ▸ Complex.exp_ne_zero L
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hRe : Real.log ‖z‖ = L.re := by
    rw [← hL,Complex.norm_exp,Real.log_exp]
  rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Real.rpow_def_of_pos hn,hRe,mul_comm]

/-- A puncture power combined with a simple pole has exactly the real
modulus exponent gamma-1, for every legitimate branch. -/
theorem branch_power_pole_norm (z L : ℂ) (hL : Complex.exp L = z) (gamma : ℝ) :
    ‖Complex.exp ((gamma : ℂ)*L) / z‖ = ‖z‖^(gamma-1) := by
  have hz : z ≠ 0 := hL ▸ Complex.exp_ne_zero L
  rw [norm_div,branch_power_norm z L hL gamma,
    Real.rpow_sub_one (norm_pos_iff.mpr hz).ne']

/-- Literal magnitude of the potentially singular outer factor at the
puncture on a different shrinking ray. -/
def rayPole (a b : ℂ) (gamma eps t : ℝ) : ℝ :=
  ‖(t : ℂ)*a - (eps : ℂ)*b‖^(gamma-1)

def rayPoleConstant (a b : ℂ) (gamma : ℝ) : ℝ :=
  if 0 ≤ gamma-1 then 2^(gamma-1) else (raySeparation a b)^(gamma-1)

theorem rayPoleConstant_pos {a b : ℂ} (hab : a ≠ b) (gamma : ℝ) :
    0 < rayPoleConstant a b gamma := by
  unfold rayPoleConstant
  split
  · exact Real.rpow_pos_of_pos (by norm_num) _
  · exact Real.rpow_pos_of_pos (raySeparation_pos hab) _

/-- Uniform outer-ray pole majorant in the precise form used for the
shrinking-ray independence argument: exponent min(0,gamma-1). -/
theorem shrinking_ray_pole_bound (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : a ≠ b) (gamma : ℝ) {eps t : ℝ}
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    rayPole a b gamma eps t ≤
      rayPoleConstant a b gamma * t ^ min 0 (gamma-1) := by
  unfold rayPole rayPoleConstant
  by_cases hgamma : 0 ≤ gamma-1
  · rw [if_pos hgamma,min_eq_left hgamma,Real.rpow_zero,mul_one]
    apply Real.rpow_le_rpow (norm_nonneg _) _ hgamma
    exact (ray_upper_bound a b ha hb ht0.le he0).trans (by linarith)
  · rw [if_neg hgamma,min_eq_right (le_of_not_ge hgamma)]
    have Hpos := mul_pos (raySeparation_pos hab) ht0
    have Hlow : raySeparation a b*t ≤ ‖(t : ℂ)*a - (eps : ℂ)*b‖ :=
      (mul_le_mul_of_nonneg_left (by linarith : t ≤ t+eps) (raySeparation_pos hab).le).trans
        (ray_separation_bound a b ha hb ht0.le he0)
    calc
      _ ≤ (raySeparation a b*t)^(gamma-1) :=
        Real.rpow_le_rpow_of_exponent_nonpos Hpos Hlow (le_of_not_ge hgamma)
      _ = _ := Real.mul_rpow (raySeparation_pos hab).le ht0.le

/-- Actual positions on the same ray and at its endpoints. -/
theorem common_endpoint_distance (a : ℂ) (ha : ‖a‖ = 1)
    {rho t : ℝ} (hr : 0 ≤ rho) (ht : 0 ≤ t) :
    ‖((rho*t : ℝ) : ℂ)*a‖ = rho*t := by
  rw [norm_mul,ha,Complex.norm_of_nonneg (mul_nonneg hr ht),mul_one]

theorem own_endpoint_distance (a : ℂ) (ha : ‖a‖ = 1)
    {rho t : ℝ} (hr : 0 ≤ rho) (ht : t ≤ 1) :
    ‖((rho*t : ℝ) : ℂ)*a - (rho : ℂ)*a‖ = rho*(1-t) := by
  rw [← sub_mul,← Complex.ofReal_sub,norm_mul,ha,mul_one,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_of_nonpos (by nlinarith)]
  ring

/-- For all three puncture configurations (common endpoint, own endpoint,
and a separated ray) the labelled distance is bounded below by a positive
constant times t*(1-t), uniformly in the other radius. -/
theorem common_endpoint_lower (a : ℂ) (ha : ‖a‖ = 1)
    {rho t : ℝ} (hr : 0 ≤ rho) (ht : t ∈ Icc (0:ℝ) 1) :
    rho*(t*(1-t)) ≤ ‖((rho*t : ℝ) : ℂ)*a‖ := by
  rw [common_endpoint_distance a ha hr ht.1]
  nlinarith [mul_nonneg (mul_nonneg hr ht.1) ht.1]

theorem own_endpoint_lower (a : ℂ) (ha : ‖a‖ = 1)
    {rho t : ℝ} (hr : 0 ≤ rho) (ht : t ∈ Icc (0:ℝ) 1) :
    rho*(t*(1-t)) ≤ ‖((rho*t : ℝ) : ℂ)*a - (rho : ℂ)*a‖ := by
  rw [own_endpoint_distance a ha hr ht.2]
  nlinarith [mul_nonneg (mul_nonneg hr (sub_nonneg.mpr ht.2)) (sub_nonneg.mpr ht.2)]

theorem other_endpoint_lower (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    {rho eps t : ℝ} (hr : 0 ≤ rho) (he : 0 ≤ eps) (ht : t ∈ Icc (0:ℝ) 1) :
    (raySeparation a b*rho)*(t*(1-t)) ≤
      ‖((rho*t : ℝ) : ℂ)*a - (eps : ℂ)*b‖ := by
  have hc : 0 ≤ raySeparation a b := by unfold raySeparation; positivity
  calc
    _ ≤ raySeparation a b*(rho*t+eps) := by
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hc hr) ht.1) ht.1,mul_nonneg hc he]
    _ ≤ _ := ray_separation_bound a b ha hb (mul_nonneg hr ht.1) he

section LocalKernel

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Literal puncture factor for a single integration variable, with one
simple pole at the labelled puncture. Logs are allowed to be arbitrary
legitimate branch choices. -/
def punctureKernel (gamma : I → ℝ) (label : I)
    (z logs : I → ℂ) : ℂ :=
  (∏ i, Complex.exp ((gamma i : ℂ)*logs i)) / z label

theorem punctureKernel_norm (gamma : I → ℝ) (label : I)
    (z logs : I → ℂ) (hlog : ∀ i, Complex.exp (logs i) = z i) :
    ‖punctureKernel gamma label z logs‖ =
      ‖z label‖^(gamma label-1) *
        (∏ i ∈ Finset.univ.erase label, ‖z i‖^gamma i) := by
  have hpos : 0 < ‖z label‖ := norm_pos_iff.mpr
    (hlog label ▸ Complex.exp_ne_zero (logs label))
  rw [punctureKernel,norm_div,norm_prod]
  simp_rw [branch_power_norm _ _ (hlog _) _]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => ‖z i‖^gamma i) (Finset.mem_univ label)]
  rw [Real.rpow_sub_one hpos.ne']
  ring

/-- Constant in the full one-variable bound, with an independently
specified positive lower-bound constant for the labelled distance. -/
def punctureBound (gamma : I → ℝ) (label : I) (A B : ℝ) : ℝ :=
  (if 0 ≤ gamma label-1 then B^(gamma label-1) else A^(gamma label-1)) *
    (∏ i ∈ Finset.univ.erase label, B^gamma i)

theorem punctureBound_nonneg (gamma : I → ℝ) (label : I) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) :
    0 ≤ punctureBound gamma label A B := by
  unfold punctureBound
  apply mul_nonneg
  · split <;> exact Real.rpow_nonneg (by first | exact hA.le | exact hB.le) _
  · exact Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg hB.le _)

/-- Exact modulus bound for the product of all actual puncture branch
factors, allowing precisely the single labelled pole. The only geometric
inputs are the upper distance bound and the lower labelled distance just
established for rays. -/
theorem punctureKernel_majorant
    (gamma : I → ℝ) (hg : ∀ i, 0 < gamma i) (label : I)
    (z logs : I → ℂ) (hlog : ∀ i, Complex.exp (logs i) = z i)
    {A B t : ℝ} (hA : 0 < A) (hB : 0 < B) (ht : t ∈ Ioo (0:ℝ) 1)
    (hu : ∀ i, ‖z i‖ ≤ B) (hl : A*(t*(1-t)) ≤ ‖z label‖) :
    ‖punctureKernel gamma label z logs‖ ≤
      punctureBound gamma label A B * (t*(1-t))^min 0 (gamma label-1) := by
  rw [punctureKernel_norm gamma label z logs hlog]
  have hbase : 0 < t*(1-t) := mul_pos ht.1 (by linarith [ht.2])
  have hothers : (∏ i ∈ Finset.univ.erase label, ‖z i‖^gamma i) ≤
      ∏ i ∈ Finset.univ.erase label, B^gamma i :=
    Finset.prod_le_prod (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
      (fun i _ => Real.rpow_le_rpow (norm_nonneg _) (hu i) (hg i).le)
  have hnonneg : 0 ≤ (∏ i ∈ Finset.univ.erase label, ‖z i‖^gamma i) :=
    Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
  unfold punctureBound
  by_cases h : 0 ≤ gamma label-1
  · rw [if_pos h,min_eq_left h,Real.rpow_zero,mul_one]
    exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (hu label) h)
      hothers hnonneg (Real.rpow_nonneg hB.le _)
  · rw [if_neg h,min_eq_right (le_of_not_ge h)]
    have H := Real.rpow_le_rpow_of_exponent_nonpos (mul_pos hA hbase) hl (le_of_not_ge h)
    rw [Real.mul_rpow hA.le hbase.le] at H
    calc
      _ ≤ (A^(gamma label-1)*(t*(1-t))^(gamma label-1)) *
        (∏ i ∈ Finset.univ.erase label, B^gamma i) :=
        mul_le_mul H hothers hnonneg (mul_nonneg (Real.rpow_nonneg hA.le _)
          (Real.rpow_nonneg hbase.le _))
      _ = _ := by ring

end LocalKernel

/-- Actual full integrand summand: one labelled pole per integration
variable and all positive-exponent pair branches. The averaging over
permutations of labels can be handled separately by linearity. -/
def periodKernel {I : Type*} [Fintype I] {n : Nat}
    (gamma : I → ℝ) (label : Fin n → I)
    (z logs : Fin n → I → ℂ) (c : ℝ)
    (pairs : Finset (Fin n × Fin n)) (pairLogs : (Fin n × Fin n) → ℂ) : ℂ :=
  (∏ i, punctureKernel gamma (label i) (z i) (logs i)) *
    (∏ p ∈ pairs, Complex.exp (((2*c : ℝ):ℂ)*pairLogs p))

/-- Explicit global product constant: local puncture constants and pair
powers. -/
def periodKernelBound {I : Type*} [Fintype I] [DecidableEq I] {n : Nat}
    (gamma : I → ℝ) (label : Fin n → I) (A : Fin n → ℝ) (B C c : ℝ)
    (pairs : Finset (Fin n × Fin n)) : ℝ :=
  (∏ i, punctureBound gamma (label i) (A i) B) * (∏ _ ∈ pairs, C^(2*c))

/-- Uniform modulus bound for the actual finite-product period integrand,
with all branch factors and precisely one pole per variable.  This
supplies the exact product endpoint majorant in the paper. -/
theorem periodKernel_majorant {I : Type*} [Fintype I] [DecidableEq I] {n : Nat}
    (gamma : I → ℝ) (hg : ∀ i, 0 < gamma i)
    (label : Fin n → I) (z logs : Fin n → I → ℂ)
    (hlogs : ∀ i j, Complex.exp (logs i j) = z i j)
    (c : ℝ) (hc : 0 < c) (pairs : Finset (Fin n × Fin n))
    (w pairLogs : (Fin n × Fin n) → ℂ)
    (hpair : ∀ p ∈ pairs, Complex.exp (pairLogs p) = w p)
    (t A : Fin n → ℝ) (B C : ℝ) (ht : ∀ i, t i ∈ Ioo (0:ℝ) 1)
    (hA : ∀ i, 0 < A i) (hB : 0 < B) (_hC : 0 < C)
    (hu : ∀ i j, ‖z i j‖ ≤ B)
    (hl : ∀ i, A i*(t i*(1-t i)) ≤ ‖z i (label i)‖)
    (hw : ∀ p ∈ pairs, ‖w p‖ ≤ C) :
    ‖periodKernel gamma label z logs c pairs pairLogs‖ ≤
      periodKernelBound gamma label A B C c pairs *
        ∏ i, (t i*(1-t i))^min 0 (gamma (label i)-1) := by
  rw [periodKernel,norm_mul,norm_prod,norm_prod]
  have H1 : (∏ i, ‖punctureKernel gamma (label i) (z i) (logs i)‖) ≤
      ∏ i, punctureBound gamma (label i) (A i) B *
        (t i*(1-t i))^min 0 (gamma (label i)-1) :=
    Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      (fun i _ => punctureKernel_majorant gamma hg (label i) (z i) (logs i)
        (hlogs i) (hA i) hB (ht i) (hu i) (hl i))
  have H2 : (∏ p ∈ pairs, ‖Complex.exp (((2*c : ℝ):ℂ)*pairLogs p)‖) ≤
      ∏ _ ∈ pairs, C^(2*c) := by
    apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    intro p hp
    rw [branch_power_norm (w p) (pairLogs p) (hpair p hp)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hw p hp) (by linarith)
  have H := mul_le_mul H1 H2
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
    (Finset.prod_nonneg (fun i _ => mul_nonneg
      (punctureBound_nonneg gamma (label i) (hA i) hB)
      (Real.rpow_nonneg (mul_nonneg (ht i).1.le (by linarith [(ht i).2])) _)))
  rw [Finset.prod_mul_distrib] at H
  simpa [periodKernelBound,mul_assoc,mul_left_comm,mul_comm] using H

/-- Positive gamma gives the exact endpoint integrability range. -/
theorem endpoint_exponent (gamma : ℝ) (hg : 0 < gamma) :
    -1 < min 0 (gamma-1) ∧ min 0 (gamma-1) ≤ 0 := by
  constructor
  · exact lt_min (by norm_num) (by linarith)
  · exact min_le_left _ _

/-- Derivative of positive-base real power directly from exp/log, avoiding
a dependence on extra non-cached real-power calculus modules. -/
theorem hasDerivAt_rpow_positive (x p : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t^p) (p*x^(p-1)) x := by
  have Hlog := (Real.hasDerivAt_log hx.ne').mul_const p
  have Hexp := (Real.hasDerivAt_exp (Real.log x*p)).comp x Hlog
  have E : (fun t : ℝ => t^p) =ᶠ[𝓝 x] (fun t : ℝ => Real.exp (Real.log t*p)) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact Real.rpow_def_of_pos ht p
  have HH := Hexp.congr_of_eventuallyEq E
  convert HH using 1
  rw [← Real.rpow_def_of_pos hx,Real.rpow_sub_one hx.ne']
  field_simp [hx.ne']
  ring

/-- Lebesgue integrability of the actual power majorant at zero. -/
theorem rpow_start_integrable (p b : ℝ) (hp : -1 < p) :
    IntegrableOn (fun t : ℝ => t^p) (Ioo 0 b) volume := by
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
  refine intervalIntegral.integrableOn_deriv_of_nonneg
    (g := fun t : ℝ => t^(p+1)/(p+1)) (g' := fun t => t^p) ?_ ?_ ?_
  · exact (continuousOn_id.rpow_const (fun _ _ => Or.inr (by linarith))).div_const _
  · intro t ht
    have H := (hasDerivAt_rpow_positive t (p+1) ht.1).div_const (p+1)
    convert H using 1
    rw [show p+1-1=p by ring]
    field_simp [show p+1 ≠ 0 by linarith]
  · intro t ht
    exact Real.rpow_nonneg ht.1.le p

/-- The reflected power majorant is integrable at the far endpoint. -/
theorem rpow_end_integrable (p : ℝ) (hp : -1 < p) :
    IntegrableOn (fun t : ℝ => (1-t)^p) (Ioo 0 1) volume := by
  have H := (intervalIntegrable_iff_integrableOn_Ioo_of_le
    (show (0:ℝ) ≤ 1 by norm_num)).2 (rpow_start_integrable p 1 hp)
  have E := (H.comp_sub_left 1).symm
  simp only [sub_self,sub_zero] at E
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le
    (show (0:ℝ) ≤ 1 by norm_num)).1 E

/-- The exact two-endpoint per-variable majorant under the article's
positivity condition is integrable. -/
theorem endpoint_majorant_integrable (p : ℝ) (hp1 : -1 < p) (hp0 : p ≤ 0) :
    IntegrableOn (fun t : ℝ => (t*(1-t))^p) (Ioo 0 1) volume := by
  let mu := volume.restrict (Ioo (0:ℝ) 1)
  have H1 : Integrable (fun t : ℝ => t^p) mu := rpow_start_integrable p 1 hp1
  have H2 : Integrable (fun t : ℝ => (1-t)^p) mu := rpow_end_integrable p hp1
  have Hb : Integrable (fun t : ℝ => (1/2:ℝ)^p*(t^p+(1-t)^p)) mu :=
    (H1.add H2).const_mul _
  have hc : ContinuousOn (fun t : ℝ => (t*(1-t))^p) (Ioo (0:ℝ) 1) := by
    apply (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn.rpow_const
    intro t ht
    left
    change t*(1-t) ≠ 0
    exact (mul_pos ht.1 (by linarith [ht.2])).ne'
  refine Hb.mono' (hc.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))] with t ht
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg ht.1.le (by linarith [ht.2])) _),
    Real.mul_rpow ht.1.le (by linarith [ht.2])]
  have hleft := Real.rpow_nonneg ht.1.le p
  have hright := Real.rpow_nonneg (by linarith [ht.2] : 0 ≤ 1-t) p
  have hhalf := Real.rpow_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) p
  by_cases h : t ≤ 1/2
  · have H := Real.rpow_le_rpow_of_exponent_nonpos (by norm_num : (0:ℝ)<1/2)
      (by linarith : 1/2 ≤ 1-t) hp0
    calc
      t^p*(1-t)^p ≤ t^p*(1/2:ℝ)^p := mul_le_mul_of_nonneg_left H hleft
      _ ≤ (1/2:ℝ)^p*(t^p+(1-t)^p) := by nlinarith [mul_nonneg hhalf hright]
  · have H := Real.rpow_le_rpow_of_exponent_nonpos (by norm_num : (0:ℝ)<1/2)
      (by linarith : 1/2 ≤ t) hp0
    calc
      t^p*(1-t)^p ≤ (1/2:ℝ)^p*(1-t)^p := mul_le_mul_of_nonneg_right H hright
      _ ≤ (1/2:ℝ)^p*(t^p+(1-t)^p) := by nlinarith [mul_nonneg hhalf hleft]

theorem gamma_endpoint_majorant_integrable (gamma : ℝ) (hg : 0 < gamma) :
    IntegrableOn (fun t : ℝ => (t*(1-t))^min 0 (gamma-1)) (Ioo 0 1) volume :=
  endpoint_majorant_integrable _ (endpoint_exponent gamma hg).1 (endpoint_exponent gamma hg).2

theorem rayPole_continuousOn (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : a ≠ b) (gamma eps : ℝ) (he : 0 ≤ eps) :
    ContinuousOn (rayPole a b gamma eps) (Ioo 0 1) := by
  unfold rayPole
  have H : Continuous (fun t : ℝ => ‖(t : ℂ)*a - (eps : ℂ)*b‖) :=
    ((Complex.continuous_ofReal.mul continuous_const).sub continuous_const).norm
  apply H.continuousOn.rpow_const
  intro t ht
  exact Or.inl (ray_distance_pos a b ha hb hab ht.1 he).ne'

/-- Pointwise collapse limit at each positive outer-ray position. -/
theorem rayPole_tendsto (a b : ℂ) (ha : ‖a‖ = 1) (gamma t : ℝ) (ht : 0 < t)
    (eps : Nat → ℝ) (he : Tendsto eps atTop (𝓝 0)) :
    Tendsto (fun n => rayPole a b gamma (eps n) t) atTop (𝓝 (t^(gamma-1))) := by
  have HC : Tendsto (fun n => (eps n : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    simpa using (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.comp he
  have HM : Tendsto (fun n => (t : ℂ)*a - (eps n : ℂ)*b) atTop
      (𝓝 ((t : ℂ)*a - (0 : ℂ)*b)) := tendsto_const_nhds.sub (HC.mul tendsto_const_nhds)
  have HN : Tendsto (fun n => ‖(t : ℂ)*a - (eps n : ℂ)*b‖) atTop (𝓝 t) := by
    simpa [norm_mul,ha,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] using HM.norm
  exact (Real.continuousAt_rpow_const t (gamma-1) (Or.inl ht.ne')).tendsto.comp HN

/-- An actual one-dimensional Lebesgue dominated-convergence calculation
for the outer pole factor: epsilon→0 can be interchanged with integration.
This uses the proved separation bound and the integrable real-power majorant,
rather than assuming a dominating function for this factor. -/
theorem shrinking_ray_pole_integral_tendsto
    (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b)
    (gamma : ℝ) (hg : 0 < gamma)
    (eps : Nat → ℝ) (he0 : ∀ n, 0 ≤ eps n) (he1 : ∀ n, eps n ≤ 1)
    (he : Tendsto eps atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t in Ioo (0:ℝ) 1, rayPole a b gamma (eps n) t)
      atTop (𝓝 (∫ t in Ioo (0:ℝ) 1, t^(gamma-1))) := by
  apply tendsto_integral_of_dominated_convergence
    (fun t => rayPoleConstant a b gamma * t ^ min 0 (gamma-1))
  · intro n
    exact (rayPole_continuousOn a b ha hb hab gamma (eps n) (he0 n)).aestronglyMeasurable measurableSet_Ioo
  · exact (rpow_start_integrable _ 1 (endpoint_exponent gamma hg).1).const_mul _
  · intro n
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))] with t ht
    rw [Real.norm_of_nonneg (show 0 ≤ rayPole a b gamma (eps n) t from Real.rpow_nonneg (norm_nonneg _) _)]
    exact shrinking_ray_pole_bound a b ha hb hab gamma (he0 n) (he1 n) ht.1 ht.2.le
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))] with t ht
    exact rayPole_tendsto a b ha gamma t ht.1 eps he

/-- Product of one-dimensional interval measures on all the actual
parameter variables. -/
def cubeMeasure (n : Nat) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => volume.restrict (Ioo (0:ℝ) 1))

/-- The ordered-simplex region for one arc, viewed inside the unit cube. -/
def orderedSimplex (n : Nat) : Set (Fin n → ℝ) :=
  {t | ∀ i j, i < j → t i < t j}

/-- Explicit-measure version of Mathlib's finite product integrability. -/
theorem integrable_product_explicit {I X : Type*} [Fintype I] [MeasurableSpace X]
    (mu : Measure X) [SigmaFinite mu] (g : I → X → ℝ)
    (hg : ∀ i, Integrable (g i) mu) :
    Integrable (fun x : I → X => ∏ i, g i (x i)) (Measure.pi (fun _ => mu)) := by
  letI : MeasureSpace X := MeasureSpace.mk mu
  haveI : SigmaFinite (volume : Measure X) := inferInstanceAs (SigmaFinite mu)
  have H : Integrable (fun x : I → X => ∏ i, g i (x i)) (volume : Measure (I → X)) :=
    Integrable.fintype_prod hg
  simpa only [volume_pi] using H

/-- Product endpoint majorants are genuinely integrable on the full
parameter cube, before restriction to any one of the ordered chambers. -/
theorem endpoint_product_integrable {n : Nat} (gamma : Fin n → ℝ)
    (hg : ∀ i, 0 < gamma i) :
    Integrable (fun t : Fin n → ℝ => ∏ i, (t i*(1-t i))^min 0 (gamma i-1))
      (cubeMeasure n) := by
  let mu : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)
  have H (i : Fin n) : Integrable (fun t : ℝ => (t*(1-t))^min 0 (gamma i-1)) mu :=
    gamma_endpoint_majorant_integrable (gamma i) (hg i)
  haveI : IsFiniteMeasure mu := ⟨by simp [mu]⟩
  exact integrable_product_explicit mu _ H

/-- The article's finite product bound is integrable on each ordered
simplex (or on a subdivided integration chamber), since restriction can
only decrease measure. -/
theorem endpoint_product_chamber_integrable {n : Nat} (gamma : Fin n → ℝ)
    (hg : ∀ i, 0 < gamma i) (chamber : Set (Fin n → ℝ)) :
    IntegrableOn (fun t : Fin n → ℝ => ∏ i, (t i*(1-t i))^min 0 (gamma i-1))
      chamber (cubeMeasure n) :=
  (endpoint_product_integrable gamma hg).mono_measure Measure.restrict_le_self

/-- Dominated convergence on the actual n-dimensional chamber using the
integrable product endpoint estimate proved above.  One supplies only
the function estimates, measurability, and the pointwise branch limit,
not a new analytic integrability assumption. -/
theorem period_chamber_dominated_convergence {n : Nat} (gamma : Fin n → ℝ)
    (hg : ∀ i, 0 < gamma i)
    (chamber : Set (Fin n → ℝ))
    (B : ℝ) (F : Nat → (Fin n → ℝ) → ℂ) (f : (Fin n → ℝ) → ℂ)
    (hmeas : ∀ k, AEStronglyMeasurable (F k) ((cubeMeasure n).restrict chamber))
    (hbound : ∀ k, ∀ᵐ t ∂((cubeMeasure n).restrict chamber),
      ‖F k t‖ ≤ B*∏ i, (t i*(1-t i))^min 0 (gamma i-1))
    (hlim : ∀ᵐ t ∂((cubeMeasure n).restrict chamber),
      Tendsto (fun k => F k t) atTop (𝓝 (f t))) :
    Tendsto (fun k => ∫ t in chamber, F k t ∂(cubeMeasure n)) atTop
      (𝓝 (∫ t in chamber, f t ∂(cubeMeasure n))) := by
  let bound (t : Fin n → ℝ) : ℝ := B*∏ i, (t i*(1-t i))^min 0 (gamma i-1)
  have H : Integrable bound ((cubeMeasure n).restrict chamber) :=
    (endpoint_product_chamber_integrable gamma hg chamber).const_mul _
  exact tendsto_integral_of_dominated_convergence (μ:=((cubeMeasure n).restrict chamber))
    (F:=F) (f:=f) bound hmeas H hbound hlim

/-- Concrete geometric and branch data on a fixed parameter point.
The lower estimate is available for common, own, and separated endpoints
from the lemmas above. -/
structure KernelChart {I : Type*} {n : Nat} (label : Fin n → I)
    (pairs : Finset (Fin n × Fin n))
    (z logs : Fin n → I → ℂ) (w pairLogs : (Fin n × Fin n) → ℂ)
    (t A : Fin n → ℝ) (B C : ℝ) : Prop where
  inside : ∀ i, t i ∈ Ioo (0:ℝ) 1
  punctureLogs : ∀ i j, Complex.exp (logs i j) = z i j
  pairLogs_eq : ∀ p ∈ pairs, Complex.exp (pairLogs p) = w p
  upper : ∀ i j, ‖z i j‖ ≤ B
  labelledLower : ∀ i, A i*(t i*(1-t i)) ≤ ‖z i (label i)‖
  pairUpper : ∀ p ∈ pairs, ‖w p‖ ≤ C

/-- Actual finite product integral is absolutely integrable on every
chamber once the concrete branch chart is measured and the geometric
bounds hold almost everywhere. -/
theorem periodKernel_integrable_chamber
    {I : Type*} [Fintype I] [DecidableEq I] {n : Nat}
    (gamma : I → ℝ) (hg : ∀ i, 0 < gamma i)
    (label : Fin n → I) (c : ℝ) (hc : 0 < c)
    (pairs : Finset (Fin n × Fin n)) (A : Fin n → ℝ) (B C : ℝ)
    (hA : ∀ i, 0 < A i) (hB : 0 < B) (hC : 0 < C)
    (chamber : Set (Fin n → ℝ))
    (z logs : (Fin n → ℝ) → Fin n → I → ℂ)
    (w pairLogs : (Fin n → ℝ) → (Fin n × Fin n) → ℂ)
    (hchart : ∀ᵐ t ∂((cubeMeasure n).restrict chamber),
      KernelChart label pairs (z t) (logs t) (w t) (pairLogs t) t A B C)
    (hmeas : AEStronglyMeasurable
      (fun t => periodKernel gamma label (z t) (logs t) c pairs (pairLogs t))
      ((cubeMeasure n).restrict chamber)) :
    IntegrableOn
      (fun t => periodKernel gamma label (z t) (logs t) c pairs (pairLogs t))
      chamber (cubeMeasure n) := by
  let g : Fin n → ℝ := gamma ∘ label
  let K := periodKernelBound gamma label A B C c pairs
  have H : Integrable (fun t : Fin n → ℝ => K*∏ i, (t i*(1-t i))^min 0 (g i-1))
      ((cubeMeasure n).restrict chamber) :=
    (endpoint_product_chamber_integrable g (fun i => hg (label i)) chamber).const_mul _
  refine H.mono' hmeas ?_
  filter_upwards [hchart] with t Ht
  exact periodKernel_majorant gamma hg label (z t) (logs t) Ht.punctureLogs
    c hc pairs (w t) (pairLogs t) Ht.pairLogs_eq t A B C Ht.inside hA hB hC
    Ht.upper Ht.labelledLower Ht.pairUpper

/-- Actual finite-product dominated convergence on an ordered chamber
along a shrinking-ray sequence. The hypotheses still include branch-chart
measurability and actual pointwise convergence, but neither the norm
majorant nor its integrability is assumed. -/
theorem periodKernel_chamber_tendsto
    {I : Type*} [Fintype I] [DecidableEq I] {n : Nat}
    (gamma : I → ℝ) (hg : ∀ i, 0 < gamma i)
    (label : Fin n → I) (c : ℝ) (hc : 0 < c)
    (pairs : Finset (Fin n × Fin n)) (A : Fin n → ℝ) (B C : ℝ)
    (hA : ∀ i, 0 < A i) (hB : 0 < B) (hC : 0 < C)
    (chamber : Set (Fin n → ℝ))
    (z logs : ℕ → (Fin n → ℝ) → Fin n → I → ℂ)
    (w pairLogs : ℕ → (Fin n → ℝ) → (Fin n × Fin n) → ℂ)
    (f : (Fin n → ℝ) → ℂ)
    (hchart : ∀ k, ∀ᵐ t ∂((cubeMeasure n).restrict chamber),
      KernelChart label pairs (z k t) (logs k t) (w k t) (pairLogs k t) t A B C)
    (hmeas : ∀ k, AEStronglyMeasurable
      (fun t => periodKernel gamma label (z k t) (logs k t) c pairs (pairLogs k t))
      ((cubeMeasure n).restrict chamber))
    (hlim : ∀ᵐ t ∂((cubeMeasure n).restrict chamber),
      Tendsto
        (fun k => periodKernel gamma label (z k t) (logs k t) c pairs (pairLogs k t))
        atTop (𝓝 (f t))) :
    Tendsto (fun k => ∫ t in chamber,
        periodKernel gamma label (z k t) (logs k t) c pairs (pairLogs k t)
        ∂(cubeMeasure n)) atTop (𝓝 (∫ t in chamber, f t ∂(cubeMeasure n))) := by
  refine period_chamber_dominated_convergence (gamma ∘ label) (fun i => hg (label i))
    chamber (periodKernelBound gamma label A B C c pairs) _ f hmeas ?_ hlim
  intro k
  filter_upwards [hchart k] with t Ht
  exact periodKernel_majorant gamma hg label (z k t) (logs k t) Ht.punctureLogs
    c hc pairs (w k t) (pairLogs k t) Ht.pairLogs_eq t A B C Ht.inside hA hB hC
    Ht.upper Ht.labelledLower Ht.pairUpper

/-- A continuous real function on an interval that takes only integral
values is constant. This is the elementary topological core of branch
uniqueness, proved by the actual intermediate value theorem. -/
theorem continuous_integer_constant (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc (0:ℝ) 1))
    (hi : ∀ t ∈ Icc (0:ℝ) 1, ∃ m : ℤ, f t = (m:ℝ))
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    f u = f v := by
  have hle (a b : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
      f a ≤ f b := by
    by_contra! H
    obtain ⟨m,hm⟩ := hi b hb
    obtain ⟨n,hn⟩ := hi a ha
    have Hmn : m < n := by exact_mod_cast (show (m:ℝ) < (n:ℝ) by linarith)
    have Hbnd : (m:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast (show m+1 ≤ n by omega)
    have Hy : (m:ℝ)+1/2 ∈ Icc (f b) (f a) := ⟨by linarith,by linarith⟩
    have Him := (isPreconnected_Icc.image f hf).Icc_subset
      (show f b ∈ f '' Icc (0:ℝ) 1 from ⟨b,hb,rfl⟩)
      (show f a ∈ f '' Icc (0:ℝ) 1 from ⟨a,ha,rfl⟩) Hy
    obtain ⟨x,hx,hx'⟩ := Him
    obtain ⟨j,hj⟩ := hi x hx
    have Hj1 : m < j := by exact_mod_cast (show (m:ℝ)<(j:ℝ) by linarith)
    have Hj2 : j < m+1 := by exact_mod_cast (show (j:ℝ)<(m:ℝ)+1 by linarith)
    omega
  exact le_antisymm (hle u v hu hv) (hle v u hv hu)

/-- Two continuous logarithm lifts of the same complex path differ by
a constant integral period, rather than an arbitrary time-varying phase. -/
theorem logarithm_lift_difference_const (L M : ℝ → ℂ)
    (hL : ContinuousOn L (Icc (0:ℝ) 1))
    (hM : ContinuousOn M (Icc (0:ℝ) 1))
    (he : ∀ t ∈ Icc (0:ℝ) 1, Complex.exp (L t) = Complex.exp (M t))
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    L u - M u = L v - M v := by
  let d (t : ℝ) : ℝ := (L t-M t).im/(2*Real.pi)
  have hD : ContinuousOn d (Icc (0:ℝ) 1) :=
    (Complex.continuous_im.comp_continuousOn (hL.sub hM)).div_const _
  have hdata (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ∃ m : ℤ, L t-M t = (m:ℂ)*(2*Real.pi*Complex.I) ∧ d t = (m:ℝ) := by
    obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp (he t ht)
    have H : L t-M t = (m:ℂ)*(2*Real.pi*Complex.I) := by rw [hm]; ring
    refine ⟨m,H,?_⟩
    unfold d
    rw [H]
    simp [Complex.mul_im,Complex.mul_re]
    field_simp [Real.pi_ne_zero]
  have hconst := continuous_integer_constant d hD
    (fun t ht => let ⟨m,_,hd⟩ := hdata t ht; ⟨m,hd⟩) hu hv
  obtain ⟨m,hm,hdm⟩ := hdata u hu
  obtain ⟨n,hn,hdn⟩ := hdata v hv
  have Hmn : m = n := by exact_mod_cast (show (m:ℝ)=(n:ℝ) by rw [← hdm,← hdn,hconst])
  rw [hm,hn,Hmn]

/-- A loop whose differences from the puncture admit a fixed rotated
slit-plane branch contributes zero winding to every continuous log lift.
This is useful for excluding the other punctures/fixed integration points
from the contour's winding phase calculation. -/
theorem logarithm_loop_zero_on_rotated_slitPlane (p L : ℝ → ℂ) (rot : ℂ)
    (hrot : rot ≠ 0)
    (hp : ContinuousOn p (Icc (0:ℝ) 1))
    (hL : ContinuousOn L (Icc (0:ℝ) 1))
    (hclosed : p 0 = p 1)
    (hslit : ∀ t ∈ Icc (0:ℝ) 1, rot*p t ∈ Complex.slitPlane)
    (he : ∀ t ∈ Icc (0:ℝ) 1, Complex.exp (L t) = p t) :
    L 1 = L 0 := by
  let M (t : ℝ) : ℂ := Complex.log (rot*p t)-Complex.log rot
  have hM : ContinuousOn M (Icc (0:ℝ) 1) :=
    ((continuousOn_const.mul hp).clog hslit).sub continuousOn_const
  have heM (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Complex.exp (M t) = p t := by
    unfold M
    rw [Complex.exp_sub,Complex.exp_log (Complex.slitPlane_ne_zero (hslit t ht)),
      Complex.exp_log hrot]
    field_simp
  have H := logarithm_lift_difference_const L M hL hM
    (fun t ht => (he t ht).trans (heM t ht).symm)
    (show (1:ℝ) ∈ Icc 0 1 by norm_num) (show (0:ℝ) ∈ Icc 0 1 by norm_num)
  have Hclosed : M 1 = M 0 := by unfold M; rw [hclosed]
  rw [Hclosed] at H
  exact sub_left_inj.mp H

/-- When the actual geometric polar-angle lift increases by 2π around
the moved puncture, every continuous logarithm lift has increment 2πi.
This connects a geometric winding calculation to the exact phase used
by the two-chamber cancellation. -/
theorem logarithm_winding_one_of_polar (p L : ℝ → ℂ) (rho theta : ℝ → ℝ)
    (hL : ContinuousOn L (Icc (0:ℝ) 1))
    (hrho : ContinuousOn rho (Icc (0:ℝ) 1))
    (htheta : ContinuousOn theta (Icc (0:ℝ) 1))
    (hpos : ∀ t ∈ Icc (0:ℝ) 1, 0 < rho t)
    (hpolar : ∀ t ∈ Icc (0:ℝ) 1,
      p t = (rho t : ℂ)*Complex.exp ((theta t : ℂ)*Complex.I))
    (he : ∀ t ∈ Icc (0:ℝ) 1, Complex.exp (L t) = p t)
    (hrclosed : rho 1 = rho 0) (hangle : theta 1 = theta 0+2*Real.pi) :
    L 1-L 0 = 2*Real.pi*Complex.I := by
  let M (t : ℝ) : ℂ := (Real.log (rho t) : ℂ) + (theta t : ℂ)*Complex.I
  have hM : ContinuousOn M (Icc (0:ℝ) 1) :=
    (Complex.continuous_ofReal.comp_continuousOn
      (hrho.log (fun t ht => (hpos t ht).ne'))).add
      ((Complex.continuous_ofReal.comp_continuousOn htheta).mul continuousOn_const)
  have heM (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Complex.exp (M t) = p t := by
    unfold M
    rw [Complex.exp_add,← Complex.ofReal_exp,Real.exp_log (hpos t ht),hpolar t ht]
  have H := logarithm_lift_difference_const L M hL hM
    (fun t ht => (he t ht).trans (heM t ht).symm)
    (show (1:ℝ) ∈ Icc 0 1 by norm_num) (show (0:ℝ) ∈ Icc 0 1 by norm_num)
  have HM : M 1-M 0 = 2*Real.pi*Complex.I := by
    unfold M
    rw [hrclosed,hangle]
    push_cast
    ring
  calc
    L 1-L 0 = (L 1-M 1)-(L 0-M 0)+(M 1-M 0) := by ring
    _ = _ := by rw [H,sub_self,zero_add,HM]

/-- Translation of a logarithm by the positively oriented winding period.
The exact factor induced on a real-exponent branch is exp(2*pi*i*gamma). -/
theorem branch_winding_one_factor (L : ℂ) (gamma : ℝ) :
    Complex.exp ((gamma : ℂ)*(L+2*Real.pi*Complex.I)) =
      Complex.exp ((gamma : ℂ)*L) *
        Complex.exp ((gamma : ℂ)*(2*Real.pi*Complex.I)) := by
  rw [mul_add,Complex.exp_add]

/-- Opposite orientations of the outward and return chambers with branch
difference one winding about the moved puncture, and no other logarithm
difference, give the exact j=1 coefficient in the appendix.  The assertion
that the particular deformed contour has that winding remains topological. -/
theorem oriented_two_chambers (L A : ℂ) (gamma : ℝ) :
    A*Complex.exp ((gamma : ℂ)*L) -
      A*Complex.exp ((gamma : ℂ)*(L+2*Real.pi*Complex.I)) =
    (A*Complex.exp ((gamma : ℂ)*L)) *
      (1-Complex.exp ((gamma : ℂ)*(2*Real.pi*Complex.I))) := by
  rw [branch_winding_one_factor]
  ring

theorem oriented_two_chambers_nonzero (L A : ℂ) (gamma : ℝ)
    (hA : A ≠ 0) (hg : ∀ m : ℤ, gamma ≠ (m : ℝ)) :
    A*Complex.exp ((gamma : ℂ)*L) -
      A*Complex.exp ((gamma : ℂ)*(L+2*Real.pi*Complex.I)) ≠ 0 := by
  rw [oriented_two_chambers]
  apply mul_ne_zero (mul_ne_zero hA (Complex.exp_ne_zero _))
  intro he
  have hphase : Complex.exp ((gamma : ℂ)*(2*Real.pi*Complex.I)) = 1 :=
    (sub_eq_zero.mp he).symm
  obtain ⟨m,hm⟩ := Complex.exp_eq_one_iff.mp hphase
  have hperiod : (2*(Real.pi : ℂ)*Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have E : (gamma : ℂ) = (m : ℂ) := mul_right_cancel₀ hperiod hm
  exact hg m (by exact_mod_cast E)

end AVCheck.ActualPeriods
