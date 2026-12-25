import AVCheck.ActualHorizontalTransport
import AVCheck.ActualHighCollision
import Mathlib.Analysis.NormedSpace.FunctionSeries
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.SpecialFunctions.Integrals

/-!
# Actual entire transport of the radial linear ODE

Picard iterates are genuine recursively time-ordered integrals in a
complex Banach algebra. The factorial estimate is proved from the
recursion and gives the entire parameter dependence used when
continuing the real-c horizontal-transport identity.
-/

namespace AVCheck.ActualTransportODE

noncomputable section
open MeasureTheory Set Filter
open scoped Real NNReal ENNReal Topology BigOperators Interval
set_option maxHeartbeats 1000000

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]

/-- The time-ordered Picard coefficients of a linear equation
U'(t)=c A(t) U(t), U(0)=1. -/
noncomputable def picardCoeff (A : ℝ → R) : ℕ → ℝ → R
  | 0 => fun _ => 1
  | n+1 => fun t => ∫ u in (0:ℝ)..t, A u * picardCoeff A n u

theorem picardCoeff_zero (A : ℝ → R) (t : ℝ) : picardCoeff A 0 t = 1 := rfl

theorem picardCoeff_succ (A : ℝ → R) (n : ℕ) (t : ℝ) :
    picardCoeff A (n+1) t = ∫ u in (0:ℝ)..t, A u * picardCoeff A n u := rfl

theorem picardCoeff_continuous (A : ℝ → R) (hA : Continuous A) (n : ℕ) :
    Continuous (picardCoeff A n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    change Continuous (fun t => ∫ u in (0:ℝ)..t, A u * picardCoeff A n u)
    exact intervalIntegral.continuous_primitive (μ:=volume) (fun a b => (hA.mul ih).intervalIntegrable a b) 0

theorem picardCoeff_hasDerivAt (A : ℝ → R) (hA : Continuous A) (n : ℕ) (t : ℝ) :
    HasDerivAt (picardCoeff A (n+1)) (A t * picardCoeff A n t) t := by
  change HasDerivAt (fun s => ∫ u in (0:ℝ)..s, A u * picardCoeff A n u)
    (A t * picardCoeff A n t) t
  have h := hA.mul (picardCoeff_continuous A hA n)
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem picardCoeff_succ_at_zero (A : ℝ → R) (n : ℕ) :
    picardCoeff A (n+1) 0 = 0 := by
  simp [picardCoeff_succ]

/-- Factorial estimate for actual iterated integrals on the
time interval [0,T]. The factor ‖1‖ keeps the statement valid in
any complex Banach algebra (including the zero algebra). -/
theorem picardCoeff_bound (A : ℝ → R) (hA : Continuous A) (T M : ℝ)
    (hM : 0 ≤ M) (hbound : ∀ u ∈ Icc 0 T, ‖A u‖ ≤ M)
    (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖picardCoeff A n t‖ ≤ ‖(1:R)‖ * M^n * t^n / (n.factorial:ℝ) := by
  induction n generalizing t with
  | zero => simp [picardCoeff_zero]
  | succ n ih =>
    have hcont : Continuous (fun u => A u * picardCoeff A n u) :=
      hA.mul (picardCoeff_continuous A hA n)
    have hcont' : Continuous (fun u : ℝ => ‖(1:R)‖ * M^(n+1) / (n.factorial:ℝ) * u^n) :=
      continuous_const.mul (continuous_id.pow n)
    rw [picardCoeff_succ]
    calc
      _ ≤ ∫ u in (0:ℝ)..t, ‖A u * picardCoeff A n u‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ u in (0:ℝ)..t, ‖(1:R)‖ * M^(n+1) / (n.factorial:ℝ) * u^n := by
        apply intervalIntegral.integral_mono_on ht.1 (hcont.norm.intervalIntegrable _ _)
          (hcont'.intervalIntegrable _ _)
        intro u hu
        have hu' : u ∈ Icc 0 T := ⟨hu.1,hu.2.trans ht.2⟩
        calc
          ‖A u * picardCoeff A n u‖ ≤ ‖A u‖ * ‖picardCoeff A n u‖ := norm_mul_le _ _
          _ ≤ M * (‖(1:R)‖ * M^n * u^n / (n.factorial:ℝ)) :=
            mul_le_mul (hbound u hu') (ih u hu') (norm_nonneg _) hM
          _ = _ := by rw [pow_succ]; ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
          sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        have hn : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
        have hn' : (n:ℝ)+1 ≠ 0 := by positivity
        field_simp [hn,hn']
        <;> simp [mul_comm]

/-- The actual radial parallel transport, as a pointwise convergent
sum of the time-ordered iterated-integral series. -/
noncomputable def transport (A : ℝ → R) (c : ℂ) (t : ℝ) : R :=
  ∑' n : ℕ, (c^n) • picardCoeff A n t

theorem transportTerm_bound (A : ℝ → R) (hA : Continuous A) (T M : ℝ)
    (hM : 0 ≤ M) (hbound : ∀ u ∈ Icc 0 T, ‖A u‖ ≤ M)
    (c : ℂ) (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖(c^n) • picardCoeff A n t‖ ≤ ‖(1:R)‖ * (‖c‖*M*T)^n / (n.factorial:ℝ) := by
  rw [norm_smul,norm_pow]
  calc
    _ ≤ ‖c‖^n * (‖(1:R)‖ * M^n * t^n / (n.factorial:ℝ)) :=
      mul_le_mul_of_nonneg_left (picardCoeff_bound A hA T M hM hbound n t ht) (pow_nonneg (norm_nonneg _) _)
    _ ≤ ‖c‖^n * (‖(1:R)‖ * M^n * T^n / (n.factorial:ℝ)) := by
      gcongr <;> first | exact ht.1 | exact ht.2 | positivity
    _ = _ := by rw [mul_pow,mul_pow]; ring

theorem transport_summable_norm (A : ℝ → R) (hA : Continuous A) (T M : ℝ)
    (hM : 0 ≤ M) (hbound : ∀ u ∈ Icc 0 T, ‖A u‖ ≤ M)
    (c : ℂ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    Summable (fun n : ℕ => ‖(c^n) • picardCoeff A n t‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => transportTerm_bound A hA T M hM hbound c n t ht)
    (by simpa only [mul_div_assoc] using
      (Real.summable_pow_div_factorial (‖c‖*M*T)).mul_left ‖(1:R)‖)

theorem transport_continuousOn (A : ℝ → R) (hA : Continuous A) (T M : ℝ)
    (hM : 0 ≤ M) (hbound : ∀ u ∈ Icc 0 T, ‖A u‖ ≤ M) (c : ℂ) :
    ContinuousOn (transport A c) (Icc 0 T) := by
  unfold transport
  apply continuousOn_tsum (fun n => ((picardCoeff_continuous A hA n).const_smul (c^n)).continuousOn)
    (u := fun n => ‖(1:R)‖ * (‖c‖*M*T)^n / (n.factorial:ℝ))
  · simpa only [mul_div_assoc] using
      (Real.summable_pow_div_factorial (‖c‖*M*T)).mul_left ‖(1:R)‖
  · exact fun n t ht => transportTerm_bound A hA T M hM hbound c n t ht

theorem transport_at_zero (A : ℝ → R) (c : ℂ) : transport A c 0 = 1 := by
  unfold transport
  rw [tsum_eq_single 0]
  · simp [picardCoeff_zero]
  · intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [picardCoeff_succ_at_zero]

/-- The actual complex power series of the transport parameter,
with coefficients supplied by the time-ordered integrals above. -/
noncomputable def transportPowerSeries (A : ℝ → R) (t : ℝ) :
    FormalMultilinearSeries ℂ ℂ R :=
  fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (picardCoeff A n t)

theorem transportPowerSeries_apply (A : ℝ → R) (t : ℝ) (c : ℂ) (n : ℕ) :
    transportPowerSeries A t n (fun _ => c) = (c^n) • picardCoeff A n t := by
  simp [transportPowerSeries,ContinuousMultilinearMap.mkPiRing]

theorem transport_eq_powerSeries_sum (A : ℝ → R) (t : ℝ) (c : ℂ) :
    transport A c t = (transportPowerSeries A t).sum c := by
  unfold transport FormalMultilinearSeries.sum
  exact tsum_congr (fun n => (transportPowerSeries_apply A t c n).symm)

/-- Full infinite radius of convergence, proved from the factorial
Picard bound, not from a hypothesized analytic ODE transport. -/
theorem transportPowerSeries_radius_top (A : ℝ → R) (hA : Continuous A) (T M : ℝ)
    (hM : 0 ≤ M) (hbound : ∀ u ∈ Icc 0 T, ‖A u‖ ≤ M)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    (transportPowerSeries A t).radius = ∞ := by
  apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
  intro r
  have h := transport_summable_norm A hA T M hM hbound (r:ℂ) t ht
  simpa [transportPowerSeries, ContinuousMultilinearMap.norm_mkPiRing,
    norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg r.coe_nonneg,mul_comm] using h

theorem transport_entire (A : ℝ → R) (hA : Continuous A) (T M : ℝ)
    (hM : 0 ≤ M) (hbound : ∀ u ∈ Icc 0 T, ‖A u‖ ≤ M)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    AnalyticOnNhd ℂ (fun c => transport A c t) Set.univ := by
  have hr := transportPowerSeries_radius_top A hA T M hM hbound t ht
  have hp := (transportPowerSeries A t).hasFPowerSeriesOnBall (by rw [hr]; exact bot_lt_top)
  intro c hc
  have hc' : c ∈ EMetric.ball (0:ℂ) (transportPowerSeries A t).radius := by
    rw [hr]
    exact edist_lt_top _ _
  have h := hp.analyticAt_of_mem hc'
  have he : (fun c => transport A c t) = (transportPowerSeries A t).sum := funext
    (transport_eq_powerSeries_sum A t)
  rwa [he]

/-- A scalar entry (continuous complex-linear readout) of the transport
is entire as well. This is the precise scalar analyticity needed by
the appendix identity theorem. -/
theorem transport_readout_entire (A : ℝ → R) (hA : Continuous A) (T M : ℝ)
    (hM : 0 ≤ M) (hbound : ∀ u ∈ Icc 0 T, ‖A u‖ ≤ M)
    (t : ℝ) (ht : t ∈ Icc 0 T) (L : R →L[ℂ] ℂ) :
    AnalyticOnNhd ℂ (fun c => L (transport A c t)) Set.univ :=
  L.comp_analyticOnNhd (transport_entire A hA T M hM hbound t ht)

section Equation

theorem transport_integrand_term (A : ℝ → R) (c : ℂ) (n : ℕ) (u : ℝ) :
    (c^(n+1)) • (A u * picardCoeff A n u) =
      (c • A u) * ((c^n) • picardCoeff A n u) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ, mul_comm (c^n) c]

/-- Norm-convergent time-ordered series can be integrated termwise
on any compact path interval, with a single uniform summable
factorial majorant. -/
theorem transport_integral_equation (A : ℝ → R) (hA : Continuous A)
    (T M : ℝ) (hM : 0 ≤ M) (hbound : ∀ u ∈ Icc 0 T, ‖A u‖ ≤ M)
    (c : ℂ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    transport A c t = 1 + ∫ u in (0:ℝ)..t, (c • A u) * transport A c u := by
  let F := fun n : ℕ => fun u : ℝ => (c^(n+1)) • (A u * picardCoeff A n u)
  let B := fun n : ℕ => ‖c‖*M*(‖(1:R)‖ * (‖c‖*M*T)^n / (n.factorial:ℝ))
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  have hcont : ∀ n, Continuous (F n) := fun n =>
    ((hA.mul (picardCoeff_continuous A hA n)).const_smul (c^(n+1)))
  have hi : ∀ n, Integrable (F n) μ := by
    intro n
    have hh := (hcont n).intervalIntegrable (μ:=volume) 0 t
    rw [intervalIntegrable_iff, uIoc_of_le ht.1] at hh
    exact hh
  have hB : ∀ n u, u ∈ Icc 0 T → ‖F n u‖ ≤ B n := by
    intro n u hu
    unfold F B
    rw [transport_integrand_term]
    calc
      _ ≤ ‖c • A u‖ * ‖c^n • picardCoeff A n u‖ := norm_mul_le _ _
      _ ≤ ‖c‖*M * (‖(1:R)‖ * (‖c‖*M*T)^n / (n.factorial:ℝ)) := by
        rw [norm_smul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hbound u hu) (norm_nonneg _))
          (transportTerm_bound A hA T M hM hbound c n u hu) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) hM)
  have hsB : Summable B := by
    unfold B
    simpa only [mul_div_assoc] using
      ((Real.summable_pow_div_factorial (‖c‖*M*T)).mul_left ‖(1:R)‖).mul_left (‖c‖*M)
  have hnorm_integral : ∀ n, (∫ u, ‖F n u‖ ∂μ) ≤ B n*t := by
    intro n
    have hh : (∫ u in (0:ℝ)..t, ‖F n u‖) ≤ ∫ u in (0:ℝ)..t, B n := by
      apply intervalIntegral.integral_mono_on ht.1 ((hcont n).norm.intervalIntegrable _ _)
        ((continuous_const : Continuous (fun _ : ℝ => B n)).intervalIntegrable _ _)
      intro u hu
      exact hB n u ⟨hu.1,hu.2.trans ht.2⟩
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t] at hh
    simpa [μ,intervalIntegral.integral_of_le ht.1] using hh
  have hsum : Summable (fun n => ∫ u, ‖F n u‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _))
      hnorm_integral (hsB.mul_right t)
  have hsum0 := (transport_summable_norm A hA T M hM hbound c t ht).of_norm
  calc
    transport A c t = 1 + ∑' n : ℕ, c^(n+1) • picardCoeff A (n+1) t := by
      unfold transport
      rw [hsum0.tsum_eq_zero_add]
      simp [picardCoeff_zero]
    _ = 1 + ∑' n, ∫ u, F n u ∂μ := by
      congr 1
      apply tsum_congr
      intro n
      rw [picardCoeff_succ,← intervalIntegral.integral_smul,intervalIntegral.integral_of_le ht.1]
    _ = 1 + ∫ u, ∑' n, F n u ∂μ := by
      rw [integral_tsum_of_summable_integral_norm hi hsum]
    _ = 1 + ∫ u in (0:ℝ)..t, (c • A u) * transport A c u := by
      rw [intervalIntegral.integral_of_le ht.1]
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) t))] with u hu
      have he : ∀ n, F n u = (c • A u) * (c^n • picardCoeff A n u) :=
        fun n => transport_integrand_term A c n u
      change (∑' n, F n u) = (c • A u) * transport A c u
      simp_rw [he]
      exact ((transport_summable_norm A hA T M hM hbound c u
        ⟨hu.1.le,hu.2.trans ht.2⟩).of_norm).tsum_mul_left (c • A u)

/-- On every interior time the actual Picard sum solves the linear
ODE, proved by its integral equation and FTC. -/
theorem transport_hasDerivAt (A : ℝ → R) (hA : Continuous A)
    (T M : ℝ) (hM : 0 ≤ M) (hbound : ∀ u ∈ Icc 0 T, ‖A u‖ ≤ M)
    (c : ℂ) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (transport A c) ((c • A t) * transport A c t) t := by
  let g := fun u => (c • A u) * transport A c u
  have hc : ContinuousOn g (Icc 0 T) :=
    (hA.const_smul c).continuousOn.mul (transport_continuousOn A hA T M hM hbound c)
  have hi : IntervalIntegrable g volume 0 t :=
    (hc.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
  have hc' : ContinuousAt g t := hc.continuousAt
    (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self)
  have hm : StronglyMeasurableAtFilter g (𝓝 t) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hc.mono Ioo_subset_Icc_self) t ht
  have hd := (intervalIntegral.integral_hasDerivAt_right hi hm hc').const_add (1:R)
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  exact transport_integral_equation A hA T M hM hbound c u ⟨hu.1.le,hu.2.le⟩

end Equation

section VectorUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- A homogeneous Volterra equation with zero initial data can
have only the zero solution. The factorial estimate is iterated
on the actual integral equation, rather than assumed from ODE
uniqueness. -/
theorem volterra_zero (A : ℝ → E →L[ℂ] E) (hA : Continuous A)
    (T : ℝ) (w : ℝ → E) (hw : ContinuousOn w (Icc 0 T))
    (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hboundA : ∀ u ∈ Icc 0 T, ‖A u‖ ≤ M)
    (hboundW : ∀ u ∈ Icc 0 T, ‖w u‖ ≤ K)
    (hV : ∀ t ∈ Icc 0 T, w t = ∫ u in (0:ℝ)..t, A u (w u)) :
    ∀ t ∈ Icc 0 T, w t = 0 := by
  have hfac : ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      ‖w t‖ ≤ K * M^n * t^n / (n.factorial:ℝ) := by
    intro n
    induction n with
    | zero => intro t ht; simpa using hboundW t ht
    | succ n ih =>
      intro t ht
      have hcont : ContinuousOn (fun u => A u (w u)) (Icc 0 T) :=
        hA.continuousOn.clm_apply hw
      have hcont' : Continuous (fun u : ℝ => K * M^(n+1) / (n.factorial:ℝ) * u^n) :=
        continuous_const.mul (continuous_id.pow n)
      calc
        ‖w t‖ = ‖∫ u in (0:ℝ)..t, A u (w u)‖ := congrArg norm (hV t ht)
        _ ≤ ∫ u in (0:ℝ)..t, ‖A u (w u)‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
        _ ≤ ∫ u in (0:ℝ)..t, K * M^(n+1) / (n.factorial:ℝ) * u^n := by
          apply intervalIntegral.integral_mono_on ht.1
            ((hcont.mono (Icc_subset_Icc_right ht.2)).norm.intervalIntegrable_of_Icc ht.1)
            (hcont'.intervalIntegrable _ _)
          intro u hu
          have hu' : u ∈ Icc 0 T := ⟨hu.1,hu.2.trans ht.2⟩
          calc
            ‖A u (w u)‖ ≤ ‖A u‖ * ‖w u‖ := (A u).le_opNorm (w u)
            _ ≤ M * (K*M^n*u^n/(n.factorial:ℝ)) :=
              mul_le_mul (hboundA u hu') (ih u hu') (norm_nonneg _) hM
            _ = _ := by rw [pow_succ]; ring
        _ = _ := by
          rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (Nat.succ_ne_zero _),
            sub_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
          have hn : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
          have hn' : (n:ℝ)+1 ≠ 0 := by positivity
          field_simp [hn,hn']
          <;> simp [mul_comm]
  intro t ht
  have hs : Summable (fun n : ℕ => K * (M*t)^n / (n.factorial:ℝ)) := by
    simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial (M*t)).mul_left K
  have hlim : Tendsto (fun n : ℕ => K*(M*t)^n/(n.factorial:ℝ)) atTop (𝓝 (0:ℝ)) :=
    hs.tendsto_atTop_zero
  have hb : ∀ n : ℕ, ‖w t‖ ≤ K * (M*t)^n / (n.factorial:ℝ) := by
    intro n
    simpa only [mul_pow,← mul_assoc] using hfac n t ht
  exact norm_eq_zero.mp (le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hb)) (norm_nonneg _))

/-- Uniqueness for vector-valued linear ODE solutions. Equal initial
data and actual derivatives on the interior of the time interval
force equality on the whole compact interval. -/
theorem linearODE_unique (A : ℝ → E →L[ℂ] E) (hA : Continuous A)
    (T : ℝ) (hT : 0 ≤ T) (u v : ℝ → E)
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (h0 : u 0 = v 0)
    (hdu : ∀ t ∈ Ioo 0 T, HasDerivAt u (A t (u t)) t)
    (hdv : ∀ t ∈ Ioo 0 T, HasDerivAt v (A t (v t)) t) :
    EqOn u v (Icc 0 T) := by
  let w := fun t => u t-v t
  have hw : ContinuousOn w (Icc 0 T) := hu.sub hv
  obtain ⟨M,hM⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=T)).exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨K,hK⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=T)).exists_bound_of_continuousOn hw
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have hK0 : 0 ≤ max K 0 := le_max_right _ _
  have hA' : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ max M 0 := fun t ht => (hM t ht).trans (le_max_left _ _)
  have hw' : ∀ t ∈ Icc 0 T, ‖w t‖ ≤ max K 0 := fun t ht => (hK t ht).trans (le_max_left _ _)
  have hV : ∀ t ∈ Icc 0 T, w t = ∫ s in (0:ℝ)..t, A s (w s) := by
    intro t ht
    have hc : ContinuousOn (fun s => A s (w s)) (Icc 0 T) :=
      hA.continuousOn.clm_apply hw
    have hd : ∀ s ∈ Ioo 0 t, HasDerivAt w (A s (w s)) s := by
      intro s hs
      have hs' : s ∈ Ioo 0 T := ⟨hs.1,hs.2.trans_le ht.2⟩
      simpa [w,map_sub] using (hdu s hs').sub (hdv s hs')
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hw.mono (Icc_subset_Icc_right ht.2)) hd
      ((hc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    have hz : w 0 = 0 := sub_eq_zero.mpr h0
    rw [hz,sub_zero] at h
    exact h.symm
  have hzero := volterra_zero A hA T w hw (max M 0) (max K 0) hM0 hK0 hA' hw' hV
  intro t ht
  exact sub_eq_zero.mp (hzero t ht)

/-- The transport algebra can be instantiated by bounded complex
linear endomorphisms, and its action on an arbitrary initial vector
is a solution of the actual vector ODE. -/
theorem transport_vector_hasDerivAt (A : ℝ → E →L[ℂ] E) (hA : Continuous A)
    (T M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ M)
    (c : ℂ) (v : E) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => transport A c s v) ((c • A t) (transport A c t v)) t := by
  let L : (E →L[ℂ] E) →L[ℝ] E := (ContinuousLinearMap.apply ℂ E v).restrictScalars ℝ
  have h := L.hasFDerivAt.comp_hasDerivAt t (transport_hasDerivAt A hA T M hM hbound c t ht)
  simpa [L,ContinuousLinearMap.mul_apply] using h

theorem transport_vector_continuousOn (A : ℝ → E →L[ℂ] E) (hA : Continuous A)
    (T M : ℝ) (hM : 0 ≤ M) (hbound : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ M)
    (c : ℂ) (v : E) :
    ContinuousOn (fun s => transport A c s v) (Icc 0 T) :=
  (transport_continuousOn A hA T M hM hbound c).clm_apply continuousOn_const

/-- Every genuine solution with given initial value is exactly the
Picard transport of that value; no independent transport existence
or uniqueness hypothesis is needed. -/
theorem transport_vector_unique (A : ℝ → E →L[ℂ] E) (hA : Continuous A)
    (T M : ℝ) (hT : 0≤T) (hM : 0≤M) (hbound : ∀ t ∈ Icc 0 T, ‖A t‖≤M)
    (c : ℂ) (u : ℝ → E) (hu : ContinuousOn u (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt u ((c • A t) (u t)) t) :
    EqOn u (fun t => transport A c t (u 0)) (Icc 0 T) := by
  refine linearODE_unique (fun t => c • A t) (hA.const_smul c) T hT _ _ hu
    (transport_vector_continuousOn A hA T M hM hbound c (u 0)) ?_ hd
    (fun t ht => transport_vector_hasDerivAt A hA T M hM hbound c (u 0) t ht)
  rw [transport_at_zero,ContinuousLinearMap.one_apply]

/-- Analytic dependence of the initial vector is preserved under
the actual entire transport, using joint analytic bilinear
evaluation of continuous linear operators. -/
theorem transport_vector_analytic (A : ℝ → E →L[ℂ] E) (hA : Continuous A)
    (T M : ℝ) (hM : 0≤M) (hbound : ∀ t ∈ Icc 0 T, ‖A t‖≤M)
    (t : ℝ) (ht : t ∈ Icc 0 T) (v : ℂ → E) (S : Set ℂ)
    (hv : AnalyticOnNhd ℂ v S) :
    AnalyticOnNhd ℂ (fun c => transport A c t (v c)) S := by
  intro c hc
  have hT := transport_entire A hA T M hM hbound t ht c (Set.mem_univ c)
  exact ((ContinuousLinearMap.apply ℂ E).analyticAt_bilinear (v c, transport A c t)).comp₂
    (hv c hc) hT

/-- Reversing a path reverses the sign of its time derivative. -/
def reverseOperator (A : ℝ → E →L[ℂ] E) (T : ℝ) (t : ℝ) :
    E →L[ℂ] E := -A (T-t)

theorem reverseOperator_continuous (A : ℝ → E →L[ℂ] E) (hA : Continuous A) (T : ℝ) :
    Continuous (reverseOperator A T) :=
  (hA.comp (continuous_const.sub continuous_id)).neg

theorem reverseOperator_involution (A : ℝ → E →L[ℂ] E) (T : ℝ) :
    reverseOperator (reverseOperator A T) T = A := by
  funext t
  simp [reverseOperator]

/-- Reversed time transport is a left inverse of forward transport.
This is proved by the derivative of the reversed actual solution
and the established vector uniqueness. -/
theorem transport_reverse_leftInverse (A : ℝ → E →L[ℂ] E) (hA : Continuous A)
    (T M : ℝ) (hT : 0≤T) (hM : 0≤M) (hb : ∀ t ∈ Icc 0 T, ‖A t‖≤M)
    (c : ℂ) :
    Function.LeftInverse (⇑(transport (R:=E →L[ℂ] E) (reverseOperator A T) c T)) (⇑(transport (R:=E →L[ℂ] E) A c T)) := by
  intro v
  let U := fun t => transport A c (T-t) v
  have hm : Set.MapsTo (fun t : ℝ => T-t) (Icc 0 T) (Icc 0 T) :=
    fun t ht => ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have hc : ContinuousOn U (Icc 0 T) :=
    (transport_vector_continuousOn A hA T M hM hb c v).comp
      (continuous_const.sub continuous_id).continuousOn hm
  have hd : ∀ t ∈ Ioo 0 T, HasDerivAt U ((c • reverseOperator A T t) (U t)) t := by
    intro t ht
    have ht' : T-t ∈ Ioo 0 T := ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
    have h := transport_vector_hasDerivAt A hA T M hM hb c v (T-t) ht'
    have h' : HasDerivAt (fun t : ℝ => T-t) (-1) t := by
      simpa using (hasDerivAt_const t T).sub (hasDerivAt_id t)
    have h'' := h.scomp t h'
    simpa [U,reverseOperator,ContinuousLinearMap.smul_apply,smul_neg,neg_smul] using h''
  have hbr : ∀ t ∈ Icc 0 T, ‖reverseOperator A T t‖≤M := by
    intro t ht
    simpa [reverseOperator] using hb (T-t) (hm ht)
  have h := transport_vector_unique _ (reverseOperator_continuous A hA T)
    T M hT hM hbr c U hc hd (show T ∈ Icc 0 T from ⟨hT,le_rfl⟩)
  change transport A c (T-T) v = transport (reverseOperator A T) c T (transport A c (T-0) v) at h
  simpa [transport_at_zero,ContinuousLinearMap.one_apply] using h.symm

/-- The concrete solution operator is bijective, with inverse the
actual reversed path Picard integral series. -/
theorem transport_reverse_inverse (A : ℝ → E →L[ℂ] E) (hA : Continuous A)
    (T M : ℝ) (hT : 0≤T) (hM : 0≤M) (hb : ∀ t ∈ Icc 0 T, ‖A t‖≤M)
    (c : ℂ) :
    Function.LeftInverse (⇑(transport (R:=E →L[ℂ] E) (reverseOperator A T) c T)) (⇑(transport (R:=E →L[ℂ] E) A c T)) ∧
    Function.RightInverse (⇑(transport (R:=E →L[ℂ] E) (reverseOperator A T) c T)) (⇑(transport (R:=E →L[ℂ] E) A c T)) := by
  constructor
  · exact transport_reverse_leftInverse A hA T M hT hM hb c
  · have hbr : ∀ t ∈ Icc 0 T, ‖reverseOperator A T t‖≤M := by
      intro t ht
      simpa [reverseOperator] using hb (T-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    have h := transport_reverse_leftInverse (reverseOperator A T)
      (reverseOperator_continuous A hA T) T M hT hM hbr c
    rw [reverseOperator_involution] at h
    exact h

theorem transport_bijective (A : ℝ → E →L[ℂ] E) (hA : Continuous A)
    (T M : ℝ) (hT : 0≤T) (hM : 0≤M) (hb : ∀ t ∈ Icc 0 T, ‖A t‖≤M)
    (c : ℂ) :
    Function.Bijective (⇑(transport (R:=E →L[ℂ] E) A c T)) := by
  obtain ⟨hleft,hright⟩ := transport_reverse_inverse A hA T M hT hM hb c
  exact ⟨hleft.injective,hright.surjective⟩

end VectorUniqueness

section RadialPath

open AVCheck.ActualHighCollision

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- A finite coefficient matrix acting on the actual complex vector
of all row coordinates, realized as a bounded endomorphism. -/
noncomputable def matrixOperator (Q : J → J → ℂ) : (J → ℂ) →L[ℂ] (J → ℂ) :=
  ContinuousLinearMap.pi (fun a => ∑ b, (Q a b) • (ContinuousLinearMap.proj b))

theorem matrixOperator_apply (Q : J → J → ℂ) (w : J → ℂ) (a : J) :
    matrixOperator Q w a = ∑ b, Q a b * w b := by
  simp [matrixOperator,ContinuousLinearMap.sum_apply]

/-- Clamp is only an extension mechanism outside the actual time
interval. On the actual regular path it is the identity. -/
def clampTime (L t : ℝ) : ℝ := max 0 (min L t)

theorem clampTime_mem (L t : ℝ) (hL : 0≤L) : clampTime L t ∈ Icc 0 L := by
  constructor
  · exact le_max_left _ _
  · exact max_le hL (min_le_left _ _)

theorem clampTime_eq (L t : ℝ) (ht : t ∈ Icc 0 L) : clampTime L t = t := by
  unfold clampTime
  rw [min_eq_right ht.2,max_eq_right ht.1]

theorem clampTime_continuous (L : ℝ) : Continuous (clampTime L) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- The actual matrix coefficient of the radial equation contracted
with the puncture velocity. Time is clamped solely to give a
globally continuous extension for the abstract integral theorem. -/
noncomputable def radialPathOperator (L : ℝ) (x v : ℝ → I → ℂ)
    (Q : I → I → J → J → ℂ) (t : ℝ) : (J → ℂ) →L[ℂ] (J → ℂ) :=
  ∑ i, ∑ j ∈ Finset.univ.erase i,
    (v (clampTime L t) i / (x (clampTime L t) i - x (clampTime L t) j)) •
      matrixOperator (Q i j)

theorem radialPathOperator_apply (L : ℝ) (x v : ℝ → I → ℂ) (Q : I → I → J → J → ℂ)
    (t : ℝ) (ht : t ∈ Icc 0 L) (w : J → ℂ) (a : J) :
    radialPathOperator L x v Q t w a =
      ∑ i, ∑ j ∈ Finset.univ.erase i,
        (v t i/(x t i-x t j)) * ∑ b, Q i j a b*w b := by
  unfold radialPathOperator
  simp [clampTime_eq L t ht,ContinuousLinearMap.sum_apply,matrixOperator_apply]

theorem radialPathOperator_continuous (L : ℝ) (hL : 0≤L)
    (x v : ℝ → I → ℂ) (Q : I → I → J → J → ℂ)
    (hx : ContinuousOn x (Icc 0 L)) (hv : ContinuousOn v (Icc 0 L))
    (hreg : ∀ t ∈ Icc 0 L, Function.Injective (x t)) :
    Continuous (radialPathOperator L x v Q) := by
  have hx' : Continuous (fun t => x (clampTime L t)) :=
    hx.comp_continuous (clampTime_continuous L) (fun t => clampTime_mem L t hL)
  have hv' : Continuous (fun t => v (clampTime L t)) :=
    hv.comp_continuous (clampTime_continuous L) (fun t => clampTime_mem L t hL)
  unfold radialPathOperator
  apply continuous_finset_sum
  intro i hi
  apply continuous_finset_sum
  intro j hj
  apply Continuous.smul _ continuous_const
  apply Continuous.div ((continuous_apply i).comp hv')
    (((continuous_apply i).comp hx').sub ((continuous_apply j).comp hx'))
  intro t
  exact sub_ne_zero.mpr ((hreg _ (clampTime_mem L t hL)).ne
    (Ne.symm (Finset.mem_erase.mp hj).1))

/-- Explicit pathwise coordinate derivative supplied by the radial
differential identity and puncture velocity. It involves only the
actual kernel's fixed pair matrices and ordinary derivatives. -/
def RadialPathSolution (L : ℝ) (x v : ℝ → I → ℂ) (Q : I → I → J → J → ℂ)
    (c : ℂ) (U : ℝ → J → ℂ) : Prop :=
  ContinuousOn U (Icc 0 L) ∧
  ∀ t ∈ Ioo 0 L, ∀ a,
    HasDerivAt (fun s => U s a)
      (c * ∑ i, ∑ j ∈ Finset.univ.erase i,
        (v t i/(x t i-x t j)) * ∑ b, Q i j a b * U t b) t

theorem radialPathSolution_hasDerivAt (L : ℝ) (x v : ℝ → I → ℂ)
    (Q : I → I → J → J → ℂ) (c : ℂ) (U : ℝ → J → ℂ)
    (h : RadialPathSolution L x v Q c U) (t : ℝ) (ht : t ∈ Ioo 0 L) :
    HasDerivAt U ((c • radialPathOperator L x v Q t) (U t)) t := by
  apply hasDerivAt_pi.mpr
  intro a
  simpa [ContinuousLinearMap.smul_apply,radialPathOperator_apply L x v Q t
    ⟨ht.1.le,ht.2.le⟩] using h.2 t ht a

/-- The chain rule for actual multivariate polynomials evaluated
along a complex C1 path in the real time parameter. -/
theorem eval_path_hasDerivAt (P : MvPolynomial I ℂ) (x : ℝ → I → ℂ)
    (v : I → ℂ) (t : ℝ)
    (hd : ∀ i, HasDerivAt (fun s => x s i) (v i) t) :
    HasDerivAt (fun s => MvPolynomial.eval (x s) P)
      (∑ i, v i * MvPolynomial.eval (x t) (MvPolynomial.pderiv i P)) t := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa [MvPolynomial.pderiv_C] using (hasDerivAt_const t a)
  | add P Q hP hQ =>
    simpa only [map_add,mul_add,Finset.sum_add_distrib] using hP.add hQ
  | mul_X P j hP =>
    have h := hP.mul (hd j)
    have heq : (fun s => MvPolynomial.eval (x s) (P*MvPolynomial.X j)) =
      fun s => MvPolynomial.eval (x s) P * x s j := by
      funext s; simp
    rw [heq]
    apply h.congr_deriv
    simp only [MvPolynomial.pderiv_mul, map_add,map_mul,MvPolynomial.eval_X]
    simp_rw [mul_add,Finset.sum_add_distrib,← mul_assoc]
    rw [← Finset.sum_mul]
    have he : (∑ i, v i * MvPolynomial.eval (x t) P *
        MvPolynomial.eval (x t) (MvPolynomial.pderiv i (MvPolynomial.X j))) =
        MvPolynomial.eval (x t) P * v j := by
      rw [Finset.sum_eq_single j]
      · simp [MvPolynomial.pderiv_X_self, mul_comm]
      · intro b hb hbj
        simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hbj)]
      · simp
    rw [he]

/-- For a polynomial row solution of the radial system already
kernel-verified on the regular configuration, contraction along
any actual regular C1 path gives the above vector ODE. -/
theorem polynomial_radialPathSolution (L : ℝ) (x v : ℝ → I → ℂ)
    (Q : I → I → J → J → ℂ) (c : ℂ) (P : J → MvPolynomial I ℂ)
    (hx : ContinuousOn x (Icc 0 L))
    (hreg : ∀ t ∈ Icc 0 L, Function.Injective (x t))
    (hd : ∀ t ∈ Ioo 0 L, ∀ i, HasDerivAt (fun s => x s i) (v t i) t)
    (hP : RadialSolution c Q P) :
    RadialPathSolution L x v Q c (fun t a => MvPolynomial.eval (x t) (P a)) := by
  constructor
  · apply continuousOn_pi.mpr
    intro a
    have hc : ∀ p : MvPolynomial I ℂ, ContinuousOn (fun t => MvPolynomial.eval (x t) p) (Icc 0 L) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C k => simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ => k) (Icc 0 L))
      | add p q hp hq => simpa only [map_add] using hp.add hq
      | mul_X p i hp => simpa only [map_mul,MvPolynomial.eval_X] using hp.mul ((continuous_apply i).comp_continuousOn hx)
    exact hc (P a)
  · intro t ht a
    have h := eval_path_hasDerivAt (P a) x (v t) t (hd t ht)
    convert h using 1
    simp_rw [hP (x t) (hreg t ⟨ht.1.le,ht.2.le⟩)]
    have he (i : I) : (∑ j, MvPolynomial.eval (x t) (radialNumerator c Q P i j a) /
        (x t i - x t j)) =
        ∑ j ∈ Finset.univ.erase i, MvPolynomial.eval (x t) (radialNumerator c Q P i j a) /
          (x t i - x t j) := by
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
      simp
    simp_rw [he]
    unfold radialNumerator
    simp only [map_sum,map_mul,MvPolynomial.eval_C]
    simp_rw [mul_assoc,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_div,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    ring

/-- A genuine regular radial path uses the actual Picard transport.
The coefficient bound follows from compactness and continuity of
the concrete rational path matrix. -/
theorem radialPath_transport (L : ℝ) (hL : 0≤L)
    (x v : ℝ → I → ℂ) (Q : I → I → J → J → ℂ)
    (hx : ContinuousOn x (Icc 0 L)) (hv : ContinuousOn v (Icc 0 L))
    (hreg : ∀ t ∈ Icc 0 L, Function.Injective (x t))
    (c : ℂ) (U : ℝ → J → ℂ) (h : RadialPathSolution L x v Q c U) :
    EqOn U (fun t => transport (radialPathOperator L x v Q) c t (U 0)) (Icc 0 L) := by
  have hA := radialPathOperator_continuous L hL x v Q hx hv hreg
  obtain ⟨M,hM⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=L)).exists_bound_of_continuousOn hA.continuousOn
  exact transport_vector_unique _ hA L (max M 0) hL (le_max_right _ _)
    (fun t ht => (hM t ht).trans (le_max_left _ _)) c U h.1
    (fun t ht => radialPathSolution_hasDerivAt L x v Q c U h t ht)

/-- Holomorphic dependence on the complex parameter of the actual
regular radial transport matrix. -/
theorem radialPath_transport_entire (L : ℝ) (hL : 0≤L)
    (x v : ℝ → I → ℂ) (Q : I → I → J → J → ℂ)
    (hx : ContinuousOn x (Icc 0 L)) (hv : ContinuousOn v (Icc 0 L))
    (hreg : ∀ t ∈ Icc 0 L, Function.Injective (x t)) :
    AnalyticOnNhd ℂ (fun c => transport (radialPathOperator L x v Q) c L) Set.univ := by
  have hA := radialPathOperator_continuous L hL x v Q hx hv hreg
  obtain ⟨M,hM⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=L)).exists_bound_of_continuousOn hA.continuousOn
  exact transport_entire _ hA L (max M 0) (le_max_right _ _)
    (fun t ht => (hM t ht).trans (le_max_left _ _)) L ⟨hL,le_rfl⟩

/-- Exact continuation of the true radial transport identity:
for each real c>2 the pathwise ODE and endpoint values are enough
to deduce the equality, and the actual Picard transport supplies
the entire parameter dependence required for extension to Re c>0. -/
theorem radialPath_horizontal_analytic_continuation (L : ℝ) (hL : 0≤L)
    (x v : ℝ → I → ℂ) (Q : I → I → J → J → ℂ)
    (hx : ContinuousOn x (Icc 0 L)) (hv : ContinuousOn v (Icc 0 L))
    (hreg : ∀ t ∈ Icc 0 L, Function.Injective (x t))
    (initial endpoint : ℂ → J → ℂ)
    (hi : AnalyticOnNhd ℂ initial AVCheck.ActualHorizontalTransport.rightHalfPlane)
    (hf : AnalyticOnNhd ℂ endpoint AVCheck.ActualHorizontalTransport.rightHalfPlane)
    (hreal : ∀ r : ℝ, 2<r → ∃ U : ℝ → J → ℂ,
      RadialPathSolution L x v Q (r:ℂ) U ∧ U 0 = initial (r:ℂ) ∧ U L = endpoint (r:ℂ)) :
    EqOn endpoint
      (fun c => transport (radialPathOperator L x v Q) c L (initial c))
      AVCheck.ActualHorizontalTransport.rightHalfPlane := by
  have hA := radialPathOperator_continuous L hL x v Q hx hv hreg
  obtain ⟨M,hM⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=L)).exists_bound_of_continuousOn hA.continuousOn
  have htA : AnalyticOnNhd ℂ
      (fun c => transport (radialPathOperator L x v Q) c L (initial c))
      AVCheck.ActualHorizontalTransport.rightHalfPlane :=
    transport_vector_analytic _ hA L (max M 0) (le_max_right _ _)
      (fun t ht => (hM t ht).trans (le_max_left _ _)) L ⟨hL,le_rfl⟩
      initial _ hi
  have hr : ∀ r : ℝ, 2<r →
      endpoint (r:ℂ) = transport (radialPathOperator L x v Q) (r:ℂ) L (initial (r:ℂ)) := by
    intro r hr
    obtain ⟨U,hU,h0,h1⟩ := hreal r hr
    have he := radialPath_transport L hL x v Q hx hv hreg (r:ℂ) U hU
      (show L ∈ Icc 0 L from ⟨hL,le_rfl⟩)
    rw [← h0,← h1]
    exact he
  intro c hc
  funext a
  let p : (J → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj a
  exact AVCheck.ActualHorizontalTransport.horizontal_transport_analytic_continuation
    (p.comp_analyticOnNhd hf) (p.comp_analyticOnNhd htA)
    (fun r hr' => congrArg p (hr r hr')) hc

/-- The actual ordered-tuple occupancy matrices are a distinguished
instance of the concrete radial path operator. -/
theorem occupancy_radial_transport_entire {n s : ℕ}
    (L : ℝ) (hL : 0≤L) (x v : ℝ → Fin n → ℂ)
    (hx : ContinuousOn x (Icc 0 L)) (hv : ContinuousOn v (Icc 0 L))
    (hreg : ∀ t ∈ Icc 0 L, Function.Injective (x t)) :
    AnalyticOnNhd ℂ (fun c => transport
      (radialPathOperator L x v (occupancyPairMatrix (n:=n) (s:=s))) c L) Set.univ :=
  radialPath_transport_entire L hL x v _ hx hv hreg

/-- In particular a kernel-verified polynomial radial solution
propagates any value along the actual regular path. -/
theorem polynomial_radialPath_transport (L : ℝ) (hL : 0≤L)
    (x v : ℝ → I → ℂ) (Q : I → I → J → J → ℂ) (c : ℂ)
    (P : J → MvPolynomial I ℂ)
    (hx : ContinuousOn x (Icc 0 L)) (hv : ContinuousOn v (Icc 0 L))
    (hreg : ∀ t ∈ Icc 0 L, Function.Injective (x t))
    (hd : ∀ t ∈ Ioo 0 L, ∀ i, HasDerivAt (fun s => x s i) (v t i) t)
    (hP : RadialSolution c Q P) :
    EqOn (fun t a => MvPolynomial.eval (x t) (P a))
      (fun t => transport (radialPathOperator L x v Q) c t
        (fun a => MvPolynomial.eval (x 0) (P a))) (Icc 0 L) :=
  radialPath_transport L hL x v Q hx hv hreg c _
    (polynomial_radialPathSolution L x v Q c P hx hreg hd hP)

theorem polynomial_radialPath_zero (L : ℝ) (hL : 0≤L)
    (x v : ℝ → I → ℂ) (Q : I → I → J → J → ℂ) (c : ℂ)
    (P : J → MvPolynomial I ℂ)
    (hx : ContinuousOn x (Icc 0 L)) (hv : ContinuousOn v (Icc 0 L))
    (hreg : ∀ t ∈ Icc 0 L, Function.Injective (x t))
    (hd : ∀ t ∈ Ioo 0 L, ∀ i, HasDerivAt (fun s => x s i) (v t i) t)
    (hP : RadialSolution c Q P)
    (hzero : ∀ a, MvPolynomial.eval (x 0) (P a) = 0) :
    ∀ t ∈ Icc 0 L, ∀ a, MvPolynomial.eval (x t) (P a) = 0 := by
  intro t ht a
  have h := polynomial_radialPath_transport L hL x v Q c P hx hv hreg hd hP ht
  have he : (fun a => MvPolynomial.eval (x 0) (P a)) = 0 := funext hzero
  rw [he] at h
  change (fun a => MvPolynomial.eval (x t) (P a)) = transport (radialPathOperator L x v Q) c t 0 at h
  rw [map_zero] at h
  exact congrFun h a

/-- Actual radial transport on a regular puncture path is invertible,
not merely pointwise analytic. -/
theorem radialPath_transport_bijective (L : ℝ) (hL : 0≤L)
    (x v : ℝ → I → ℂ) (Q : I → I → J → J → ℂ)
    (hx : ContinuousOn x (Icc 0 L)) (hv : ContinuousOn v (Icc 0 L))
    (hreg : ∀ t ∈ Icc 0 L, Function.Injective (x t)) (c : ℂ) :
    Function.Bijective (⇑(transport (radialPathOperator L x v Q) c L)) := by
  have hA := radialPathOperator_continuous L hL x v Q hx hv hreg
  obtain ⟨M,hM⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=L)).exists_bound_of_continuousOn hA.continuousOn
  exact transport_bijective _ hA L (max M 0) hL (le_max_right _ _)
    (fun t ht => (hM t ht).trans (le_max_left _ _)) c

end RadialPath

section PeriodEndpoint
open AVCheck.ActualHorizontalTransport

/-- A concrete product-measure endpoint column written row by row
in its weighted exponential form. These are precisely the rows
of the period kernel of the appendix, including possible contour
amplitudes in the factor K. The analytic bounds are the ones proved
for actual period charts in ActualHorizontalTransport. -/
structure WeightedPeriodEndpoint (J X : Type*) [MeasurableSpace X] where
  measure : J → Measure X
  K : J → X → ℂ
  logs : J → X → ℂ
  upper : J → ℝ
  argUpper : J → ℝ
  measurable_K : ∀ a, AEStronglyMeasurable (K a) (measure a)
  measurable_logs : ∀ a, AEStronglyMeasurable (logs a) (measure a)
  upper_nonneg : ∀ a, 0≤upper a
  argUpper_nonneg : ∀ a, 0≤argUpper a
  chartBound : ∀ a, ∀ᵐ u ∂measure a, (logs a u).re≤upper a ∧ |(logs a u).im|≤argUpper a
  real_integrable : ∀ a (r : ℝ), 0<r →
    Integrable (fun u => weightedExp (K a u) (logs a u) (r:ℂ)) (measure a)

noncomputable def WeightedPeriodEndpoint.value {J X : Type*} [MeasurableSpace X]
    (P : WeightedPeriodEndpoint J X) (c : ℂ) : J → ℂ :=
  fun a => ∫ u, weightedExp (P.K a u) (P.logs a u) c ∂P.measure a

theorem weightedPeriodEndpoint_holomorphic {J X : Type*} [Fintype J] [MeasurableSpace X]
    (P : WeightedPeriodEndpoint J X) :
    AnalyticOnNhd ℂ P.value rightHalfPlane := by
  apply analyticOnNhd_pi_iff.mpr
  intro a
  exact weighted_integral_holomorphic (P.measure a) (P.K a) (P.logs a)
    (P.measurable_K a) (P.measurable_logs a) (P.upper a) (P.argUpper a)
    (P.upper_nonneg a) (P.argUpper_nonneg a) (P.chartBound a) (P.real_integrable a)

/-- For actual weighted period endpoint columns the analytic
continuation of their radial transport requires no separate
holomorphy or entire-transport assumption. The only remaining
pathwise input is the real-c moving-contour derivative identity,
proved separately by boundary cancellation. -/
theorem weightedPeriodEndpoint_transport {I J X Y : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [MeasurableSpace X] [MeasurableSpace Y]
    (L : ℝ) (hL : 0≤L) (x v : ℝ → I → ℂ) (Q : I → I → J → J → ℂ)
    (hx : ContinuousOn x (Icc 0 L)) (hv : ContinuousOn v (Icc 0 L))
    (hreg : ∀ t ∈ Icc 0 L, Function.Injective (x t))
    (initial : WeightedPeriodEndpoint J X) (endpoint : WeightedPeriodEndpoint J Y)
    (hreal : ∀ r : ℝ, 2<r → ∃ U : ℝ → J → ℂ,
      RadialPathSolution L x v Q (r:ℂ) U ∧ U 0 = initial.value (r:ℂ) ∧
      U L = endpoint.value (r:ℂ)) :
    EqOn endpoint.value
      (fun c => transport (radialPathOperator L x v Q) c L (initial.value c))
      rightHalfPlane :=
  radialPath_horizontal_analytic_continuation L hL x v Q hx hv hreg
    initial.value endpoint.value (weightedPeriodEndpoint_holomorphic initial)
    (weightedPeriodEndpoint_holomorphic endpoint) hreal

end PeriodEndpoint

section MovingChamber

open AVCheck.ActualHorizontalTransport AVCheck.ActualPeriods AVCheck.ActualContourTransport

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
variable {n : ℕ}

/-- The pointwise puncture contribution of the horizontal derivative,
with the exact finite row-matrix coefficients of the radial path. -/
noncomputable def punctureRadialPart (x v : ℝ → I → ℂ) (Q : I → I → J → J → ℂ)
    (c : ℂ) (F : J → ℝ → (Fin (n+1) → ℝ) → ℂ)
    (a : J) (t : ℝ) (z : Fin (n+1) → ℝ) : ℂ :=
  c * ∑ i, ∑ j ∈ Finset.univ.erase i,
    (v t i/(x t i-x t j)) * ∑ b, Q i j a b * F b t z

theorem punctureRadialPart_integrable
    (mu : Measure (Fin (n+1) → ℝ)) (x v : ℝ → I → ℂ) (Q : I → I → J → J → ℂ)
    (c : ℂ) (F : J → ℝ → (Fin (n+1) → ℝ) → ℂ) (a : J) (t : ℝ)
    (hF : ∀ b, Integrable (F b t) mu) :
    Integrable (punctureRadialPart x v Q c F a t) mu := by
  unfold punctureRadialPart
  apply Integrable.const_mul
  apply integrable_finset_sum
  intro i hi
  apply integrable_finset_sum
  intro j hj
  apply Integrable.const_mul
  exact integrable_finset_sum _ (fun b _ => (hF b).const_mul _)

theorem punctureRadialPart_integral
    (mu : Measure (Fin (n+1) → ℝ)) (x v : ℝ → I → ℂ) (Q : I → I → J → J → ℂ)
    (c : ℂ) (F : J → ℝ → (Fin (n+1) → ℝ) → ℂ) (a : J) (t : ℝ)
    (hF : ∀ b, Integrable (F b t) mu) :
    (∫ z, punctureRadialPart x v Q c F a t z ∂mu) =
      c * ∑ i, ∑ j ∈ Finset.univ.erase i,
        (v t i/(x t i-x t j)) * ∑ b, Q i j a b * ∫ z, F b t z ∂mu := by
  unfold punctureRadialPart
  rw [integral_const_mul,integral_finset_sum]
  · congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [integral_const_mul,integral_finset_sum]
      · congr 1
        apply Finset.sum_congr rfl
        intro b hb
        rw [integral_const_mul]
      · intro b hb
        exact (hF b).const_mul _
    · intro j hj
      exact (integrable_finset_sum _ (fun b _ => (hF b).const_mul _)).const_mul _
  · intro i hi
    exact integrable_finset_sum _ (fun j _ =>
      (integrable_finset_sum _ (fun b _ => (hF b).const_mul _)).const_mul _)

/-- Actual rowwise local input to the moving-contour FTC theorem
from R4. It contains only pointwise derivatives, integrability,
and traces of the coordinate primitives on the fiber boundary.
In particular it does not assume an integrated derivative or
any transport identity. -/
structure HorizontalRowChart
    (ord : Fin (n+1) → Fin (n+1) → Prop) [∀ i j, Decidable (ord i j)]
    (F G : ℝ → (Fin (n+1) → ℝ) → ℂ) (tau : ℝ) where
  m : ℕ
  which : Fin m → Fin (n+1)
  P : Fin m → ℝ → (Fin (n+1) → ℝ) → ℂ
  D : Fin m → ℝ → (Fin (n+1) → ℝ) → ℂ
  eps : ℝ
  eps_pos : 0<eps
  bound : (Fin (n+1) → ℝ) → ℝ
  Fmeas : ∀ᶠ a in 𝓝 tau, AEStronglyMeasurable (F a)
    ((cubeMeasure (n+1)).restrict (unitChamber ord))
  Fint : IntegrableOn (F tau) (unitChamber ord) (cubeMeasure (n+1))
  Dint : ∀ k, IntegrableOn (D k tau) (unitChamber ord) (cubeMeasure (n+1))
  bound_deriv : ∀ᵐ z ∂((cubeMeasure (n+1)).restrict (unitChamber ord)),
    ∀ a ∈ Metric.ball tau eps, ‖G a z+∑ k, D k a z‖≤bound z
  bound_int : IntegrableOn bound (unitChamber ord) (cubeMeasure (n+1))
  diff : ∀ᵐ z ∂((cubeMeasure (n+1)).restrict (unitChamber ord)),
    ∀ a ∈ Metric.ball tau eps, HasDerivAt (fun a => F a z) (G a z+∑ k, D k a z) a
  boundary : ∀ k (v : Fin n → ℝ),
    let i := which k
    let t := i.insertNth (α:=fun _ => ℝ) (0:ℝ) v
    otherValid ord i t →
    let a := lowerEndpoint ord i t
    let b := upperEndpoint ord i t
    ContinuousOn (fun u => P k tau (i.insertNth (α:=fun _ => ℝ) u v)) (Icc a b) ∧
    (∀ u ∈ Ioo a b, HasDerivAt (fun u => P k tau (i.insertNth (α:=fun _ => ℝ) u v))
      (D k tau (i.insertNth (α:=fun _ => ℝ) u v)) u) ∧
    IntegrableOn (fun u => D k tau (i.insertNth (α:=fun _ => ℝ) u v)) (Ioo a b) ∧
    P k tau (i.insertNth (α:=fun _ => ℝ) a v) = P k tau (i.insertNth (α:=fun _ => ℝ) b v)

theorem HorizontalRowChart.hasDerivAt
    (ord : Fin (n+1) → Fin (n+1) → Prop) [∀ i j, Decidable (ord i j)]
    (hi : ∀ i, ¬ ord i i)
    (F G : ℝ → (Fin (n+1) → ℝ) → ℂ) (tau : ℝ)
    (C : HorizontalRowChart ord F G tau)
    (hGint : IntegrableOn (G tau) (unitChamber ord) (cubeMeasure (n+1))) :
    HasDerivAt (fun a => ∫ z in unitChamber ord, F a z ∂(cubeMeasure (n+1)))
      (∫ z in unitChamber ord, G tau z ∂(cubeMeasure (n+1))) tau :=
  integrated_horizontal_derivative ord hi C.which F G C.P C.D tau C.eps C.eps_pos C.bound
    C.Fmeas C.Fint hGint C.Dint C.bound_deriv C.bound_int C.diff C.boundary

/-- The actual moving ordered-chamber integrals solve the concrete
radial vector ODE when supplied with the rowwise local FTC data.
The puncture term is integrated using its literal finite matrix,
not a presumed equality of period derivatives. -/
theorem movingChamber_radialPathSolution
    (ord : Fin (n+1) → Fin (n+1) → Prop) [∀ i j, Decidable (ord i j)]
    (hi : ∀ i, ¬ ord i i)
    (L : ℝ) (x v : ℝ → I → ℂ) (Q : I → I → J → J → ℂ) (c : ℂ)
    (F : J → ℝ → (Fin (n+1) → ℝ) → ℂ)
    (hcont : ContinuousOn (fun t a => ∫ z in unitChamber ord, F a t z ∂(cubeMeasure (n+1))) (Icc 0 L))
    (hchart : ∀ t ∈ Ioo 0 L, ∀ a,
      HorizontalRowChart ord (F a) (punctureRadialPart x v Q c F a) t) :
    RadialPathSolution L x v Q c
      (fun t a => ∫ z in unitChamber ord, F a t z ∂(cubeMeasure (n+1))) := by
  refine ⟨hcont,?_⟩
  intro t ht a
  let mu := (cubeMeasure (n+1)).restrict (unitChamber ord)
  have hiF : ∀ b, Integrable (F b t) mu := fun b => (hchart t ht b).Fint
  have hG := punctureRadialPart_integrable mu x v Q c F a t hiF
  have hd := (hchart t ht a).hasDerivAt ord hi (F a) _ t hG
  rw [punctureRadialPart_integral mu x v Q c F a t hiF] at hd
  exact hd

/-- The complete analytic bridge for an actual moving chamber.
Pointwise contour-motion derivatives and boundary traces for real
c>2 are the only motion inputs. The actual product-measure integral,
finite radial row matrix, Picard ODE transport, and analytic
continuation to Re c>0 are all derived. -/
theorem movingChamber_weightedEndpoint_transport
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ord : Fin (n+1) → Fin (n+1) → Prop) [∀ i j, Decidable (ord i j)]
    (hi : ∀ i, ¬ ord i i)
    (L : ℝ) (hL : 0≤L) (x v : ℝ → I → ℂ) (Q : I → I → J → J → ℂ)
    (hx : ContinuousOn x (Icc 0 L)) (hv : ContinuousOn v (Icc 0 L))
    (hreg : ∀ t ∈ Icc 0 L, Function.Injective (x t))
    (initial : WeightedPeriodEndpoint J X) (endpoint : WeightedPeriodEndpoint J Y)
    (F : ℝ → J → ℝ → (Fin (n+1) → ℝ) → ℂ)
    (hcont : ∀ r : ℝ, 2<r →
      ContinuousOn (fun t a => ∫ z in unitChamber ord, F r a t z ∂(cubeMeasure (n+1))) (Icc 0 L))
    (hchart : ∀ (r : ℝ), 2<r → ∀ t ∈ Ioo 0 L, ∀ a,
      HorizontalRowChart ord (F r a) (punctureRadialPart x v Q (r:ℂ) (F r) a) t)
    (hstart : ∀ r : ℝ, 2<r → ∀ a,
      (∫ z in unitChamber ord, F r a 0 z ∂(cubeMeasure (n+1))) = initial.value (r:ℂ) a)
    (hend : ∀ r : ℝ, 2<r → ∀ a,
      (∫ z in unitChamber ord, F r a L z ∂(cubeMeasure (n+1))) = endpoint.value (r:ℂ) a) :
    EqOn endpoint.value
      (fun c => transport (radialPathOperator L x v Q) c L (initial.value c))
      rightHalfPlane := by
  apply weightedPeriodEndpoint_transport L hL x v Q hx hv hreg initial endpoint
  intro r hr
  exact ⟨(fun t a => ∫ z in unitChamber ord, F r a t z ∂(cubeMeasure (n+1))),
    movingChamber_radialPathSolution ord hi L x v Q (r:ℂ) (F r) (hcont r hr) (hchart r hr),
    funext (hstart r hr), funext (hend r hr)⟩

end MovingChamber

section Piecewise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- One smooth stage of an actual path. The coefficient is globally
continuous (for a regular puncture path it is the clamped rational
operator above), and the interval is compact. -/
structure TransportStage (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  duration : ℝ
  operator : ℝ → E →L[ℂ] E
  nonneg_duration : 0≤duration
  continuous_operator : Continuous operator

noncomputable def stageTransport (s : TransportStage E) (c : ℂ) : E →L[ℂ] E :=
  transport s.operator c s.duration

theorem stageTransport_entire (s : TransportStage E) :
    AnalyticOnNhd ℂ (stageTransport s) Set.univ := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=s.duration)).exists_bound_of_continuousOn
    s.continuous_operator.continuousOn
  exact transport_entire _ s.continuous_operator s.duration (max M 0) (le_max_right _ _)
    (fun t ht => (hM t ht).trans (le_max_left _ _)) s.duration ⟨s.nonneg_duration,le_rfl⟩

theorem stageTransport_bijective (s : TransportStage E) (c : ℂ) :
    Function.Bijective (⇑(stageTransport s c)) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=s.duration)).exists_bound_of_continuousOn
    s.continuous_operator.continuousOn
  exact transport_bijective _ s.continuous_operator s.duration (max M 0)
    s.nonneg_duration (le_max_right _ _) (fun t ht => (hM t ht).trans (le_max_left _ _)) c

/-- Actual chronological product of time transports over all
smooth stages: later operators act on the left. -/
noncomputable def chainTransport : List (TransportStage E) → ℂ → E →L[ℂ] E
  | [], _ => 1
  | s::ss, c => chainTransport ss c * stageTransport s c

theorem chainTransport_entire (ss : List (TransportStage E)) :
    AnalyticOnNhd ℂ (chainTransport ss) Set.univ := by
  induction ss with
  | nil => exact analyticOnNhd_const
  | cons s ss ih =>
    exact ih.mul (stageTransport_entire s)

theorem chainTransport_bijective (ss : List (TransportStage E)) (c : ℂ) :
    Function.Bijective (⇑(chainTransport ss c)) := by
  induction ss with
  | nil => exact Function.bijective_id
  | cons s ss ih =>
    exact ih.comp (stageTransport_bijective s c)

/-- A vector follows all the smooth stages with matching endpoints.
This records actual derivatives and continuity, not assumed
transport equalities. -/
def FollowsStages (c : ℂ) : List (TransportStage E) → E → E → Prop
  | [], u, v => u=v
  | s::ss, u, v =>
    ∃ f : ℝ → E, ContinuousOn f (Icc 0 s.duration) ∧
      f 0=u ∧ (∀ t ∈ Ioo 0 s.duration, HasDerivAt f ((c • s.operator t) (f t)) t) ∧
        FollowsStages c ss (f s.duration) v

theorem followsStages_eq_transport (c : ℂ) (ss : List (TransportStage E)) (u v : E)
    (h : FollowsStages c ss u v) : v = chainTransport ss c u := by
  induction ss generalizing u v with
  | nil =>
    change u=v at h
    exact h.symm
  | cons s ss ih =>
    obtain ⟨f,hf,h0,hd,ht⟩ := h
    obtain ⟨M,hM⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=s.duration)).exists_bound_of_continuousOn
      s.continuous_operator.continuousOn
    have hstage := transport_vector_unique s.operator s.continuous_operator s.duration (max M 0)
      s.nonneg_duration (le_max_right _ _) (fun t ht => (hM t ht).trans (le_max_left _ _))
      c f hf hd (show s.duration ∈ Icc 0 s.duration from ⟨s.nonneg_duration,le_rfl⟩)
    change f s.duration = stageTransport s c (f 0) at hstage
    rw [h0] at hstage
    have he := ih (f s.duration) v ht
    rw [hstage] at he
    exact he

theorem chainTransport_analytic_vector (ss : List (TransportStage E))
    (f : ℂ → E) (S : Set ℂ) (hf : AnalyticOnNhd ℂ f S) :
    AnalyticOnNhd ℂ (fun c => chainTransport ss c (f c)) S := by
  intro c hc
  have hT := chainTransport_entire ss c (Set.mem_univ c)
  exact ((ContinuousLinearMap.apply ℂ E).analyticAt_bilinear (f c, chainTransport ss c)).comp₂
    (hf c hc) hT

/-- The same actual identity theorem applies to arbitrarily many
smooth stages. This also covers intermediate fixed-endpoint motions
and gluing at C1 corners. -/
theorem chainTransport_horizontal_continuation {J : Type*} [Fintype J]
    (ss : List (TransportStage (J → ℂ)))
    (initial endpoint : ℂ → J → ℂ)
    (hi : AnalyticOnNhd ℂ initial AVCheck.ActualHorizontalTransport.rightHalfPlane)
    (he : AnalyticOnNhd ℂ endpoint AVCheck.ActualHorizontalTransport.rightHalfPlane)
    (hreal : ∀ r : ℝ, 2<r → FollowsStages (r:ℂ) ss (initial (r:ℂ)) (endpoint (r:ℂ))) :
    EqOn endpoint (fun c => chainTransport ss c (initial c))
      AVCheck.ActualHorizontalTransport.rightHalfPlane := by
  have ht := chainTransport_analytic_vector ss initial _ hi
  intro c hc
  funext a
  let p : (J → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj a
  exact AVCheck.ActualHorizontalTransport.horizontal_transport_analytic_continuation
    (p.comp_analyticOnNhd he) (p.comp_analyticOnNhd ht)
    (fun r hr => congrArg p (followsStages_eq_transport (r:ℂ) ss
      (initial (r:ℂ)) (endpoint (r:ℂ)) (hreal r hr))) hc

/-- Construct a smooth transport stage from the concrete regular
radial puncture path. -/
noncomputable def makeRadialStage {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (L : ℝ) (hL : 0≤L) (x v : ℝ → I → ℂ) (Q : I → I → J → J → ℂ)
    (hx : ContinuousOn x (Icc 0 L)) (hv : ContinuousOn v (Icc 0 L))
    (hreg : ∀ t ∈ Icc 0 L, Function.Injective (x t)) :
    TransportStage (J → ℂ) where
  duration := L
  operator := radialPathOperator L x v Q
  nonneg_duration := hL
  continuous_operator := radialPathOperator_continuous L hL x v Q hx hv hreg

end Piecewise

end
end AVCheck.ActualTransportODE
