import AVCheck.ActualCanonicalTop

/-! Analytic continuation in the common exponent for the literal
canonical straight-ray periods. All bounds are consequences of the
actual canonical branch sheet, not a presumed analytic dependence. -/
namespace AVCheck.ActualCanonicalAnalytic
noncomputable section
set_option maxHeartbeats 0
open Set Filter MeasureTheory Complex
open scoped BigOperators Topology
open AVCheck.ActualPeriodBasis AVCheck.ActualPeriodBasisBridge
open AVCheck.ActualPeriods AVCheck.ActualPeriodIndependence AVCheck.ActualHorizontalTransport
open AVCheck.ActualPeriodContraction AVCheck.ActualPeriodDilation
open AVCheck.ActualSymmetricWeights AVCheck.ActualOccupancyCasimir

/-- The linear coefficient of the common exponent in every actual factor. -/
def parameterSlope {n L : ℕ} : RayFactor n L → ℝ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => 2
  | Sum.inr (Sum.inr _) => 0

def parameterShift {n L : ℕ} (label : Fin n → Fin (L+1)) : RayFactor n L → ℝ
  | Sum.inl p => -(if p.2=label p.1 then 1 else 0)
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr _) => 1

theorem factorExponent_affine {n L : ℕ} (label : Fin n → Fin (L+1)) (c : ℝ) (f : RayFactor n L) :
    factorExponent (fun _ => c) label c f = c*parameterSlope f + parameterShift label f := by
  rcases f with p|⟨p|i⟩ <;> simp [ActualPeriodBasis.factorExponent,parameterSlope,parameterShift,sub_eq_add_neg,mul_comm]

theorem parameterSlope_nonneg {n L : ℕ} (f : RayFactor n L) : 0 ≤ parameterSlope f := by
  rcases f with p|⟨p|i⟩ <;> norm_num [parameterSlope]

def parameterLog {n L : ℕ} {a : Fin L → ℂ} {b : Fin n → Fin L}
    (S : ActualRaySheet a b) (r : Fin L → ℝ) (t : Fin n → ℝ) : ℂ :=
  ∑ f : RayFactor n L, (parameterSlope f:ℂ) * S.logs r t f

def parameterAmplitude {n L : ℕ} {a : Fin L → ℂ} {b : Fin n → Fin L}
    (S : ActualRaySheet a b) (label : Fin n → Fin (L+1))
    (r : Fin L → ℝ) (t : Fin n → ℝ) : ℂ :=
  Complex.exp (∑ f : RayFactor n L, (parameterShift label f:ℂ) * S.logs r t f)

theorem actualRayKernel_parameter {n L : ℕ} {a : Fin L → ℂ} {b : Fin n → Fin L}
    (S : ActualRaySheet a b) (label : Fin n → Fin (L+1))
    (r : Fin L → ℝ) (t : Fin n → ℝ) (c : ℝ) :
    actualRayKernel S (fun _=>c) label c r t =
      weightedExp (parameterAmplitude S label r t) (parameterLog S r t) (c:ℂ) := by
  unfold actualRayKernel rayProductKernel weightedExp parameterAmplitude parameterLog
  rw [←Complex.exp_add]
  congr 1
  simp only [factorExponent_affine,Complex.ofReal_add,Complex.ofReal_mul,add_mul,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

theorem parameterLog_continuousOn {n L : ℕ} {a : Fin L → ℂ} {b : Fin n → Fin L}
    (S : ActualRaySheet a b) (r : Fin L → ℝ) (hr : r ∈ positiveRadii L) :
    ContinuousOn (parameterLog S r) (orderedRayChamber b) := by
  unfold parameterLog
  exact continuousOn_finset_sum _ (fun f _ => continuousOn_const.mul (S.variableContinuous r hr f))

theorem parameterAmplitude_continuousOn {n L : ℕ} {a : Fin L → ℂ} {b : Fin n → Fin L}
    (S : ActualRaySheet a b) (label : Fin n → Fin (L+1))
    (r : Fin L → ℝ) (hr : r ∈ positiveRadii L) :
    ContinuousOn (parameterAmplitude S label r) (orderedRayChamber b) := by
  unfold parameterAmplitude
  exact Complex.continuous_exp.comp_continuousOn
    (continuousOn_finset_sum _ (fun f _ => continuousOn_const.mul (S.variableContinuous r hr f)))

theorem canonical_log_im_bound {n L : ℕ} (a : Fin L → ℂ) (ha : ∀ i, ‖a i‖=1)
    (hinj : Function.Injective a) (b : Fin n→Fin L) (r : Fin L→ℝ) (t : Fin n→ℝ)
    (f : RayFactor n L) :
    |((canonicalRaySheet a ha hinj b).logs r t f).im| ≤ 2*Real.pi := by
  change |(Complex.log (factorRotation a b f) + Complex.log
    (factorDifference a b r t f / factorRotation a b f)).im| ≤ _
  rw [Complex.add_im]
  calc
    _ ≤ |(Complex.log (factorRotation a b f)).im| +
      |(Complex.log (factorDifference a b r t f / factorRotation a b f)).im| := abs_add_le _ _
    _ ≤ _ := by
      have h1 : |(Complex.log (factorRotation a b f)).im| ≤ Real.pi := by
        rw [Complex.log_im]
        exact abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩
      have h2 : |(Complex.log (factorDifference a b r t f / factorRotation a b f)).im| ≤ Real.pi := by
        rw [Complex.log_im]
        exact abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩
      linarith

/-- Uniform real upper bound and imaginary absolute bound on the
actual coefficient of c in the logarithmic expression. -/
theorem canonical_parameterLog_bounds {n L : ℕ} (a : Fin L→ℂ) (ha : ∀ i, ‖a i‖=1)
    (hinj : Function.Injective a) (b : Fin n→Fin L) (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (t : Fin n→ℝ) (ht : t∈orderedRayChamber b) :
    let B := 2*(1+∑ i,r i)
    let M := ∑ f : RayFactor n L, parameterSlope f
    (parameterLog (canonicalRaySheet a ha hinj b) r t).re ≤ M*max 0 (Real.log B) ∧
      |(parameterLog (canonicalRaySheet a ha hinj b) r t).im| ≤ M*(2*Real.pi) := by
  dsimp only
  let B := 2*(1+∑ i,r i)
  let S := canonicalRaySheet a ha hinj b
  have hB : 0 < B := by
    have H : 0 ≤ ∑ i,r i := Finset.sum_nonneg (fun i _ => (hr i).le)
    dsimp [B]; linarith
  have hR (f : RayFactor n L) : (S.logs r t f).re ≤ max 0 (Real.log B) := by
    rw [log_real_of_exp_eq (S.lift r hr t ht f)]
    have hn : 0 < ‖factorDifference a b r t f‖ := norm_pos_iff.mpr
      (S.lift r hr t ht f ▸ Complex.exp_ne_zero _)
    exact (Real.log_le_log hn (ray_factor_upper a ha hinj b r hr ht f)).trans (le_max_right _ _)
  have hI (f : RayFactor n L) : |(S.logs r t f).im| ≤ 2*Real.pi :=
    canonical_log_im_bound a ha hinj b r t f
  constructor
  · unfold parameterLog
    simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (hR f) (parameterSlope_nonneg f))
  · unfold parameterLog
    simp only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ f : RayFactor n L, |parameterSlope f*(S.logs r t f).im| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro f hf
        rw [abs_mul,abs_of_nonneg (parameterSlope_nonneg f)]
        exact mul_le_mul_of_nonneg_left (hI f) (parameterSlope_nonneg f)

def complexRayIntegral {n L : ℕ} {a : Fin L→ℂ} {b : Fin n→Fin L}
    (S : ActualRaySheet a b) (label : Fin n→Fin (L+1)) (r : Fin L→ℝ) (c : ℂ) : ℂ :=
  ∫ t in orderedRayChamber b, weightedExp (parameterAmplitude S label r t) (parameterLog S r t) c
    ∂(cubeMeasure n)

theorem complexRayIntegral_real {n L : ℕ} {a : Fin L→ℂ} {b : Fin n→Fin L}
    (S : ActualRaySheet a b) (label : Fin n→Fin (L+1)) (r : Fin L→ℝ) (c : ℝ) :
    complexRayIntegral S label r (c:ℂ) = actualRayIntegral S (fun _=>c) label c r := by
  unfold complexRayIntegral actualRayIntegral
  simp_rw [←actualRayKernel_parameter S label r _ c]

theorem canonical_complexRayIntegral_analytic {n L : ℕ} (a : Fin L→ℂ) (ha : ∀ i, ‖a i‖=1)
    (hinj : Function.Injective a) (b : Fin n→Fin L) (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (label : Fin n→Fin (L+1)) :
    AnalyticOnNhd ℂ (complexRayIntegral (canonicalRaySheet a ha hinj b) label r) rightHalfPlane := by
  let S := canonicalRaySheet a ha hinj b
  let B := 2*(1+∑ i,r i)
  let M := ∑ f : RayFactor n L, parameterSlope f
  let mu := (cubeMeasure n).restrict (orderedRayChamber b)
  have hM : 0 ≤ M := Finset.sum_nonneg (fun f _ => parameterSlope_nonneg f)
  have hU : 0 ≤ M*max 0 (Real.log B) := mul_nonneg hM (le_max_left _ _)
  have hV : 0 ≤ M*(2*Real.pi) := mul_nonneg hM (by positivity)
  apply weighted_integral_holomorphic mu (parameterAmplitude S label r) (parameterLog S r)
    ((parameterAmplitude_continuousOn S label r hr).aestronglyMeasurable (orderedRayChamber_open b).measurableSet)
    ((parameterLog_continuousOn S r hr).aestronglyMeasurable (orderedRayChamber_open b).measurableSet)
    (M*max 0 (Real.log B)) (M*(2*Real.pi)) hU hV
  · filter_upwards [ae_restrict_mem (μ:=cubeMeasure n) (orderedRayChamber_open b).measurableSet] with t ht
    exact canonical_parameterLog_bounds a ha hinj b r hr t ht
  · intro c hc
    simp_rw [←actualRayKernel_parameter S label r _ c]
    exact actualRayKernel_integrable S ha hinj (fun _=>c) (fun _=>hc) label hc hr

def complexAveragedIntegral {n L : ℕ} {a : Fin L→ℂ} {b : Fin n→Fin L}
    (S : ActualRaySheet a b) (label : Fin n→Fin (L+1)) (r : Fin L→ℝ) (c : ℂ) : ℂ :=
  ((n.factorial:ℂ)⁻¹)*∑ perm : Equiv.Perm (Fin n), complexRayIntegral S (label ∘ perm) r c

theorem complexAveragedIntegral_real {n L : ℕ} {a : Fin L→ℂ} {b : Fin n→Fin L}
    (S : ActualRaySheet a b) (label : Fin n→Fin (L+1)) (r : Fin L→ℝ) (c : ℝ) :
    complexAveragedIntegral S label r (c:ℂ) = averagedRayIntegral S (fun _=>c) label c r := by
  unfold complexAveragedIntegral averagedRayIntegral
  simp_rw [complexRayIntegral_real]

theorem canonical_complexAveragedIntegral_analytic {n L : ℕ} (a : Fin L→ℂ) (ha : ∀ i, ‖a i‖=1)
    (hinj : Function.Injective a) (b : Fin n→Fin L) (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (label : Fin n→Fin (L+1)) :
    AnalyticOnNhd ℂ (complexAveragedIntegral (canonicalRaySheet a ha hinj b) label r) rightHalfPlane := by
  intro c hc
  unfold complexAveragedIntegral
  exact analyticAt_const.mul (Finset.analyticAt_sum _ fun p _ =>
    canonical_complexRayIntegral_analytic a ha hinj b r hr (label ∘ p) c hc)

/-- A literal parameter-analytic column on the true occupancy coordinates. -/
def complexCanonicalColumn {L k : ℕ} (a : Fin L→ℂ) (ha : ∀ i, ‖a i‖=1)
    (hinj : Function.Injective a) (b : Fin (k+1)→Fin L) (r : Fin L→ℝ)
    (c : ℂ) : Occ (L+1) (k+1) → ℂ :=
  fun x => complexAveragedIntegral (canonicalRaySheet a ha hinj b) (representative x) r c

theorem complexCanonicalColumn_real {L k : ℕ} (a : Fin L→ℂ) (ha : ∀ i, ‖a i‖=1)
    (hinj : Function.Injective a) (b : Fin (k+1)→Fin L) (r : Fin L→ℝ)
    (hr : r∈positiveRadii L) {c : ℝ} (hc : 0<c) :
    complexCanonicalColumn a ha hinj b r (c:ℂ) =
      straightColumn c (rayEndpoints a r) b (canonicalStraightChart a ha hinj b r hr) := by
  unfold canonicalStraightChart
  rw [←actualColumn_eq_straightColumn (canonicalRaySheet a ha hinj b) ha hinj hc r hr]
  funext x
  exact complexAveragedIntegral_real _ _ _ _

theorem complexCanonicalColumn_row_analytic {L k : ℕ} (a : Fin L→ℂ) (ha : ∀ i, ‖a i‖=1)
    (hinj : Function.Injective a) (b : Fin (k+1)→Fin L) (r : Fin L→ℝ)
    (hr : r∈positiveRadii L) (x : Occ (L+1) (k+1)) :
    AnalyticOnNhd ℂ (fun c => complexCanonicalColumn a ha hinj b r c x) rightHalfPlane :=
  canonical_complexAveragedIntegral_analytic a ha hinj b r hr (representative x)

theorem canonicalColumn_contraction_analytic {L k : ℕ} (a : Fin L→ℂ) (ha : ∀ i, ‖a i‖=1)
    (hinj : Function.Injective a) (b : Fin (k+1)→Fin L) (r : Fin L→ℝ)
    (hr : r∈positiveRadii L) (x : Occ (L+1) k) :
    AnalyticOnNhd ℂ (fun c => contraction (complexCanonicalColumn a ha hinj b r c) x)
      rightHalfPlane := by
  intro c hc
  change AnalyticAt ℂ (fun c => ∑ i : Fin (L+1), ((x.val i:ℂ)+1) *
    complexCanonicalColumn a ha hinj b r c (raiseOcc x i)) c
  exact Finset.analyticAt_sum _ (fun i _ =>
    analyticAt_const.mul (complexCanonicalColumn_row_analytic a ha hinj b r hr (raiseOcc x i) c hc))

/-- Real c>2 zero-flux identities imply actual top membership on
the entire open complex right half-plane. -/
theorem canonicalColumn_complex_top_of_real_top {L k : ℕ} (a : Fin L→ℂ) (ha : ∀ i, ‖a i‖=1)
    (hinj : Function.Injective a) (b : Fin (k+1)→Fin L) (r : Fin L→ℝ)
    (hr : r∈positiveRadii L)
    (hReal : ∀ c : ℝ, 2<c → contraction
      (straightColumn c (rayEndpoints a r) b (canonicalStraightChart a ha hinj b r hr))=0)
    (c : ℂ) (hc : c ∈ rightHalfPlane) :
    contraction (complexCanonicalColumn a ha hinj b r c) = 0 := by
  funext x
  have H := horizontal_transport_analytic_continuation
    (canonicalColumn_contraction_analytic a ha hinj b r hr x)
    (show AnalyticOnNhd ℂ (fun _ : ℂ => (0:ℂ)) rightHalfPlane from fun _ _ => analyticAt_const)
    (fun t ht => by
      rw [complexCanonicalColumn_real a ha hinj b r hr (show 0<t by linarith),hReal t ht]
      rfl)
  exact H hc

theorem canonicalColumn_top_of_real_top {L k : ℕ} (a : Fin L→ℂ) (ha : ∀ i, ‖a i‖=1)
    (hinj : Function.Injective a) (b : Fin (k+1)→Fin L) (r : Fin L→ℝ)
    (hr : r∈positiveRadii L)
    (hReal : ∀ c : ℝ, 2<c → contraction
      (straightColumn c (rayEndpoints a r) b (canonicalStraightChart a ha hinj b r hr))=0)
    (c : ℝ) (hc : 0<c) :
    contraction (straightColumn c (rayEndpoints a r) b (canonicalStraightChart a ha hinj b r hr))=0 := by
  rw [←complexCanonicalColumn_real a ha hinj b r hr hc]
  exact canonicalColumn_complex_top_of_real_top a ha hinj b r hr hReal (c:ℂ) (by simpa [rightHalfPlane] using hc)


end
end AVCheck.ActualCanonicalAnalytic
