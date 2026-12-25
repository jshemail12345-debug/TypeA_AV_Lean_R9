import AVCheck.ActualTransportODE
import AVCheck.ActualCircle

/-!
# Actual moving period kernel and horizontal differential

The branch weight is made from the literal logarithms of all
puncture and ordered pair differences. We differentiate it on
smooth real paths, with arbitrary continuous logarithm sheets,
and combine the contour velocity and puncture exact differential
into a single coordinate primitive.
-/

namespace AVCheck.ActualMovingHorizontal

noncomputable section
open TypeAAV.Radial TypeAAV.ActualRadial TypeAAV.ActualCircle
open AVCheck.ActualPeriods AVCheck.ActualHorizontalTransport AVCheck.ActualTransportODE
open AVCheck.ActualContourTransport
open Complex MeasureTheory Filter Set
open scoped Topology Real BigOperators Interval
set_option maxHeartbeats 2000000

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- All unordered pairs, with the orientation y_b-y_a for a<b,
exactly as in the branch product of the paper. -/
def orderedPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1<p.2)

def punctureDiff (n : ℕ) (x : I → ℂ) (y : Fin n → ℂ) : Fin n → I → ℂ :=
  fun a j => y a-x j

def pairDiff (n : ℕ) (y : Fin n → ℂ) : Fin n × Fin n → ℂ :=
  fun p => y p.2-y p.1

/-- Dummy non-increasing pair slots are filled with the exact
logarithm 0 of 1, so the finite index coincides with PhiIndex. -/
def sheetLogs (n : ℕ) (logs : Fin n → I → ℂ) (pairLogs : Fin n × Fin n → ℂ) :
    PhiIndex (Fin n) I → ℂ
  | .inl (a,j) => logs a j
  | .inr p => if p.1<p.2 then pairLogs p else 0

theorem sheetLogs_exp (n : ℕ) (x : I → ℂ) (y : Fin n → ℂ)
    (logs : Fin n → I → ℂ) (pairLogs : Fin n × Fin n → ℂ)
    (hl : ∀ a j, Complex.exp (logs a j)=y a-x j)
    (hp : ∀ p ∈ orderedPairs n, Complex.exp (pairLogs p)=y p.2-y p.1) :
    ∀ p, Complex.exp (sheetLogs n logs pairLogs p)=phiArg x y p := by
  intro p
  rcases p with ⟨a,j⟩ | ⟨a,b⟩
  · exact hl a j
  · by_cases hab:a<b
    · simp [sheetLogs,phiArg,hab,hp (a,b) (by simp [orderedPairs,hab])]
    · simp [sheetLogs,phiArg,hab]

noncomputable def sheetWeight (n : ℕ) (c : ℝ) (L : PhiIndex (Fin n) I → ℂ) : ℂ :=
  ∏ p, Complex.exp (phiExponent (c:ℂ) p * L p)

noncomputable def sheetKernel (n : ℕ) (c : ℝ) (x : I → ℂ) (y : Fin n → ℂ)
    (L : PhiIndex (Fin n) I → ℂ) (l : Fin n → I) : ℂ :=
  sheetWeight n c L * kernel x y l

/-- Equality with the literal product-measure kernel of the period
integral, not a newly introduced analytic weight. -/
theorem sheetKernel_eq_periodKernel (n : ℕ) (c : ℝ) (x : I → ℂ) (y : Fin n → ℂ)
    (logs : Fin n → I → ℂ) (pairLogs : Fin n × Fin n → ℂ) (l : Fin n → I) :
    sheetKernel n c x y (sheetLogs n logs pairLogs) l =
    periodKernel (fun _ => c) l (punctureDiff n x y) logs c (orderedPairs n) pairLogs := by
  have hp : (∏ a : Fin n, ∏ b : Fin n, Complex.exp (2*(c:ℂ) *
      (if a<b then pairLogs (a,b) else 0))) =
      ∏ p ∈ orderedPairs n, Complex.exp (2*(c:ℂ)*pairLogs p) := by
    rw [← Fintype.prod_prod_type (fun p : Fin n × Fin n =>
      Complex.exp (2*(c:ℂ)*(if p.1<p.2 then pairLogs p else 0)))]
    unfold orderedPairs
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p hp
    by_cases h:p.1<p.2 <;> simp [h]
  rw [periodKernel_as_weightedExp]
  unfold sheetKernel sheetWeight weightedExp rationalPoleProduct kernel periodLogSum punctureDiff
  simp only [Fintype.prod_sum_type,Fintype.prod_prod_type,phiExponent,sheetLogs]
  rw [hp]
  simp_rw [← Complex.exp_sum,← Finset.mul_sum]
  rw [mul_add,Complex.exp_add]
  simp [P]
  ring

/-- Local version of the continuous-branch derivative. Only an
eventual logarithm identity near the interior time is required;
the branch may be undefined at the endpoints of the cell. -/
theorem continuous_branch_real_derivative_local (z L : ℝ → ℂ) (a : ℝ) (v : ℂ)
    (hL : ∀ᶠ t in 𝓝 a, Complex.exp (L t)=z t)
    (hc : ContinuousAt L a) (hz : HasDerivAt z v a) :
    HasDerivAt L (v/z a) a := by
  have hLa := hL.self_of_nhds
  have hza : z a ≠ 0 := hLa ▸ Complex.exp_ne_zero (L a)
  have hi : ContinuousAt (fun t => (L t-L a).im) a :=
    Complex.continuous_im.continuousAt.comp (hc.sub continuousAt_const)
  have Hrange : ∀ᶠ t in 𝓝 a, -Real.pi < (L t-L a).im ∧ (L t-L a).im < Real.pi := by
    have Hmem : (L a-L a).im ∈ Ioo (-Real.pi) Real.pi := by simp [Real.pi_pos]
    exact hi (isOpen_Ioo.mem_nhds Hmem)
  have Heq : L =ᶠ[𝓝 a] (fun t => nearLog (z a) (L a) (z t)) := by
    filter_upwards [Hrange,hL] with t ht hLt
    have H := Complex.log_exp ht.1 ht.2.le
    rw [Complex.exp_sub,hLt,hLa] at H
    rw [nearLog,H]
    ring
  have hslit : z a/z a ∈ Complex.slitPlane := by simp [hza]
  have HD := (nearLog_hasDerivAt (L:=L a) hza hslit).hasFDerivAt.restrictScalars ℝ
  have H : HasDerivAt (fun t => nearLog (z a) (L a) (z t)) (v/z a) a := by
    simpa [Function.comp_def,div_eq_mul_inv,mul_comm] using HD.comp_hasDerivAt a hz
  exact H.congr_of_eventuallyEq Heq

/-- Velocity of each actual difference under simultaneous motion
of punctures and integration points. -/
def phiVelocity (n : ℕ) (vx : I → ℂ) (vy : Fin n → ℂ) :
    PhiIndex (Fin n) I → ℂ
  | .inl (a,j) => vy a-vx j
  | .inr (a,b) => if a<b then vy b-vy a else 0

theorem phiVelocity_eq_slopes (n : ℕ) (vx : I → ℂ) (vy : Fin n → ℂ)
    (p : PhiIndex (Fin n) I) :
    phiVelocity n vx vy p =
      (∑ j, vx j * phiSlopeX j p) + ∑ a, vy a * phiSlopeY a p := by
  rcases p with ⟨a,j⟩ | ⟨a,b⟩
  · simp only [phiVelocity,phiSlopeX,phiSlopeY,mul_ite,mul_neg_one,mul_one,mul_zero,
      Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    ring
  · by_cases h:a<b
    · simp only [phiVelocity,phiSlopeX,phiSlopeY,h,if_true,mul_zero,Finset.sum_const_zero,
        zero_add,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,
        Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ]
    · simp [phiVelocity,phiSlopeX,phiSlopeY,h]

theorem phiArg_curve_hasDerivAt (n : ℕ) (x : ℝ → I → ℂ) (y : ℝ → Fin n → ℂ)
    (vx : I → ℂ) (vy : Fin n → ℂ) (tau : ℝ)
    (hx : ∀ j, HasDerivAt (fun t => x t j) (vx j) tau)
    (hy : ∀ a, HasDerivAt (fun t => y t a) (vy a) tau)
    (p : PhiIndex (Fin n) I) :
    HasDerivAt (fun t => phiArg (x t) (y t) p) (phiVelocity n vx vy p) tau := by
  rcases p with ⟨a,j⟩ | ⟨a,b⟩
  · exact (hy a).sub (hx j)
  · by_cases h:a<b
    · simpa [phiArg,phiVelocity,h] using (hy b).sub (hy a)
    · simpa [phiArg,phiVelocity,h] using hasDerivAt_const tau (1:ℂ)

theorem branchLog_motion (n : ℕ) (c : ℝ) (x : I → ℂ) (y : Fin n → ℂ)
    (vx : I → ℂ) (vy : Fin n → ℂ) :
    (∑ p, phiExponent (c:ℂ) p * phiVelocity n vx vy p / phiArg x y p) =
      (∑ j, vx j * (-(c:ℂ) * ∑ a, P (x j) (y a))) +
      ∑ a, vy a * ((c:ℂ)*(∑ j, P (x j) (y a)) + 2*(c:ℂ)*∑ b,(y a-y b)⁻¹) := by
  calc
    _ = ∑ p : PhiIndex (Fin n) I,
        (∑ j, vx j * (phiExponent (c:ℂ) p * phiSlopeX j p / phiArg x y p)) +
          ∑ p : PhiIndex (Fin n) I,
            ∑ a, vy a * (phiExponent (c:ℂ) p * phiSlopeY a p / phiArg x y p) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      rw [phiVelocity_eq_slopes,mul_add,add_div,Finset.mul_sum,Finset.mul_sum,
        Finset.sum_div,Finset.sum_div]
      congr 1
      · apply Finset.sum_congr rfl; intro j hj; ring
      · apply Finset.sum_congr rfl; intro a ha; ring
    _ = _ := by
      congr 1
      · rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum,phiLog_x]
      · rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum,phiLog_y]

noncomputable def xLogKernel (n : ℕ) (c : ℝ) (x : I → ℂ) (y : Fin n → ℂ)
    (l : Fin n → I) (j : I) : ℂ :=
  -(c:ℂ)*(∑ a, P (x j) (y a)) + ∑ a ∈ occurrences l j, P (x j) (y a)

noncomputable def yLogKernel (n : ℕ) (c : ℝ) (x : I → ℂ) (y : Fin n → ℂ)
    (l : Fin n → I) (a : Fin n) : ℂ :=
  (c:ℂ)*(∑ j, P (x j) (y a)) + 2*(c:ℂ)*(∑ b, (y a-y b)⁻¹) - P (x (l a)) (y a)

/-- Exact logarithmic derivative of the arbitrary-sheet weight along
an actual simultaneous puncture/integration-point motion. -/
theorem sheetWeight_curve_hasDerivAt (n : ℕ) (c : ℝ)
    (x : ℝ → I → ℂ) (y : ℝ → Fin n → ℂ) (L : ℝ → PhiIndex (Fin n) I → ℂ)
    (vx : I → ℂ) (vy : Fin n → ℂ) (tau : ℝ)
    (hx : ∀ j, HasDerivAt (fun t => x t j) (vx j) tau)
    (hy : ∀ a, HasDerivAt (fun t => y t a) (vy a) tau)
    (hL : ∀ p, ContinuousAt (fun t => L t p) tau)
    (hexp : ∀ p, ∀ᶠ t in 𝓝 tau, Complex.exp (L t p)=phiArg (x t) (y t) p) :
    HasDerivAt (fun t => sheetWeight n c (L t))
      (sheetWeight n c (L tau) * ((∑ j, vx j * (-(c:ℂ) * ∑ a, P (x tau j) (y tau a))) +
        ∑ a, vy a * ((c:ℂ)*(∑ j, P (x tau j) (y tau a)) +
          2*(c:ℂ)*∑ b,(y tau a-y tau b)⁻¹))) tau := by
  have hD : ∀ p, HasDerivAt (fun t => L t p)
      (phiVelocity n vx vy p / phiArg (x tau) (y tau) p) tau := fun p =>
    continuous_branch_real_derivative_local _ _ tau _ (hexp p) (hL p)
      (phiArg_curve_hasDerivAt n x y vx vy tau hx hy p)
  have h := hasDerivAt_product_log_real
    (fun p t => Complex.exp (phiExponent (c:ℂ) p * L t p))
    (fun p => phiExponent (c:ℂ) p * phiVelocity n vx vy p / phiArg (x tau) (y tau) p) tau (by
      intro p
      have hd := (Complex.hasDerivAt_exp (phiExponent (c:ℂ) p * L tau p)).hasFDerivAt.restrictScalars ℝ
      have h := hd.comp_hasDerivAt tau ((hD p).const_mul (phiExponent (c:ℂ) p))
      convert h using 1 <;> simp [mul_div_assoc,mul_comm] <;> ring)
  simpa only [sheetWeight,branchLog_motion] using h

theorem kernel_curve_hasDerivAt (n : ℕ)
    (x : ℝ → I → ℂ) (y : ℝ → Fin n → ℂ) (l : Fin n → I)
    (vx : I → ℂ) (vy : Fin n → ℂ) (tau : ℝ)
    (hx : ∀ j, HasDerivAt (fun t => x t j) (vx j) tau)
    (hy : ∀ a, HasDerivAt (fun t => y t a) (vy a) tau)
    (hxy : ∀ a j, y tau a ≠ x tau j) :
    HasDerivAt (fun t => kernel (x t) (y t) l)
      (kernel (x tau) (y tau) l * ∑ a, ((vx (l a)-vy a)*P (x tau (l a)) (y tau a))) tau := by
  unfold kernel
  apply hasDerivAt_product_log_real
  intro a
  have hh := (hy a).sub (hx (l a))
  have hi := (hasDerivAt_inv (sub_ne_zero.mpr (hxy a (l a)))).hasFDerivAt.restrictScalars ℝ
  have h := hi.comp_hasDerivAt tau hh
  unfold P
  convert h using 1
  change _ = (vy a-vx (l a)) * (-((y tau a-x tau (l a))^2)⁻¹)
  simp only [div_eq_mul_inv,← inv_pow]
  ring

theorem sheetKernel_curve_hasDerivAt (n : ℕ) (c : ℝ)
    (x : ℝ → I → ℂ) (y : ℝ → Fin n → ℂ) (L : ℝ → PhiIndex (Fin n) I → ℂ)
    (l : Fin n → I) (vx : I → ℂ) (vy : Fin n → ℂ) (tau : ℝ)
    (hx : ∀ j, HasDerivAt (fun t => x t j) (vx j) tau)
    (hy : ∀ a, HasDerivAt (fun t => y t a) (vy a) tau)
    (hxy : ∀ a j, y tau a ≠ x tau j)
    (hL : ∀ p, ContinuousAt (fun t => L t p) tau)
    (hexp : ∀ p, ∀ᶠ t in 𝓝 tau, Complex.exp (L t p)=phiArg (x t) (y t) p) :
    HasDerivAt (fun t => sheetKernel n c (x t) (y t) (L t) l)
      (sheetKernel n c (x tau) (y tau) (L tau) l *
        ((∑ j, vx j * xLogKernel n c (x tau) (y tau) l j) +
          ∑ a, vy a * yLogKernel n c (x tau) (y tau) l a)) tau := by
  have h := (sheetWeight_curve_hasDerivAt n c x y L vx vy tau hx hy hL hexp).mul
    (kernel_curve_hasDerivAt n x y l vx vy tau hx hy hxy)
  unfold sheetKernel
  have he : (∑ j, vx j * ∑ a ∈ occurrences l j, P (x tau j) (y tau a)) =
      ∑ a, vx (l a)*P (x tau (l a)) (y tau a) := by
    simp_rw [Finset.mul_sum,occurrences,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_eq_single (l a)]
    · simp
    · intro b hb hne
      simp [Ne.symm hne]
    · simp
  have hxsum : (∑ j, vx j*xLogKernel n c (x tau) (y tau) l j) =
      (∑ j, vx j*(-(c:ℂ)*∑ a, P (x tau j) (y tau a))) +
      ∑ a, vx (l a)*P (x tau (l a)) (y tau a) := by
    unfold xLogKernel
    simp_rw [mul_add,Finset.sum_add_distrib]
    rw [he]
  have hysum : (∑ a, vy a*yLogKernel n c (x tau) (y tau) l a) =
      (∑ a, vy a*((c:ℂ)*(∑ j,P (x tau j) (y tau a))+
        2*(c:ℂ)*∑ b,(y tau a-y tau b)⁻¹)) -
      ∑ a, vy a*P (x tau (l a)) (y tau a) := by
    unfold yLogKernel
    simp_rw [mul_sub,Finset.sum_sub_distrib]
  have hksum : (∑ a, (vx (l a)-vy a)*P (x tau (l a)) (y tau a)) =
      (∑ a, vx (l a)*P (x tau (l a)) (y tau a)) -
      ∑ a, vy a*P (x tau (l a)) (y tau a) := by
    simp_rw [sub_mul,Finset.sum_sub_distrib]
  convert h using 1
  rw [hxsum,hysum,hksum]
  ring

/-- The exact logarithmic differential behind the paper's radial
identity, valid for a literal kernel with arbitrary branch sheets. -/
theorem xyLogKernel_exact (n : ℕ) (c : ℝ) (x : I → ℂ) (y : Fin n → ℂ)
    (l : Fin n → I) (i : I) :
    xLogKernel n c x y l i + ∑ a ∈ occurrences l i, yLogKernel n c x y l a =
      (c:ℂ)*(singleLog x y l i + 2*pairLog y l i) := by
  unfold xLogKernel yLogKernel
  have he : (∑ a ∈ occurrences l i, P (x (l a)) (y a)) =
      ∑ a ∈ occurrences l i, P (x i) (y a) := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [(mem_occurrences l i a).mp ha]
  simp_rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [he]
  unfold singleLog pairLog
  rw [Finset.sum_add_distrib,Finset.sum_neg_distrib,← Finset.sum_filter]
  simp only [occurrences]
  ring

theorem xyLogKernel_contract (n : ℕ) (c : ℝ) (x : I → ℂ) (y : Fin n → ℂ)
    (l : Fin n → I) (vx : I → ℂ) :
    (∑ j, vx j * xLogKernel n c x y l j) +
      ∑ a, vx (l a) * yLogKernel n c x y l a =
      (c:ℂ)*∑ j, vx j * (singleLog x y l j + 2*pairLog y l j) := by
  have he : (∑ a, vx (l a) * yLogKernel n c x y l a) =
      ∑ j, vx j * ∑ a ∈ occurrences l j, yLogKernel n c x y l a := by
    rw [← sum_over_occurrences l (fun a => vx (l a) * yLogKernel n c x y l a)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [(mem_occurrences l j a).mp ha]
  rw [he,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← mul_add,xyLogKernel_exact]
  ring

section MovingCell

/-- A literal smooth piece of a moving ordered contour cell:
time-dependent punctures, real path parameters, curve tangents,
velocities and continuously transported logarithm sheets. -/
structure MovingCell (n : ℕ) (I : Type*) where
  x : ℝ → I → ℂ
  xVel : ℝ → I → ℂ
  y : Fin n → ℝ → ℝ → ℂ
  tan : Fin n → ℝ → ℝ → ℂ
  vel : Fin n → ℝ → ℝ → ℂ
  mixed : Fin n → ℝ → ℝ → ℂ
  logs : ℝ → (Fin n → ℝ) → Fin n → I → ℂ
  pairLogs : ℝ → (Fin n → ℝ) → Fin n × Fin n → ℂ

def MovingCell.values {n : ℕ} (C : MovingCell n I) (tau : ℝ) (t : Fin n → ℝ) : Fin n → ℂ :=
  fun a => C.y a tau (t a)

def MovingCell.sheets {n : ℕ} (C : MovingCell n I) (tau : ℝ) (t : Fin n → ℝ) :
    PhiIndex (Fin n) I → ℂ :=
  sheetLogs n (C.logs tau t) (C.pairLogs tau t)

/-- Local regularity assumptions are actual curve derivatives and
continuity of the logarithm sheets; the logarithm derivatives,
pointwise radial equation, and coordinate flux derivative are all
derived, not included among these input fields. -/
structure MovingCell.Regular {n : ℕ} (C : MovingCell n I) (tau : ℝ) (t : Fin n → ℝ) : Prop where
  xInjective : Function.Injective (C.x tau)
  yInjective : Function.Injective (C.values tau t)
  disjoint : ∀ a j, C.values tau t a ≠ C.x tau j
  xTime : ∀ j, HasDerivAt (fun s => C.x s j) (C.xVel tau j) tau
  yTime : ∀ a, HasDerivAt (fun s => C.y a s (t a)) (C.vel a tau (t a)) tau
  yParam : ∀ a, HasDerivAt (fun u => C.y a tau u) (C.tan a tau (t a)) (t a)
  tanTime : ∀ a, HasDerivAt (fun s => C.tan a s (t a)) (C.mixed a tau (t a)) tau
  velParam : ∀ a, HasDerivAt (fun u => C.vel a tau u) (C.mixed a tau (t a)) (t a)
  timeSheetCont : ∀ p, ContinuousAt (fun s => C.sheets s t p) tau
  timeSheetExp : ∀ p, ∀ᶠ s in 𝓝 tau, Complex.exp (C.sheets s t p) =
    phiArg (C.x s) (C.values s t) p
  coordSheetCont : ∀ a p, ContinuousAt (fun u => C.sheets tau (Function.update t a u) p) (t a)
  coordSheetExp : ∀ a p, ∀ᶠ u in 𝓝 (t a), Complex.exp (C.sheets tau (Function.update t a u) p) =
    phiArg (C.x tau) (C.values tau (Function.update t a u)) p

noncomputable def MovingCell.kernel {n : ℕ} (C : MovingCell n I) (c : ℝ)
    (l : Fin n → I) (tau : ℝ) (t : Fin n → ℝ) : ℂ :=
  sheetKernel n c (C.x tau) (C.values tau t) (C.sheets tau t) l

noncomputable def MovingCell.pulled {n : ℕ} (C : MovingCell n I) (c : ℝ)
    (l : Fin n → I) (tau : ℝ) (t : Fin n → ℝ) : ℂ :=
  C.kernel c l tau t * ∏ a, C.tan a tau (t a)

/-- The combined contour-velocity and puncture exact primitive.
The one missing tangent is replaced by actual relative velocity:
dy_a/dtau - dx_{label(a)}/dtau. This is why tangent jumps at corners
do not appear in the boundary primitive. -/
noncomputable def MovingCell.flux {n : ℕ} (C : MovingCell n I) (c : ℝ)
    (l : Fin n → I) (a : Fin n) (tau : ℝ) (t : Fin n → ℝ) : ℂ :=
  C.kernel c l tau t * (C.vel a tau (t a)-C.xVel tau (l a)) *
    ∏ b ∈ Finset.univ.erase a, C.tan b tau (t b)

noncomputable def MovingCell.fluxD {n : ℕ} (C : MovingCell n I) (c : ℝ)
    (l : Fin n → I) (a : Fin n) (tau : ℝ) (t : Fin n → ℝ) : ℂ :=
  C.kernel c l tau t *
    ((C.vel a tau (t a)-C.xVel tau (l a)) * C.tan a tau (t a) *
      yLogKernel n c (C.x tau) (C.values tau t) l a + C.mixed a tau (t a)) *
    ∏ b ∈ Finset.univ.erase a, C.tan b tau (t b)

theorem MovingCell.kernel_eq_periodKernel {n : ℕ} (C : MovingCell n I)
    (c : ℝ) (l : Fin n → I) (tau : ℝ) (t : Fin n → ℝ) :
    C.kernel c l tau t =
      periodKernel (fun _ => c) l (punctureDiff n (C.x tau) (C.values tau t))
        (C.logs tau t) c (orderedPairs n) (C.pairLogs tau t) :=
  sheetKernel_eq_periodKernel n c _ _ _ _ l

theorem MovingCell.kernel_time_hasDerivAt {n : ℕ} (C : MovingCell n I)
    (c : ℝ) (l : Fin n → I) (tau : ℝ) (t : Fin n → ℝ) (h : C.Regular tau t) :
    HasDerivAt (fun s => C.kernel c l s t)
      (C.kernel c l tau t *
        ((∑ j, C.xVel tau j * xLogKernel n c (C.x tau) (C.values tau t) l j) +
          ∑ a, C.vel a tau (t a) * yLogKernel n c (C.x tau) (C.values tau t) l a)) tau :=
  sheetKernel_curve_hasDerivAt n c C.x (fun s => C.values s t) (fun s => C.sheets s t)
    l (C.xVel tau) (fun a => C.vel a tau (t a)) tau h.xTime h.yTime h.disjoint
    h.timeSheetCont h.timeSheetExp

theorem MovingCell.kernel_coord_hasDerivAt {n : ℕ} (C : MovingCell n I)
    (c : ℝ) (l : Fin n → I) (a : Fin n) (tau : ℝ) (t : Fin n → ℝ) (h : C.Regular tau t) :
    HasDerivAt (fun u => C.kernel c l tau (Function.update t a u))
      (C.kernel c l tau t * (C.tan a tau (t a) *
        yLogKernel n c (C.x tau) (C.values tau t) l a)) (t a) := by
  have hY : ∀ b, HasDerivAt (fun u => C.values tau (Function.update t a u) b)
      (if b=a then C.tan a tau (t a) else 0) (t a) := by
    intro b
    by_cases hb:b=a
    · subst b
      simpa [MovingCell.values] using h.yParam a
    · simpa [MovingCell.values,hb] using hasDerivAt_const (t a) (C.y b tau (t b))
  have he : Function.update t a (t a) = t := by
    funext b; by_cases hb:b=a <;> simp [hb]
  have hK := sheetKernel_curve_hasDerivAt n c (fun _ => C.x tau)
    (fun u => C.values tau (Function.update t a u))
    (fun u => C.sheets tau (Function.update t a u)) l (fun _ => 0)
    (fun b => if b=a then C.tan a tau (t a) else 0) (t a)
    (fun j => hasDerivAt_const _ _) hY (by simpa [he] using h.disjoint)
    (h.coordSheetCont a) (h.coordSheetExp a)
  simp only [he,zero_mul,Finset.sum_const_zero,zero_add,ite_mul,Finset.sum_ite_eq',
    Finset.mem_univ,if_true] at hK
  exact hK

/-- Actual coordinate derivative of the relative-velocity primitive
with the same arbitrary continuous logarithm sheets. -/
theorem MovingCell.flux_hasDerivAt {n : ℕ} (C : MovingCell n I)
    (c : ℝ) (l : Fin n → I) (a : Fin n) (tau : ℝ) (t : Fin n → ℝ) (h : C.Regular tau t) :
    HasDerivAt (fun u => C.flux c l a tau (Function.update t a u))
      (C.fluxD c l a tau t) (t a) := by
  have hh := ((C.kernel_coord_hasDerivAt c l a tau t h).mul
    ((h.velParam a).sub_const (C.xVel tau (l a)))).mul_const
      (∏ b ∈ Finset.univ.erase a, C.tan b tau (t b))
  unfold MovingCell.flux MovingCell.fluxD
  convert hh using 1
  · funext u
    rw [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro b hb
    rw [Function.update_of_ne (Finset.mem_erase.mp hb).1]
  · have he : Function.update t a (t a) = t := by
      funext b; by_cases hb:b=a <;> simp [hb]
    rw [he]
    ring

/-- Actual time derivative of one unsymmetrized period integrand.
The exact puncture term and contour term are the derivatives of
the combined primitive, with no branch-phase or residue premise. -/
theorem MovingCell.pulled_hasDerivAt {n : ℕ} (C : MovingCell n I)
    (c : ℝ) (l : Fin n → I) (tau : ℝ) (t : Fin n → ℝ) (h : C.Regular tau t) :
    HasDerivAt (fun s => C.pulled c l s t)
      ((c:ℂ) * C.pulled c l tau t *
        (∑ j, C.xVel tau j *
          (singleLog (C.x tau) (C.values tau t) l j + 2*pairLog (C.values tau t) l j)) +
        ∑ a, C.fluxD c l a tau t) tau := by
  have htan : HasDerivAt (fun s => ∏ a, C.tan a s (t a))
      (∑ a, (∏ b ∈ Finset.univ.erase a, C.tan b tau (t b))*C.mixed a tau (t a)) tau := by
    simpa [smul_eq_mul] using HasDerivAt.finset_prod (u:=Finset.univ) (fun a _ => h.tanTime a)
  have hh := (C.kernel_time_hasDerivAt c l tau t h).mul htan
  unfold MovingCell.pulled MovingCell.fluxD
  let W := C.kernel c l tau t
  let J := ∏ a, C.tan a tau (t a)
  let J' := fun a => ∏ b ∈ Finset.univ.erase a, C.tan b tau (t b)
  let Y := yLogKernel n c (C.x tau) (C.values tau t) l
  let X := xLogKernel n c (C.x tau) (C.values tau t) l
  let v := fun a => C.vel a tau (t a)
  let vx := C.xVel tau
  let m := fun a => C.mixed a tau (t a)
  have hJ : ∀ a, J' a * C.tan a tau (t a) = J :=
    fun a => Finset.prod_erase_mul _ _ (Finset.mem_univ a)
  have hf : ∀ a, W * ((v a-vx (l a))*C.tan a tau (t a)*Y a + m a)*J' a =
      W*J*((v a-vx (l a))*Y a)+W*(J' a*m a) := by
    intro a
    rw [← hJ a]
    ring
  have hcontract := xyLogKernel_contract n c (C.x tau) (C.values tau t) l vx
  convert hh using 1
  change (c:ℂ)*(W*J)*(∑ j, vx j*(singleLog (C.x tau) (C.values tau t) l j+
      2*pairLog (C.values tau t) l j)) +
      ∑ a, W*((v a-vx (l a))*C.tan a tau (t a)*Y a+m a)*J' a =
      (W*((∑ j, vx j*X j)+∑ a,v a*Y a))*J + W*(∑ a,J' a*m a)
  rw [Finset.sum_congr rfl (fun a _ => hf a),Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  change (∑ j,vx j*X j)+(∑ a,vx (l a)*Y a) = _ at hcontract
  have hsource : (c:ℂ)*(W*J)*(∑ j, vx j*(singleLog (C.x tau) (C.values tau t) l j+
      2*pairLog (C.values tau t) l j)) = W*J*((∑ j,vx j*X j)+∑ a,vx (l a)*Y a) := by
    rw [hcontract]
    ring
  rw [hsource]
  simp_rw [sub_mul,Finset.sum_sub_distrib]
  ring

/-- Unnormalized finite permutation average, preserving the actual
label list and all its repeated entries. Division by the positive
cardinality of the permutation group can be performed afterward. -/
noncomputable def MovingCell.sumPulled {n : ℕ} (C : MovingCell n I)
    (c : ℝ) (l : Fin n → I) (tau : ℝ) (t : Fin n → ℝ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n), C.pulled c (l ∘ σ) tau t

noncomputable def MovingCell.sumFlux {n : ℕ} (C : MovingCell n I)
    (c : ℝ) (l : Fin n → I) (a : Fin n) (tau : ℝ) (t : Fin n → ℝ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n), C.flux c (l ∘ σ) a tau t

noncomputable def MovingCell.sumFluxD {n : ℕ} (C : MovingCell n I)
    (c : ℝ) (l : Fin n → I) (a : Fin n) (tau : ℝ) (t : Fin n → ℝ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n), C.fluxD c (l ∘ σ) a tau t

theorem MovingCell.sumFlux_hasDerivAt {n : ℕ} (C : MovingCell n I)
    (c : ℝ) (l : Fin n → I) (a : Fin n) (tau : ℝ) (t : Fin n → ℝ) (h : C.Regular tau t) :
    HasDerivAt (fun u => C.sumFlux c l a tau (Function.update t a u))
      (C.sumFluxD c l a tau t) (t a) :=
  HasDerivAt.sum (fun σ _ => C.flux_hasDerivAt c (l ∘ σ) a tau t h)

theorem MovingCell.sumPulled_eq_kernelSum {n : ℕ} (C : MovingCell n I)
    (c : ℝ) (l : Fin n → I) (tau : ℝ) (t : Fin n → ℝ) :
    C.sumPulled c l tau t =
      (sheetWeight n c (C.sheets tau t) * ∏ a, C.tan a tau (t a)) *
        kernelSum (C.x tau) (C.values tau t) l := by
  unfold MovingCell.sumPulled MovingCell.pulled MovingCell.kernel sheetKernel kernelSum permKernel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ hσ
  ring

end MovingCell

section Occupancy

open AVCheck.ActualHighCollision

theorem changedSum_eq_changedCoord {n d : ℕ} (x : Fin d → ℂ) (y : Fin n → ℂ)
    (l : Fin n → Fin d) (i j : Fin d) :
    changedSum x y l i j = kernelSum x y (changedCoord l i j) := by
  classical
  unfold changedSum changedCoord
  split <;> first | rfl | simp_all [relabel]

theorem occurrenceCount_eq_occurrences {n d : ℕ} (l : Fin n → Fin d) (i : Fin d) :
    occurrenceCount l i = (occurrences l i).card := rfl

theorem occupancyPairMatrix_action {n d : ℕ} (f : (Fin n → Fin d) → ℂ)
    (i j : Fin d) (l : Fin n → Fin d) :
    (∑ b, occupancyPairMatrix i j l b * f b) =
      ((occurrences l i).card:ℂ)*(1+((occurrences l j).card:ℂ)) *
        (f l - f (changedCoord l i j)) +
      ((occurrences l j).card:ℂ)*(1+((occurrences l i).card:ℂ)) *
        (f l - f (changedCoord l j i)) := by
  let A : ℂ := ((occurrences l i).card:ℂ)*(1+((occurrences l j).card:ℂ))
  let B : ℂ := ((occurrences l j).card:ℂ)*(1+((occurrences l i).card:ℂ))
  have H (p : Fin n → Fin d) : (∑ b, (if p=b then (1:ℂ) else 0)*f b)=f p := by
    simp [ite_mul]
  unfold occupancyPairMatrix
  simp only [occurrenceCount_eq_occurrences]
  change (∑ b, (A*((if l=b then 1 else 0)-(if changedCoord l i j=b then 1 else 0)) +
    B*((if l=b then 1 else 0)-(if changedCoord l j i=b then 1 else 0)))*f b) =
      A*(f l-f (changedCoord l i j))+B*(f l-f (changedCoord l j i))
  calc
    _ = ∑ b, (A*((if l=b then 1 else 0)*f b) -
        A*((if changedCoord l i j=b then 1 else 0)*f b) +
        B*((if l=b then 1 else 0)*f b) -
        B*((if changedCoord l j i=b then 1 else 0)*f b)) := by
      apply Finset.sum_congr rfl
      intro b hb
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,H]
      ring

/-- Exact finite permutation-averaged puncture source.
The occupancy action on the literal pulled period kernel is
obtained from the already verified rational partial-fraction
identity, with the same actual matrix as R5's radial path. -/
theorem MovingCell.sumPulled_radialSource {n d : ℕ} (C : MovingCell (n+1) (Fin d))
    (c : ℝ) (l : Fin (n+1) → Fin d) (tau : ℝ) (t : Fin (n+1) → ℝ)
    (h : C.Regular tau t) :
    (∑ σ : Equiv.Perm (Fin (n+1)), (c:ℂ)*C.pulled c (l ∘ σ) tau t *
      ∑ j, C.xVel tau j * (singleLog (C.x tau) (C.values tau t) (l ∘ σ) j +
        2*pairLog (C.values tau t) (l ∘ σ) j)) =
    punctureRadialPart C.x C.xVel occupancyPairMatrix (c:ℂ)
      (fun b s u => C.sumPulled c b s u) l tau t := by
  let x := C.x tau
  let y := C.values tau t
  let W := sheetWeight (n+1) c (C.sheets tau t)
  let J := ∏ a, C.tan a tau (t a)
  let vx := C.xVel tau
  have hsum : ∀ b : Fin (n+1) → Fin d, C.sumPulled c b tau t =
      (W*J)*kernelSum x y b := fun b => C.sumPulled_eq_kernelSum c b tau t
  have hterm : ∀ σ : Equiv.Perm (Fin (n+1)), C.pulled c (l ∘ σ) tau t =
      (W*J)*permKernel x y l σ := by
    intro σ
    unfold MovingCell.pulled MovingCell.kernel sheetKernel permKernel W J x y
    ring
  simp_rw [hterm]
  have hleft : (∑ σ : Equiv.Perm (Fin (n+1)), (c:ℂ)*(W*J)*permKernel x y l σ *
      ∑ j, vx j*(singleLog x y (l ∘ σ) j+2*pairLog y (l ∘ σ) j)) =
      (c:ℂ)*(W*J)*∑ j, vx j*completeLogSum x y l j := by
    unfold completeLogSum
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro σ hσ
    ring
  change (∑ σ : Equiv.Perm (Fin (n+1)), (c:ℂ)*((W*J)*permKernel x y l σ)*
      ∑ j, vx j*(singleLog x y (l ∘ σ) j+2*pairLog y (l ∘ σ) j)) = _
  simp_rw [← mul_assoc (c:ℂ) (W*J)]
  rw [hleft]
  unfold punctureRadialPart
  simp_rw [occupancyPairMatrix_action, hsum]
  have hid (i : Fin d) := completeLogSum_identity x y l i h.xInjective h.yInjective h.disjoint
  simp_rw [hid,changedSum_eq_changedCoord]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  change _ = _
  ring

/-- Full pointwise horizontal exact-differential identity for the
actual moving period integrand and the actual occupancy matrix.
The derivative of the finite permutation sum is not assumed. -/
theorem MovingCell.sumPulled_hasDerivAt {n d : ℕ} (C : MovingCell (n+1) (Fin d))
    (c : ℝ) (l : Fin (n+1) → Fin d) (tau : ℝ) (t : Fin (n+1) → ℝ)
    (h : C.Regular tau t) :
    HasDerivAt (fun s => C.sumPulled c l s t)
      (punctureRadialPart C.x C.xVel occupancyPairMatrix (c:ℂ)
        (fun b s u => C.sumPulled c b s u) l tau t + ∑ a, C.sumFluxD c l a tau t) tau := by
  have hd := HasDerivAt.sum (u:=Finset.univ) (fun σ : Equiv.Perm (Fin (n+1)) => fun _ =>
      C.pulled_hasDerivAt c (l ∘ σ) tau t h)
  apply hd.congr_deriv
  rw [Finset.sum_add_distrib, MovingCell.sumPulled_radialSource C c l tau t h, Finset.sum_comm]
  rfl

end Occupancy

section UniformAndBoundary

/-- Pointwise branch identities extracted from local curve data. -/
theorem MovingCell.Regular.puncture_exp {n : ℕ} {C : MovingCell n I}
    {tau : ℝ} {t : Fin n → ℝ} (h : C.Regular tau t) (a : Fin n) (j : I) :
    Complex.exp (C.logs tau t a j) = punctureDiff n (C.x tau) (C.values tau t) a j := by
  exact (h.timeSheetExp (.inl (a,j))).self_of_nhds

theorem MovingCell.Regular.pair_exp {n : ℕ} {C : MovingCell n I}
    {tau : ℝ} {t : Fin n → ℝ} (h : C.Regular tau t)
    (p : Fin n × Fin n) (hp : p∈orderedPairs n) :
    Complex.exp (C.pairLogs tau t p) = pairDiff n (C.values tau t) p := by
  have hh : p.1<p.2 := (Finset.mem_filter.mp hp).2
  simpa [MovingCell.sheets,sheetLogs,phiArg,pairDiff,hh] using
    (h.timeSheetExp (.inr p)).self_of_nhds

abbrev CellFactor (I : Type*) (n : ℕ) := PeriodFactorIndex I n (orderedPairs n)

noncomputable def cellKernelBound (n : ℕ) (I : Type*) [Fintype I] (c B : ℝ) : ℝ :=
  (B^(2*c))^(Fintype.card (CellFactor I n))

theorem factorExponent_le_double {n : ℕ} (l : Fin n → I) (c : ℝ) (hc : 2<c)
    (p : CellFactor I n) : factorExponent l c p ≤ 2*c := by
  cases p with
  | inl p => rcases p with ⟨a,j⟩; simp [factorExponent,punctureExponent]; split <;> linarith
  | inr p => simp [factorExponent]

/-- Uniform bound for each power factor, valid on all logarithm
sheets. The same bound works even after division by its associated
difference, because every exponent is >1 when c>2. -/
theorem branch_factor_bounds {g c B : ℝ} {z L : ℂ}
    (hc : 2<c) (hg : 1<g) (hg' : g≤2*c) (hB : 1≤B)
    (hL : Complex.exp L=z) (hz : ‖z‖≤B) :
    ‖Complex.exp ((g:ℂ)*L)‖ ≤ B^(2*c) ∧
      ‖Complex.exp ((g:ℂ)*L)/z‖ ≤ B^(2*c) := by
  have hzne : z≠0 := hL ▸ Complex.exp_ne_zero L
  have hzn : ‖z‖≠0 := norm_ne_zero_iff.mpr hzne
  constructor
  · rw [branch_power_norm _ _ hL]
    exact (Real.rpow_le_rpow (norm_nonneg _) hz (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le hB hg')
  · rw [norm_div,branch_power_norm _ _ hL,← Real.rpow_sub_one hzn g]
    exact (Real.rpow_le_rpow (norm_nonneg _) hz (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le hB (by linarith))

theorem MovingCell.kernel_factor_product {n : ℕ} (C : MovingCell n I)
    (c : ℝ) (l : Fin n → I) (tau : ℝ) (t : Fin n → ℝ) (h : C.Regular tau t) :
    C.kernel c l tau t =
      ∏ p : CellFactor I n, Complex.exp ((factorExponent l c p:ℂ)*
        factorDistance (C.logs tau t) (C.pairLogs tau t) p) := by
  rw [MovingCell.kernel_eq_periodKernel,periodKernel_as_factor_exp_product]
  exact h.puncture_exp

theorem MovingCell.factor_exp_bounds {n : ℕ} (C : MovingCell n I)
    (c B : ℝ) (hc : 2<c) (hB : 1≤B)
    (l : Fin n → I) (tau : ℝ) (t : Fin n → ℝ) (h : C.Regular tau t)
    (hb : ∀ p : CellFactor I n, ‖factorDistance (punctureDiff n (C.x tau) (C.values tau t))
       (pairDiff n (C.values tau t)) p‖≤B)
    (p : CellFactor I n) :
    let F := Complex.exp ((factorExponent l c p:ℂ)*factorDistance (C.logs tau t) (C.pairLogs tau t) p)
    let z := factorDistance (punctureDiff n (C.x tau) (C.values tau t))
      (pairDiff n (C.values tau t)) p
    ‖F‖≤B^(2*c) ∧ ‖F/z‖≤B^(2*c) := by
  have he : Complex.exp (factorDistance (C.logs tau t) (C.pairLogs tau t) p) =
    factorDistance (punctureDiff n (C.x tau) (C.values tau t))
      (pairDiff n (C.values tau t)) p := by
    rcases p with ⟨a,j⟩ | ⟨p,hp⟩
    · exact h.puncture_exp a j
    · exact h.pair_exp p hp
  exact branch_factor_bounds hc (factorExponent_gt_one l hc p)
    (factorExponent_le_double l c hc p) hB he (hb p)

theorem MovingCell.kernel_norm_bound {n : ℕ} (C : MovingCell n I)
    (c B : ℝ) (hc : 2<c) (hB : 1≤B)
    (l : Fin n → I) (tau : ℝ) (t : Fin n → ℝ) (h : C.Regular tau t)
    (hb : ∀ p : CellFactor I n, ‖factorDistance (punctureDiff n (C.x tau) (C.values tau t))
       (pairDiff n (C.values tau t)) p‖≤B) :
    ‖C.kernel c l tau t‖ ≤ cellKernelBound n I c B := by
  rw [C.kernel_factor_product c l tau t h,norm_prod]
  calc
    _ ≤ ∏ _p : CellFactor I n, B^(2*c) := Finset.prod_le_prod (fun p _ => norm_nonneg _)
      (fun p _ => (C.factor_exp_bounds c B hc hB l tau t h hb p).1)
    _ = _ := by simp [cellKernelBound]

theorem MovingCell.kernel_div_factor_bound {n : ℕ} (C : MovingCell n I)
    (c B : ℝ) (hc : 2<c) (hB : 1≤B)
    (l : Fin n → I) (tau : ℝ) (t : Fin n → ℝ) (h : C.Regular tau t)
    (hb : ∀ p : CellFactor I n, ‖factorDistance (punctureDiff n (C.x tau) (C.values tau t))
       (pairDiff n (C.values tau t)) p‖≤B)
    (p : CellFactor I n) :
    ‖C.kernel c l tau t / factorDistance (punctureDiff n (C.x tau) (C.values tau t))
       (pairDiff n (C.values tau t)) p‖ ≤ cellKernelBound n I c B := by
  let F := fun p : CellFactor I n => Complex.exp ((factorExponent l c p:ℂ)*
        factorDistance (C.logs tau t) (C.pairLogs tau t) p)
  let z := factorDistance (punctureDiff n (C.x tau) (C.values tau t))
      (pairDiff n (C.values tau t)) p
  rw [C.kernel_factor_product c l tau t h]
  change ‖(∏ q,F q)/z‖ ≤ _
  rw [← Finset.prod_erase_mul Finset.univ F (Finset.mem_univ p),mul_div_assoc,norm_mul,norm_prod]
  calc
    _ ≤ (∏ q ∈ Finset.univ.erase p, B^(2*c)) * B^(2*c) := by
      apply mul_le_mul
      · apply Finset.prod_le_prod (fun q _ => norm_nonneg _)
        intro q _
        exact (C.factor_exp_bounds c B hc hB l tau t h hb q).1
      · exact (C.factor_exp_bounds c B hc hB l tau t h hb p).2
      · exact norm_nonneg _
      · exact Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (by linarith) _)
    _ = _ := by
      rw [Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ p)]
      simp [cellKernelBound]

theorem MovingCell.kernel_mul_P_bound {n : ℕ} (C : MovingCell n I)
    (c B : ℝ) (hc : 2<c) (hB : 1≤B)
    (l : Fin n → I) (tau : ℝ) (t : Fin n → ℝ) (h : C.Regular tau t)
    (hb : ∀ p : CellFactor I n, ‖factorDistance (punctureDiff n (C.x tau) (C.values tau t))
       (pairDiff n (C.values tau t)) p‖≤B)
    (a : Fin n) (j : I) :
    ‖C.kernel c l tau t * P (C.x tau j) (C.values tau t a)‖ ≤ cellKernelBound n I c B := by
  exact C.kernel_div_factor_bound c B hc hB l tau t h hb (.inl (a,j))

theorem MovingCell.kernel_mul_pair_bound {n : ℕ} (C : MovingCell n I)
    (c B : ℝ) (hc : 2<c) (hB : 1≤B)
    (l : Fin n → I) (tau : ℝ) (t : Fin n → ℝ) (h : C.Regular tau t)
    (hb : ∀ p : CellFactor I n, ‖factorDistance (punctureDiff n (C.x tau) (C.values tau t))
       (pairDiff n (C.values tau t)) p‖≤B)
    (a b : Fin n) :
    ‖C.kernel c l tau t * (C.values tau t a-C.values tau t b)⁻¹‖ ≤ cellKernelBound n I c B := by
  rcases lt_trichotomy a b with hab | hab | hab
  · have hh := C.kernel_div_factor_bound c B hc hB l tau t h hb
      (.inr ⟨(a,b),by simp [orderedPairs,hab]⟩)
    change ‖C.kernel c l tau t / (C.values tau t b-C.values tau t a)‖ ≤ _ at hh
    simpa [norm_mul,norm_inv,norm_div,norm_sub_rev] using hh
  · subst b
    simp [cellKernelBound,Real.rpow_nonneg (by linarith : 0≤B)]
  · exact C.kernel_div_factor_bound c B hc hB l tau t h hb
      (.inr ⟨(b,a),by simp [orderedPairs,hab]⟩)

/-- Bound of the complete actual y-log product; the singular factors
are absorbed by the exact existing kernel, not by a lower distance
bound. -/
theorem MovingCell.kernel_mul_yLog_bound {n : ℕ} (C : MovingCell n I)
    (c B : ℝ) (hc : 2<c) (hB : 1≤B)
    (l : Fin n → I) (tau : ℝ) (t : Fin n → ℝ) (h : C.Regular tau t)
    (hb : ∀ p : CellFactor I n, ‖factorDistance (punctureDiff n (C.x tau) (C.values tau t))
       (pairDiff n (C.values tau t)) p‖≤B) (a : Fin n) :
    ‖C.kernel c l tau t * yLogKernel n c (C.x tau) (C.values tau t) l a‖ ≤
      (c*(Fintype.card I:ℝ)+2*c*(n:ℝ)+1)*cellKernelBound n I c B := by
  let K := C.kernel c l tau t
  let M := cellKernelBound n I c B
  have h1 : ‖(∑ j, K * P (C.x tau j) (C.values tau t a))‖ ≤ (Fintype.card I:ℝ)*M := by
    calc
      _ ≤ ∑ j, ‖K * P (C.x tau j) (C.values tau t a)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : I, M := Finset.sum_le_sum (fun j _ => C.kernel_mul_P_bound c B hc hB l tau t h hb a j)
      _ = _ := by simp [nsmul_eq_mul]
  have h2 : ‖(∑ b, K * (C.values tau t a-C.values tau t b)⁻¹)‖ ≤ (n:ℝ)*M := by
    calc
      _ ≤ ∑ b, ‖K*(C.values tau t a-C.values tau t b)⁻¹‖ := norm_sum_le _ _
      _ ≤ ∑ _b : Fin n, M := Finset.sum_le_sum (fun b _ => C.kernel_mul_pair_bound c B hc hB l tau t h hb a b)
      _ = _ := by simp [nsmul_eq_mul]
  have h3 := C.kernel_mul_P_bound c B hc hB l tau t h hb a (l a)
  have he : K*yLogKernel n c (C.x tau) (C.values tau t) l a =
      (c:ℂ)*(∑ j, K*P (C.x tau j) (C.values tau t a)) +
      2*(c:ℂ)*(∑ b, K*(C.values tau t a-C.values tau t b)⁻¹) -
      K*P (C.x tau (l a)) (C.values tau t a) := by
    unfold yLogKernel
    rw [← Finset.mul_sum,← Finset.mul_sum]
    ring
  rw [he]
  calc
    _ ≤ ‖(c:ℂ)*(∑ j, K*P (C.x tau j) (C.values tau t a)) +
      2*(c:ℂ)*(∑ b, K*(C.values tau t a-C.values tau t b)⁻¹)‖ +
      ‖K*P (C.x tau (l a)) (C.values tau t a)‖ := norm_sub_le _ _
    _ ≤ ‖(c:ℂ)*(∑ j, K*P (C.x tau j) (C.values tau t a))‖ +
      ‖2*(c:ℂ)*(∑ b, K*(C.values tau t a-C.values tau t b)⁻¹)‖ +
      ‖K*P (C.x tau (l a)) (C.values tau t a)‖ :=
        add_le_add_right (norm_add_le _ _) _
    _ ≤ c*((Fintype.card I:ℝ)*M)+2*c*((n:ℝ)*M)+M := by
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<c)]
      norm_num
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith))
        (mul_le_mul_of_nonneg_left h2 (by positivity))) (by simpa [K,M,norm_mul] using h3)
    _ = _ := by unfold M; ring

/-- Any vanishing puncture/pair factor forces the entire sheet kernel
to vanish, with no assumed limit of the remaining logarithm sheets.
The stronger absorbed inverse bound above handles c>2 uniformly. -/
theorem MovingCell.kernel_factor_tendsto_zero {n : ℕ} {α : Type*} {f : Filter α}
    (C : MovingCell n I) (c B : ℝ) (hc : 2<c) (hB : 1≤B)
    (l : Fin n → I) (tau : α → ℝ) (t : α → Fin n → ℝ)
    (hreg : ∀ᶠ u in f, C.Regular (tau u) (t u))
    (hb : ∀ᶠ u in f, ∀ p : CellFactor I n,
      ‖factorDistance (punctureDiff n (C.x (tau u)) (C.values (tau u) (t u)))
        (pairDiff n (C.values (tau u) (t u))) p‖≤B)
    (p : CellFactor I n)
    (hzero : Tendsto (fun u => factorDistance (punctureDiff n (C.x (tau u)) (C.values (tau u) (t u)))
      (pairDiff n (C.values (tau u) (t u))) p) f (𝓝 0)) :
    Tendsto (fun u => C.kernel c l (tau u) (t u)) f (𝓝 0) := by
  let z := fun u => factorDistance (punctureDiff n (C.x (tau u)) (C.values (tau u) (t u)))
      (pairDiff n (C.values (tau u) (t u))) p
  let M := cellKernelBound n I c B
  have hbound : ∀ᶠ u in f, ‖C.kernel c l (tau u) (t u)‖ ≤ M*‖z u‖ := by
    filter_upwards [hreg,hb] with u hr hb'
    have hz : z u≠0 := by
      rcases p with ⟨a,j⟩ | ⟨p,hp⟩
      · exact sub_ne_zero.mpr (hr.disjoint a j)
      · have hh : p.1<p.2 := (Finset.mem_filter.mp hp).2
        exact sub_ne_zero.mpr (hr.yInjective.ne (ne_of_gt hh))
    have hh := C.kernel_div_factor_bound c B hc hB l (tau u) (t u) hr hb' p
    change ‖C.kernel c l (tau u) (t u)/z u‖≤M at hh
    rw [norm_div] at hh
    exact (div_le_iff₀ (norm_pos_iff.mpr hz)).mp hh
  have hlim : Tendsto (fun u => M*‖z u‖) f (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=M)).mul hzero.norm
  exact squeeze_zero_norm' hbound hlim

/-- Genuine puncture/collision boundary limit, for the actual
combined primitive with bounded relative velocity and the
remaining tangents. No zero trace is postulated. -/
theorem MovingCell.flux_factor_tendsto_zero {n : ℕ} {α : Type*} {f : Filter α}
    (C : MovingCell n I) (c B V : ℝ) (hc : 2<c) (hB : 1≤B)
    (l : Fin n → I) (a : Fin n) (tau : α → ℝ) (t : α → Fin n → ℝ)
    (hreg : ∀ᶠ u in f, C.Regular (tau u) (t u))
    (hb : ∀ᶠ u in f, ∀ p : CellFactor I n,
      ‖factorDistance (punctureDiff n (C.x (tau u)) (C.values (tau u) (t u)))
        (pairDiff n (C.values (tau u) (t u))) p‖≤B)
    (hv : ∀ᶠ u in f, ‖(C.vel a (tau u) (t u a)-C.xVel (tau u) (l a)) *
        ∏ b ∈ Finset.univ.erase a, C.tan b (tau u) (t u b)‖≤V)
    (p : CellFactor I n)
    (hzero : Tendsto (fun u => factorDistance (punctureDiff n (C.x (tau u)) (C.values (tau u) (t u)))
      (pairDiff n (C.values (tau u) (t u))) p) f (𝓝 0)) :
    Tendsto (fun u => C.flux c l a (tau u) (t u)) f (𝓝 0) := by
  have hk := C.kernel_factor_tendsto_zero c B hc hB l tau t hreg hb p hzero
  have hbound : ∀ᶠ u in f, ‖C.flux c l a (tau u) (t u)‖ ≤ V*‖C.kernel c l (tau u) (t u)‖ := by
    filter_upwards [hv] with u hv'
    rw [MovingCell.flux,mul_assoc,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right hv' (norm_nonneg _)
  have hlim : Tendsto (fun u => V*‖C.kernel c l (tau u) (t u)‖) f (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=V)).mul hk.norm
  exact squeeze_zero_norm' hbound hlim

/-- Genuine vanishing traces persist after averaging over all
permutations of the rational-kernel labels. -/
theorem MovingCell.sumFlux_factor_tendsto_zero {n : ℕ} {α : Type*} {f : Filter α}
    (C : MovingCell n I) (c B V : ℝ) (hc : 2<c) (hB : 1≤B)
    (l : Fin n → I) (a : Fin n) (tau : α → ℝ) (t : α → Fin n → ℝ)
    (hreg : ∀ᶠ u in f, C.Regular (tau u) (t u))
    (hb : ∀ᶠ u in f, ∀ p : CellFactor I n,
      ‖factorDistance (punctureDiff n (C.x (tau u)) (C.values (tau u) (t u)))
        (pairDiff n (C.values (tau u) (t u))) p‖≤B)
    (hv : ∀ σ : Equiv.Perm (Fin n), ∀ᶠ u in f,
      ‖(C.vel a (tau u) (t u a)-C.xVel (tau u) ((l ∘ σ) a)) *
        ∏ b ∈ Finset.univ.erase a, C.tan b (tau u) (t u b)‖≤V)
    (p : CellFactor I n)
    (hzero : Tendsto (fun u => factorDistance (punctureDiff n (C.x (tau u)) (C.values (tau u) (t u)))
      (pairDiff n (C.values (tau u) (t u))) p) f (𝓝 0)) :
    Tendsto (fun u => C.sumFlux c l a (tau u) (t u)) f (𝓝 0) := by
  simpa [MovingCell.sumFlux] using tendsto_finset_sum (Finset.univ : Finset (Equiv.Perm (Fin n)))
    (fun σ _ => C.flux_factor_tendsto_zero c B V hc hB (l ∘ σ) a tau t hreg hb (hv σ) p hzero)

/-- At a regular shared corner the primitive is unchanged if the
physical positions, branch sheets, puncture and contour velocities,
and all OTHER coordinate tangents agree. No matching of the moving
coordinate's own tangent is required. -/
theorem MovingCell.sumFlux_corner_congr {n : ℕ} (C D : MovingCell n I)
    (c : ℝ) (l : Fin n → I) (a : Fin n) (tau s : ℝ) (t u : Fin n → ℝ)
    (hx : C.x tau=D.x s) (hy : C.values tau t=D.values s u)
    (hsheet : C.sheets tau t=D.sheets s u)
    (hxv : C.xVel tau=D.xVel s)
    (hv : C.vel a tau (t a)=D.vel a s (u a))
    (htan : ∀ b≠a, C.tan b tau (t b)=D.tan b s (u b)) :
    C.sumFlux c l a tau t = D.sumFlux c l a s u := by
  unfold MovingCell.sumFlux
  apply Finset.sum_congr rfl
  intro σ hσ
  unfold MovingCell.flux MovingCell.kernel
  rw [hx,hy,hsheet,hxv,hv]
  congr 1
  apply Finset.prod_congr rfl
  intro b hb
  exact htan b (Finset.mem_erase.mp hb).1

/-- Uniform bounds for the actual pulled product and relative
velocity flux derivative. V bounds the puncture velocity,
path velocity, tangent, and mixed derivative. -/
structure MovingCell.AtBounds {n : ℕ} (C : MovingCell n I) (B V : ℝ)
    (tau : ℝ) (t : Fin n → ℝ) : Prop where
  dist : ∀ p : CellFactor I n,
    ‖factorDistance (punctureDiff n (C.x tau) (C.values tau t))
      (pairDiff n (C.values tau t)) p‖≤B
  xVel : ∀ j, ‖C.xVel tau j‖≤V
  vel : ∀ a, ‖C.vel a tau (t a)‖≤V
  tan : ∀ a, ‖C.tan a tau (t a)‖≤V
  mixed : ∀ a, ‖C.mixed a tau (t a)‖≤V

noncomputable def pulledBound (n : ℕ) (I : Type*) [Fintype I] (c B V : ℝ) : ℝ :=
  cellKernelBound n I c B * V^n

noncomputable def fluxDBound (n : ℕ) (I : Type*) [Fintype I] (c B V : ℝ) (a : Fin n) : ℝ :=
  ((2*V*V)*((c*(Fintype.card I:ℝ)+2*c*(n:ℝ)+1)*cellKernelBound n I c B) +
    cellKernelBound n I c B*V) * ∏ b ∈ Finset.univ.erase a, V

theorem MovingCell.pulled_norm_bound {n : ℕ} (C : MovingCell n I) (c B V : ℝ)
    (hc : 2<c) (hB : 1≤B) (hV : 0≤V) (l : Fin n → I) (tau : ℝ) (t : Fin n → ℝ)
    (h : C.Regular tau t) (hb : C.AtBounds B V tau t) :
    ‖C.pulled c l tau t‖≤pulledBound n I c B V := by
  unfold MovingCell.pulled pulledBound
  rw [norm_mul,norm_prod]
  apply mul_le_mul (C.kernel_norm_bound c B hc hB l tau t h hb.dist) _
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
    (by unfold cellKernelBound; positivity)
  calc
    _ ≤ ∏ _a : Fin n, V := Finset.prod_le_prod (fun a _ => norm_nonneg _) (fun a _ => hb.tan a)
    _ = _ := by simp

theorem MovingCell.fluxD_norm_bound {n : ℕ} (C : MovingCell n I) (c B V : ℝ)
    (hc : 2<c) (hB : 1≤B) (hV : 0≤V) (l : Fin n → I) (a : Fin n)
    (tau : ℝ) (t : Fin n → ℝ) (h : C.Regular tau t) (hb : C.AtBounds B V tau t) :
    ‖C.fluxD c l a tau t‖≤fluxDBound n I c B V a := by
  let K := C.kernel c l tau t
  let r := C.vel a tau (t a)-C.xVel tau (l a)
  let T := C.tan a tau (t a)
  let Y := yLogKernel n c (C.x tau) (C.values tau t) l a
  let m := C.mixed a tau (t a)
  let Q := ∏ b ∈ Finset.univ.erase a, C.tan b tau (t b)
  have hrel : ‖r‖ ≤ 2*V := by
    exact (norm_sub_le _ _).trans (by linarith [hb.vel a,hb.xVel (l a)])
  have hKY := C.kernel_mul_yLog_bound c B hc hB l tau t h hb.dist a
  have hK := C.kernel_norm_bound c B hc hB l tau t h hb.dist
  have he : C.fluxD c l a tau t = (r*T*(K*Y)+K*m)*Q := by
    unfold MovingCell.fluxD r T K Y m Q
    ring
  rw [he,norm_mul]
  unfold fluxDBound
  apply mul_le_mul _ _ (norm_nonneg _) _
  · calc
      _ ≤ ‖r*T*(K*Y)‖+‖K*m‖ := norm_add_le _ _
      _ = ‖r‖*‖T‖*‖K*Y‖+‖K‖*‖m‖ := by rw [norm_mul (r*T) (K*Y),norm_mul r T,norm_mul K m]
      _ ≤ _ := add_le_add
        (mul_le_mul (mul_le_mul hrel (hb.tan a) (norm_nonneg _) (by positivity))
          hKY (norm_nonneg _) (by positivity))
        (mul_le_mul hK (hb.mixed a) (norm_nonneg _) (by unfold cellKernelBound; positivity))
  · unfold Q
    rw [norm_prod]
    exact Finset.prod_le_prod (fun b _ => norm_nonneg _) (fun b _ => hb.tan b)
  · unfold cellKernelBound
    positivity

theorem MovingCell.sumPulled_norm_bound {n : ℕ} (C : MovingCell n I) (c B V : ℝ)
    (hc : 2<c) (hB : 1≤B) (hV : 0≤V) (l : Fin n → I) (tau : ℝ) (t : Fin n → ℝ)
    (h : C.Regular tau t) (hb : C.AtBounds B V tau t) :
    ‖C.sumPulled c l tau t‖≤(Fintype.card (Equiv.Perm (Fin n)):ℝ)*pulledBound n I c B V := by
  unfold MovingCell.sumPulled
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ‖C.pulled c (l ∘ σ) tau t‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), pulledBound n I c B V :=
      Finset.sum_le_sum (fun σ _ => C.pulled_norm_bound c B V hc hB hV _ tau t h hb)
    _ = _ := by simp [nsmul_eq_mul]

theorem MovingCell.sumFluxD_norm_bound {n : ℕ} (C : MovingCell n I) (c B V : ℝ)
    (hc : 2<c) (hB : 1≤B) (hV : 0≤V) (l : Fin n → I) (a : Fin n)
    (tau : ℝ) (t : Fin n → ℝ) (h : C.Regular tau t) (hb : C.AtBounds B V tau t) :
    ‖C.sumFluxD c l a tau t‖≤(Fintype.card (Equiv.Perm (Fin n)):ℝ)*fluxDBound n I c B V a := by
  unfold MovingCell.sumFluxD
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ‖C.fluxD c (l ∘ σ) a tau t‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), fluxDBound n I c B V a :=
      Finset.sum_le_sum (fun σ _ => C.fluxD_norm_bound c B V hc hB hV _ a tau t h hb)
    _ = _ := by simp [nsmul_eq_mul]

end UniformAndBoundary

section ActualCellFTC

open AVCheck.ActualHighCollision

theorem fiber_integral_eq_trace (P D : ℝ → ℂ) (a b : ℝ)
    (hcont : ContinuousOn P (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt P (D x) x)
    (hInt : IntegrableOn D (Ioo a b)) :
    (∫ x in Ioo a b, D x) = if a≤b then P b-P a else 0 := by
  by_cases h:a≤b
  · have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h hcont hderiv
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le h).mpr hInt)
    rw [intervalIntegral.integral_of_le h,integral_Ioc_eq_integral_Ioo] at H
    simpa [h] using H
  · rw [if_neg h,Ioo_eq_empty (not_lt_of_ge (le_of_not_ge h)),Measure.restrict_empty,integral_zero_measure]

/-- The actual upper-minus-lower face contribution of a single cell.
A later cell's opposite face is cancelled by the corner congruence
proved above when its physical branch and velocity are shared. -/
noncomputable def cellBoundaryContribution {n : ℕ}
    (ord : Fin (n+1) → Fin (n+1) → Prop) [∀ i j, Decidable (ord i j)]
    (a : Fin (n+1)) (P : (Fin (n+1) → ℝ) → ℂ) : ℂ := by
  classical
  exact ∫ v : Fin n → ℝ,
    let t := a.insertNth (α:=fun _ => ℝ) (0:ℝ) v
    let lo := lowerEndpoint ord a t
    let hi := upperEndpoint ord a t
    if otherValid ord a t ∧ lo≤hi then
      P (a.insertNth (α:=fun _ => ℝ) hi v) - P (a.insertNth (α:=fun _ => ℝ) lo v)
    else 0 ∂(cubeMeasure n)

/-- Fubini plus actual moving primitive derivative: the divergence
integral is its literal face trace, including nonzero corner
contributions. -/
theorem MovingCell.sumFluxD_integral_eq_trace {n : ℕ} (C : MovingCell (n+1) I)
    (ord : Fin (n+1) → Fin (n+1) → Prop) [∀ i j, Decidable (ord i j)]
    (a : Fin (n+1)) (ha : ¬ ord a a) (c : ℝ) (l : Fin (n+1) → I)
    (tau : ℝ) (P : (Fin (n+1) → ℝ) → ℂ)
    (hreg : ∀ t ∈ unitChamber ord, C.Regular tau t)
    (hP : ∀ t ∈ unitChamber ord, P t=C.sumFlux c l a tau t)
    (hInt : IntegrableOn (C.sumFluxD c l a tau) (unitChamber ord) (cubeMeasure (n+1)))
    (hfiber : ∀ v : Fin n → ℝ, otherValid ord a (a.insertNth (α:=fun _ => ℝ) (0:ℝ) v) →
      let lo := lowerEndpoint ord a (a.insertNth (α:=fun _ => ℝ) (0:ℝ) v)
      let hi := upperEndpoint ord a (a.insertNth (α:=fun _ => ℝ) (0:ℝ) v)
      ContinuousOn (fun u => P (a.insertNth (α:=fun _ => ℝ) u v)) (Icc lo hi) ∧
      IntegrableOn (fun u => C.sumFluxD c l a tau (a.insertNth (α:=fun _ => ℝ) u v)) (Ioo lo hi)) :
    (∫ t in unitChamber ord, C.sumFluxD c l a tau t ∂(cubeMeasure (n+1))) =
      cellBoundaryContribution ord a P := by
  classical
  rw [chamber_coordinate_fubini ord a ha _ hInt]
  unfold cellBoundaryContribution
  apply integral_congr_ae
  apply Eventually.of_forall
  intro v
  let t := a.insertNth (α:=fun _ => ℝ) (0:ℝ) v
  let lo := lowerEndpoint ord a t
  let hi := upperEndpoint ord a t
  by_cases hv : otherValid ord a t
  · change (if otherValid ord a t then ∫ u in Ioo lo hi,
      C.sumFluxD c l a tau (a.insertNth (α:=fun _ => ℝ) u v) else 0) =
      (if otherValid ord a t ∧ lo≤hi then P (a.insertNth (α:=fun _ => ℝ) hi v) -
        P (a.insertNth (α:=fun _ => ℝ) lo v) else 0)
    simp only [hv,true_and,if_true]
    obtain ⟨hcont,hint⟩ := hfiber v hv
    apply fiber_integral_eq_trace _ _ _ _ hcont _ hint
    intro u hu
    have hmem (w : ℝ) (hw : w∈Ioo lo hi) : a.insertNth (α:=fun _ => ℝ) w v ∈ unitChamber ord := by
      have H := (chamber_fiber_iff ord a t ha w).mpr ⟨hv,hw⟩
      simpa only [t,← AVCheck.ActualHorizontalTransport.insertNth_update] using H
    have H := C.sumFlux_hasDerivAt c l a tau (a.insertNth (α:=fun _ => ℝ) u v)
      (hreg _ (hmem u hu))
    have he : ∀ w, Function.update (a.insertNth (α:=fun _ => ℝ) u v) a w =
        a.insertNth (α:=fun _ => ℝ) w v := by
      intro w
      funext b
      refine a.succAboveCases ?_ (fun j => ?_) b
      · simp
      · simp [Fin.succAbove_ne]
    simp only [he,Fin.insertNth_apply_same] at H
    apply H.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hu] with w hw
    exact hP _ (hmem w hw)
  · change (if otherValid ord a t then _ else (0:ℂ)) =
      (if otherValid ord a t ∧ lo≤hi then _ else (0:ℂ))
    simp [hv]

/-- A uniform majorant for the literal radial term on the moving
cell. All kernel denominators were already absorbed by the powers;
only the regular puncture-puncture inverse bound occurs here. -/
theorem punctureRadialPart_norm_bound {n d : ℕ} (C : MovingCell (n+1) (Fin d))
    (c B V H : ℝ) (hc : 2<c) (hB : 1≤B) (hV : 0≤V) (hH : 0≤H)
    (l : Fin (n+1) → Fin d) (tau : ℝ) (t : Fin (n+1) → ℝ)
    (h : C.Regular tau t) (hb : C.AtBounds B V tau t)
    (hinv : ∀ i j : Fin d, i≠j → ‖(C.x tau i-C.x tau j)⁻¹‖≤H) :
    ‖punctureRadialPart C.x C.xVel occupancyPairMatrix (c:ℂ)
        (fun b s u => C.sumPulled c b s u) l tau t‖ ≤
      c*∑ i, ∑ j ∈ Finset.univ.erase i,
        (V*H)*∑ b, ‖occupancyPairMatrix i j l b‖*
          ((Fintype.card (Equiv.Perm (Fin (n+1))):ℝ)*pulledBound (n+1) (Fin d) c B V) := by
  let M := (Fintype.card (Equiv.Perm (Fin (n+1))):ℝ)*pulledBound (n+1) (Fin d) c B V
  have hF : ∀ b, ‖C.sumPulled c b tau t‖≤M := fun b => C.sumPulled_norm_bound c B V hc hB hV b tau t h hb
  unfold punctureRadialPart
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<c)]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  calc
    _ ≤ ∑ i, ‖∑ j ∈ Finset.univ.erase i,
      C.xVel tau i/(C.x tau i-C.x tau j) * ∑ b, occupancyPairMatrix i j l b*C.sumPulled c b tau t‖ :=
      norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul]
      have hz : ‖C.xVel tau i / (C.x tau i-C.x tau j)‖ ≤ V*H := by
        rw [div_eq_mul_inv,norm_mul]
        exact mul_le_mul (hb.xVel i) (hinv i j (Ne.symm (Finset.mem_erase.mp hj).1))
          (norm_nonneg _) hV
      have hs : ‖∑ b, occupancyPairMatrix i j l b*C.sumPulled c b tau t‖ ≤
          ∑ b, ‖occupancyPairMatrix i j l b‖*M := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro b hb'
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hF b) (norm_nonneg _)
      exact mul_le_mul hz hs (norm_nonneg _) (mul_nonneg hV hH)

/-- The actual real-parameter derivative of a single moving cell.
Derivatives of all factors and occupancy cancellations are derived
from Regular; all singular powers are integrably dominated by
AtBounds for c>2. The remaining face traces are precisely the
upper-minus-lower contributions, ready for finite corner gluing. -/
theorem MovingCell.integratedCell_hasDerivAt {n d : ℕ}
    (C : MovingCell (n+1) (Fin d))
    (ord : Fin (n+1) → Fin (n+1) → Prop) [∀ i j, Decidable (ord i j)] (hi : ∀ a, ¬ ord a a)
    (c B V H : ℝ) (hc : 2<c) (hB : 1≤B) (hV : 0≤V) (hH : 0≤H)
    (l : Fin (n+1) → Fin d) (tau eps : ℝ) (heps : 0<eps)
    (hreg : ∀ s ∈ Metric.ball tau eps, ∀ t∈unitChamber ord, C.Regular s t)
    (hb : ∀ s ∈ Metric.ball tau eps, ∀ t∈unitChamber ord, C.AtBounds B V s t)
    (hinv : ∀ s ∈ Metric.ball tau eps, ∀ i j : Fin d, i≠j → ‖(C.x s i-C.x s j)⁻¹‖≤H)
    (hFcont : ∀ s ∈ Metric.ball tau eps, ∀ b, ContinuousOn (C.sumPulled c b s) (unitChamber ord))
    (hDcont : ∀ a, ContinuousOn (C.sumFluxD c l a tau) (unitChamber ord))
    (P : Fin (n+1) → (Fin (n+1) → ℝ) → ℂ)
    (hP : ∀ a t, t∈unitChamber ord → P a t=C.sumFlux c l a tau t)
    (hPcont : ∀ a (v : Fin n → ℝ), otherValid ord a (a.insertNth (α:=fun _ => ℝ) (0:ℝ) v) →
      ContinuousOn (fun u => P a (a.insertNth (α:=fun _ => ℝ) u v))
        (Icc (lowerEndpoint ord a (a.insertNth (α:=fun _ => ℝ) (0:ℝ) v))
          (upperEndpoint ord a (a.insertNth (α:=fun _ => ℝ) (0:ℝ) v)))) :
    HasDerivAt (fun s => ∫ t in unitChamber ord, C.sumPulled c l s t ∂(cubeMeasure (n+1)))
      ((c:ℂ)*∑ i, ∑ j ∈ Finset.univ.erase i, (C.xVel tau i/(C.x tau i-C.x tau j)) *
        (∑ b, occupancyPairMatrix i j l b *
          (∫ t in unitChamber ord, C.sumPulled c b tau t ∂(cubeMeasure (n+1)))) +
      ∑ a, cellBoundaryContribution ord a (P a)) tau := by
  classical
  let mu := (cubeMeasure (n+1)).restrict (unitChamber ord)
  let F := fun b s t => C.sumPulled c b s t
  let G := punctureRadialPart C.x C.xVel occupancyPairMatrix (c:ℂ) F l
  let D := fun a s t => C.sumFluxD c l a s t
  let M := (Fintype.card (Equiv.Perm (Fin (n+1))):ℝ)*pulledBound (n+1) (Fin d) c B V
  let N := fun a => (Fintype.card (Equiv.Perm (Fin (n+1))):ℝ)*fluxDBound (n+1) (Fin d) c B V a
  let L := c*∑ i, ∑ j ∈ Finset.univ.erase i,
    (V*H)*∑ b, ‖occupancyPairMatrix i j l b‖*M
  let R := L+∑ a, N a
  have hτ := Metric.mem_ball_self heps (x:=tau)
  have hch := unitChamber_measurable ord
  haveI : IsFiniteMeasure (cubeMeasure (n+1)) := by unfold cubeMeasure; infer_instance
  haveI : IsFiniteMeasure mu := by dsimp [mu]; infer_instance
  have hFb : ∀ s ∈ Metric.ball tau eps, ∀ b t, t∈unitChamber ord → ‖F b s t‖≤M :=
    fun s hs b t ht => C.sumPulled_norm_bound c B V hc hB hV b s t (hreg s hs t ht) (hb s hs t ht)
  have hDb : ∀ s ∈ Metric.ball tau eps, ∀ a t, t∈unitChamber ord → ‖D a s t‖≤N a :=
    fun s hs a t ht => C.sumFluxD_norm_bound c B V hc hB hV l a s t (hreg s hs t ht) (hb s hs t ht)
  have hGb : ∀ s ∈ Metric.ball tau eps, ∀ t∈unitChamber ord, ‖G s t‖≤L :=
    fun s hs t ht => punctureRadialPart_norm_bound C c B V H hc hB hV hH l s t
      (hreg s hs t ht) (hb s hs t ht) (hinv s hs)
  have hFi : ∀ b, Integrable (F b tau) mu := by
    intro b
    apply (integrable_const (μ:=mu) M).mono' ((hFcont tau hτ b).aestronglyMeasurable hch)
    filter_upwards [ae_restrict_mem (μ:=cubeMeasure (n+1)) hch] with t ht
    exact hFb tau hτ b t ht
  have hDi : ∀ a, Integrable (D a tau) mu := by
    intro a
    apply (integrable_const (μ:=mu) (N a)).mono' ((hDcont a).aestronglyMeasurable hch)
    filter_upwards [ae_restrict_mem (μ:=cubeMeasure (n+1)) hch] with t ht
    exact hDb tau hτ a t ht
  have hGi : Integrable (G tau) mu := punctureRadialPart_integrable mu C.x C.xVel
    occupancyPairMatrix (c:ℂ) F l tau hFi
  have hsum : Integrable (fun t => ∑ a, D a tau t) mu := integrable_finset_sum _ (fun a _ => hDi a)
  have hmeas : ∀ᶠ s in 𝓝 tau, AEStronglyMeasurable (F l s) mu := by
    filter_upwards [Metric.ball_mem_nhds _ heps] with s hs
    exact (hFcont s hs l).aestronglyMeasurable hch
  have hdiff : ∀ᵐ t ∂mu, ∀ s ∈ Metric.ball tau eps,
      HasDerivAt (fun u => F l u t) (G s t+∑ a,D a s t) s := by
    filter_upwards [ae_restrict_mem (μ:=cubeMeasure (n+1)) hch] with t ht
    intro s hs
    exact C.sumPulled_hasDerivAt c l s t (hreg s hs t ht)
  have hbd : ∀ᵐ t ∂mu, ∀ s∈Metric.ball tau eps, ‖G s t+∑ a,D a s t‖≤R := by
    filter_upwards [ae_restrict_mem (μ:=cubeMeasure (n+1)) hch] with t ht
    intro s hs
    unfold R
    exact (norm_add_le _ _).trans (add_le_add (hGb s hs t ht)
      ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun a _ => hDb s hs a t ht))))
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=mu)
    (F:=F l) (F':=fun s t => G s t+∑ a,D a s t) heps hmeas (hFi l)
    (hGi.add hsum).aestronglyMeasurable hbd (integrable_const R) hdiff).2
  have htrace : ∀ a, (∫ t, D a tau t ∂mu) = cellBoundaryContribution ord a (P a) := by
    intro a
    apply C.sumFluxD_integral_eq_trace ord a (hi a) c l tau (P a) (hreg tau hτ) (hP a) (hDi a)
    intro v hv
    let s := a.insertNth (α:=fun _ => ℝ) (0:ℝ) v
    let lo := lowerEndpoint ord a s
    let hi' := upperEndpoint ord a s
    have hmem (u : ℝ) (hu : u∈Ioo lo hi') : a.insertNth (α:=fun _ => ℝ) u v∈unitChamber ord := by
      have hh := (chamber_fiber_iff ord a s (hi a) u).mpr ⟨hv,hu⟩
      simpa only [s,← AVCheck.ActualHorizontalTransport.insertNth_update] using hh
    refine ⟨hPcont a v hv,?_⟩
    have hline : Continuous (fun u : ℝ => a.insertNth (α:=fun _ => ℝ) u v) := by
      have he : (fun u : ℝ => a.insertNth (α:=fun _ => ℝ) u v) =
          (fun u => Function.update s a u) := funext (fun u => AVCheck.ActualHorizontalTransport.insertNth_update _ _ _)
      rw [he]
      exact (continuous_const : Continuous (fun _ : ℝ => s)).update a continuous_id
    have hdc := (hDcont a).comp hline.continuousOn (fun u hu => hmem u hu)
    haveI : IsFiniteMeasure (volume.restrict (Ioo lo hi')) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    apply (integrable_const (μ:=volume.restrict (Ioo lo hi')) (N a)).mono'
      (hdc.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=lo) (b:=hi'))] with u hu
    exact hDb tau hτ a _ (hmem u hu)
  rw [integral_add hGi hsum,integral_finset_sum _ (fun a _ => hDi a)] at hd
  simp_rw [htrace] at hd
  have he := punctureRadialPart_integral mu C.x C.xVel occupancyPairMatrix (c:ℂ) F l tau hFi
  rw [he] at hd
  exact hd

end ActualCellFTC

section FiniteGluing
open AVCheck.ActualHighCollision

variable {Cell : Type*} [Fintype Cell]

/-- The literal finite collection of moving-cell integrals may
be added before differentiating. The only additional term is
the signed sum of the actual face contributions. -/
theorem finiteCell_sum_hasDerivAt {n d : ℕ} (v x : Fin d → ℂ) (c : ℂ) (tau : ℝ)
    (U : Cell → ℝ → (Fin (n+1) → Fin d) → ℂ)
    (boundary : Cell → (Fin (n+1) → Fin d) → ℂ)
    (h : ∀ k l, HasDerivAt (fun s => U k s l)
      (c*∑ i, ∑ j ∈ Finset.univ.erase i, (v i/(x i-x j))*
        (∑ b, occupancyPairMatrix i j l b*U k tau b) + boundary k l) tau)
    (l : Fin (n+1) → Fin d) :
    HasDerivAt (fun s => ∑ k, U k s l)
      (c*∑ i, ∑ j ∈ Finset.univ.erase i, (v i/(x i-x j))*
        (∑ b, occupancyPairMatrix i j l b*(∑ k, U k tau b)) + ∑ k, boundary k l) tau := by
  have hd := HasDerivAt.sum (u:=Finset.univ) (fun k _ => h k l)
  apply hd.congr_deriv
  rw [Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_comm]

/-- The actual radial ODE of the finite global moving contour follows
after the signed literal face contributions cancel. Each individual
cell still carries its nonzero corner trace. -/
theorem finiteCell_sum_radialPathSolution {n d : ℕ}
    (L : ℝ) (x v : ℝ → Fin d → ℂ) (c : ℂ)
    (U : Cell → ℝ → (Fin (n+1) → Fin d) → ℂ)
    (boundary : Cell → ℝ → (Fin (n+1) → Fin d) → ℂ)
    (hcont : ∀ k, ContinuousOn (U k) (Icc 0 L))
    (hder : ∀ t∈Ioo 0 L, ∀ k l, HasDerivAt (fun s => U k s l)
      (c*∑ i, ∑ j ∈ Finset.univ.erase i, (v t i/(x t i-x t j))*
        (∑ b, occupancyPairMatrix i j l b*U k t b) + boundary k t l) t)
    (hcancel : ∀ t∈Ioo 0 L, ∀ l, ∑ k, boundary k t l=0) :
    RadialPathSolution L x v occupancyPairMatrix c (fun t l => ∑ k, U k t l) := by
  constructor
  · apply continuousOn_pi.mpr
    intro l
    exact continuousOn_finset_sum _ (fun k _ => (continuous_apply l).comp_continuousOn (hcont k))
  · intro tau ht l
    have hh := finiteCell_sum_hasDerivAt (v tau) (x tau) c tau U
      (fun k l => boundary k tau l) (hder tau ht) l
    simpa only [hcancel tau ht l,add_zero] using hh

end FiniteGluing

end
end AVCheck.ActualMovingHorizontal
