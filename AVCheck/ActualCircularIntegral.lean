import AVCheck.ActualCircle
import AVCheck.ActualBinomialSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

namespace TypeAAV.ActualCircularIntegral

open TypeAAV.Radial TypeAAV.ActualRadial TypeAAV.ActualCircle
open Complex MeasureTheory Set
open scoped Real Interval BigOperators ComplexConjugate

section Joint

/-- Actual compact carrier of the product angular measure. -/
def angularBox (n : ℕ) : Set (Fin n → ℝ) := Set.pi Set.univ fun _ => Icc 0 (2*Real.pi)

theorem angularBox_compact (n : ℕ) : IsCompact (angularBox n) := by
  exact isCompact_univ_pi (fun _ => isCompact_Icc)

theorem ae_angularBox (n : ℕ) : ∀ᵐ θ ∂angularProductMeasure n, θ ∈ angularBox n := by
  rw [ae_iff]
  change angularProductMeasure n (angularBox n)ᶜ = 0
  have hm : MeasurableSet (angularBox n) := MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Icc)
  rw [measure_compl hm (measure_ne_top _ _)]
  have he : angularProductMeasure n (angularBox n) = angularProductMeasure n Set.univ := by
    unfold angularProductMeasure angularBox
    rw [Measure.pi_pi, Measure.pi_univ]
    congr 1
    funext a
    unfold angularMeasure
    rw [Measure.restrict_apply measurableSet_Icc, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, Set.inter_eq_right.mpr Ioc_subset_Icc_self]
  rw [he, tsub_self]

theorem continuous_angular_bounded (n : ℕ) (f : (Fin n → ℝ) → ℂ)
    (hf : Continuous f) : ∃ C : ℝ, ∀ᵐ θ ∂angularProductMeasure n, ‖f θ‖ ≤ C := by
  obtain ⟨C,hC⟩ := (angularBox_compact n).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C,(ae_angularBox n).mono hC⟩

theorem continuous_angular_integrable (n : ℕ) (f : (Fin n → ℝ) → ℂ)
    (hf : Continuous f) : Integrable f (angularProductMeasure n) := by
  obtain ⟨C,hC⟩ := continuous_angular_bounded n f hf
  exact (integrable_const C).mono' hf.aestronglyMeasurable hC

theorem continuous_mul_angular_integrable (n : ℕ) (f g : (Fin n → ℝ) → ℂ)
    (hf : Continuous f) (hg : Integrable g (angularProductMeasure n)) :
    Integrable (fun θ => f θ * g θ) (angularProductMeasure n) := by
  obtain ⟨C,hC⟩ := continuous_angular_bounded n f hf
  exact hg.bdd_mul' hf.aestronglyMeasurable hC

/-- Actual pair singular factor after dividing by one chord. Its norm
is bounded by the jointly integrable power of exponent 2c−1. -/
theorem pairWeight_div_integrable (n : ℕ) (c : ℝ) (hc : 0 < c)
    (a b : Fin (n+1)) (hab : b≠a) :
    Integrable (fun θ => pairWeight c (θ a) (point (θ b)) / (point (θ a)-point (θ b)))
      (angularProductMeasure (n+1)) := by
  have hi := distancePower_integrable_product n a b hab (2*c-1) (by linarith)
  apply hi.mono'
  · have hcont : Continuous (fun θ : Fin (n+1) → ℝ => pairWeight c (θ a) (point (θ b))) := by
      simp_rw [pairWeight_real, Complex.normSq_eq_norm_sq]
      exact Complex.continuous_ofReal.comp ((Real.continuous_rpow_const hc.le).comp
        (((point_continuous.comp (continuous_apply a)).sub
          (point_continuous.comp (continuous_apply b))).norm.pow 2))
    exact (hcont.measurable.div (((point_continuous.comp (continuous_apply a)).sub
        (point_continuous.comp (continuous_apply b))).measurable)).aestronglyMeasurable
  · apply ae_of_all
    intro θ
    rw [norm_div, norm_pairWeight]
    by_cases h : ‖point (θ a)-point (θ b)‖=0
    · rw [h,div_zero]
      exact Real.rpow_nonneg (by positivity) _
    · rw [Real.rpow_sub_one h]

/-- Distinct coordinate circles collide only on a null set of the
actual product measure. -/
theorem ae_pair_noncollision (n : ℕ) (a b : Fin (n+1)) (hab : b≠a) :
    ∀ᵐ θ ∂angularProductMeasure (n+1), point (θ a) ≠ point (θ b) := by
  obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hab
  let E : (ℝ × (Fin n → ℝ)) ≃ᵐ (Fin (n+1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) a).symm
  have hE : MeasurePreserving E (angularMeasure.prod (angularProductMeasure n))
      (angularProductMeasure (n+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => angularMeasure) a).symm _
  have hm : MeasurableSet {θ : Fin (n+1) → ℝ | point (θ a) ≠ point (θ b)} :=
    (measurableSet_eq_fun (point_continuous.measurable.comp (measurable_pi_apply a))
      (point_continuous.measurable.comp (measurable_pi_apply b))).compl
  rw [← hE.map_eq, ae_map_iff hE.aemeasurable hm]
  simp only [E, MeasurableEquiv.piFinSuccAbove_symm_apply, ← hj]
  have hm' : MeasurableSet {p : ℝ × (Fin n → ℝ) | point p.1 ≠ point (p.2 j)} :=
    (measurableSet_eq_fun (point_continuous.measurable.comp measurable_fst)
      (point_continuous.measurable.comp ((measurable_pi_apply j).comp measurable_snd))).compl
  simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [Measure.ae_prod_iff_ae_ae hm', Measure.ae_ae_comm hm']
  exact ae_of_all _ (fun r => ae_restrict_of_ae (ae_point_ne (r j)))

theorem ae_circleValues_injective (n : ℕ) :
    ∀ᵐ θ ∂angularProductMeasure (n+1), Function.Injective (circleValues θ) := by
  have h : ∀ᵐ θ ∂angularProductMeasure (n+1),
      ∀ a b : Fin (n+1), b≠a → point (θ a) ≠ point (θ b) := by
    rw [ae_all_iff]
    intro a
    rw [ae_all_iff]
    intro b
    by_cases h:b=a
    · exact ae_of_all _ (fun θ hn => (hn h).elim)
    · exact (ae_pair_noncollision n a b h).mono (fun θ hn _ => hn)
  exact h.mono (fun θ hθ a b he => by
    by_contra hne
    exact hθ a b (Ne.symm hne) he)

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem weightedKernel_div_integrable_of_lt (n : ℕ) (c : ℝ) (hc : 0<c) (D : ℕ)
    (x : I → ℂ) (l : Fin (n+1) → I) (hx : ∀ j, ‖x j‖<1)
    (a b : Fin (n+1)) (hab : a<b) :
    Integrable (fun θ => weightedKernel c D x θ l / (point (θ a)-point (θ b)))
      (angularProductMeasure (n+1)) := by
  let p : CircleIndex (Fin (n+1)) I := .inr (.inr (a,b))
  let f : (Fin (n+1) → ℝ) → ℂ := fun θ =>
    (∏ q ∈ Finset.univ.erase p, circleFactor c D x θ q) * circleKernel x θ l
  have hf : Continuous f := (continuous_finset_prod _ (fun q _ =>
    circleFactor_continuous c hc D x hx q)).mul (circleKernel_continuous x l hx)
  have hint := continuous_mul_angular_integrable (n+1) f _ hf
    (pairWeight_div_integrable n c hc a b (ne_of_gt hab))
  have he : (fun θ => weightedKernel c D x θ l / (point (θ a)-point (θ b))) =
      (fun θ => f θ * (pairWeight c (θ a) (point (θ b)) / (point (θ a)-point (θ b)))) := by
    funext θ
    unfold weightedKernel circlePhi f
    rw [← Finset.prod_erase_mul Finset.univ (circleFactor c D x θ) (Finset.mem_univ p)]
    simp only [p,circleFactor,hab,if_pos]
    ring
  rw [he]
  exact hint

theorem weightedKernel_div_integrable (n : ℕ) (c : ℝ) (hc : 0<c) (D : ℕ)
    (x : I → ℂ) (l : Fin (n+1) → I) (hx : ∀ j, ‖x j‖<1)
    (a b : Fin (n+1)) (hab : b≠a) :
    Integrable (fun θ => weightedKernel c D x θ l / (point (θ a)-point (θ b)))
      (angularProductMeasure (n+1)) := by
  rcases lt_or_gt_of_ne (Ne.symm hab) with h | h
  · exact weightedKernel_div_integrable_of_lt n c hc D x l hx a b h
  · have hi := (weightedKernel_div_integrable_of_lt n c hc D x l hx b a h).neg
    convert hi using 1
    funext θ
    simp only [Pi.neg_apply]
    rw [← div_neg, neg_sub]

theorem P_continuous_angle (n : ℕ) (x : ℂ) (hx : ‖x‖<1) (a : Fin n) :
    Continuous (fun θ : Fin n → ℝ => P x (point (θ a))) := by
  unfold P
  apply Continuous.inv₀
  · exact (point_continuous.comp (continuous_apply a)).sub continuous_const
  · intro θ
    exact sub_ne_zero.mpr (Ne.symm (x_ne_point (θ a) x hx))

noncomputable def angularRegular (n : ℕ) (c : ℝ) (x : I → ℂ)
    (θ : Fin (n+1) → ℝ) (l : Fin (n+1) → I) (a : Fin (n+1)) : ℂ :=
  (c:ℂ)*(∑ j, P (x j) (point (θ a))) - P (x (l a)) (point (θ a))

theorem angularRegular_continuous (n : ℕ) (c : ℝ) (x : I → ℂ)
    (l : Fin (n+1) → I) (a : Fin (n+1)) (hx : ∀ j, ‖x j‖<1) :
    Continuous (fun θ => angularRegular n c x θ l a) := by
  unfold angularRegular
  exact (continuous_const.mul (continuous_finset_sum _ (fun j _ =>
    P_continuous_angle (n+1) (x j) (hx j) a))).sub
      (P_continuous_angle (n+1) (x (l a)) (hx _) a)

noncomputable def angularQ (n : ℕ) (c : ℝ) (D : ℕ) (x : I → ℂ)
    (θ : Fin (n+1) → ℝ) (l : Fin (n+1) → I) (a : Fin (n+1)) : ℂ :=
  weightedKernel c D x θ l * angularRegular n c x θ l a +
    2*(c:ℂ) * ∑ b ∈ Finset.univ.erase a,
      weightedKernel c D x θ l / (point (θ a)-point (θ b))

theorem angularQ_formula (n : ℕ) (c : ℝ) (D : ℕ) (x : I → ℂ)
    (θ : Fin (n+1) → ℝ) (l : Fin (n+1) → I) (a : Fin (n+1)) :
    angularQ n c D x θ l a = weightedKernel c D x θ l *
      ((c:ℂ)*(∑ j, P (x j) (point (θ a))) +
          2*(c:ℂ)*(∑ b ∈ Finset.univ.erase a, (point (θ a)-point (θ b))⁻¹)
          - P (x (l a)) (point (θ a))) := by
  unfold angularQ angularRegular
  simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
  ring

/-- The actual logarithmic Angular derivative divided by its
Jacobian is jointly L1, without any additional analytic hypothesis. -/
theorem angularQ_integrable (n : ℕ) (c : ℝ) (hc : 0<c) (D : ℕ)
    (x : I → ℂ) (l : Fin (n+1) → I) (a : Fin (n+1))
    (hx : ∀ j, ‖x j‖<1) :
    Integrable (fun θ => angularQ n c D x θ l a) (angularProductMeasure (n+1)) := by
  unfold angularQ
  apply Integrable.add
  · exact continuous_angular_integrable _ _
      ((weightedKernel_continuous c hc D x l hx).mul
        (angularRegular_continuous n c x l a hx))
  · apply Integrable.const_mul
    exact integrable_finset_sum _ (fun b hb =>
      weightedKernel_div_integrable n c hc D x l hx a b (Finset.mem_erase.mp hb).1)

/-- The complex angular Jacobian from dy/(2πi), before the irrelevant
common normalization (2π)^(-s). -/
noncomputable def angularJacobian (n : ℕ) (θ : Fin n → ℝ) : ℂ :=
  ∏ b, point (θ b)

theorem angularJacobian_continuous (n : ℕ) :
    Continuous (angularJacobian n) :=
  continuous_finset_prod _ (fun b _ => point_continuous.comp (continuous_apply b))

noncomputable def angularIntegrand (n : ℕ) (c : ℝ) (D : ℕ) (x : I → ℂ)
    (θ : Fin (n+1) → ℝ) (l : Fin (n+1) → I) (a : Fin (n+1)) : ℂ :=
  ((Complex.I) * angularJacobian (n+1) θ) * angularQ n c D x θ l a

theorem angularIntegrand_integrable (n : ℕ) (c : ℝ) (hc : 0<c) (D : ℕ)
    (x : I → ℂ) (l : Fin (n+1) → I) (a : Fin (n+1))
    (hx : ∀ j, ‖x j‖<1) :
    Integrable (fun θ => angularIntegrand n c D x θ l a)
      (angularProductMeasure (n+1)) := by
  exact continuous_mul_angular_integrable _ _ _
    (continuous_const.mul (angularJacobian_continuous _))
    (angularQ_integrable n c hc D x l a hx)

theorem angularPrimitive_actual_derivative (n : ℕ) (c : ℝ) (D : ℕ) (x : I → ℂ)
    (θ : Fin (n+1) → ℝ) (l : Fin (n+1) → I) (a : Fin (n+1)) (t : ℝ)
    (hD : (D:ℝ) = c*((Fintype.card I : ℝ)+(Fintype.card (Fin (n+1)) : ℝ)-1))
    (hx : ∀ j, ‖x j‖<1)
    (ht : ∀ b ≠ a, point t ≠ point (θ b)) :
    HasDerivAt (angularPrimitive c D x θ l a)
      (angularIntegrand n c D x (Function.update θ a t) l a) t := by
  have hh : ∀ b ≠ a, point ((Function.update θ a t) a) ≠ point ((Function.update θ a t) b) := by
    intro b hb
    simpa [hb] using ht b hb
  have he : ∀ z, Function.update (Function.update θ a t) a z = Function.update θ a z := by
    intro z; funext b; by_cases hb:b=a <;> simp [hb]
  have h := (weightedKernel_hasDerivAt_angle c D x (Function.update θ a t) l a hD hx hh).mul_const
    (∏ b ∈ Finset.univ.erase a, point (θ b))
  have hinst : (fun u v : Fin (n+1) => LinearOrder.toDecidableEq u v) =
      instDecidableEqFin (n+1) := Subsingleton.elim _ _
  simp only [hinst] at h
  rw [angularIntegrand, angularQ_formula]
  convert h using 1
  · funext z
    unfold angularPrimitive
    simp only [hinst, he]
  · unfold angularJacobian
    rw [← Finset.prod_erase_mul Finset.univ
      (fun b => point (Function.update θ a t b)) (Finset.mem_univ a)]
    have hprod :
        (∏ b ∈ Finset.univ.erase a, point (Function.update θ a t b)) =
        ∏ b ∈ Finset.univ.erase a, point (θ b) := by
      apply Finset.prod_congr rfl
      intro b hb
      rw [Function.update_of_ne (Finset.mem_erase.mp hb).1]
    rw [hprod]
    ring
  · simp

/-- Full Fubini integration by parts for the actual product measure,
using the jointly L1 derivative and the already proven periodic
slice cancellation. -/
theorem angularIntegrand_integral_zero (n : ℕ) (c : ℝ) (hc : 0<c) (D : ℕ)
    (x : I → ℂ) (l : Fin (n+1) → I) (a : Fin (n+1))
    (hD : (D:ℝ) = c*((Fintype.card I : ℝ)+(Fintype.card (Fin (n+1)) : ℝ)-1))
    (hx : ∀ j, ‖x j‖<1) :
    (∫ θ, angularIntegrand n c D x θ l a ∂angularProductMeasure (n+1)) = 0 := by
  apply integral_angular_coordinate_zero n a _ (angularIntegrand_integrable n c hc D x l a hx)
  intro θ
  have he : (fun t => angularIntegrand n c D x (Function.update θ a t) l a) =ᵐ[angularMeasure]
      fun t => deriv (angularPrimitive c D x θ l a) t := by
    filter_upwards [ae_restrict_of_ae (ae_variable_noncollision θ a)] with t ht
    exact (angularPrimitive_actual_derivative n c D x θ l a t hD hx ht).deriv.symm
  rw [integral_congr_ae he]
  unfold angularMeasure
  rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  exact angularPrimitive_integral_deriv_zero c hc D x θ l a hD hx

theorem angularQ_integral_jacobian_zero (n : ℕ) (c : ℝ) (hc : 0<c) (D : ℕ)
    (x : I → ℂ) (l : Fin (n+1) → I) (a : Fin (n+1))
    (hD : (D:ℝ) = c*((Fintype.card I : ℝ)+(Fintype.card (Fin (n+1)) : ℝ)-1))
    (hx : ∀ j, ‖x j‖<1) :
    (∫ θ, angularJacobian (n+1) θ * angularQ n c D x θ l a
      ∂angularProductMeasure (n+1)) = 0 := by
  have h := angularIntegrand_integral_zero n c hc D x l a hD hx
  unfold angularIntegrand at h
  simp_rw [mul_assoc] at h
  rw [integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero

end Joint

section XDerivative
variable {I : Type*} [Fintype I] [DecidableEq I]

def diskDomain (n : ℕ) (I : Type*) : Set ((I → ℂ) × (Fin n → ℝ)) :=
  {p | ∀ j, ‖p.1 j‖<1}

theorem circleFactor_joint_continuousOn (n : ℕ) (c : ℝ) (hc : 0<c) (D : ℕ)
    (q : CircleIndex (Fin n) I) :
    ContinuousOn (fun p : (I → ℂ) × (Fin n → ℝ) => circleFactor c D p.1 p.2 q)
      (diskDomain n I) := by
  rcases q with a | ⟨a,j⟩ | ⟨a,b⟩
  · exact ((point_continuous.comp ((continuous_apply a).comp continuous_snd)).pow D).continuousOn
  · intro p hp
    unfold circleFactor binomialFactor
    have h : ContinuousAt (fun q : (I → ℂ) × (Fin n → ℝ) =>
        1 - q.1 j / point (q.2 a)) p :=
      continuousAt_const.sub ((((continuous_apply j).comp continuous_fst).continuousAt).div
        (point_continuous.comp ((continuous_apply a).comp continuous_snd)).continuousAt
        (point_ne_zero _))
    have hpow : ContinuousAt (fun w : ℂ => w^(c:ℂ)) (1-p.1 j / point (p.2 a)) := (hasDerivAt_cpow_log (c:ℂ) (hasDerivAt_id (1-p.1 j / point (p.2 a)))
      (binomialArg_slit (p.2 a) (p.1 j) (hp j))).continuousAt
    have hh := ContinuousAt.comp (f := fun q : (I → ℂ) × (Fin n → ℝ) =>
      1-q.1 j / point (q.2 a)) (g := fun w : ℂ => w ^ (c:ℂ)) hpow h
    exact hh.continuousWithinAt
  · intro p hp
    have h := (circleFactor_continuous c hc D p.1 (fun j => hp j) (.inr (.inr (a,b)))).comp
      (continuous_snd : Continuous (fun p : (I → ℂ) × (Fin n → ℝ) => p.2))
    exact h.continuousWithinAt

theorem circlePhi_joint_continuousOn (n : ℕ) (c : ℝ) (hc : 0<c) (D : ℕ) :
    ContinuousOn (fun p : (I → ℂ) × (Fin n → ℝ) => circlePhi c D p.1 p.2)
      (diskDomain n I) := by
  unfold circlePhi
  exact continuousOn_finset_prod _ (fun q _ => circleFactor_joint_continuousOn n c hc D q)

theorem P_joint_continuousOn (n : ℕ) (j : I) (a : Fin n) :
    ContinuousOn (fun p : (I → ℂ) × (Fin n → ℝ) => P (p.1 j) (point (p.2 a)))
      (diskDomain n I) := by
  unfold P
  apply ContinuousOn.inv₀
  · exact ((point_continuous.comp ((continuous_apply a).comp continuous_snd)).sub
      ((continuous_apply j).comp continuous_fst)).continuousOn
  · intro p hp
    exact sub_ne_zero.mpr (Ne.symm (x_ne_point (p.2 a) (p.1 j) (hp j)))

theorem circleKernel_joint_continuousOn (n : ℕ) (l : Fin n → I) :
    ContinuousOn (fun p : (I → ℂ) × (Fin n → ℝ) => circleKernel p.1 p.2 l)
      (diskDomain n I) := by
  unfold circleKernel kernel circleValues
  exact continuousOn_finset_prod _ (fun a _ => P_joint_continuousOn n (l a) a)

theorem weightedKernel_joint_continuousOn (n : ℕ) (c : ℝ) (hc : 0<c) (D : ℕ)
    (l : Fin n → I) :
    ContinuousOn (fun p : (I → ℂ) × (Fin n → ℝ) => weightedKernel c D p.1 p.2 l)
      (diskDomain n I) :=
  (circlePhi_joint_continuousOn n c hc D).mul (circleKernel_joint_continuousOn n l)

noncomputable def xDerivativeIntegrand (n : ℕ) (c : ℝ) (D : ℕ) (x : I → ℂ)
    (θ : Fin n → ℝ) (l : Fin n → I) (i : I) : ℂ :=
  (angularJacobian n θ * weightedKernel c D x θ l) *
    (-(c:ℂ)*(∑ a, P (x i) (point (θ a))) +
          ∑ a ∈ occurrences l i, P (x i) (point (θ a)))

theorem xDerivativeIntegrand_joint_continuousOn (n : ℕ) (c : ℝ) (hc : 0<c) (D : ℕ)
    (l : Fin n → I) (i : I) :
    ContinuousOn (fun p : (I → ℂ) × (Fin n → ℝ) => xDerivativeIntegrand n c D p.1 p.2 l i)
      (diskDomain n I) := by
  unfold xDerivativeIntegrand
  apply ContinuousOn.mul
  · exact ((angularJacobian_continuous n).comp continuous_snd).continuousOn.mul
      (weightedKernel_joint_continuousOn n c hc D l)
  · exact (continuousOn_const.mul (continuousOn_finset_sum _ (fun a _ =>
      P_joint_continuousOn n i a))).add (continuousOn_finset_sum _ (fun a _ =>
      P_joint_continuousOn n i a))

theorem xDerivativeIntegrand_continuous (n : ℕ) (c : ℝ) (hc : 0<c) (D : ℕ)
    (x : I → ℂ) (l : Fin n → I) (i : I) (hx : ∀ j, ‖x j‖<1) :
    Continuous (fun θ => xDerivativeIntegrand n c D x θ l i) := by
  unfold xDerivativeIntegrand
  apply Continuous.mul
  · exact (angularJacobian_continuous n).mul (weightedKernel_continuous c hc D x l hx)
  · exact (continuous_const.mul (continuous_finset_sum _ (fun a _ =>
      P_continuous_angle n (x i) (hx i) a))).add (continuous_finset_sum _ (fun a _ =>
      P_continuous_angle n (x i) (hx i) a))

/-- Unnormalized integral of the actual weighted kernel, including
the angular differential Jacobian. -/
noncomputable def circleIntegralValue (n : ℕ) (c : ℝ) (D : ℕ) (x : I → ℂ)
    (l : Fin n → I) : ℂ :=
  ∫ θ, angularJacobian n θ * weightedKernel c D x θ l ∂angularProductMeasure n

theorem weightedKernel_jacobian_integrable (n : ℕ) (c : ℝ) (hc : 0<c) (D : ℕ)
    (x : I → ℂ) (l : Fin n → I) (hx : ∀ j, ‖x j‖<1) :
    Integrable (fun θ => angularJacobian n θ * weightedKernel c D x θ l)
      (angularProductMeasure n) :=
  continuous_angular_integrable _ _ ((angularJacobian_continuous n).mul
    (weightedKernel_continuous c hc D x l hx))

set_option maxHeartbeats 2000000 in
theorem xDerivativeIntegrand_uniform_bound (n : ℕ) (c : ℝ) (hc : 0<c) (D : ℕ)
    (x : I → ℂ) (l : Fin n → I) (i : I) (hx : ∀ j, ‖x j‖<1)
    (δ : ℝ) (hδ : δ < 1 - ‖x i‖) :
    ∃ C : ℝ, ∀ᵐ θ ∂angularProductMeasure n, ∀ z ∈ Metric.ball (x i) δ,
      ‖xDerivativeIntegrand n c D (Function.update x i z) θ l i‖ ≤ C := by
  have hdom : ∀ z ∈ Metric.closedBall (x i) δ, ∀ j,
      ‖Function.update x i z j‖ < 1 := by
    intro z hz j
    by_cases hj : j=i
    · subst j
      rw [Function.update_self]
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have h := norm_sub_le z (x i)
      have hh := norm_add_le (z-x i) (x i)
      rw [sub_add_cancel] at hh
      linarith
    · simpa [Function.update_of_ne hj] using hx j
  let S : Set (I → ℂ) := Set.pi Set.univ (fun j =>
    if j=i then Metric.closedBall (x i) δ else {x j})
  have hS : IsCompact S := by
    apply isCompact_univ_pi
    intro j
    by_cases hj:j=i <;> simp [hj,isCompact_closedBall,isCompact_singleton]
  have hmaps : S ×ˢ angularBox n ⊆ diskDomain n I := by
    intro p hp j
    have h := hp.1 j (Set.mem_univ j)
    by_cases hj:j=i
    · subst j
      simp only [if_true] at h
      have h' := hdom (p.1 i) h i
      simpa using h'
    · simp only [hj,if_false,Set.mem_singleton_iff] at h
      rw [h]
      exact hx j
  obtain ⟨C,hC⟩ := (hS.prod (angularBox_compact n)).exists_bound_of_continuousOn
    ((xDerivativeIntegrand_joint_continuousOn n c hc D l i).mono hmaps)
  refine ⟨C, (ae_angularBox n).mono ?_⟩
  intro θ hθ z hz
  apply hC (Function.update x i z, θ)
  refine ⟨?_,hθ⟩
  intro j _
  by_cases hj:j=i
  · subst j
    simpa [S] using Metric.ball_subset_closedBall hz
  · simp [hj]

set_option maxHeartbeats 2000000 in
/-- Actual complex differentiation under the joint integral. The
domination is obtained from continuity on a compact product box
and a closed disk strictly inside |x_i|<1. -/
theorem circleIntegralValue_hasDerivAt (n : ℕ) (c : ℝ) (hc : 0<c) (D : ℕ)
    (x : I → ℂ) (l : Fin n → I) (i : I) (hx : ∀ j, ‖x j‖<1) :
    HasDerivAt (fun z => circleIntegralValue n c D (Function.update x i z) l)
      (∫ θ, xDerivativeIntegrand n c D x θ l i ∂angularProductMeasure n) (x i) := by
  let δ := (1-‖x i‖)/2
  have hδ : 0<δ := by dsimp [δ]; linarith [hx i]
  have hδ' : δ < 1-‖x i‖ := by dsimp [δ]; linarith [hx i]
  have hu : ∀ z ∈ Metric.ball (x i) δ, ∀ j, ‖Function.update x i z j‖<1 := by
    intro z hz j
    by_cases hj : j=i
    · subst j
      rw [Function.update_self]
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hh := norm_add_le (z-x i) (x i)
      rw [sub_add_cancel] at hh
      linarith
    · simpa [Function.update_of_ne hj] using hx j
  let F := fun z θ => angularJacobian n θ * weightedKernel c D (Function.update x i z) θ l
  let F' := fun z θ => xDerivativeIntegrand n c D (Function.update x i z) θ l i
  obtain ⟨C,hC⟩ := xDerivativeIntegrand_uniform_bound n c hc D x l i hx δ hδ'
  have hm : ∀ᶠ z in nhds (x i), AEStronglyMeasurable (F z) (angularProductMeasure n) := by
    filter_upwards [Metric.ball_mem_nhds _ hδ] with z hz
    exact (weightedKernel_jacobian_integrable n c hc D _ l (hu z hz)).aestronglyMeasurable
  have he : Function.update x i (x i) = x := by
    funext j; by_cases hj:j=i <;> simp [hj]
  have hi : Integrable (F (x i)) (angularProductMeasure n) := by
    simpa [F,he] using weightedKernel_jacobian_integrable n c hc D x l hx
  have hm' : AEStronglyMeasurable (F' (x i)) (angularProductMeasure n) := by
    simpa [F',he] using (xDerivativeIntegrand_continuous n c hc D x l i hx).aestronglyMeasurable
  have hd : ∀ᵐ θ ∂angularProductMeasure n, ∀ z ∈ Metric.ball (x i) δ,
      HasDerivAt (fun w => F w θ) (F' z θ) z := by
    apply ae_of_all
    intro θ z hz
    have he' : ∀ w, Function.update (Function.update x i z) i w = Function.update x i w := by
      intro w; funext j; by_cases hj:j=i <;> simp [hj]
    have h := (weightedKernel_hasDerivAt_x c D (Function.update x i z) θ l i (hu z hz)).const_mul
      (angularJacobian n θ)
    simp only [he',Function.update_self] at h
    convert h using 1
    unfold F' xDerivativeIntegrand
    simp only [Function.update_self]
    ring
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le hδ hm hi hm' hC
    (integrable_const C) hd
  simpa [F,F',circleIntegralValue,he] using h.2

end XDerivative

section Normalization

/-- Positive density in the manuscript, with each unordered pair
counted once by the standard linear order on Fin n. -/
noncomputable def circleDensity (n : ℕ) (c : ℝ) (θ : Fin n → ℝ) : ℝ :=
  ∏ a, ∏ b ∈ Finset.univ.filter (fun b => a<b), ‖point (θ a)-point (θ b)‖^(2*c)

theorem circleDensity_continuous (n : ℕ) (c : ℝ) (hc : 0<c) :
    Continuous (circleDensity n c) := by
  unfold circleDensity
  apply continuous_finset_prod
  intro a ha
  apply continuous_finset_prod
  intro b hb
  exact (Real.continuous_rpow_const (by linarith : 0≤2*c)).comp
    (((point_continuous.comp (continuous_apply a)).sub
      (point_continuous.comp (continuous_apply b))).norm)

theorem circleDensity_nonneg (n : ℕ) (c : ℝ) (θ : Fin n → ℝ) :
    0 ≤ circleDensity n c θ := by
  unfold circleDensity
  exact Finset.prod_nonneg (fun a _ => Finset.prod_nonneg (fun b _ => Real.rpow_nonneg (norm_nonneg _) _))

theorem circleDensity_integrable (n : ℕ) (c : ℝ) (hc : 0<c) :
    Integrable (circleDensity n c) (angularProductMeasure n) := by
  have hf := circleDensity_continuous n c hc
  obtain ⟨C,hC⟩ := (angularBox_compact n).exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' hf.aestronglyMeasurable ((ae_angularBox n).mono hC)

theorem circleDensity_ae_pos (n : ℕ) (c : ℝ) :
    ∀ᵐ θ ∂angularProductMeasure (n+1), 0 < circleDensity (n+1) c θ := by
  filter_upwards [ae_circleValues_injective n] with θ hθ
  unfold circleDensity
  apply Finset.prod_pos
  intro a ha
  apply Finset.prod_pos
  intro b hb
  exact Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr
    (hθ.ne (ne_of_lt (Finset.mem_filter.mp hb).2)))) _

theorem angularProductMeasure_univ_pos (n : ℕ) :
    0 < angularProductMeasure n Set.univ := by
  unfold angularProductMeasure angularMeasure
  rw [Measure.pi_univ]
  apply pos_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro a ha
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc, sub_zero]
  exact ne_of_gt (ENNReal.ofReal_pos.mpr Real.two_pi_pos)

noncomputable def circleNormalizer (n : ℕ) (c : ℝ) : ℝ :=
  ∫ θ, circleDensity n c θ ∂angularProductMeasure n

/-- Actual normalizing integral is finite (Bochner integrable) and
strictly positive; no value of the Selberg/Morris integral is assumed. -/
theorem circleNormalizer_pos (n : ℕ) (c : ℝ) (hc : 0<c) :
    0 < circleNormalizer (n+1) c := by
  unfold circleNormalizer
  rw [integral_pos_iff_support_of_nonneg (circleDensity_nonneg (n+1) c)
    (circleDensity_integrable (n+1) c hc)]
  have h : (Function.support (circleDensity (n+1) c)) =ᵐ[angularProductMeasure (n+1)] Set.univ := by
    filter_upwards [circleDensity_ae_pos n c] with θ hθ
    apply propext
    change circleDensity (n+1) c θ ≠ 0 ↔ True
    simp [ne_of_gt hθ]
  rw [measure_congr h]
  exact angularProductMeasure_univ_pos (n+1)

/-- Actual normalized circle average of any integrable observable.
The factors (2π)^(-n) cancel between numerator and denominator. -/
noncomputable def normalizedCircleAverage (n : ℕ) (c : ℝ)
    (f : (Fin n → ℝ) → ℂ) : ℂ :=
  (∫ θ, (circleDensity n c θ:ℂ) * f θ ∂angularProductMeasure n) /
    (circleNormalizer n c : ℂ)

theorem normalizedCircleAverage_one (n : ℕ) (c : ℝ) (hc : 0<c) :
    normalizedCircleAverage (n+1) c (fun _ => 1) = 1 := by
  unfold normalizedCircleAverage circleNormalizer
  simp only [mul_one]
  rw [integral_complex_ofReal]
  exact div_self (Complex.ofReal_ne_zero.mpr (ne_of_gt (circleNormalizer_pos n c hc)))

end Normalization

section RadialEquation
variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def logIntegrand (n : ℕ) (c : ℝ) (D : ℕ)
    (x : I → ℂ) (θ : Fin (n+1) → ℝ) (l : Fin (n+1) → I) (i : I) : ℂ :=
  (c:ℂ) * angularJacobian (n+1) θ * weightedKernel c D x θ l *
    (singleLog x (circleValues θ) l i + 2*pairLog (circleValues θ) l i)

theorem logIntegrand_eq (n : ℕ) (c : ℝ) (D : ℕ)
    (x : I → ℂ) (θ : Fin (n+1) → ℝ) (l : Fin (n+1) → I) (i : I)
    (hD : (D:ℝ) = c*((Fintype.card I : ℝ)+(Fintype.card (Fin (n+1)) : ℝ)-1))
    (hx : ∀ j, ‖x j‖<1) (hθ : Function.Injective (circleValues θ)) :
    logIntegrand n c D x θ l i =
      xDerivativeIntegrand (n+1) c D x θ l i +
        ∑ a ∈ occurrences l i, angularJacobian (n+1) θ * angularQ n c D x θ l a := by
  have h := weightedKernel_differential c D x θ l i hD hx hθ
  rw [(weightedKernel_hasDerivAt_x c D x θ l i hx).deriv] at h
  have ha : ∀ a ∈ occurrences l i,
      deriv (fun t => weightedKernel c D x (Function.update θ a t) l) (θ a) /
          (point (θ a)*Complex.I) = angularQ n c D x θ l a := by
    intro a ha
    have hh := (weightedKernel_hasDerivAt_angle c D x θ l a hD hx
      (fun b hb => hθ.ne (Ne.symm hb))).deriv
    have hinst : (fun u v : Fin (n+1) => LinearOrder.toDecidableEq u v) =
      instDecidableEqFin (n+1) := Subsingleton.elim _ _
    simp only [hinst] at hh
    rw [hh, angularQ_formula]
    field_simp [point_ne_zero (θ a), Complex.I_ne_zero] <;> ring
  have hinst : (fun u v : Fin (n+1) => LinearOrder.toDecidableEq u v) =
      instDecidableEqFin (n+1) := Subsingleton.elim _ _
  simp only [hinst] at h
  rw [Finset.sum_congr rfl ha] at h
  have hh := congrArg (fun z => angularJacobian (n+1) θ * z) h
  unfold logIntegrand xDerivativeIntegrand
  rw [← Finset.mul_sum]
  linear_combination -hh

theorem logIntegrand_integral (n : ℕ) (c : ℝ) (hc : 0<c) (D : ℕ)
    (x : I → ℂ) (l : Fin (n+1) → I) (i : I)
    (hD : (D:ℝ) = c*((Fintype.card I : ℝ)+(Fintype.card (Fin (n+1)) : ℝ)-1))
    (hx : ∀ j, ‖x j‖<1) :
    (∫ θ, logIntegrand n c D x θ l i ∂angularProductMeasure (n+1)) =
      ∫ θ, xDerivativeIntegrand (n+1) c D x θ l i ∂angularProductMeasure (n+1) := by
  have he : (fun θ => logIntegrand n c D x θ l i) =ᵐ[angularProductMeasure (n+1)]
      (fun θ => xDerivativeIntegrand (n+1) c D x θ l i +
        ∑ a ∈ occurrences l i, angularJacobian (n+1) θ * angularQ n c D x θ l a) := by
    filter_upwards [ae_circleValues_injective n] with θ hθ
    exact logIntegrand_eq n c D x θ l i hD hx hθ
  have hI : Integrable (fun θ => xDerivativeIntegrand (n+1) c D x θ l i)
      (angularProductMeasure (n+1)) :=
    continuous_angular_integrable _ _ (xDerivativeIntegrand_continuous _ c hc D x l i hx)
  have hA : ∀ a, Integrable (fun θ => angularJacobian (n+1) θ * angularQ n c D x θ l a)
      (angularProductMeasure (n+1)) := fun a => continuous_mul_angular_integrable _ _ _
        (angularJacobian_continuous _) (angularQ_integrable n c hc D x l a hx)
  rw [integral_congr_ae he, integral_add hI (integrable_finset_sum _ (fun a _ => hA a)),
    integral_finset_sum _ (fun a _ => hA a)]
  simp only [angularQ_integral_jacobian_zero n c hc D x l _ hD hx, Finset.sum_const_zero, add_zero]

theorem logIntegrand_integrable (n : ℕ) (c : ℝ) (hc : 0<c) (D : ℕ)
    (x : I → ℂ) (l : Fin (n+1) → I) (i : I)
    (hD : (D:ℝ) = c*((Fintype.card I : ℝ)+(Fintype.card (Fin (n+1)) : ℝ)-1))
    (hx : ∀ j, ‖x j‖<1) :
    Integrable (fun θ => logIntegrand n c D x θ l i) (angularProductMeasure (n+1)) := by
  have he : (fun θ => logIntegrand n c D x θ l i) =ᵐ[angularProductMeasure (n+1)]
      (fun θ => xDerivativeIntegrand (n+1) c D x θ l i +
        ∑ a ∈ occurrences l i, angularJacobian (n+1) θ * angularQ n c D x θ l a) :=
    (ae_circleValues_injective n).mono (fun θ hθ => logIntegrand_eq n c D x θ l i hD hx hθ)
  apply Integrable.congr _ he.symm
  apply Integrable.add
  · exact continuous_angular_integrable _ _ (xDerivativeIntegrand_continuous _ c hc D x l i hx)
  · apply integrable_finset_sum
    intro a ha
    exact continuous_mul_angular_integrable _ _ _ (angularJacobian_continuous _)
      (angularQ_integrable n c hc D x l a hx)

noncomputable def circleIntegralSum (n : ℕ) (c : ℝ) (D : ℕ)
    (x : I → ℂ) (l : Fin n → I) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n), circleIntegralValue n c D x (l ∘ σ)

noncomputable def changedLabels (n : ℕ) (l : Fin n → I) (i j : I) : Fin n → I :=
  if h : ∃ a, l a = i then relabel l (Classical.choose h) j else l

theorem changedSum_changedLabels (n : ℕ) (x : I → ℂ) (y : Fin n → ℂ)
    (l : Fin n → I) (i j : I) :
    changedSum x y l i j = kernelSum x y (changedLabels n l i j) := by
  classical
  unfold changedSum changedLabels
  split <;> simp_all

noncomputable def sumIntegrand (n : ℕ) (c : ℝ) (D : ℕ)
    (x : I → ℂ) (θ : Fin n → ℝ) (l : Fin n → I) : ℂ :=
  angularJacobian n θ * circlePhi c D x θ * kernelSum x (circleValues θ) l

theorem sumIntegrand_eq (n : ℕ) (c : ℝ) (D : ℕ) (x : I → ℂ)
    (θ : Fin n → ℝ) (l : Fin n → I) :
    sumIntegrand n c D x θ l =
      ∑ σ : Equiv.Perm (Fin n), angularJacobian n θ * weightedKernel c D x θ (l ∘ σ) := by
  unfold sumIntegrand kernelSum permKernel weightedKernel circleKernel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ hσ
  ring

theorem sumIntegrand_integrable (n : ℕ) (c : ℝ) (hc : 0<c) (D : ℕ)
    (x : I → ℂ) (l : Fin n → I) (hx : ∀ j, ‖x j‖<1) :
    Integrable (fun θ => sumIntegrand n c D x θ l) (angularProductMeasure n) := by
  simp_rw [sumIntegrand_eq]
  exact integrable_finset_sum _ (fun σ _ => weightedKernel_jacobian_integrable n c hc D x _ hx)

theorem sumIntegrand_integral (n : ℕ) (c : ℝ) (hc : 0<c) (D : ℕ)
    (x : I → ℂ) (l : Fin n → I) (hx : ∀ j, ‖x j‖<1) :
    (∫ θ, sumIntegrand n c D x θ l ∂angularProductMeasure n) = circleIntegralSum n c D x l := by
  simp_rw [sumIntegrand_eq]
  rw [integral_finset_sum _ (fun σ _ => weightedKernel_jacobian_integrable n c hc D x _ hx)]
  rfl

noncomputable def radialAction (n : ℕ) (x : I → ℂ) (l : Fin n → I) (i : I)
    (f : (Fin n → I) → ℂ) : ℂ :=
  ∑ j ∈ Finset.univ.erase i,
      (((occurrences l i).card : ℂ) * (1+((occurrences l j).card : ℂ)) *
        (f l - f (changedLabels n l i j)) +
      ((occurrences l j).card : ℂ) * (1+((occurrences l i).card : ℂ)) *
        (f l - f (changedLabels n l j i))) / (x i-x j)

theorem radialAction_integral (n : ℕ) (c : ℝ) (hc : 0<c) (D : ℕ)
    (x : I → ℂ) (l : Fin n → I) (i : I) (hx : ∀ j, ‖x j‖<1) :
    (∫ θ, radialAction n x l i (fun m => sumIntegrand n c D x θ m)
      ∂angularProductMeasure n) =
      radialAction n x l i (circleIntegralSum n c D x) := by
  have hI := sumIntegrand_integrable n c hc D x
  unfold radialAction
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [integral_div, integral_add, integral_const_mul, integral_const_mul,
      integral_sub (hI _ hx) (hI _ hx), integral_sub (hI _ hx) (hI _ hx)]
    simp_rw [sumIntegrand_integral n c hc D x _ hx]
    · exact (Integrable.sub (hI _ hx) (hI _ hx)).const_mul _
    · exact (Integrable.sub (hI _ hx) (hI _ hx)).const_mul _
  · intro j hj
    exact (((Integrable.sub (hI _ hx) (hI _ hx)).const_mul _).add
      ((Integrable.sub (hI _ hx) (hI _ hx)).const_mul _)).div_const _

/-- Actual radial equation after all angular derivatives are
integrated out, for the finite permutation sum of circle integrals.
This closes the analytic transfer from (eq:exact) to the radial ODE. -/
theorem circleIntegralSum_radial (n : ℕ) (c : ℝ) (hc : 0<c) (D : ℕ)
    (x : I → ℂ) (l : Fin (n+1) → I) (i : I)
    (hD : (D:ℝ) = c*((Fintype.card I : ℝ)+(Fintype.card (Fin (n+1)) : ℝ)-1))
    (hx : ∀ j, ‖x j‖<1) (hinj : Function.Injective x) :
    HasDerivAt (fun z => circleIntegralSum (n+1) c D (Function.update x i z) l)
      ((c:ℂ)*radialAction (n+1) x l i (circleIntegralSum (n+1) c D x)) (x i) := by
  have hd := HasDerivAt.sum (u:=Finset.univ) (fun σ : Equiv.Perm (Fin (n+1)) => fun _ =>
      circleIntegralValue_hasDerivAt (n+1) c hc D x (l ∘ σ) i hx)
  apply hd.congr_deriv
  simp_rw [← logIntegrand_integral n c hc D x _ i hD hx]
  rw [← integral_finset_sum _ (fun σ _ => logIntegrand_integrable n c hc D x _ i hD hx)]
  have he : (fun θ => ∑ σ : Equiv.Perm (Fin (n+1)), logIntegrand n c D x θ (l ∘ σ) i) =ᵐ[
    angularProductMeasure (n+1)] (fun θ => (c:ℂ)*
      radialAction (n+1) x l i (fun m => sumIntegrand (n+1) c D x θ m)) := by
    filter_upwards [ae_circleValues_injective n] with θ hθ
    have hxy : ∀ a j, circleValues θ a ≠ x j := fun a j => Ne.symm (x_ne_point (θ a) (x j) (hx j))
    have h := completeLogSum_identity x (circleValues θ) l i hinj hθ hxy
    unfold logIntegrand weightedKernel circleKernel
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    change (c:ℂ) * (angularJacobian (n+1) θ *
      (∑ σ : Equiv.Perm (Fin (n+1)), circlePhi c D x θ *
        (kernel x (circleValues θ) (l ∘ σ) *
         (singleLog x (circleValues θ) (l ∘ σ) i + 2*pairLog (circleValues θ) (l ∘ σ) i)))) = _
    rw [← Finset.mul_sum]
    change (c:ℂ) * (angularJacobian (n+1) θ *
      (circlePhi c D x θ * completeLogSum x (circleValues θ) l i)) = _
    rw [h]
    unfold radialAction sumIntegrand
    simp_rw [changedSum_changedLabels, Finset.mul_sum]
    congr 1
    funext j
    ring
  rw [integral_congr_ae he, integral_const_mul, radialAction_integral (n+1) c hc D x l i hx]

/-- Normalized permutation average of the actual integral is also
a radial solution. -/
noncomputable def normalizedCircleSolution (n : ℕ) (c : ℝ) (D : ℕ)
    (x : I → ℂ) (l : Fin n → I) : ℂ :=
  circleIntegralSum n c D x l /
    ((Fintype.card (Equiv.Perm (Fin n)) : ℂ)*(circleNormalizer n c : ℂ))

theorem radialAction_div_const (n : ℕ) (x : I → ℂ) (l : Fin n → I) (i : I)
    (f : (Fin n → I) → ℂ) (q : ℂ) :
    radialAction n x l i (fun m => f m/q) = radialAction n x l i f/q := by
  unfold radialAction
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem normalizedCircleSolution_radial (n : ℕ) (c : ℝ) (hc : 0<c) (D : ℕ)
    (x : I → ℂ) (l : Fin (n+1) → I) (i : I)
    (hD : (D:ℝ) = c*((Fintype.card I : ℝ)+(Fintype.card (Fin (n+1)) : ℝ)-1))
    (hx : ∀ j, ‖x j‖<1) (hinj : Function.Injective x) :
    HasDerivAt (fun z => normalizedCircleSolution (n+1) c D (Function.update x i z) l)
      ((c:ℂ)*radialAction (n+1) x l i (normalizedCircleSolution (n+1) c D x)) (x i) := by
  unfold normalizedCircleSolution
  rw [radialAction_div_const]
  rw [← mul_div_assoc]
  exact (circleIntegralSum_radial n c hc D x l i hD hx hinj).div_const _

end RadialEquation

section Rotation

/-- Coordinate-periodicity is the exact condition needed for
translation invariance of integration over a complete angular
period. -/
def coordinatePeriodic (n : ℕ) (f : (Fin n → ℝ) → ℂ) : Prop :=
  ∀ θ a, Function.Periodic (fun t => f (Function.update θ a t)) (2*Real.pi)

theorem integral_coordinate_shift (n : ℕ) (f : (Fin (n+1) → ℝ) → ℂ)
    (hf : Continuous f) (hp : coordinatePeriodic (n+1) f) (a : Fin (n+1)) (φ : ℝ) :
    (∫ θ, f (Function.update θ a (θ a+φ)) ∂angularProductMeasure (n+1)) =
      ∫ θ, f θ ∂angularProductMeasure (n+1) := by
  have hs : Continuous (fun θ : Fin (n+1) → ℝ => Function.update θ a (θ a+φ)) :=
    continuous_id.update a ((continuous_apply a).add continuous_const)
  have hi : Integrable (fun θ => f (Function.update θ a (θ a+φ))) (angularProductMeasure (n+1)) :=
    continuous_angular_integrable _ _ (hf.comp hs)
  have hI := continuous_angular_integrable _ _ hf
  apply sub_eq_zero.mp
  rw [← integral_sub hi hI]
  apply integral_angular_coordinate_zero n a _ (hi.sub hI)
  intro θ
  have he : ∀ t, Function.update (Function.update θ a t) a
      ((Function.update θ a t) a+φ) = Function.update θ a (t+φ) := by
    intro t
    funext b
    by_cases hb:b=a <;> simp [hb]
  change (∫ t, f (Function.update (Function.update θ a t) a ((Function.update θ a t) a+φ)) -
    f (Function.update θ a t) ∂angularMeasure) = 0
  simp_rw [he]
  rw [integral_sub]
  · unfold angularMeasure
    rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le,
        ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
        intervalIntegral.integral_comp_add_right (f := fun t => f (Function.update θ a t)) φ]
    have h := (hp θ a).intervalIntegral_add_eq φ 0
    rw [zero_add] at h
    rw [zero_add, add_comm (2*Real.pi) φ, h, sub_self]
  · have hcont : Continuous (fun t : ℝ => f (Function.update θ a (t+φ))) := hf.comp
      ((continuous_const : Continuous (fun _ : ℝ => θ)).update a
        (continuous_id.add (continuous_const : Continuous (fun _ : ℝ => φ))))
    have h := hcont.intervalIntegrable (μ:=volume) 0 (2*Real.pi)
    rwa [intervalIntegrable_iff, uIoc_of_le Real.two_pi_pos.le] at h
  · have hcont : Continuous (fun t : ℝ => f (Function.update θ a t)) := hf.comp
      ((continuous_const : Continuous (fun _ : ℝ => θ)).update a continuous_id)
    have h := hcont.intervalIntegrable (μ:=volume) 0 (2*Real.pi)
    rwa [intervalIntegrable_iff, uIoc_of_le Real.two_pi_pos.le] at h

def shiftOn (n : ℕ) (S : Finset (Fin n)) (φ : ℝ) (θ : Fin n → ℝ) : Fin n → ℝ :=
  fun a => if a∈S then θ a+φ else θ a

theorem shiftOn_continuous (n : ℕ) (S : Finset (Fin n)) (φ : ℝ) :
    Continuous (shiftOn n S φ) := by
  apply continuous_pi
  intro a
  by_cases h:a∈S
  · simpa [shiftOn,h] using ((continuous_apply a).add (continuous_const : Continuous (fun _ : Fin n → ℝ => φ)))
  · simpa [shiftOn,h] using (continuous_apply a : Continuous (fun θ : Fin n → ℝ => θ a))

theorem shiftOn_coordinatePeriodic (n : ℕ) (f : (Fin n → ℝ) → ℂ)
    (hp : coordinatePeriodic n f) (S : Finset (Fin n)) (φ : ℝ) :
    coordinatePeriodic n (fun θ => f (shiftOn n S φ θ)) := by
  intro θ a t
  have he : ∀ t, shiftOn n S φ (Function.update θ a t) =
      Function.update (shiftOn n S φ θ) a (if a∈S then t+φ else t) := by
    intro t
    funext b
    by_cases hb:b=a
    · subst b; simp [shiftOn]
    · simp [shiftOn,hb]
  change f (shiftOn n S φ (Function.update θ a (t+2*Real.pi))) =
    f (shiftOn n S φ (Function.update θ a t))
  simp only [he]
  by_cases h:a∈S
  · simp only [h,if_true]
    rw [add_right_comm]
    exact hp (shiftOn n S φ θ) a (t+φ)
  · simpa [h] using hp (shiftOn n S φ θ) a t

theorem integral_shiftOn (n : ℕ) (f : (Fin (n+1) → ℝ) → ℂ)
    (hf : Continuous f) (hp : coordinatePeriodic (n+1) f)
    (S : Finset (Fin (n+1))) (φ : ℝ) :
    (∫ θ, f (shiftOn (n+1) S φ θ) ∂angularProductMeasure (n+1)) =
      ∫ θ, f θ ∂angularProductMeasure (n+1) := by
  induction S using Finset.induction_on with
  | empty =>
    have he : shiftOn (n+1) ∅ φ = id := by
      funext θ a
      simp [shiftOn]
    rw [he]
    rfl
  | @insert a S ha ih =>
    have he : ∀ θ, shiftOn (n+1) (insert a S) φ θ =
        shiftOn (n+1) S φ (Function.update θ a (θ a+φ)) := by
      intro θ
      funext b
      by_cases hb:b=a
      · subst b
        simp [shiftOn,ha]
      · simp [shiftOn,hb]
    simp_rw [he]
    rw [integral_coordinate_shift n (fun θ => f (shiftOn (n+1) S φ θ))
      (hf.comp (shiftOn_continuous _ S φ)) (shiftOn_coordinatePeriodic _ f hp S φ)]
    exact ih

theorem integral_simultaneous_rotation (n : ℕ) (f : (Fin (n+1) → ℝ) → ℂ)
    (hf : Continuous f) (hp : coordinatePeriodic (n+1) f) (φ : ℝ) :
    (∫ θ, f (fun a => θ a+φ) ∂angularProductMeasure (n+1)) =
      ∫ θ, f θ ∂angularProductMeasure (n+1) := by
  have he : shiftOn (n+1) Finset.univ φ = fun θ a => θ a+φ := by
    funext θ a
    simp [shiftOn]
  simpa only [he] using integral_shiftOn n f hf hp Finset.univ φ

theorem circleDensity_periodic_update (n : ℕ) (c : ℝ) (θ : Fin n → ℝ) (a : Fin n) :
    Function.Periodic (fun t => circleDensity n c (Function.update θ a t)) (2*Real.pi) := by
  intro t
  have he : ∀ b, point (Function.update θ a (t+2*Real.pi) b) =
      point (Function.update θ a t b) := by
    intro b
    by_cases h:b=a
    · subst b; simp only [Function.update_self,point_periodic t]
    · simp only [Function.update_of_ne h]
  change circleDensity n c (Function.update θ a (t+2*Real.pi)) = circleDensity n c (Function.update θ a t)
  simp only [circleDensity,he]

theorem circleDensity_rotation (n : ℕ) (c : ℝ) (θ : Fin n → ℝ) (φ : ℝ) :
    circleDensity n c (fun a => θ a+φ) = circleDensity n c θ := by
  unfold circleDensity
  apply Finset.prod_congr rfl
  intro a ha
  apply Finset.prod_congr rfl
  intro b hb
  simp only [point_add,← sub_mul,norm_mul,norm_point,mul_one]

noncomputable def angularMonomial (n : ℕ) (m : Fin n → ℤ) (θ : Fin n → ℝ) : ℂ :=
  ∏ a, point (θ a) ^ (m a)

theorem angularMonomial_continuous (n : ℕ) (m : Fin n → ℤ) :
    Continuous (angularMonomial n m) := by
  unfold angularMonomial
  apply continuous_finset_prod
  intro a ha
  exact (point_continuous.comp (continuous_apply a)).zpow₀ (m a) (fun θ => Or.inl (point_ne_zero _))

theorem angularMonomial_periodic_update (n : ℕ) (m : Fin n → ℤ) :
    coordinatePeriodic n (angularMonomial n m) := by
  intro θ a t
  have he : ∀ b, point (Function.update θ a (t+2*Real.pi) b) =
      point (Function.update θ a t b) := by
    intro b
    by_cases h:b=a
    · subst b; simp only [Function.update_self,point_periodic t]
    · simp only [Function.update_of_ne h]
  change angularMonomial n m (Function.update θ a (t+2*Real.pi)) = angularMonomial n m (Function.update θ a t)
  simp only [angularMonomial,he]

theorem angularMonomial_rotation (n : ℕ) (m : Fin n → ℤ) (θ : Fin n → ℝ) (φ : ℝ) :
    angularMonomial n m (fun a => θ a+φ) =
      (point φ)^(∑ a, m a) * angularMonomial n m θ := by
  unfold angularMonomial
  simp only [point_add,mul_zpow,Finset.prod_mul_distrib]
  have hp : ∀ S : Finset (Fin n), (∏ a ∈ S, point φ ^ m a) = point φ ^ ∑ a ∈ S, m a := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih => rw [Finset.prod_insert ha,Finset.sum_insert ha,ih,zpow_add₀ (point_ne_zero φ)]
  rw [hp]
  ring

theorem point_pow_pi_div (d : ℤ) (hd : d≠0) :
    point (Real.pi/(d:ℝ))^d = -1 := by
  unfold point
  rw [← Complex.exp_int_mul]
  push_cast
  have h : (d:ℂ) ≠ 0 := by exact_mod_cast hd
  have he : (d:ℂ)*((Real.pi:ℂ)/(d:ℂ)*Complex.I) = (Real.pi:ℂ)*Complex.I := by
    field_simp
  rw [he, Complex.exp_pi_mul_I]

/-- Vanishing of the true normalized Laurent moment in any nonzero
total degree. This uses simultaneous angular rotation of the
actual product measure, not an assumed abstract moment functional. -/
theorem normalizedCircleAverage_monomial_zero (n : ℕ) (c : ℝ) (m : Fin (n+1) → ℤ)
    (hc : 0<c) (hm : ∑ a, m a ≠ 0) :
    normalizedCircleAverage (n+1) c (angularMonomial (n+1) m) = 0 := by
  let f := fun θ => (circleDensity (n+1) c θ:ℂ) * angularMonomial (n+1) m θ
  have hf : Continuous f := (Complex.continuous_ofReal.comp (circleDensity_continuous _ c hc)).mul
    (angularMonomial_continuous _ m)
  have hp : coordinatePeriodic (n+1) f := by
    intro θ a t
    change (circleDensity _ c (Function.update θ a (t+2*Real.pi)):ℂ) * angularMonomial _ m (Function.update θ a (t+2*Real.pi)) =
      (circleDensity _ c (Function.update θ a t):ℂ) * angularMonomial _ m (Function.update θ a t)
    have h1 := circleDensity_periodic_update _ c θ a t
    have h2 := angularMonomial_periodic_update _ m θ a t
    exact congrArg₂ (fun (r : ℝ) (z : ℂ) => (r:ℂ)*z) h1 h2
  have h := integral_simultaneous_rotation n f hf hp (Real.pi/(↑(∑ a, m a):ℝ))
  have he : ∀ θ, f (fun a => θ a+Real.pi/(↑(∑ a, m a):ℝ)) = -f θ := by
    intro θ
    unfold f
    rw [circleDensity_rotation,angularMonomial_rotation,point_pow_pi_div _ hm]
    ring
  simp_rw [he] at h
  rw [integral_neg] at h
  have hzero : (∫ θ, f θ ∂angularProductMeasure (n+1)) = 0 := by linear_combination (-1/2:ℂ)*h
  unfold normalizedCircleAverage
  change (∫ θ, f θ ∂angularProductMeasure (n+1)) / _ = 0
  rw [hzero,zero_div]

end Rotation

section LaurentExtraction

theorem angularMonomial_norm (n : ℕ) (m : Fin n → ℤ) (θ : Fin n → ℝ) :
    ‖angularMonomial n m θ‖ = 1 := by
  unfold angularMonomial
  simp [norm_prod,norm_zpow,norm_point]

/-- The finite shell of nonnegative exponents whose total is nD.
It is explicitly constructed from bounded integer coordinates. -/
def degreeShell (n D : ℕ) : Finset (Fin n → ℕ) :=
  (Finset.univ.image (fun m : Fin n → Fin (n*D+1) => fun a => (m a : ℕ))).filter
    (fun m => ∑ a,m a = n*D)

theorem mem_degreeShell (n D : ℕ) (m : Fin n → ℕ) :
    m ∈ degreeShell n D ↔ ∑ a,m a = n*D := by
  unfold degreeShell
  simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
  refine ⟨And.right,fun hm => ⟨?_,hm⟩⟩
  let u : Fin n → Fin (n*D+1) := fun a => ⟨m a, by
    have h : m a ≤ ∑ b,m b := Finset.single_le_sum (fun b _ => Nat.zero_le (m b)) (Finset.mem_univ a)
    omega⟩
  exact ⟨u,rfl⟩

/-- Absolute summability of arbitrary Laurent coefficients suffices
to justify termwise integration against the actual finite density.
Rotation then removes all but the finite shell of total degree
zero. The observable is the actual convergent angular series. -/
theorem normalizedCircleAverage_series_shell (n D : ℕ) (c : ℝ) (hc : 0<c)
    (coeff : (Fin (n+1) → ℕ) → ℂ) (hcoeff : Summable (fun m => ‖coeff m‖)) :
    normalizedCircleAverage (n+1) c
      (fun θ => ∑' m, coeff m * angularMonomial (n+1) (fun a => (D:ℤ)-(m a:ℤ)) θ) =
    ∑ m ∈ degreeShell (n+1) D,
      coeff m * normalizedCircleAverage (n+1) c
        (angularMonomial (n+1) (fun a => (D:ℤ)-(m a:ℤ))) := by
  let term := fun (m : Fin (n+1) → ℕ) (θ : Fin (n+1) → ℝ) =>
    (circleDensity (n+1) c θ:ℂ) * (coeff m * angularMonomial (n+1) (fun a => (D:ℤ)-(m a:ℤ)) θ)
  have hi : ∀ m, Integrable (term m) (angularProductMeasure (n+1)) := by
    intro m
    exact continuous_angular_integrable _ _
      ((Complex.continuous_ofReal.comp (circleDensity_continuous _ c hc)).mul
        (continuous_const.mul (angularMonomial_continuous _ _)))
  have hm : ∀ m, (∫ θ, ‖term m θ‖ ∂angularProductMeasure (n+1)) =
      (circleNormalizer (n+1) c) * ‖coeff m‖ := by
    intro m
    unfold term
    simp_rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (circleDensity_nonneg _ c _),angularMonomial_norm,mul_one]
    rw [integral_mul_const]
    rfl
  have hs : Summable (fun m => ∫ θ, ‖term m θ‖ ∂angularProductMeasure (n+1)) := by
    simp_rw [hm]
    exact hcoeff.mul_left _
  have heq := integral_tsum_of_summable_integral_norm hi hs
  unfold normalizedCircleAverage
  have hfun : (fun θ => (circleDensity (n+1) c θ:ℂ) *
      (∑' m, coeff m * angularMonomial (n+1) (fun a => (D:ℤ)-(m a:ℤ)) θ)) =
      (fun θ => ∑' m, term m θ) := by
    funext θ
    unfold term
    rw [tsum_mul_left]
  rw [hfun,← heq,← tsum_div_const]
  have ht : ∀ m, (∫ θ, term m θ ∂angularProductMeasure (n+1)) / (circleNormalizer (n+1) c:ℂ) =
      coeff m * ((∫ θ, (circleDensity (n+1) c θ:ℂ) *
        angularMonomial (n+1) (fun a => (D:ℤ)-(m a:ℤ)) θ ∂angularProductMeasure (n+1)) /
        (circleNormalizer (n+1) c:ℂ)) := by
    intro m
    unfold term
    simp_rw [mul_left_comm ((circleDensity _ _ _:ℝ):ℂ) (coeff m)]
    rw [integral_const_mul,mul_div_assoc]
  simp_rw [ht]
  apply tsum_eq_sum
  intro m hm
  have hdeg : (∑ a : Fin (n+1), ((D:ℤ)-(m a:ℤ))) ≠ 0 := by
    intro he
    apply hm
    rw [mem_degreeShell]
    rw [Finset.sum_sub_distrib] at he
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
    have hcast : (∑ a, (m a:ℤ)) = ((∑ a,m a:ℕ):ℤ) := by norm_cast
    rw [hcast,sub_eq_zero] at he
    exact_mod_cast he.symm
  have hz := normalizedCircleAverage_monomial_zero n c (fun a => (D:ℤ)-(m a:ℤ)) hc hdeg
  unfold normalizedCircleAverage at hz
  rw [hz,mul_zero]

end LaurentExtraction

section Permutation

noncomputable def fullCircleDensity (n : ℕ) (c : ℝ) (θ : Fin n → ℝ) : ℝ :=
  ∏ a, ∏ b, if a=b then 1 else ‖point (θ a)-point (θ b)‖^(2*c)

theorem circleDensity_all_pairs (n : ℕ) (c : ℝ) (θ : Fin n → ℝ) :
    circleDensity n c θ =
      ∏ a, ∏ b, if a<b then ‖point (θ a)-point (θ b)‖^(2*c) else 1 := by
  unfold circleDensity
  simp only [Finset.prod_filter,Finset.mem_univ,true_and]

theorem fullCircleDensity_sq (n : ℕ) (c : ℝ) (θ : Fin n → ℝ) :
    fullCircleDensity n c θ = circleDensity n c θ ^ 2 := by
  let F := fun (a b : Fin n) => if a<b then ‖point (θ a)-point (θ b)‖^(2*c) else 1
  have h : ∀ a b, (if a=b then 1 else ‖point (θ a)-point (θ b)‖^(2*c)) =
      F a b * F b a := by
    intro a b
    rcases lt_trichotomy a b with hab | hab | hab
    · simp [F,hab,ne_of_lt hab,not_lt_of_gt hab]
    · subst b
      simp [F]
    · simp [F,hab,ne_of_gt hab,not_lt_of_gt hab,norm_sub_rev]
  unfold fullCircleDensity
  simp_rw [h,Finset.prod_mul_distrib]
  rw [pow_two, circleDensity_all_pairs]
  change (∏ a, ∏ b, F a b)*(∏ a, ∏ b, F b a) = _
  rw [Finset.prod_comm (f:=fun a b => F b a)]

theorem fullCircleDensity_perm (n : ℕ) (c : ℝ) (θ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    fullCircleDensity n c (θ ∘ σ) = fullCircleDensity n c θ := by
  unfold fullCircleDensity
  apply Fintype.prod_equiv σ
  intro a
  apply Fintype.prod_equiv σ
  intro b
  simp

theorem circleDensity_perm (n : ℕ) (c : ℝ) (θ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    circleDensity n c (θ ∘ σ) = circleDensity n c θ := by
  have h := fullCircleDensity_perm n c θ σ
  rw [fullCircleDensity_sq, fullCircleDensity_sq] at h
  have h1 := circleDensity_nonneg n c (θ ∘ σ)
  have h2 := circleDensity_nonneg n c θ
  nlinarith

theorem integral_perm_angles (n : ℕ) (f : (Fin n → ℝ) → ℂ) (σ : Equiv.Perm (Fin n)) :
    (∫ θ, f (θ ∘ σ) ∂angularProductMeasure n) = ∫ θ, f θ ∂angularProductMeasure n := by
  let E : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ
  have hE : MeasurePreserving E (angularProductMeasure n) (angularProductMeasure n) :=
    measurePreserving_piCongrLeft (fun _ : Fin n => angularMeasure) σ
  rw [← hE.integral_comp']
  apply integral_congr_ae
  exact ae_of_all _ (fun θ => by
    change f (E θ ∘ σ) = f θ
    apply congrArg f
    funext a
    exact MeasurableEquiv.piCongrLeft_apply_apply σ (β:=fun _ : Fin n => ℝ) θ a)

theorem normalizedCircleAverage_perm (n : ℕ) (c : ℝ)
    (f : (Fin n → ℝ) → ℂ) (σ : Equiv.Perm (Fin n)) :
    normalizedCircleAverage n c (fun θ => f (θ ∘ σ)) = normalizedCircleAverage n c f := by
  unfold normalizedCircleAverage
  congr 1
  have h := integral_perm_angles n (fun θ => (circleDensity n c θ:ℂ)*f θ) σ
  simp_rw [circleDensity_perm] at h
  exact h

end Permutation

section KernelObservable
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Identification of the pair product in the analytic weight with
the real nonnegative density. -/
theorem circlePhi_density (n : ℕ) (c : ℝ) (D : ℕ) (x : I → ℂ) (θ : Fin n → ℝ) :
    circlePhi c D x θ =
      (∏ a, point (θ a)^D) * (∏ a, ∏ j, binomialFactor c (θ a) (x j)) *
      (circleDensity n c θ:ℂ) := by
  rw [circlePhi_factorization]
  congr 1
  unfold circleDensity
  simp only [Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro a ha
  apply Finset.prod_congr rfl
  intro b hb
  rw [pairWeight_real,Complex.normSq_eq_norm_sq,← Real.rpow_natCast_mul (norm_nonneg _) 2]
  norm_num

/-- Rational factor with its angular Jacobian is the ordinary
one-variable generating-function denominator in y inverse. -/
theorem point_mul_P_eq (x : ℂ) (t : ℝ) (hx : ‖x‖<1) :
    point t * P x (point t) = (1-x/point t)⁻¹ := by
  unfold P
  have h : 1-x/point t = (point t-x)/point t := by
    field_simp [point_ne_zero t]
  rw [h,inv_div,div_eq_mul_inv]

noncomputable def generatingObservable (n : ℕ) (c : ℝ) (D : ℕ)
    (x : I → ℂ) (l : Fin n → I) (θ : Fin n → ℝ) : ℂ :=
  ∏ a, point (θ a)^D * (∏ j, binomialFactor c (θ a) (x j)) /
    (1-x (l a)/point (θ a))

theorem generatingObservable_eq_kernel (n : ℕ) (c : ℝ) (D : ℕ)
    (x : I → ℂ) (l : Fin n → I) (θ : Fin n → ℝ) (hx : ∀ j, ‖x j‖<1) :
    (circleDensity n c θ:ℂ) * generatingObservable n c D x l θ =
      angularJacobian n θ * weightedKernel c D x θ l := by
  unfold weightedKernel angularJacobian circleKernel kernel circleValues generatingObservable
  rw [circlePhi_density]
  simp_rw [div_eq_mul_inv,Finset.prod_mul_distrib]
  have h : (∏ a, point (θ a))*(∏ a, P (x (l a)) (point (θ a))) =
      ∏ a, (1-x (l a)/point (θ a))⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun a _ => point_mul_P_eq _ _ (hx _))
  simp only [div_eq_mul_inv] at h
  rw [← h]
  simp only [Function.comp_apply]
  ring

theorem generatingObservable_integral (n : ℕ) (c : ℝ) (D : ℕ)
    (x : I → ℂ) (l : Fin n → I) (hx : ∀ j, ‖x j‖<1) :
    normalizedCircleAverage n c (generatingObservable n c D x l) =
      circleIntegralValue n c D x l / (circleNormalizer n c:ℂ) := by
  unfold normalizedCircleAverage circleIntegralValue
  simp_rw [generatingObservable_eq_kernel n c D x l _ hx]

theorem generatingObservable_perm (n : ℕ) (c : ℝ) (D : ℕ)
    (x : I → ℂ) (l : Fin n → I) (σ : Equiv.Perm (Fin n)) (θ : Fin n → ℝ) :
    generatingObservable n c D x (l ∘ σ) θ =
      generatingObservable n c D x l (θ ∘ σ.symm) := by
  unfold generatingObservable
  apply Fintype.prod_equiv σ
  intro a
  simp

theorem circleIntegralValue_perm (n : ℕ) (c : ℝ) (D : ℕ)
    (x : I → ℂ) (l : Fin n → I) (σ : Equiv.Perm (Fin n)) (hx : ∀ j, ‖x j‖<1) :
    circleIntegralValue n c D x (l ∘ σ) = circleIntegralValue n c D x l := by
  unfold circleIntegralValue
  simp_rw [← generatingObservable_eq_kernel n c D x _ _ hx]
  simp_rw [generatingObservable_perm n c D x l σ]
  have h := integral_perm_angles n (fun θ => (circleDensity n c θ:ℂ) *
    generatingObservable n c D x l θ) σ.symm
  simp_rw [circleDensity_perm] at h
  exact h

theorem normalizedCircleSolution_eq_observable (n : ℕ) (c : ℝ) (D : ℕ)
    (x : I → ℂ) (l : Fin n → I) (hx : ∀ j, ‖x j‖<1) :
    normalizedCircleSolution n c D x l = normalizedCircleAverage n c (generatingObservable n c D x l) := by
  unfold normalizedCircleSolution circleIntegralSum
  simp_rw [circleIntegralValue_perm n c D x l _ hx]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul, generatingObservable_integral n c D x l hx]
  have h : (Fintype.card (Equiv.Perm (Fin n)):ℂ)≠0 := by
    exact normalization_nonzero
  exact mul_div_mul_left _ _ h

/-- With an absolutely convergent expansion of the actual generating
observable, the normalized radial solution equals its finite shell.
The explicit convergence/identification hypotheses here refer only
to the scalar binomial generating series, not the radial equation. -/
theorem normalizedCircleSolution_eq_shell (n D : ℕ) (c : ℝ) (hc : 0<c)
    (x : I → ℂ) (l : Fin (n+1) → I) (hx : ∀ j, ‖x j‖<1)
    (coeff : (Fin (n+1) → ℕ) → ℂ) (hcoeff : Summable (fun m => ‖coeff m‖))
    (hexp : ∀ θ, generatingObservable (n+1) c D x l θ =
      ∑' m, coeff m * angularMonomial (n+1) (fun a => (D:ℤ)-(m a:ℤ)) θ) :
    normalizedCircleSolution (n+1) c D x l =
      ∑ m ∈ degreeShell (n+1) D,
        coeff m * normalizedCircleAverage (n+1) c
          (angularMonomial (n+1) (fun a => (D:ℤ)-(m a:ℤ))) := by
  rw [normalizedCircleSolution_eq_observable _ c D x l hx]
  rw [show generatingObservable (n+1) c D x l = fun θ => ∑' m,
    coeff m * angularMonomial (n+1) (fun a => (D:ℤ)-(m a:ℤ)) θ from funext hexp]
  exact normalizedCircleAverage_series_shell n D c hc coeff hcoeff

end KernelObservable

section RowSeries

/-- Absolute convergence is preserved by the finite tensor product
of independently indexed coefficient families. -/
theorem summable_norm_row_product (n : ℕ) (v : Fin n → ℕ → ℂ)
    (hv : ∀ a, Summable (fun k => ‖v a k‖)) :
    Summable (fun m : Fin n → ℕ => ‖∏ a, v a (m a)‖) := by
  induction n with
  | zero =>
    letI : Fintype (Fin 0 → ℕ) := Fintype.ofFinite _
    exact (hasSum_fintype _).summable
  | succ n ih =>
    let E := Fin.consEquiv (fun _ : Fin (n+1) => ℕ)
    apply E.summable_iff.mp
    have ht := ih (fun a => v a.succ) (fun a => hv a.succ)
    have h := (hv 0).mul_norm ht
    have he : (fun m : ℕ × (Fin n → ℕ) => ‖∏ a, v a (E m a)‖) =
      (fun m => ‖v 0 m.1 * ∏ a : Fin n, v a.succ (m.2 a)‖) := by
      funext m
      rw [Fin.prod_univ_succ]
      simp [E,Fin.consEquiv_apply]
    simpa only [Function.comp_def,he] using h

theorem tsum_row_product (n : ℕ) (v : Fin n → ℕ → ℂ)
    (hv : ∀ a, Summable (fun k => ‖v a k‖)) :
    (∏ a, ∑' k, v a k) = ∑' m : Fin n → ℕ, ∏ a, v a (m a) := by
  induction n with
  | zero =>
    letI : Fintype (Fin 0 → ℕ) := Fintype.ofFinite _
    rw [tsum_fintype]
    simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, ih (fun a => v a.succ) (fun a => hv a.succ)]
    rw [tsum_mul_tsum_of_summable_norm (hv 0)
      (summable_norm_row_product n (fun a => v a.succ) (fun a => hv a.succ))]
    let E := Fin.consEquiv (fun _ : Fin (n+1) => ℕ)
    rw [← E.tsum_eq]
    apply tsum_congr
    intro m
    rw [Fin.prod_univ_succ]
    simp [E,Fin.consEquiv_apply]

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Reduction of the actual multivariable expansion and absolute
summability to the one-variable generating function in each slot.
No multivariable expansion or coefficient extraction is assumed. -/
theorem normalizedCircleSolution_eq_row_shell (n D : ℕ) (c : ℝ) (hc : 0<c)
    (x : I → ℂ) (l : Fin (n+1) → I) (hx : ∀ j, ‖x j‖<1)
    (B : Fin (n+1) → ℕ → ℂ) (hB : ∀ a, Summable (fun k => ‖B a k‖))
    (hrow : ∀ a t, (∏ j, binomialFactor c t (x j))/(1-x (l a)/point t) =
      ∑' k, B a k * (point t)^(-(k:ℤ))) :
    normalizedCircleSolution (n+1) c D x l =
      ∑ m ∈ degreeShell (n+1) D,
        (∏ a, B a (m a)) * normalizedCircleAverage (n+1) c
          (angularMonomial (n+1) (fun a => (D:ℤ)-(m a:ℤ))) := by
  apply normalizedCircleSolution_eq_shell n D c hc x l hx
    (fun m => ∏ a, B a (m a)) (summable_norm_row_product _ B hB)
  intro θ
  let v := fun (a : Fin (n+1)) k => B a k * point (θ a)^((D:ℤ)-(k:ℤ))
  have hv : ∀ a, Summable (fun k => ‖v a k‖) := by
    intro a
    simpa [v,norm_mul,norm_zpow,norm_point] using hB a
  have he : ∀ a, point (θ a)^D * (∏ j, binomialFactor c (θ a) (x j)) /
      (1-x (l a)/point (θ a)) = ∑' k, v a k := by
    intro a
    rw [mul_div_assoc, hrow a (θ a),← tsum_mul_left]
    apply tsum_congr
    intro k
    unfold v
    rw [sub_eq_add_neg,zpow_add₀ (point_ne_zero _),zpow_natCast]
    ring
  unfold generatingObservable
  simp_rw [he]
  rw [tsum_row_product _ v hv]
  apply tsum_congr
  intro m
  unfold v angularMonomial
  rw [Finset.prod_mul_distrib]

end RowSeries

section ScalarBinomial
open scoped NNReal
open AVCheck.High AVCheck.ActualSymmetric AVCheck.ActualBinomialSeries

theorem one_sub_cpow_slit (z : ℂ) (hz : ‖z‖<1) : 1-z ∈ Complex.slitPlane := by
  rw [sub_eq_add_neg]
  exact Complex.mem_slitPlane_of_norm_lt_one (by simpa using hz)

theorem iteratedDeriv_one_sub_cpow (c : ℂ) (k : ℕ) (z : ℂ) (hz : ‖z‖<1) :
    iteratedDeriv k (fun w : ℂ => (1-w)^c) z =
      (-1:ℂ)^k * (∏ j ∈ Finset.range k, (c-(j:ℂ))) * (1-z)^(c-(k:ℂ)) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have hn : ∀ᶠ w in nhds z, ‖w‖<1 :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds hz
    have he : iteratedDeriv k (fun w : ℂ => (1-w)^c) =ᶠ[nhds z]
        (fun w => (-1:ℂ)^k * (∏ j ∈ Finset.range k, (c-(j:ℂ))) * (1-w)^(c-(k:ℂ))) :=
      hn.mono (fun w hw => ih w hw)
    rw [iteratedDeriv_succ,he.deriv_eq]
    have harg : HasDerivAt (fun w : ℂ => 1-w) (-1) z := by
      simpa using (hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z)
    have h := (hasDerivAt_cpow_log (c-(k:ℂ)) harg (one_sub_cpow_slit z hz)).const_mul
      ((-1:ℂ)^k * ∏ j ∈ Finset.range k, (c-(j:ℂ)))
    rw [h.deriv, pow_succ, Finset.prod_range_succ, Nat.cast_succ]
    have hnz := Complex.slitPlane_ne_zero (one_sub_cpow_slit z hz)
    have hp : (1-z)^(c-(k:ℂ)-1) = (1-z)^(c-(k:ℂ))/(1-z) := by
      rw [Complex.cpow_sub _ _ hnz, Complex.cpow_one]
    rw [← sub_sub, hp]
    ring

/-- The actual scalar binomial series on the full open unit disk,
obtained from the complex Cauchy theorem and explicit iterated
derivatives, not assumed as an analytic expansion. -/
theorem binomialH_hasSum_cpow (c z : ℂ) (hz : ‖z‖<1) :
    HasSum (fun k => binomialH c k * z^k) ((1-z)^c) ∧
      Summable (fun k => ‖binomialH c k * z^k‖) := by
  let r : ℝ≥0 := ⟨(‖z‖+1)/2, by positivity⟩
  have hr : 0<r := by exact_mod_cast (show 0 < (‖z‖+1)/2 by positivity)
  have hr₁ : (r:ℝ)<1 := by dsimp [r]; linarith
  have hzr : ‖z‖ < (r:ℝ) := by dsimp [r]; linarith
  let f := fun w : ℂ => (1-w)^c
  have hd : DifferentiableOn ℂ f (Metric.closedBall 0 r) := by
    intro w hw
    have hw' : ‖w‖<1 := lt_of_le_of_lt (by simpa [Metric.mem_closedBall,dist_zero_right] using hw) hr₁
    have hh : HasDerivAt (fun v : ℂ => 1-v) (-1) w := by
      simpa using (hasDerivAt_const w (1:ℂ)).sub (hasDerivAt_id w)
    exact (hasDerivAt_cpow_log c hh (one_sub_cpow_slit w hw')).differentiableAt.differentiableWithinAt
  let p := cauchyPowerSeries f 0 r
  have hp : HasFPowerSeriesOnBall f p 0 r := hd.hasFPowerSeriesOnBall hr
  have hz' : z ∈ EMetric.ball (0:ℂ) r := by
    rw [Metric.emetric_ball_nnreal]
    simpa [Metric.mem_ball,dist_zero_right] using hzr
  have he : ∀ k, p k (fun _ => z) = binomialH c k * z^k := by
    intro k
    have hh := hp.factorial_smul 1 k
    simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff,Finset.prod_const, Finset.card_univ,
      Fintype.card_fin,smul_eq_mul,nsmul_eq_mul,one_pow,one_mul] at hh
    rw [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_one_sub_cpow c k 0 (by norm_num)] at hh
    simp only [sub_zero,one_cpow,mul_one] at hh
    rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff]
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    unfold binomialH binomEval
    have hn : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    field_simp [hn]
    linear_combination z^k * hh
  constructor
  · have hs := hp.hasSum_sub hz'
    simp only [sub_zero] at hs
    simpa only [he,f] using hs
  · have hs := p.summable_norm_apply (EMetric.ball_subset_ball hp.r_le hz')
    simpa only [he] using hs

/-- Absolute analytic evaluation of a literal formal power series.
This definition is used to connect the formal binomial coefficients
to the actual scalar values on the unit circles. -/
def SeriesEval (P : PowerSeries ℂ) (z v : ℂ) : Prop :=
  HasSum (fun k => PowerSeries.coeff ℂ k P * z^k) v ∧
    Summable (fun k => ‖PowerSeries.coeff ℂ k P * z^k‖)

theorem SeriesEval_one (z : ℂ) : SeriesEval 1 z 1 := by
  unfold SeriesEval
  have h : (fun k => PowerSeries.coeff ℂ k (1:PowerSeries ℂ)*z^k) =
      fun k => if k=0 then 1 else 0 := by
    funext k
    rw [PowerSeries.coeff_one]
    by_cases hk:k=0 <;> simp [hk]
  rw [h]
  exact ⟨hasSum_ite_eq 0 1, by
    have he : (fun k : ℕ => ‖PowerSeries.coeff ℂ k (1:PowerSeries ℂ)*z^k‖) = fun k => if k=0 then (1:ℝ) else 0 := by
      funext k
      rw [congrFun h k]
      by_cases hk:k=0 <;> simp [hk]
    rw [he]
    exact (hasSum_ite_eq 0 (1:ℝ)).summable⟩

theorem SeriesEval_mul (P Q : PowerSeries ℂ) (z v w : ℂ)
    (hP : SeriesEval P z v) (hQ : SeriesEval Q z w) : SeriesEval (P*Q) z (v*w) := by
  let p := fun k => PowerSeries.coeff ℂ k P * z^k
  let q := fun k => PowerSeries.coeff ℂ k Q * z^k
  have he : ∀ k, PowerSeries.coeff ℂ k (P*Q) * z^k =
      ∑ j ∈ Finset.antidiagonal k, p j.1 * q j.2 := by
    intro k
    rw [PowerSeries.coeff_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    unfold p q
    rw [← Finset.mem_antidiagonal.mp hj, pow_add]
    ring
  have hnorm := summable_norm_sum_mul_antidiagonal_of_summable_norm hP.2 hQ.2
  have htsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hP.2 hQ.2
  rw [hP.1.tsum_eq,hQ.1.tsum_eq] at htsum
  unfold SeriesEval
  simp_rw [he]
  exact ⟨hnorm.of_norm.hasSum_iff.mpr htsum.symm,hnorm⟩

theorem genSeries_evaluation (c x z : ℂ) (hxz : ‖x*z‖<1) :
    SeriesEval (genSeries c x) z ((1-x*z)^c) := by
  unfold SeriesEval
  have he : ∀ k, PowerSeries.coeff ℂ k (genSeries c x)*z^k =
      binomialH c k * (x*z)^k := by
    intro k
    rw [genSeries_coeff]
    simp [mul_pow,mul_assoc]
  simpa only [he] using binomialH_hasSum_cpow c (x*z) hxz

theorem genProduct_evaluation {A : Type*} [Fintype A] (c : ℂ) (x : A → ℂ) (z : ℂ)
    (hxz : ∀ a, ‖x a*z‖<1) :
    SeriesEval (genProduct c x) z (∏ a, (1-x a*z)^c) := by
  classical
  unfold genProduct
  have h : ∀ S : Finset A, SeriesEval (∏ a ∈ S, genSeries c (x a)) z
      (∏ a ∈ S, (1-x a*z)^c) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using SeriesEval_one z
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha,Finset.prod_insert ha]
      exact SeriesEval_mul _ _ _ _ _ (genSeries_evaluation c (x a) z (hxz a)) ih
  exact h Finset.univ

noncomputable def geometricSeries (u : ℂ) : PowerSeries ℂ := PowerSeries.mk fun k => u^k

theorem geometricSeries_evaluation (u z : ℂ) (huz : ‖u*z‖<1) :
    SeriesEval (geometricSeries u) z (1-u*z)⁻¹ := by
  unfold SeriesEval geometricSeries
  simp only [PowerSeries.coeff_mk,← mul_pow]
  exact ⟨hasSum_geometric_of_norm_lt_one huz, by
    simp_rw [norm_pow]
    exact summable_geometric_of_lt_one (norm_nonneg _) huz⟩

theorem coeff_genProduct_mul_geometric {A : Type*} [Fintype A] (c : ℂ) (x : A → ℂ)
    (u : ℂ) (k : ℕ) :
    PowerSeries.coeff ℂ k (genProduct c x * geometricSeries u) =
      AVCheck.High.B (fun j => PowerSeries.coeff ℂ j (genProduct c x)) u k := by
  rw [PowerSeries.coeff_mul, AVCheck.High.B_eq_sum]
  unfold geometricSeries
  simp only [PowerSeries.coeff_mk,smul_eq_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
    PowerSeries.coeff ℂ a (genProduct c x) * u^b) k

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The exact scalar series of the manuscript at a literal circle
point, with its actual formal B coefficients and absolute norm
summability. -/
theorem actual_B_row_series (c : ℝ) (x : J → ℂ) (u : ℂ)
    (hx : ∀ j, ‖x j‖<1) (hu : ‖u‖<1) (t : ℝ) :
    HasSum (fun k => AVCheck.High.B (fun j => PowerSeries.coeff ℂ j
      (genProduct (c:ℂ) x)) u k * point t^(-(k:ℤ)))
      ((∏ j, binomialFactor c t (x j))/(1-u/point t)) ∧
    Summable (fun k => ‖AVCheck.High.B (fun j => PowerSeries.coeff ℂ j
      (genProduct (c:ℂ) x)) u k‖) := by
  have hxz : ∀ j, ‖x j * (point t)⁻¹‖<1 := by
    intro j
    simpa [norm_mul,norm_inv,norm_point] using hx j
  have huz : ‖u*(point t)⁻¹‖<1 := by simpa [norm_mul,norm_inv,norm_point] using hu
  have h := SeriesEval_mul (genProduct (c:ℂ) x) (geometricSeries u) (point t)⁻¹ _ _
    (genProduct_evaluation (c:ℂ) x (point t)⁻¹ hxz)
    (geometricSeries_evaluation u (point t)⁻¹ huz)
  unfold SeriesEval at h
  simp_rw [coeff_genProduct_mul_geometric] at h
  constructor
  · convert h.1 using 1
    · funext k
      rw [zpow_neg,zpow_natCast,inv_pow]
  · simpa [norm_mul,norm_pow,norm_inv,norm_point] using h.2

theorem actual_B_circle_solution_shell (n D : ℕ) (c : ℝ) (hc : 0<c)
    (x : J → ℂ) (l : Fin (n+1) → J) (hx : ∀ j, ‖x j‖<1) :
    normalizedCircleSolution (n+1) c D x l =
      ∑ m ∈ degreeShell (n+1) D,
        (∏ a, AVCheck.High.B (fun j => PowerSeries.coeff ℂ j (genProduct (c:ℂ) x))
          (x (l a)) (m a)) * normalizedCircleAverage (n+1) c
          (angularMonomial (n+1) (fun a => (D:ℤ)-(m a:ℤ))) := by
  apply normalizedCircleSolution_eq_row_shell n D c hc x l hx
  · intro a
    exact (actual_B_row_series c x (x (l a)) hx (hx _) 0).2
  · intro a t
    exact (actual_B_row_series c x (x (l a)) hx (hx _) t).1.tsum_eq.symm

end ScalarBinomial
end TypeAAV.ActualCircularIntegral
