import AVCheck.ActualPeriodBasisBridge
import AVCheck.ActualCanonicalInduction

/-!
# Actual shrinking-ray normalized period kernels

Every factor of the canonical ordered-ray kernel is either wholly on
the first ray, or has at least one point on an unchanged ray. The former
have exactly one copy of the shrinking radius in their difference; the
latter have legitimate limit logarithms at radius zero. This permits
a uniform majorant even when labels or variables approach the origin.
-/

noncomputable section
open Complex Filter Set MeasureTheory Metric
open scoped Topology BigOperators Real Matrix
namespace AVCheck.ActualShrinkEstimates
open AVCheck.ActualPeriods AVCheck.ActualContourTransport AVCheck.ActualPeriodIndependence
open AVCheck.ActualPeriodBasis AVCheck.ActualPeriodBasisBridge AVCheck.ActualSymmetricWeights
open AVCheck.Uniqueness
set_option maxHeartbeats 1000000

def shrinkRadii {L : ℕ} (eps : ℝ) (r : Fin L → ℝ) : Fin (L+1) → ℝ :=
  Fin.cases eps r

theorem shrinkRadii_zero {L : ℕ} (eps : ℝ) (r : Fin L → ℝ) :
    shrinkRadii eps r 0 = eps := rfl

theorem shrinkRadii_succ {L : ℕ} (eps : ℝ) (r : Fin L → ℝ) (j : Fin L) :
    shrinkRadii eps r j.succ = r j := rfl

theorem shrinkRadii_nonneg {L : ℕ} {eps : ℝ} (he : 0 ≤ eps) {r : Fin L → ℝ}
    (hr : r ∈ positiveRadii L) (i : Fin (L+1)) : 0 ≤ shrinkRadii eps r i := by
  refine Fin.cases he (fun j => (hr j).le) i

theorem shrinkRadii_pos {L : ℕ} {eps : ℝ} (he : 0 < eps) {r : Fin L → ℝ}
    (hr : r ∈ positiveRadii L) : shrinkRadii eps r ∈ positiveRadii (L+1) :=
  fun i => Fin.cases he (fun j => hr j) i

theorem shrinkRadii_pos_of_ne_zero {L : ℕ} {eps : ℝ} {r : Fin L → ℝ}
    (hr : r ∈ positiveRadii L) {i : Fin (L+1)} (hi : i ≠ 0) :
    0 < shrinkRadii eps r i := by
  revert hi
  refine Fin.cases ?_ (fun j _ => hr j) i
  intro hi; exact (hi rfl).elim

/-- The actual geometrical condition for scaling. The common puncture
has amount zero and is encoded on the same ray as its variable. -/
def shrinksFactor {n L : ℕ} (b : Fin n → Fin (L+1)) (f : RayFactor n (L+1)) : Prop :=
  factorLeftRay b f = 0 ∧ factorRightRay b f = 0

instance shrinksFactorDecidable {n L : ℕ} (b : Fin n → Fin (L+1)) (f : RayFactor n (L+1)) :
    Decidable (shrinksFactor b f) := inferInstanceAs (Decidable (_ ∧ _))

def innerSet {n L : ℕ} (b : Fin n → Fin (L+1)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => b i = 0)

def innerCount {n L : ℕ} (b : Fin n → Fin (L+1)) : ℕ := (innerSet b).card

def innerMarkedSet {n L : ℕ} (b : Fin n → Fin (L+1)) (label : Fin n → Fin (L+2)) :
    Finset (Fin n) := (innerSet b).filter (fun i => label i = 1)

def innerMarkedCount {n L : ℕ} (b : Fin n → Fin (L+1)) (label : Fin n → Fin (L+2)) : ℕ :=
  (innerMarkedSet b label).card

theorem innerMarkedCount_le_innerCount {n L : ℕ}
    (b : Fin n → Fin (L+1)) (label : Fin n → Fin (L+2)) :
    innerMarkedCount b label ≤ innerCount b := Finset.card_filter_le _ _

/-- The rescaled difference itself, without any division by zero at
epsilon=0. The shrinking factors see first radius one. -/
def reducedFactorDifference {n L : ℕ} (a : Fin (L+1) → ℂ) (b : Fin n → Fin (L+1))
    (r : Fin L → ℝ) (eps : ℝ) (t : Fin n → ℝ) (f : RayFactor n (L+1)) : ℂ :=
  factorDifference a b (shrinkRadii (if shrinksFactor b f then 1 else eps) r) t f

def reducedFactorLog {n L : ℕ} (a : Fin (L+1) → ℂ) (b : Fin n → Fin (L+1))
    (r : Fin L → ℝ) (eps : ℝ) (t : Fin n → ℝ) (f : RayFactor n (L+1)) : ℂ :=
  Complex.log (factorRotation a b f) +
    Complex.log (reducedFactorDifference a b r eps t f / factorRotation a b f)

def reducedKernel {n L : ℕ} (a : Fin (L+1) → ℂ) (b : Fin n → Fin (L+1))
    (r : Fin L → ℝ) (eps : ℝ) (γ : Fin (L+2) → ℝ)
    (label : Fin n → Fin (L+2)) (c : ℝ) (t : Fin n → ℝ) : ℂ :=
  ∏ f : RayFactor n (L+1), Complex.exp
    ((factorExponent γ label c f:ℂ)*reducedFactorLog a b r eps t f)

def shrinkingLimitKernel {n L : ℕ} (a : Fin (L+1) → ℂ) (b : Fin n → Fin (L+1))
    (r : Fin L → ℝ) (γ : Fin (L+2) → ℝ)
    (label : Fin n → Fin (L+2)) (c : ℝ) (t : Fin n → ℝ) : ℂ :=
  if innerCount b = innerMarkedCount b label then reducedKernel a b r 0 γ label c t else 0

/-- Every left amount is positive, and the right amount is positive
unless the factor is an origin puncture or a tangent, which are on the
same ray. -/
theorem factorLeftAmount_pos {n L : ℕ} (b : Fin n → Fin L)
    {t : Fin n → ℝ} (ht : t ∈ orderedRayChamber b) (f : RayFactor n L) :
    0 < factorLeftAmount f t := by
  rcases f with ⟨i,j⟩ | ⟨p|i⟩
  · exact (ht.1 i).1
  · exact (ht.1 p.val.2).1
  · exact zero_lt_one

theorem factorRightAmount_pos_of_diffRay {n L : ℕ} (b : Fin n → Fin L)
    {t : Fin n → ℝ} (ht : t ∈ orderedRayChamber b) (f : RayFactor n L)
    (h : factorLeftRay b f ≠ factorRightRay b f) : 0 < factorRightAmount f t := by
  rcases f with ⟨i,j⟩ | ⟨p|i⟩
  · revert h
    refine Fin.cases ?_ (fun j _ => zero_lt_one) j
    intro h; exact (h rfl).elim
  · exact (ht.1 p.val.1).1
  · exact (h rfl).elim

theorem factorRightAmount_nonneg {n L : ℕ} (b : Fin n → Fin L)
    {t : Fin n → ℝ} (ht : t ∈ orderedRayChamber b) (f : RayFactor n L) :
    0 ≤ factorRightAmount f t := by
  rcases f with ⟨i,j⟩ | ⟨p|i⟩
  · refine Fin.cases ?_ (fun j => ?_) j
    · exact le_rfl
    · exact zero_le_one
  · exact (ht.1 p.val.1).1.le
  · exact le_rfl

theorem reduced_radii_nonneg {n L : ℕ} (b : Fin n → Fin (L+1)) (f : RayFactor n (L+1))
    {eps : ℝ} (he : 0 ≤ eps) {r : Fin L → ℝ} (hr : r ∈ positiveRadii L) (i : Fin (L+1)) :
    0 ≤ shrinkRadii (if shrinksFactor b f then 1 else eps) r i := by
  apply shrinkRadii_nonneg _ hr
  split <;> positivity

theorem reduced_radii_pos_unchanged {n L : ℕ} (b : Fin n → Fin (L+1)) (f : RayFactor n (L+1))
    (eps : ℝ) {r : Fin L → ℝ} (hr : r ∈ positiveRadii L) {i : Fin (L+1)} (hi : i ≠ 0) :
    0 < shrinkRadii (if shrinksFactor b f then 1 else eps) r i :=
  shrinkRadii_pos_of_ne_zero hr hi

/-- All reduced factors have legitimate logarithms even at epsilon zero.
The same-ray case has a positive unchanged or normalized radius; the
cross-ray case lies in the rotated right half-plane with a positive
contribution from at least one unchanged ray. -/
theorem reducedFactor_rotated_slit {n L : ℕ} (a : Fin (L+1) → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a)
    (b : Fin n → Fin (L+1)) {r : Fin L → ℝ} (hr : r ∈ positiveRadii L)
    {eps : ℝ} (he : 0 ≤ eps) {t : Fin n → ℝ} (ht : t ∈ orderedRayChamber b)
    (f : RayFactor n (L+1)) :
    reducedFactorDifference a b r eps t f / factorRotation a b f ∈ Complex.slitPlane := by
  let i := factorLeftRay b f
  let j := factorRightRay b f
  let x := factorLeftAmount f t
  let y := factorRightAmount f t
  let R := shrinkRadii (if shrinksFactor b f then 1 else eps) r
  have hx : 0 < x := factorLeftAmount_pos b ht f
  have hy : 0 ≤ y := factorRightAmount_nonneg b ht f
  apply Complex.mem_slitPlane_iff.mpr
  left
  change 0 < (rayDifference a R i j x y / factorRotation a b f).re
  by_cases hij : i=j
  · have H := factorSameSign_pos b ht f hij
    have H' : ‖a i‖ ≠ 0 := by rw [ha]; norm_num
    have E : factorRotation a b f = (factorSign f:ℂ)*a i := if_pos hij
    have hR : 0 < R i := by
      by_cases hi : i=0
      · have hsh : shrinksFactor b f := ⟨hi,hij.symm.trans hi⟩
        simp [R,hsh,hi,shrinkRadii]
      · exact reduced_radii_pos_unchanged b f eps hr hi
    rw [E]
    unfold rayDifference
    rw [← hij,←sub_mul,←Complex.ofReal_sub,mul_div_mul_right _ _ (norm_ne_zero_iff.mp H')]
    rw [←Complex.ofReal_div,Complex.ofReal_re]
    have hsq := factorSign_sq f
    have hne := factorSign_ne_zero f
    have E' : (R i*x-R i*y)/factorSign f = R i*(factorSign f*(x-y)) := by
      apply (div_eq_iff hne).mpr
      calc
        _ = R i*(x-y) := by ring
        _ = R i*(x-y)*(factorSign f)^2 := by rw [hsq,mul_one]
        _ = _ := by ring
    rw [E']
    exact mul_pos hR H
  · have E : factorRotation a b f = a i-a j := if_neg hij
    rw [E,rayDifference,ray_difference_rotated_re _ _ (ha i) (ha j) (hinj.ne hij)]
    have hRi : 0 ≤ R i := reduced_radii_nonneg b f he hr i
    have hRj : 0 ≤ R j := reduced_radii_nonneg b f he hr j
    apply div_pos _ (by norm_num)
    by_cases hi : i=0
    · have hj : j ≠ 0 := fun hj=>hij (hi.trans hj.symm)
      apply add_pos_of_nonneg_of_pos (mul_nonneg hRi hx.le)
      exact mul_pos (reduced_radii_pos_unchanged b f eps hr hj)
        (factorRightAmount_pos_of_diffRay b ht f hij)
    · exact add_pos_of_pos_of_nonneg (mul_pos (reduced_radii_pos_unchanged b f eps hr hi) hx)
        (mul_nonneg hRj hy)

theorem reducedFactorLog_exp {n L : ℕ} (a : Fin (L+1) → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a) (b : Fin n → Fin (L+1))
    {r : Fin L → ℝ} (hr : r ∈ positiveRadii L) {eps : ℝ} (he : 0 ≤ eps)
    {t : Fin n → ℝ} (ht : t ∈ orderedRayChamber b) (f : RayFactor n (L+1)) :
    Complex.exp (reducedFactorLog a b r eps t f) = reducedFactorDifference a b r eps t f := by
  have hz := factorRotation_ne_zero a ha hinj b f
  have hs := reducedFactor_rotated_slit a ha hinj b hr he ht f
  unfold reducedFactorLog
  rw [Complex.exp_add,Complex.exp_log hz,Complex.exp_log (Complex.slitPlane_ne_zero hs)]
  field_simp

theorem reducedFactorDifference_ne_zero {n L : ℕ} (a : Fin (L+1) → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a) (b : Fin n → Fin (L+1))
    {r : Fin L → ℝ} (hr : r ∈ positiveRadii L) {eps : ℝ} (he : 0 ≤ eps)
    {t : Fin n → ℝ} (ht : t ∈ orderedRayChamber b) (f : RayFactor n (L+1)) :
    reducedFactorDifference a b r eps t f ≠ 0 :=
  reducedFactorLog_exp a ha hinj b hr he ht f ▸ Complex.exp_ne_zero _


section ExactScaling

theorem shrinksFactor_puncture {n L : ℕ} (b : Fin n → Fin (L+1))
    (i : Fin n) (j : Fin (L+2)) :
    shrinksFactor b (Sum.inl (i,j)) ↔ b i=0 ∧ (j=0 ∨ j=1) := by
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [shrinksFactor,factorLeftRay,factorRightRay]
  · rw [show (1:Fin (L+2))=(0:Fin (L+1)).succ by rfl]
    simp only [shrinksFactor,factorLeftRay,factorRightRay,Fin.cases_succ,id_eq,Fin.succ_ne_zero,false_or,Fin.succ_inj]

theorem shrinksFactor_pair {n L : ℕ} (b : Fin n → Fin (L+1))
    (p : {p : Fin n × Fin n // p ∈ innerPairs n}) :
    shrinksFactor b (Sum.inr (Sum.inl p)) ↔ b p.val.1=0 ∧ b p.val.2=0 := by
  simp [shrinksFactor,factorLeftRay,factorRightRay,and_comm]

theorem shrinksFactor_tangent {n L : ℕ} (b : Fin n → Fin (L+1)) (i : Fin n) :
    shrinksFactor b (Sum.inr (Sum.inr i)) ↔ b i=0 := by
  simp [shrinksFactor,factorLeftRay,factorRightRay]

theorem factorDifference_scaled {n L : ℕ} (a : Fin (L+1) → ℂ)
    (b : Fin n → Fin (L+1)) (r : Fin L → ℝ) (eps : ℝ)
    (t : Fin n → ℝ) (f : RayFactor n (L+1)) :
    factorDifference a b (shrinkRadii eps r) t f =
      (if shrinksFactor b f then (eps:ℂ) else 1)*reducedFactorDifference a b r eps t f := by
  unfold reducedFactorDifference
  by_cases h : shrinksFactor b f
  · simp only [if_pos h]
    obtain ⟨hi,hj⟩ := h
    unfold factorDifference rayDifference
    rw [hi,hj]
    simp only [shrinkRadii_zero,one_mul,Complex.ofReal_mul]
    ring
  · simp [h]

theorem canonicalLog_scaled {n L : ℕ} (a : Fin (L+1) → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a) (b : Fin n → Fin (L+1))
    {r : Fin L → ℝ} (hr : r ∈ positiveRadii L) {eps : ℝ} (he : 0 < eps)
    {t : Fin n → ℝ} (ht : t ∈ orderedRayChamber b) (f : RayFactor n (L+1)) :
    (canonicalRaySheet a ha hinj b).logs (shrinkRadii eps r) t f =
      (if shrinksFactor b f then (Real.log eps:ℂ) else 0)+reducedFactorLog a b r eps t f := by
  change Complex.log (factorRotation a b f)+Complex.log
      (factorDifference a b (shrinkRadii eps r) t f/factorRotation a b f) = _
  unfold reducedFactorLog
  rw [factorDifference_scaled]
  by_cases h : shrinksFactor b f
  · simp only [if_pos h,mul_div_assoc]
    rw [Complex.log_ofReal_mul he (div_ne_zero
      (reducedFactorDifference_ne_zero a ha hinj b hr he.le ht f)
      (factorRotation_ne_zero a ha hinj b f))]
    ring
  · simp [h]

def scalingExponent {n L : ℕ} (b : Fin n → Fin (L+1)) (γ : Fin (L+2) → ℝ)
    (label : Fin n → Fin (L+2)) (c : ℝ) : ℝ :=
  ∑ f : RayFactor n (L+1), if shrinksFactor b f then factorExponent γ label c f else 0

def innerRayPairs {n L : ℕ} (b : Fin n → Fin (L+1)) : Finset (Fin n × Fin n) :=
  (innerPairs n).filter (fun p => b p.1=0 ∧ b p.2=0)

theorem innerRayPairs_card_double {n L : ℕ} (b : Fin n → Fin (L+1)) :
    2*(innerRayPairs b).card = innerCount b*(innerCount b-1) := by
  classical
  let S := innerSet b
  let R := (innerRayPairs b).image Prod.swap
  have HR : ∀ p : Fin n × Fin n, p ∈ R ↔ p.2<p.1 ∧ b p.1=0 ∧ b p.2=0 := by
    intro p
    unfold R
    rw [Finset.mem_image]
    constructor
    · rintro ⟨q,hq,rfl⟩
      simpa [innerRayPairs,innerPairs,and_assoc,and_left_comm,and_comm] using hq
    · rintro ⟨hp,h1,h2⟩
      refine ⟨p.swap,?_,Prod.swap_swap p⟩
      simp [innerRayPairs,innerPairs,hp,h1,h2]
  have hcard : R.card = (innerRayPairs b).card := Finset.card_image_of_injective _ Prod.swap_injective
  have hd : Disjoint (innerRayPairs b) R := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have h1 : p.1<p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    exact (lt_asymm h1) ((HR p).mp hq).1
  have H : (innerRayPairs b) ∪ R = S.offDiag := by
    ext p
    rw [Finset.mem_union,HR,Finset.mem_offDiag]
    simp only [innerRayPairs,innerPairs,innerSet,S,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro (⟨hlt,h1,h2⟩|⟨hlt,h1,h2⟩)
      · exact ⟨h1,h2,hlt.ne⟩
      · exact ⟨h1,h2,hlt.ne'⟩
    · rintro ⟨h1,h2,hne⟩
      rcases lt_or_gt_of_ne hne with h|h
      · exact Or.inl ⟨h,h1,h2⟩
      · exact Or.inr ⟨h,h1,h2⟩
  have H' := congrArg Finset.card H
  rw [Finset.card_union_of_disjoint hd,hcard,Finset.offDiag_card] at H'
  change (innerRayPairs b).card + (innerRayPairs b).card =
      innerCount b*innerCount b-innerCount b at H'
  rw [Nat.mul_sub_left_distrib,Nat.mul_one]
  omega

theorem innerRayPairs_exponent {n L : ℕ} (b : Fin n → Fin (L+1)) (c : ℝ) :
    (2*c)*(innerRayPairs b).card = c*(innerCount b)*(innerCount b-1) := by
  have H := innerRayPairs_card_double b
  by_cases h : innerCount b=0
  · simp [h] at H ⊢
    simp [H]
  · have hk : 1 ≤ innerCount b := by omega
    have E : (2:ℝ)*(innerRayPairs b).card = (innerCount b:ℝ)*(innerCount b-1) := by
      exact_mod_cast (show 2*(innerRayPairs b).card = innerCount b*(innerCount b-1) by exact H)
    nlinarith [congrArg (fun x : ℝ => c*x) E]

theorem puncture_scaling_sum {n L : ℕ} (b : Fin n → Fin (L+1)) (γ : Fin (L+2) → ℝ)
    (label : Fin n → Fin (L+2)) (hlabel : ∀ i, label i ≠ 0) (c : ℝ) (i : Fin n) :
    (∑ j : Fin (L+2), if shrinksFactor b (Sum.inl (i,j)) then
      factorExponent γ label c (Sum.inl (i,j)) else 0) =
      if b i=0 then γ 0+γ 1-(if label i=1 then 1 else 0) else 0 := by
  simp only [shrinksFactor_puncture,factorExponent]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  have H (j : Fin L) : j.succ.succ ≠ (1:Fin (L+2)) := by
    rw [←Fin.succ_zero_eq_one,ne_eq,Fin.succ_inj]
    exact j.succ_ne_zero
  simp only [Fin.succ_ne_zero,Fin.succ_zero_eq_one,false_or,or_true,or_false,hlabel i |>.symm,
    if_false,sub_zero,H,Finset.sum_const_zero,add_zero,and_false,and_true]
  by_cases h : b i=0
  · simp [h,eq_comm]
    split <;> ring
  · simp [h]

theorem scalingExponent_formula {n L : ℕ} (b : Fin n → Fin (L+1)) (γ : Fin (L+2) → ℝ)
    (label : Fin n → Fin (L+2)) (hlabel : ∀ i, label i ≠ 0) (c : ℝ) :
    scalingExponent b γ label c =
      innerScaleExponent (innerCount b) (γ 0) (γ 1) c +
        ((innerCount b-innerMarkedCount b label : ℕ):ℝ) := by
  classical
  unfold scalingExponent
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp_rw [puncture_scaling_sum b γ label hlabel c]
  have P : (∑ i : Fin n, if b i=0 then γ 0+γ 1-(if label i=1 then 1 else 0) else 0) =
      (innerCount b:ℝ)*(γ 0+γ 1)-innerMarkedCount b label := by
    rw [←Finset.sum_filter,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
      ←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [P]
  simp only [shrinksFactor_pair,shrinksFactor_tangent,factorExponent]
  have Q : (∑ p : {p : Fin n × Fin n // p ∈ innerPairs n},
       if b p.val.1=0 ∧ b p.val.2=0 then 2*c else 0) =
       (innerRayPairs b).card*(2*c) := by
    rw [←Finset.sum_subtype (innerPairs n) (fun _=>Iff.rfl)
      (fun p => if b p.1=0 ∧ b p.2=0 then (2*c:ℝ) else 0),←Finset.sum_filter,
      Finset.sum_const,nsmul_eq_mul]
    rfl
  rw [Q,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  change (innerCount b:ℝ)*(γ 0+γ 1)-innerMarkedCount b label+
    (((innerRayPairs b:Finset _).card:ℝ)*(2*c)+innerCount b) = _
  rw [mul_comm ((innerRayPairs b).card:ℝ),innerRayPairs_exponent,Nat.cast_sub (innerMarkedCount_le_innerCount b label)]
  unfold innerScaleExponent
  ring

theorem actualKernel_scaled_reduced {n L : ℕ} (a : Fin (L+1) → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a) (b : Fin n → Fin (L+1))
    {r : Fin L → ℝ} (hr : r ∈ positiveRadii L) {eps : ℝ} (he : 0 < eps)
    (γ : Fin (L+2) → ℝ) (label : Fin n → Fin (L+2)) (c : ℝ)
    {t : Fin n → ℝ} (ht : t ∈ orderedRayChamber b) :
    actualRayKernel (canonicalRaySheet a ha hinj b) γ label c (shrinkRadii eps r) t =
      (eps^scalingExponent b γ label c:ℝ)*reducedKernel a b r eps γ label c t := by
  unfold actualRayKernel rayProductKernel reducedKernel scalingExponent
  rw [Complex.exp_sum,Real.rpow_sum_of_pos he,Complex.ofReal_prod,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro f _
  rw [canonicalLog_scaled a ha hinj b hr he ht]
  by_cases h : shrinksFactor b f
  · simp only [if_pos h]
    exact log_branch_scale eps _ he _
  · simp [h]

/-- The exactly normalized kernel carries the integer residual factor
epsilon^(k−h'). No limit or analytic estimate appears in the proof. -/
theorem actualKernel_normalized_eq {n L : ℕ} (a : Fin (L+1) → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a) (b : Fin n → Fin (L+1))
    {r : Fin L → ℝ} (hr : r ∈ positiveRadii L) {eps : ℝ} (he : 0 < eps)
    (γ : Fin (L+2) → ℝ) (label : Fin n → Fin (L+2)) (hlabel : ∀ i, label i ≠ 0)
    (c : ℝ) {t : Fin n → ℝ} (ht : t ∈ orderedRayChamber b) :
    actualRayKernel (canonicalRaySheet a ha hinj b) γ label c (shrinkRadii eps r) t /
      (eps^innerScaleExponent (innerCount b) (γ 0) (γ 1) c:ℝ) =
      ((eps^(innerCount b-innerMarkedCount b label):ℝ):ℂ)*reducedKernel a b r eps γ label c t := by
  rw [actualKernel_scaled_reduced a ha hinj b hr he γ label c ht,
    scalingExponent_formula b γ label hlabel c,Real.rpow_add he,Real.rpow_natCast,Complex.ofReal_mul]
  have hn : ((eps^innerScaleExponent (innerCount b) (γ 0) (γ 1) c:ℝ):ℂ) ≠ 0 :=
    by exact_mod_cast (Real.rpow_pos_of_pos he _).ne'
  field_simp
  ring

end ExactScaling


section UniformBounds

theorem shrinkRadii_eq_fixed_of_ne_zero {L : ℕ} (eps : ℝ) (r : Fin L → ℝ)
    {i : Fin (L+1)} (hi : i ≠ 0) :
    shrinkRadii eps r i = shrinkRadii 1 r i := by
  revert hi
  refine Fin.cases ?_ (fun j _ => rfl) i
  intro h; exact (h rfl).elim

theorem reduced_same_ray_radius {n L : ℕ} (b : Fin n → Fin (L+1)) (f : RayFactor n (L+1))
    (eps : ℝ) (r : Fin L → ℝ) (h : factorLeftRay b f=factorRightRay b f) :
    shrinkRadii (if shrinksFactor b f then 1 else eps) r (factorLeftRay b f) =
      shrinkRadii 1 r (factorLeftRay b f) := by
  by_cases hi : factorLeftRay b f=0
  · have hs : shrinksFactor b f := ⟨hi,h.symm.trans hi⟩
    simp [hs]
  · exact shrinkRadii_eq_fixed_of_ne_zero _ r hi

def shrinkDistanceBound {L : ℕ} (r : Fin L → ℝ) : ℝ :=
  2*(1+∑ i, r i)

theorem shrinkDistanceBound_pos {L : ℕ} {r : Fin L → ℝ} (hr : r ∈ positiveRadii L) :
    0 < shrinkDistanceBound r := by
  unfold shrinkDistanceBound
  have H : 0 ≤ ∑ i, r i := Finset.sum_nonneg fun i _ => (hr i).le
  linarith

theorem shrinkRadii_upper {L : ℕ} {eps : ℝ} (he : eps ≤ 1)
    {r : Fin L → ℝ} (hr : r ∈ positiveRadii L) (i : Fin (L+1)) :
    shrinkRadii eps r i ≤ 1+∑ j, r j := by
  have H : 0 ≤ ∑ j, r j := Finset.sum_nonneg fun j _ => (hr j).le
  refine Fin.cases ?_ (fun j=>?_) i
  · change eps ≤ _
    linarith
  · change r j ≤ _
    have Hj : r j ≤ ∑ i, r i :=
      Finset.single_le_sum (fun i _ => (hr i).le) (Finset.mem_univ j)
    linarith

theorem reducedFactor_upper {n L : ℕ} (a : Fin (L+1) → ℂ) (ha : ∀ i, ‖a i‖ = 1)
    (b : Fin n → Fin (L+1)) {r : Fin L → ℝ} (hr : r ∈ positiveRadii L)
    {eps : ℝ} (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    {t : Fin n → ℝ} (ht : t ∈ orderedRayChamber b) (f : RayFactor n (L+1)) :
    ‖reducedFactorDifference a b r eps t f‖ ≤ shrinkDistanceBound r := by
  let i := factorLeftRay b f
  let j := factorRightRay b f
  let x := factorLeftAmount f t
  let y := factorRightAmount f t
  let R := shrinkRadii (if shrinksFactor b f then 1 else eps) r
  have hRi : 0 ≤ R i := reduced_radii_nonneg b f he0 hr i
  have hRj : 0 ≤ R j := reduced_radii_nonneg b f he0 hr j
  have hR : ∀ i, R i ≤ 1+∑ j, r j := by
    intro i
    apply shrinkRadii_upper _ hr
    split
    · exact le_rfl
    · exact he1
  obtain ⟨hx,hy⟩ := factor_amount_le_one b ht f
  have Hx : R i*x ≤ R i := mul_le_of_le_one_right hRi hx
  have Hy : R j*y ≤ R j := mul_le_of_le_one_right hRj hy
  change ‖rayDifference a R i j x y‖ ≤ _
  exact (ray_upper_bound (a i) (a j) (ha i) (ha j)
    (mul_nonneg hRi (factorLeftAmount_pos b ht f).le)
    (mul_nonneg hRj (factorRightAmount_nonneg b ht f))).trans
      (by unfold shrinkDistanceBound; linarith [hR i,hR j])

/-- A positive lower bound for each labelled puncture, uniform as the
first ray collapses. If the variable is on the collapsing ray but the
label is a different puncture, the unchanged endpoint radius provides
the bound. If the label collapses but the variable does not, the
unchanged variable radius provides the bound. -/
theorem reducedLabel_lower {n L : ℕ} (a : Fin (L+1) → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a)
    (b : Fin n → Fin (L+1)) {r : Fin L → ℝ} (hr : r ∈ positiveRadii L)
    (i : Fin n) (j : Fin (L+2)) :
    ∃ A : ℝ, 0 < A ∧ ∀ eps, 0 ≤ eps → ∀ t ∈ orderedRayChamber b,
      A*(t i*(1-t i)) ≤ ‖reducedFactorDifference a b r eps t (Sum.inl (i,j))‖ := by
  let R0 := shrinkRadii 1 r
  have hR0 : ∀ q, 0 < R0 q := shrinkRadii_pos one_pos hr
  refine Fin.cases ?_ (fun j=>?_) j
  · refine ⟨R0 (b i),hR0 _,?_⟩
    intro eps he t ht
    have E : reducedFactorDifference a b r eps t (Sum.inl (i,0)) =
        ((R0 (b i)*t i:ℝ):ℂ)*a (b i) := by
      unfold reducedFactorDifference factorDifference rayDifference
      simp only [factorLeftRay,factorRightRay,factorLeftAmount,factorRightAmount,Fin.cases_zero,
        mul_zero,Complex.ofReal_zero,zero_mul,sub_zero]
      have H := reduced_same_ray_radius b (Sum.inl (i,0)) eps r rfl
      simp only [factorLeftRay] at H
      rw [H]
    rw [E]
    exact common_endpoint_lower (a (b i)) (ha _) (hR0 _).le ⟨(ht.1 i).1.le,(ht.1 i).2.le⟩
  · by_cases h : b i=j
    · subst j
      refine ⟨R0 (b i),hR0 _,?_⟩
      intro eps he t ht
      have E : reducedFactorDifference a b r eps t (Sum.inl (i,(b i).succ)) =
          ((R0 (b i)*t i:ℝ):ℂ)*a (b i)-(R0 (b i):ℂ)*a (b i) := by
        unfold reducedFactorDifference factorDifference rayDifference
        simp only [factorLeftRay,factorRightRay,factorLeftAmount,factorRightAmount,Fin.cases_succ,
          id_eq,mul_one]
        have H := reduced_same_ray_radius b (Sum.inl (i,(b i).succ)) eps r rfl
        simp only [factorLeftRay] at H
        rw [H]
      rw [E]
      exact own_endpoint_lower (a (b i)) (ha _) (hR0 _).le ⟨(ht.1 i).1.le,(ht.1 i).2.le⟩
    · let A := raySeparation (a (b i)) (a j)* (if b i=0 then R0 j else R0 (b i))
      have hA : 0 < A := mul_pos (raySeparation_pos (hinj.ne h)) (by split <;> exact hR0 _)
      refine ⟨A,hA,?_⟩
      intro eps he t ht
      let R := shrinkRadii eps r
      have hj : ¬shrinksFactor b (Sum.inl (i,j.succ)) := by
        intro hh
        exact h (hh.1.trans hh.2.symm)
      have E : reducedFactorDifference a b r eps t (Sum.inl (i,j.succ)) =
          ((R (b i)*t i:ℝ):ℂ)*a (b i)-(R j:ℂ)*a j := by
        simp [reducedFactorDifference,hj,factorDifference,rayDifference,factorLeftRay,
          factorRightRay,factorLeftAmount,factorRightAmount,R]
      rw [E]
      have hRi : 0 ≤ R (b i) := shrinkRadii_nonneg he hr _
      have hRj : 0 ≤ R j := shrinkRadii_nonneg he hr _
      have H := ray_separation_bound (a (b i)) (a j) (ha _) (ha _)
        (mul_nonneg hRi (ht.1 i).1.le) hRj
      have hc := (raySeparation_pos (hinj.ne h)).le
      have hx := (ht.1 i).1.le
      have hy := (ht.1 i).2.le
      have hp : 0 ≤ t i*(1-t i) := mul_nonneg hx (by linarith)
      have hp1 : t i*(1-t i) ≤ t i := by
        nlinarith [sq_nonneg (t i)]
      apply le_trans _ H
      unfold A
      by_cases hi : b i=0
      · have hj0 : j ≠ 0 := fun hj=>h (hi.trans hj.symm)
        rw [if_pos hi,show R j = R0 j from shrinkRadii_eq_fixed_of_ne_zero eps r hj0] at *
        have HH : t i*(1-t i) ≤ 1 := hp1.trans hy
        have J := mul_le_of_le_one_right (hR0 j).le HH
        nlinarith [mul_le_mul_of_nonneg_left (show R0 j*(t i*(1-t i)) ≤ R (b i)*t i+R0 j by
          nlinarith [mul_nonneg hRi hx]) hc]
      · rw [if_neg hi,show R (b i)=R0 (b i) from shrinkRadii_eq_fixed_of_ne_zero eps r hi] at *
        have J := mul_le_mul_of_nonneg_left hp1 (hR0 (b i)).le
        nlinarith [mul_le_mul_of_nonneg_left (show R0 (b i)*(t i*(1-t i)) ≤ R0 (b i)*t i+R j by linarith) hc]


/-- The reduced product has the literal puncture kernel, ordered pair
powers, and the reduced differentials. This recombines the shifted
labelled exponents with their simple poles. -/
theorem reducedKernel_eq_periodKernel {n L : ℕ} (a : Fin (L+1) → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a)
    (b : Fin n → Fin (L+1)) {r : Fin L → ℝ} (hr : r ∈ positiveRadii L)
    {eps : ℝ} (he : 0 ≤ eps) (γ : Fin (L+2) → ℝ) (label : Fin n → Fin (L+2))
    (c : ℝ) {t : Fin n → ℝ} (ht : t ∈ orderedRayChamber b) :
    reducedKernel a b r eps γ label c t =
      periodKernel γ label (fun i j => reducedFactorDifference a b r eps t (Sum.inl (i,j)))
        (fun i j => reducedFactorLog a b r eps t (Sum.inl (i,j))) c (innerPairs n)
        (fun p => if hp : p ∈ innerPairs n then reducedFactorLog a b r eps t (Sum.inr (Sum.inl ⟨p,hp⟩)) else 0) *
      ∏ i, reducedFactorDifference a b r eps t (Sum.inr (Sum.inr i)) := by
  classical
  unfold reducedKernel periodKernel
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_prod_type]
  have H (i : Fin n) : (∏ j : Fin (L+2), Complex.exp
      ((factorExponent γ label c (Sum.inl (i,j)) : ℂ)*reducedFactorLog a b r eps t (Sum.inl (i,j)))) =
      punctureKernel γ (label i)
        (fun j => reducedFactorDifference a b r eps t (Sum.inl (i,j)))
        (fun j => reducedFactorLog a b r eps t (Sum.inl (i,j))) := by
    unfold punctureKernel
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (label i)),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (label i))]
    have J : (∏ j ∈ Finset.univ.erase (label i), Complex.exp
         ((factorExponent γ label c (Sum.inl (i,j)) : ℂ)*reducedFactorLog a b r eps t (Sum.inl (i,j)))) =
         ∏ j ∈ Finset.univ.erase (label i), Complex.exp
           ((γ j:ℂ)*reducedFactorLog a b r eps t (Sum.inl (i,j))) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [factorExponent,(Finset.mem_erase.mp hj).1]
    rw [J]
    simp only [factorExponent,if_true]
    rw [exp_shift_pole _ _ _ (reducedFactorLog_exp a ha hinj b hr he ht _)]
    ring
  simp_rw [H]
  have Hp : (∏ f : {p : Fin n × Fin n // p ∈ innerPairs n},
      Complex.exp ((factorExponent γ label c (Sum.inr (Sum.inl f)) : ℂ)*
        reducedFactorLog a b r eps t (Sum.inr (Sum.inl f)))) =
      ∏ p ∈ innerPairs n, Complex.exp (((2*c:ℝ):ℂ)*
        (if hp : p ∈ innerPairs n then reducedFactorLog a b r eps t (Sum.inr (Sum.inl ⟨p,hp⟩)) else 0)) := by
    rw [Finset.prod_subtype (innerPairs n) (fun _ => Iff.rfl)]
    apply Finset.prod_congr rfl
    intro p _
    simp [factorExponent,p.property]
  rw [Hp]
  have Hd (i : Fin n) : Complex.exp
      ((factorExponent γ label c (Sum.inr (Sum.inr i)) : ℂ)*reducedFactorLog a b r eps t (Sum.inr (Sum.inr i))) =
      reducedFactorDifference a b r eps t (Sum.inr (Sum.inr i)) := by
    simp only [factorExponent,Complex.ofReal_one,one_mul]
    exact reducedFactorLog_exp a ha hinj b hr he ht _
  simp_rw [Hd]
  ring

/-- Uniform *integrable* endpoint majorant for the reduced literal
kernel, including all pair factors and all tangent differentials.
The constant depends on the fixed remaining radii, never on epsilon. -/
theorem reducedKernel_majorant {n L : ℕ} (a : Fin (L+1) → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a)
    (b : Fin n → Fin (L+1)) {r : Fin L → ℝ} (hr : r ∈ positiveRadii L)
    (γ : Fin (L+2) → ℝ) (hγ : ∀ j, 0 < γ j)
    (label : Fin n → Fin (L+2)) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ eps, 0 ≤ eps → eps ≤ 1 → ∀ t ∈ orderedRayChamber b,
      ‖reducedKernel a b r eps γ label c t‖ ≤
        K*(∏ i, (t i*(1-t i))^min 0 (γ (label i)-1)) := by
  classical
  choose A hA hl using fun i => reducedLabel_lower a ha hinj b hr i (label i)
  let B := shrinkDistanceBound r
  have hB : 0 < B := shrinkDistanceBound_pos hr
  let K0 := periodKernelBound γ label A B B c (innerPairs n)
  have hK0 : 0 ≤ K0 := by
    unfold K0 periodKernelBound
    exact mul_nonneg (Finset.prod_nonneg fun i _ => punctureBound_nonneg γ (label i) (hA i) hB)
      (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg hB.le _)
  refine ⟨K0*B^n,mul_nonneg hK0 (pow_nonneg hB.le _),?_⟩
  intro eps he0 he1 t ht
  let z (i : Fin n) (j : Fin (L+2)) := reducedFactorDifference a b r eps t (Sum.inl (i,j))
  let logs (i : Fin n) (j : Fin (L+2)) := reducedFactorLog a b r eps t (Sum.inl (i,j))
  let w (p : Fin n × Fin n) := if h : p ∈ innerPairs n then
    reducedFactorDifference a b r eps t (Sum.inr (Sum.inl ⟨p,h⟩)) else 0
  let lp (p : Fin n × Fin n) := if h : p ∈ innerPairs n then
    reducedFactorLog a b r eps t (Sum.inr (Sum.inl ⟨p,h⟩)) else 0
  have he : ∀ i j, Complex.exp (logs i j) = z i j :=
    fun i j => reducedFactorLog_exp a ha hinj b hr he0 ht _
  have hep : ∀ p ∈ innerPairs n, Complex.exp (lp p) = w p := by
    intro p hp
    simp only [lp,w,dif_pos hp]
    exact reducedFactorLog_exp a ha hinj b hr he0 ht _
  have hu : ∀ i j, ‖z i j‖ ≤ B := fun i j =>
    reducedFactor_upper a ha b hr he0 he1 ht _
  have hp : ∀ p ∈ innerPairs n, ‖w p‖ ≤ B := by
    intro p hp
    simp only [w,dif_pos hp]
    exact reducedFactor_upper a ha b hr he0 he1 ht _
  have H := periodKernel_majorant γ hγ label z logs he c hc (innerPairs n) w lp hep
    t A B B ht.1 hA hB hB hu (fun i => hl i eps he0 t ht) hp
  have Hd : ‖∏ i : Fin n, reducedFactorDifference a b r eps t (Sum.inr (Sum.inr i))‖ ≤ B^n := by
    rw [norm_prod]
    calc
      _ ≤ ∏ _i : Fin n, B := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        (fun i _ => reducedFactor_upper a ha b hr he0 he1 ht _)
      _ = B^n := by simp
  rw [reducedKernel_eq_periodKernel a ha hinj b hr he0 γ label c ht,norm_mul]
  change ‖periodKernel γ label z logs c (innerPairs n) lp‖ * _ ≤ _
  exact (mul_le_mul H Hd (norm_nonneg _) (mul_nonneg hK0
    (Finset.prod_nonneg fun i _ => Real.rpow_nonneg
      (mul_nonneg (ht.1 i).1.le (sub_nonneg.mpr (ht.1 i).2.le)) _))).trans_eq (by ring)

/-- The normalized actual kernel satisfies the *same* majorant: its
remaining epsilon power is a nonnegative integer. -/
theorem normalizedKernel_majorant {n L : ℕ} (a : Fin (L+1) → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a)
    (b : Fin n → Fin (L+1)) {r : Fin L → ℝ} (hr : r ∈ positiveRadii L)
    (γ : Fin (L+2) → ℝ) (hγ : ∀ j, 0 < γ j)
    (label : Fin n → Fin (L+2)) (hlabel : ∀ i, label i ≠ 0) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ eps, 0 < eps → eps ≤ 1 → ∀ t ∈ orderedRayChamber b,
      ‖actualRayKernel (canonicalRaySheet a ha hinj b) γ label c (shrinkRadii eps r) t /
        (eps^innerScaleExponent (innerCount b) (γ 0) (γ 1) c:ℝ)‖ ≤
        K*(∏ i, (t i*(1-t i))^min 0 (γ (label i)-1)) := by
  obtain ⟨K,hK,H⟩ := reducedKernel_majorant a ha hinj b hr γ hγ label hc
  refine ⟨K,hK,?_⟩
  intro eps he0 he1 t ht
  rw [actualKernel_normalized_eq a ha hinj b hr he0 γ label hlabel c ht,norm_mul,
    Complex.norm_of_nonneg (pow_nonneg he0.le _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ he0.le he1)).trans (H eps he0.le he1 t ht)

end UniformBounds


section ActualLimits

theorem shrinkRadii_continuous {L : ℕ} (r : Fin L → ℝ) :
    Continuous (fun eps : ℝ => shrinkRadii eps r) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · exact continuous_id
  · exact continuous_const

theorem reducedFactorDifference_continuous_eps {n L : ℕ}
    (a : Fin (L+1) → ℂ) (b : Fin n → Fin (L+1)) (r : Fin L → ℝ)
    (t : Fin n → ℝ) (f : RayFactor n (L+1)) :
    Continuous (fun eps : ℝ => reducedFactorDifference a b r eps t f) := by
  unfold reducedFactorDifference
  by_cases h : shrinksFactor b f
  · simp only [if_pos h]
    exact continuous_const
  · simp only [if_neg h]
    exact (factorDifference_continuous_radii a b t f).comp (shrinkRadii_continuous r)

theorem reducedFactorLog_continuousAt_zero {n L : ℕ}
    (a : Fin (L+1) → ℂ) (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a)
    (b : Fin n → Fin (L+1)) {r : Fin L → ℝ} (hr : r ∈ positiveRadii L)
    {t : Fin n → ℝ} (ht : t ∈ orderedRayChamber b) (f : RayFactor n (L+1)) :
    ContinuousAt (fun eps : ℝ => reducedFactorLog a b r eps t f) 0 := by
  unfold reducedFactorLog
  apply continuousAt_const.add
  exact ((reducedFactorDifference_continuous_eps a b r t f).div_const _).continuousAt.clog
    (reducedFactor_rotated_slit a ha hinj b hr le_rfl ht f)

/-- The residual product really converges to its value at radius zero.
All logarithms are legitimate there by the rotated-ray geometry above. -/
theorem reducedKernel_tendsto {n L : ℕ}
    (a : Fin (L+1) → ℂ) (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a)
    (b : Fin n → Fin (L+1)) {r : Fin L → ℝ} (hr : r ∈ positiveRadii L)
    (γ : Fin (L+2) → ℝ) (label : Fin n → Fin (L+2)) (c : ℝ)
    {t : Fin n → ℝ} (ht : t ∈ orderedRayChamber b)
    (eps : ℕ → ℝ) (hlim : Tendsto eps atTop (𝓝 0)) :
    Tendsto (fun m => reducedKernel a b r (eps m) γ label c t) atTop
      (𝓝 (reducedKernel a b r 0 γ label c t)) := by
  unfold reducedKernel
  apply tendsto_finset_prod
  intro f _
  have H := (reducedFactorLog_continuousAt_zero a ha hinj b hr ht f).tendsto.comp hlim
  exact Complex.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul H)

theorem normalizedKernel_tendsto {n L : ℕ}
    (a : Fin (L+1) → ℂ) (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a)
    (b : Fin n → Fin (L+1)) {r : Fin L → ℝ} (hr : r ∈ positiveRadii L)
    (γ : Fin (L+2) → ℝ) (label : Fin n → Fin (L+2)) (hlabel : ∀ i, label i ≠ 0) (c : ℝ)
    {t : Fin n → ℝ} (ht : t ∈ orderedRayChamber b)
    (eps : ℕ → ℝ) (he : ∀ m, 0 < eps m) (hlim : Tendsto eps atTop (𝓝 0)) :
    Tendsto (fun m => actualRayKernel (canonicalRaySheet a ha hinj b) γ label c
        (shrinkRadii (eps m) r) t /
        (eps m ^ innerScaleExponent (innerCount b) (γ 0) (γ 1) c:ℝ)) atTop
      (𝓝 (shrinkingLimitKernel a b r γ label c t)) := by
  let d := innerCount b-innerMarkedCount b label
  have H : Tendsto (fun m => ((eps m^d:ℝ):ℂ)) atTop
      (𝓝 (((0:ℝ)^d:ℝ):ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (hlim.pow d)
  have J := H.mul (reducedKernel_tendsto a ha hinj b hr γ label c ht eps hlim)
  have E : ((0:ℝ)^d:ℝ) * reducedKernel a b r 0 γ label c t =
      shrinkingLimitKernel a b r γ label c t := by
    unfold shrinkingLimitKernel
    by_cases h : innerCount b=innerMarkedCount b label
    · have hd : d = 0 := by simp [d,h]
      simp [h,hd]
    · have hd : d ≠ 0 := by
        have H := innerMarkedCount_le_innerCount b label
        dsimp [d]
        omega
      simp [h,zero_pow hd]
  rw [E] at J
  exact J.congr' (Eventually.of_forall fun m =>
    (actualKernel_normalized_eq a ha hinj b hr (he m) γ label hlabel c ht).symm)

def shrinkingLimitIntegral {n L : ℕ} (a : Fin (L+1) → ℂ) (b : Fin n → Fin (L+1))
    (r : Fin L → ℝ) (γ : Fin (L+2) → ℝ) (label : Fin n → Fin (L+2)) (c : ℝ) : ℂ :=
  ∫ t in orderedRayChamber b, shrinkingLimitKernel a b r γ label c t ∂(cubeMeasure n)

/-- Dominated convergence for the genuine normalized ray integral,
including all rows, not just those of the diagonal block. -/
theorem normalizedRayIntegral_tendsto {n L : ℕ}
    (a : Fin (L+1) → ℂ) (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a)
    (b : Fin n → Fin (L+1)) {r : Fin L → ℝ} (hr : r ∈ positiveRadii L)
    (γ : Fin (L+2) → ℝ) (hγ : ∀ i, 0 < γ i)
    (label : Fin n → Fin (L+2)) (hlabel : ∀ i, label i ≠ 0) {c : ℝ} (hc : 0 < c)
    (eps : ℕ → ℝ) (he0 : ∀ m, 0 < eps m) (he1 : ∀ m, eps m ≤ 1)
    (hlim : Tendsto eps atTop (𝓝 0)) :
    Tendsto (fun m => actualRayIntegral (canonicalRaySheet a ha hinj b) γ label c
        (shrinkRadii (eps m) r) /
        (eps m ^ innerScaleExponent (innerCount b) (γ 0) (γ 1) c:ℝ)) atTop
      (𝓝 (shrinkingLimitIntegral a b r γ label c)) := by
  let S := canonicalRaySheet a ha hinj b
  let F (m : ℕ) (t : Fin n → ℝ) :=
    actualRayKernel S γ label c (shrinkRadii (eps m) r) t /
      (eps m ^ innerScaleExponent (innerCount b) (γ 0) (γ 1) c:ℝ)
  let μ := (cubeMeasure n).restrict (orderedRayChamber b)
  have Hch : ∀ᵐ t ∂μ, t ∈ orderedRayChamber b :=
    ae_restrict_mem (orderedRayChamber_open b).measurableSet
  obtain ⟨K,hK,hmajor⟩ := normalizedKernel_majorant a ha hinj b hr γ hγ label hlabel hc
  have hmeas (m : ℕ) : AEStronglyMeasurable (F m) μ :=
    ((actualRayKernel_continuousOn S γ label c (shrinkRadii_pos (he0 m) hr)).div_const _).aestronglyMeasurable
      (orderedRayChamber_open b).measurableSet
  have hbound (m : ℕ) : ∀ᵐ t ∂μ,
      ‖F m t‖ ≤ K*(∏ i, (t i*(1-t i))^min 0 (γ (label i)-1)) :=
    Hch.mono fun t ht => hmajor (eps m) (he0 m) (he1 m) t ht
  have hp : ∀ᵐ t ∂μ,
      Tendsto (fun m => F m t) atTop (𝓝 (shrinkingLimitKernel a b r γ label c t)) :=
    Hch.mono fun t ht =>
      normalizedKernel_tendsto a ha hinj b hr γ label hlabel c ht eps he0 hlim
  have H := period_chamber_dominated_convergence (γ ∘ label) (fun i => hγ (label i))
    (orderedRayChamber b) K F (shrinkingLimitKernel a b r γ label c)
    hmeas hbound hp
  apply H.congr'
  filter_upwards with m
  unfold F actualRayIntegral
  rw [integral_div]

theorem shrinkingLimitIntegral_eq_zero_of_count_lt {n L : ℕ}
    (a : Fin (L+1) → ℂ) (b : Fin n → Fin (L+1)) (r : Fin L → ℝ)
    (γ : Fin (L+2) → ℝ) (label : Fin n → Fin (L+2)) (c : ℝ)
    (h : innerMarkedCount b label < innerCount b) :
    shrinkingLimitIntegral a b r γ label c = 0 := by
  simp [shrinkingLimitIntegral,shrinkingLimitKernel,h.ne']

def shrinkingLimitAveragedIntegral {n L : ℕ} (a : Fin (L+1) → ℂ)
    (b : Fin n → Fin (L+1)) (r : Fin L → ℝ) (γ : Fin (L+2) → ℝ)
    (label : Fin n → Fin (L+2)) (c : ℝ) : ℂ :=
  ((n.factorial:ℂ)⁻¹)*∑ perm : Equiv.Perm (Fin n), shrinkingLimitIntegral a b r γ (label ∘ perm) c

theorem normalizedAveragedRayIntegral_tendsto {n L : ℕ}
    (a : Fin (L+1) → ℂ) (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a)
    (b : Fin n → Fin (L+1)) {r : Fin L → ℝ} (hr : r ∈ positiveRadii L)
    (γ : Fin (L+2) → ℝ) (hγ : ∀ i, 0 < γ i)
    (label : Fin n → Fin (L+2)) (hlabel : ∀ i, label i ≠ 0) {c : ℝ} (hc : 0 < c)
    (eps : ℕ → ℝ) (he0 : ∀ m, 0 < eps m) (he1 : ∀ m, eps m ≤ 1)
    (hlim : Tendsto eps atTop (𝓝 0)) :
    Tendsto (fun m => averagedRayIntegral (canonicalRaySheet a ha hinj b) γ label c
        (shrinkRadii (eps m) r) /
        (eps m ^ innerScaleExponent (innerCount b) (γ 0) (γ 1) c:ℝ)) atTop
      (𝓝 (shrinkingLimitAveragedIntegral a b r γ label c)) := by
  unfold shrinkingLimitAveragedIntegral
  have H := (tendsto_finset_sum (Finset.univ : Finset (Equiv.Perm (Fin n))) fun perm _ =>
    normalizedRayIntegral_tendsto a ha hinj b hr γ hγ (label ∘ perm) (fun i => hlabel (perm i)) hc
      eps he0 he1 hlim).const_mul ((n.factorial:ℂ)⁻¹)
  apply H.congr'
  filter_upwards with m
  unfold averagedRayIntegral
  rw [mul_div_assoc,Finset.sum_div]

end ActualLimits


section ActualMatrices
open AVCheck.ActualPeriodCoordinates AVCheck.ActualCanonicalInduction
local instance compositionEq (L n : ℕ) : DecidableEq (Composition L n) := Classical.decEq _

theorem innerCount_assignment {n L : ℕ} (y : Composition (L+1) n) :
    innerCount (sortedRayAssignment y) = headGrade y := by
  rw [←sortedRayAssignment_head_count y]
  unfold innerCount innerSet count
  exact (Fintype.card_subtype _).symm

theorem omittedRow_label_ne_zero {n L : ℕ} (x : Composition (L+1) n) (i : Fin n) :
    representative (omitRow (L+1) n x) i ≠ 0 := by
  intro h
  have H := representative_count (omitRow (L+1) n x) 0
  rw [omitRow_zero] at H
  have hp : 0 < count (representative (omitRow (L+1) n x)) 0 := by
    unfold count
    exact Fintype.card_pos_iff.mpr ⟨⟨i,h⟩⟩
  omega

theorem omittedRow_firstLabel_count {n L : ℕ} (x : Composition (L+1) n) :
    count (representative (omitRow (L+1) n x)) 1 = headGrade x := by
  rw [representative_count,←Fin.succ_zero_eq_one,omitRow_succ]
  change x.val.get _ = x.val.headD 0
  have G : ∀ (l : List ℕ) (h : 0 < l.length), l.get ⟨0,h⟩ = l.headD 0 := by
    intro l h
    cases l with
    | nil => simp at h
    | cons v vs => rfl
  exact G _ _

theorem innerMarkedCount_le_labelCount {n L : ℕ}
    (b : Fin n → Fin (L+1)) (label : Fin n → Fin (L+2)) :
    innerMarkedCount b label ≤ count label 1 := by
  unfold innerMarkedCount innerMarkedSet count
  rw [Fintype.card_subtype]
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi).2⟩

theorem innerMarkedCount_perm_le_rowGrade {n L : ℕ} (x y : Composition (L+1) n)
    (perm : Equiv.Perm (Fin n)) :
    innerMarkedCount (sortedRayAssignment y) (representative (omitRow (L+1) n x) ∘ perm) ≤
      headGrade x := by
  refine (innerMarkedCount_le_labelCount _ _).trans ?_
  rw [show count (representative (omitRow (L+1) n x) ∘ perm) 1 =
      count (representative (omitRow (L+1) n x)) 1 from count_comp _ perm _,
    omittedRow_firstLabel_count]

/-- The exact matrix of limiting chamber integrals after the first
radius shrinks. The formula is valid in every row, even below the
diagonal, since each residual kernel is defined at epsilon zero. -/
def shrinkingLimitMatrix (L n : ℕ) (a : Fin (L+1) → ℂ)
    (γ : Fin (L+2) → ℝ) (c : ℝ) (r : Fin L → ℝ) :
    Matrix (Composition (L+1) n) (Composition (L+1) n) ℂ :=
  fun x y => shrinkingLimitAveragedIntegral a (sortedRayAssignment y) r γ
    (representative (omitRow (L+1) n x)) c

theorem shrinkingLimitMatrix_zero_above (L n : ℕ) (a : Fin (L+1) → ℂ)
    (γ : Fin (L+2) → ℝ) (c : ℝ) (r : Fin L → ℝ) (x y : Composition (L+1) n)
    (h : headGrade x < headGrade y) :
    shrinkingLimitMatrix L n a γ c r x y = 0 := by
  unfold shrinkingLimitMatrix shrinkingLimitAveragedIntegral
  have H (perm : Equiv.Perm (Fin n)) :
      innerMarkedCount (sortedRayAssignment y) (representative (omitRow (L+1) n x) ∘ perm) <
        innerCount (sortedRayAssignment y) := by
    rw [innerCount_assignment]
    exact (innerMarkedCount_perm_le_rowGrade x y perm).trans_lt h
  simp_rw [shrinkingLimitIntegral_eq_zero_of_count_lt _ _ _ _ _ _ (H _)]
  simp

theorem shrinkRadii_eq_cons {L : ℕ} (eps : ℝ) (r : Fin L → ℝ) :
    shrinkRadii eps r = Fin.cons eps r := by
  funext i
  exact Fin.cases rfl (fun j=>rfl) i

theorem shrinkingRadius_le_one (m : ℕ) : shrinkingRadius m ≤ 1 := by
  unfold shrinkingRadius
  exact (div_le_iff₀ (by positivity : (0:ℝ)<(m:ℝ)+1)).mpr (by linarith)

/-- All entries of the actual normalized canonical period matrices
converge to the matrix of explicit residual integrals. In particular,
no entrywise limit or dominated-convergence premise remains. -/
theorem canonicalShrunkMatrix_tendsto (L n : ℕ) (a : Fin (L+1) → ℂ)
    (ha : ∀ i, ‖a i‖=1) (hinj : Function.Injective a)
    (γ : Fin (L+2) → ℝ) (hγ : ∀ i, 0<γ i) {c : ℝ} (hc : 0<c)
    {r : Fin L → ℝ} (hr : r ∈ positiveRadii L) (x y : Composition (L+1) n) :
    Tendsto (fun m => canonicalShrunkMatrix L n a ha hinj γ c r m x y) atTop
      (𝓝 (shrinkingLimitMatrix L n a γ c r x y)) := by
  have H := normalizedAveragedRayIntegral_tendsto a ha hinj (sortedRayAssignment y) hr
    γ hγ (representative (omitRow (L+1) n x)) (omittedRow_label_ne_zero x) hc
    shrinkingRadius shrinkingRadius_pos shrinkingRadius_le_one shrinkingRadius_tendsto
  rw [innerCount_assignment] at H
  change Tendsto _ atTop (𝓝 (shrinkingLimitMatrix L n a γ c r x y)) at H
  apply H.congr'
  filter_upwards with m
  rw [canonicalShrunkMatrix_apply,←shrinkRadii_eq_cons,div_eq_mul_inv]
  rfl

end ActualMatrices

end AVCheck.ActualShrinkEstimates
