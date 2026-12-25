import AVCheck.ActualCanonicalInduction
import AVCheck.ActualMovingContour
import AVCheck.ActualHighExchangePath

namespace AVCheck.ActualCanonicalBase
noncomputable section
set_option maxHeartbeats 0
open Complex Set
open AVCheck.ActualPeriodBasis AVCheck.ActualPeriodBasisBridge
open AVCheck.ActualPeriodDilation AVCheck.ActualPeriodIndependence
open AVCheck.ActualMovingContour
open AVCheck.ActualCanonicalInduction AVCheck.ActualPeriodCoordinates
open AVCheck.ActualCanonicalAnalytic AVCheck.ActualOccupancyCasimir
open AVCheck.ActualSymmetricWeights AVCheck.Uniqueness
open AVCheck.ActualHighExchangePath

/-- Strictly increasing slopes in the open sector between the real
axis and slope one, available in every finite rank. -/
def baseSlope {L : ℕ} (i : Fin L) : ℝ := ((i.val:ℝ)+1)/((L:ℝ)+1)

theorem baseSlope_pos {L : ℕ} (i : Fin L) : 0 < baseSlope i := by
  unfold baseSlope; positivity

theorem baseSlope_lt_one {L : ℕ} (i : Fin L) : baseSlope i < 1 := by
  unfold baseSlope
  apply (div_lt_one (by positivity)).mpr
  exact_mod_cast (show i.val+1 < L+1 by omega)

theorem baseSlope_strictMono (L : ℕ) : StrictMono (@baseSlope L) := by
  intro i j hij
  unfold baseSlope
  apply (div_lt_div_iff_of_pos_right (by positivity : 0 < (L:ℝ)+1)).mpr
  exact_mod_cast (show i.val+1 < j.val+1 by omega)

def baseDirection {L : ℕ} (i : Fin L) : ℂ :=
  (‖ray (baseSlope i) 1‖⁻¹:ℝ)*ray (baseSlope i) 1

theorem baseDirection_norm {L : ℕ} (i : Fin L) : ‖baseDirection i‖=1 := by
  have h : ‖ray (baseSlope i) 1‖ ≠ 0 := norm_ne_zero_iff.mpr (ray_nonzero (by norm_num))
  unfold baseDirection
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_cancel₀ h

theorem baseDirection_real_pos {L : ℕ} (i : Fin L) : 0 < (baseDirection i).re := by
  unfold baseDirection
  simp [Complex.mul_re]
  exact ray_nonzero (m:=baseSlope i) (r:=1) (by norm_num)

theorem baseDirection_im_div_re {L : ℕ} (i : Fin L) :
    (baseDirection i).im/(baseDirection i).re = baseSlope i := by
  have h : ‖ray (baseSlope i) 1‖ ≠ 0 := norm_ne_zero_iff.mpr (ray_nonzero (by norm_num))
  unfold baseDirection
  simp [Complex.mul_re,Complex.mul_im]
  field_simp

theorem baseDirection_injective (L : ℕ) : Function.Injective (@baseDirection L) := by
  intro i j h
  apply (baseSlope_strictMono L).injective
  simpa only [baseDirection_im_div_re] using congrArg (fun z:ℂ => z.im/z.re) h

/-- Different unit directions with positive radii produce different
actual punctures, including the common endpoint zero. -/
theorem rayEndpoints_injective {L : ℕ} (a : Fin L→ℂ) (ha : ∀ i, ‖a i‖=1)
    (hinj : Function.Injective a) (r : Fin L→ℝ) (hr : r∈positiveRadii L) :
    Function.Injective (rayEndpoints a r) := by
  intro i j h
  have he : r i = r j := by
    have H := congrArg norm h
    simpa [rayEndpoints,norm_mul,ha,Real.norm_eq_abs,abs_of_pos (hr i),abs_of_pos (hr j)] using H
  apply hinj
  change (r i:ℂ)*a i = (r j:ℂ)*a j at h
  rw [←he] at h
  exact mul_left_cancel₀ (by exact_mod_cast (hr i).ne') h

theorem rayEndpoints_ne_zero {L : ℕ} (a : Fin L→ℂ) (ha : ∀ i, ‖a i‖=1)
    (r : Fin L→ℝ) (hr : r∈positiveRadii L) (i : Fin L) : rayEndpoints a r i≠0 := by
  unfold rayEndpoints
  exact mul_ne_zero (by exact_mod_cast (hr i).ne') (fun h => by simpa [h] using ha i)

theorem canonicalBase_injective {L : ℕ} (a : Fin L→ℂ) (ha : ∀ i, ‖a i‖=1)
    (hinj : Function.Injective a) (r : Fin L→ℝ) (hr : r∈positiveRadii L) :
    Function.Injective (puncturePoint (rayEndpoints a r)) := by
  intro i j
  refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
  · intro _; rfl
  · intro h; exact False.elim (rayEndpoints_ne_zero a ha r hr j h.symm)
  · intro h; exact False.elim (rayEndpoints_ne_zero a ha r hr i h)
  · intro h; exact congrArg Fin.succ (rayEndpoints_injective a ha hinj r hr h)

/-- Actual canonical punctures have the exact slope-ray form used
in the exchange-path construction, not merely abstract regularity. -/
theorem baseEndpoint_as_ray {L : ℕ} (r : Fin L→ℝ) (i : Fin L) :
    rayEndpoints (@baseDirection L) r i =
      ray (baseSlope i) (r i / ‖ray (baseSlope i) 1‖) := by
  unfold rayEndpoints baseDirection ray
  push_cast
  ring

/-- The exact slope after rotating the chosen first ray to the real
axis. The denominator is positive throughout the chosen sector. -/
def relativeSlope (s t : ℝ) : ℝ := (t-s)/(1+s*t)

theorem relativeSlope_zero (s : ℝ) : relativeSlope s s=0 := by simp [relativeSlope]

theorem relativeSlope_strictMonoOn (s : ℝ) (hs : 0 < s) :
    StrictMonoOn (relativeSlope s) (Ioi (0:ℝ)) := by
  intro t ht u hu htu
  have ht' : 0 < t := ht
  have hu' : 0 < u := hu
  unfold relativeSlope
  have h1 : 0 < 1+s*t := by positivity
  have h2 : 0 < 1+s*u := by positivity
  apply (div_lt_div_iff₀ h1 h2).mpr
  have H : 0 < (u-t)*(1+s^2) := mul_pos (sub_pos.mpr htu) (by positivity)
  nlinarith

theorem relativeBaseSlope_strictMono {L : ℕ} (i : Fin L) :
    StrictMono (fun j : Fin L => relativeSlope (baseSlope i) (baseSlope j)) :=
  fun _ _ h => relativeSlope_strictMonoOn _ (baseSlope_pos i) (baseSlope_pos _) (baseSlope_pos _)
    (baseSlope_strictMono L h)

theorem baseDirection_im_eq {L : ℕ} (i : Fin L) :
    (baseDirection i).im = baseSlope i * (baseDirection i).re :=
  (div_eq_iff (baseDirection_real_pos i).ne').mp (baseDirection_im_div_re i)

def alignedLength {L : ℕ} (r : Fin L→ℝ) (i j : Fin L) : ℝ :=
  r j * (baseDirection i).re * (baseDirection j).re * (1+baseSlope i*baseSlope j)

theorem alignedLength_pos {L : ℕ} (r : Fin L→ℝ) (hr : r∈positiveRadii L) (i j : Fin L) :
    0 < alignedLength r i j := by
  unfold alignedLength
  exact mul_pos (mul_pos (mul_pos (hr j) (baseDirection_real_pos i)) (baseDirection_real_pos j))
    (by have := baseSlope_pos i; have := baseSlope_pos j; positivity)

/-- Rotation by the conjugate of the unit direction at i turns every
actual endpoint into the literal real-coordinate ray of the exchange
geometry. -/
theorem baseEndpoint_aligned {L : ℕ} (r : Fin L→ℝ) (i j : Fin L) :
    star (baseDirection i) * rayEndpoints (@baseDirection L) r j =
      ray (relativeSlope (baseSlope i) (baseSlope j)) (alignedLength r i j) := by
  apply Complex.ext
  · simp only [rayEndpoints,Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,zero_add,ray_re,baseDirection_im_eq,alignedLength]
    ring
  · simp only [rayEndpoints,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,zero_add,ray_im,baseDirection_im_eq,alignedLength,relativeSlope]
    have h : 1+baseSlope i*baseSlope j ≠ 0 := by
      have hi := baseSlope_pos i
      have hj := baseSlope_pos j
      positivity
    field_simp
    <;> ring

/-- An explicit uniform margin below the first ray after rotation. -/
def lowerGap (L : ℕ) : ℝ := 1/(4*((L:ℝ)+1))

theorem lowerGap_pos (L : ℕ) : 0 < lowerGap L := by unfold lowerGap; positivity

theorem earlier_relativeSlope_lt_neg_gap {L : ℕ} (i j : Fin L) (hji : j < i) :
    relativeSlope (baseSlope i) (baseSlope j) < -(lowerGap L) := by
  have hi := baseSlope_pos i
  have hj := baseSlope_pos j
  have hi' := baseSlope_lt_one i
  have hj' := baseSlope_lt_one j
  have hden : 0 < 1+baseSlope i*baseSlope j := by positivity
  have H : baseSlope j-baseSlope i ≤ -(1/((L:ℝ)+1)) := by
    unfold baseSlope
    rw [←sub_div,←neg_div]
    apply (div_le_div_iff_of_pos_right (by positivity : 0 < (L:ℝ)+1)).mpr
    have hJ : (j.val:ℝ)+1 ≤ (i.val:ℝ) := by exact_mod_cast (show j.val + 1 ≤ i.val by omega)
    linarith
  have hD : 1+baseSlope i*baseSlope j<2 := by nlinarith [mul_lt_mul_of_pos_left hj' hi]
  unfold relativeSlope lowerGap
  rw [←neg_div]
  apply (div_lt_div_iff₀ hden (by positivity : 0 < 4*((L:ℝ)+1))).mpr
  -- Move the negative sign outside the denominator, preserving the
  -- uniform strict margin.
  have HH := mul_le_mul_of_nonneg_right H (show 0 < 4*((L:ℝ)+1) by positivity).le
  have Htmp : (-(1/((L:ℝ)+1)))*(4*((L:ℝ)+1)) = -4 := by
    field_simp
  rw [Htmp] at HH
  linarith


/-- Small ε may be taken as the actual connector coordinate, with
all untouched rays outside the entire wedge of the five pieces. -/
def adjacentExchangeParams {L : ℕ} (r : Fin L→ℝ) (i j : Fin L) (eps : ℝ)
    (he : 0 < eps) (hx : eps < alignedLength r i i) (hR : eps < alignedLength r i j)
    (hb : eps < relativeSlope (baseSlope i) (baseSlope j)) : ExchangeParams where
  x := alignedLength r i i
  r := eps
  eps := eps
  b := relativeSlope (baseSlope i) (baseSlope j)
  R := alignedLength r i j
  r_pos := he
  r_lt_x := hx
  r_lt_R := hR
  eps_pos := he
  eps_lt_b := hb

theorem exists_adjacentExchangeParams {L : ℕ} (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (i j : Fin L) (hij : i < j) :
    ∃ d : ℝ, 0 < d ∧ ∀ eps, 0 < eps → eps < d →
      eps < alignedLength r i i ∧ eps < alignedLength r i j ∧
      eps < relativeSlope (baseSlope i) (baseSlope j) ∧ eps < lowerGap L := by
  let s := relativeSlope (baseSlope i) (baseSlope j)
  have hs : 0 < s := by
    have H : relativeSlope (baseSlope i) (baseSlope i) < relativeSlope (baseSlope i) (baseSlope j) := relativeBaseSlope_strictMono i hij
    rw [relativeSlope_zero] at H
    exact H
  let d := min (min (alignedLength r i i) (alignedLength r i j)) (min s (lowerGap L))
  have hd : 0 < d := lt_min
    (lt_min (alignedLength_pos r hr i i) (alignedLength_pos r hr i j))
    (lt_min hs (lowerGap_pos L))
  refine ⟨d,hd,?_⟩
  intro eps he h
  dsimp [d] at h
  obtain ⟨h1,h2⟩ := lt_min_iff.mp h
  exact ⟨(lt_min_iff.mp h1).1,(lt_min_iff.mp h1).2,(lt_min_iff.mp h2).1,(lt_min_iff.mp h2).2⟩

def adjacentGrowthStage {L : ℕ} (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (i j : Fin L) (hij : i < j) (hadj : ∀ k, ¬ (i < k ∧ k < j))
    (eps : ℝ) (he : 0 < eps) (hx : eps < alignedLength r i i) (hR : eps < alignedLength r i j)
    (hb : eps < relativeSlope (baseSlope i) (baseSlope j)) (hgap : eps < lowerGap L)
    (active : ExchangeParams.Piece) (τ : ℝ) (hτ : τ∈Ioc (0:ℝ) 1) :
    (adjacentExchangeParams r i j eps he hx hR hb).GrowthStage {k : Fin L // k ≠ i ∧ k ≠ j} where
  active := active
  τ := τ
  hτ := hτ
  slope := fun k => relativeSlope (baseSlope i) (baseSlope k.val)
  length := fun k => alignedLength r i k.val
  length_pos := fun k => alignedLength_pos r hr i k.val
  external := by
    intro k
    change relativeSlope (baseSlope i) (baseSlope k.val) < -eps ∨
      relativeSlope (baseSlope i) (baseSlope j) < relativeSlope (baseSlope i) (baseSlope k.val)
    by_cases hk : k.val < i
    · left
      exact (earlier_relativeSlope_lt_neg_gap i k.val hk).trans (neg_lt_neg hgap)
    · right
      have hik : i < k.val := lt_of_le_of_ne (le_of_not_gt hk) (Ne.symm k.property.1)
      have hjk : j < k.val := by
        rcases lt_trichotomy k.val j with H|H|H
        · exact (hadj k.val ⟨hik,H⟩).elim
        · exact (k.property.2 H).elim
        · exact H
      exact relativeBaseSlope_strictMono i hjk
  slope_inj := fun a b h => Subtype.ext ((relativeBaseSlope_strictMono i).injective h)


end
end AVCheck.ActualCanonicalBase
