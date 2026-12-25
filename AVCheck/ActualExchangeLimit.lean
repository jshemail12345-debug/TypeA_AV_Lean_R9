import AVCheck.ActualExchangeChambers
import AVCheck.ActualMovingContour
import AVCheck.ActualHighExchangePath

/-!
# The actual collapsing exchange and its endpoint coefficient matrix

This module identifies the moving points of the surviving long-arc
pieces in physical coordinates, computes the comparison logarithm
increments when the other B-tail points themselves move, and constructs
the adjacent coefficient map from the chamber sum.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AVCheck.ActualExchangeLimit
open AVCheck.ActualContourTransport AVCheck.ActualMovingContour
open AVCheck.ActualExchangeChambers AVCheck.ActualPeriods
set_option maxHeartbeats 1500000

section MovingCenters

/-- The other punctures and the other integration points may vary with
epsilon. If their limit is off the compact comparison segment then the
actual comparison loop excludes them for all sufficiently small epsilon. -/
theorem moving_center_eventual_gap (t x : ℝ) (eps : ℕ → ℝ)
    (hlim : Tendsto eps atTop (𝓝 0)) (w : ℕ→ℂ) (w0 : ℂ)
    (hw : Tendsto w atTop (𝓝 w0)) (hoff : LoopParams.OffRealSegment t x w0) :
    ∀ᶠ n in atTop, (w n).re < t ∨ x+eps n*x < (w n).re ∨ eps n*x < |(w n).im| := by
  have Hre := Complex.continuous_re.continuousAt.tendsto.comp hw
  have Him := Complex.continuous_im.continuousAt.tendsto.comp hw
  have Hε : Tendsto (fun n => eps n*x) atTop (𝓝 0) := by
    simpa using hlim.mul (tendsto_const_nhds (x:=x))
  rcases hoff with h|h|h
  · exact (Hre.eventually_lt_const h).mono (fun n hn => Or.inl hn)
  · have H : Tendsto (fun n => x+eps n*x) atTop (𝓝 x) := by
      simpa using (tendsto_const_nhds (x:=x)).add Hε
    exact (H.eventually_lt Hre h).mono (fun n hn => Or.inr (Or.inl hn))
  · exact (Hε.eventually_lt Him.abs (abs_pos.mpr h)).mono (fun n hn => Or.inr (Or.inr hn))

/-- The same fixed rotation works on the short closing segment when
both the loop and the excluded point vary. -/
theorem moving_center_closer_slit (t x : ℝ) (ht : 0<t) (htx : t<x)
    (eps : ℕ→ℝ) (he : ∀ n,0<eps n) (hlim : Tendsto eps atTop (𝓝 0))
    (w : ℕ→ℂ) (w0 : ℂ) (hw : Tendsto w atTop (𝓝 w0)) (hw0 : (t:ℂ)≠w0) :
    ∀ᶠ n in atTop, ∀ s∈Icc (0:ℝ) 1,
      (starRingEnd ℂ) ((t:ℂ)-w0)*
        (sequenceParams t x ht htx eps he n).relative (w n) .shut s ∈ Complex.slitPlane := by
  let z := (t:ℂ)-w0
  let rot := (starRingEnd ℂ) z
  have hz : z≠0 := sub_ne_zero.mpr hw0
  have hN : 0<Complex.normSq z := Complex.normSq_pos.mpr hz
  have Hε : Tendsto (fun n => eps n*t+‖w n-w0‖) atTop (𝓝 0) := by
    simpa using (hlim.mul (tendsto_const_nhds (x:=t))).add
      (hw.sub (tendsto_const_nhds (x:=w0))).norm
  have Hbound : Tendsto (fun n => ‖rot‖*(eps n*t+‖w n-w0‖)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=‖rot‖)).mul Hε
  filter_upwards [Hbound.eventually_lt_const hN] with n hn s hs
  let p := sequenceParams t x ht htx eps he n
  have hcalc : rot*p.relative (w n) .shut s =
      (Complex.normSq z : ℂ)+rot*((p.close s-(t:ℂ))-(w n-w0)) := by
    rw [Complex.normSq_eq_conj_mul_self]
    change rot*(p.close s-w n)=rot*z+rot*((p.close s-(t:ℂ))-(w n-w0))
    unfold z
    ring
  have hB : ‖rot*((p.close s-(t:ℂ))-(w n-w0))‖ ≤ ‖rot‖*(eps n*t+‖w n-w0‖) := by
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (norm_sub_le _ _).trans (add_le_add_right (p.close_displacement_bound hs) _)
  have hR := Complex.abs_re_le_norm (rot*((p.close s-(t:ℂ))-(w n-w0)))
  have hA := neg_abs_le (rot*((p.close s-(t:ℂ))-(w n-w0))).re
  change rot*p.relative (w n) .shut s ∈ Complex.slitPlane
  rw [Complex.mem_slitPlane_iff,hcalc,Complex.add_re,Complex.ofReal_re]
  exact Or.inl (by linarith)

/-- The short closing increment really tends to zero even for a
moving center. Any chosen continuous lift has the same increment. -/
theorem moving_center_closing_increment (t x : ℝ) (ht : 0<t) (htx : t<x)
    (eps : ℕ→ℝ) (he : ∀ n,0<eps n) (hlim : Tendsto eps atTop (𝓝 0))
    (w : ℕ→ℂ) (w0 : ℂ) (hw : Tendsto w atTop (𝓝 w0)) (hw0 : (t:ℂ)≠w0)
    (L : ∀ n,(sequenceParams t x ht htx eps he n).LoopLog (w n)) :
    Tendsto (fun n => (L n).closingIncrement) atTop (𝓝 0) := by
  let rot := (starRingEnd ℂ) ((t:ℂ)-w0)
  have hz : (t:ℂ)-w0≠0 := sub_ne_zero.mpr hw0
  have hrot : rot≠0 := by simpa only [rot,starRingEnd_apply,star_ne_zero] using hz
  have hc := (sequenceParams t x ht htx eps he 0).closing_center_slit w0 hw0
  have Hlim (s : ℝ) : Tendsto (fun n => rot*
      (sequenceParams t x ht htx eps he n).relative (w n) .shut s)
      atTop (𝓝 (rot*((t:ℂ)-w0))) :=
    tendsto_const_nhds.mul ((closing_path_point_tendsto t x ht htx eps he hlim s).sub hw)
  have H := ((Hlim 1).clog hc).sub ((Hlim 0).clog hc)
  rw [sub_self] at H
  refine H.congr' ?_
  filter_upwards [moving_center_closer_slit t x ht htx eps he hlim w w0 hw hw0] with n hn
  exact (LoopParams.LoopLog.leg_increment _ (L n) .shut rot hrot hn).symm

theorem offSegment_ne_start {t x : ℝ} (htx : t<x) {w : ℂ}
    (hoff : LoopParams.OffRealSegment t x w) : (t:ℂ)≠w := by
  rintro rfl
  rcases hoff with h|h|h
  · simp at h
  · exact (not_lt_of_ge htx.le) (by simpa using h)
  · simp at h

/-- All varying excluded pair points have vanishing long logarithm
increment, by actual winding zero and the computed closer. -/
theorem moving_center_long_increment_zero (t x : ℝ) (ht : 0<t) (htx : t<x)
    (eps : ℕ→ℝ) (he : ∀ n,0<eps n) (hlim : Tendsto eps atTop (𝓝 0))
    (w : ℕ→ℂ) (w0 : ℂ) (hw : Tendsto w atTop (𝓝 w0))
    (hoff : LoopParams.OffRealSegment t x w0)
    (L : ∀ n,(sequenceParams t x ht htx eps he n).LoopLog (w n)) :
    Tendsto (fun n => (L n).longIncrement) atTop (𝓝 0) := by
  have H := moving_center_closing_increment t x ht htx eps he hlim w w0 hw
    (offSegment_ne_start htx hoff) L
  have H0 := (tendsto_const_nhds (x:=(0:ℂ))).sub H
  rw [sub_self] at H0
  refine H0.congr' ?_
  filter_upwards [moving_center_eventual_gap t x eps hlim w w0 hw hoff] with n hn
  have Hdec := (L n).increment_decompose
  rw [(sequenceParams t x ht htx eps he n).other_point_winding_zero (w n) hn (L n)] at Hdec
  exact sub_eq_of_eq_add Hdec

theorem longIncrement_cast {p : LoopParams} {w w' : ℂ} (h : w=w') (L : p.LoopLog w) :
    (cast (congrArg p.LoopLog h) L).longIncrement=L.longIncrement := by
  subst w'
  rfl

/-- Actual moving-point comparison phase. The unique fixed puncture x
contributes one winding; all other limiting terms are off the real
segment, including B-tail points that move as the connector shrinks. -/
theorem moving_center_branch_multiplier_limit
    {J : Type*} [Fintype J] [DecidableEq J]
    (t x : ℝ) (ht : 0<t) (htx : t<x)
    (eps : ℕ→ℝ) (he : ∀ n,0<eps n) (hlim : Tendsto eps atTop (𝓝 0))
    (powers : J→ℝ) (w : ℕ→J→ℂ) (w0 : J→ℂ) (k : J)
    (hk : ∀ n,w n k=(x:ℂ))
    (hw : ∀ l,Tendsto (fun n=>w n l) atTop (𝓝 (w0 l)))
    (hoff : ∀ l,l≠k → LoopParams.OffRealSegment t x (w0 l))
    (L : ∀ n l,(sequenceParams t x ht htx eps he n).LoopLog (w n l)) :
    Tendsto (fun n => ∏ l, Complex.exp ((powers l:ℂ)*(L n l).longIncrement))
      atTop (𝓝 (Complex.exp ((powers k:ℂ)*(2*Real.pi*Complex.I)))) := by
  have H (l : J) : Tendsto (fun n => (L n l).longIncrement) atTop
      (𝓝 (if l=k then 2*(Real.pi:ℂ)*Complex.I else 0)) := by
    by_cases hl : l=k
    · subst l
      simp only [if_pos rfl]
      let L' (n : ℕ) : (sequenceParams t x ht htx eps he n).LoopLog (x:ℂ) :=
        cast (congrArg (LoopParams.LoopLog (sequenceParams t x ht htx eps he n)) (hk n)) (L n k)
      have E (n : ℕ) : (L' n).longIncrement=(L n k).longIncrement := by
        exact longIncrement_cast (hk n) (L n k)
      simpa only [E] using long_increment_tendsto_one t x ht htx eps he hlim L'
    · rw [if_neg hl]
      exact moving_center_long_increment_zero t x ht htx eps he hlim
        (fun n=>w n l) (w0 l) (hw l) (hoff l hl) (fun n=>L n l)
  have HP (l : J) : Tendsto (fun n => Complex.exp ((powers l:ℂ)*(L n l).longIncrement))
      atTop (𝓝 (if l=k then Complex.exp ((powers k:ℂ)*(2*Real.pi*Complex.I)) else 1)) := by
    have T := Complex.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x:=(powers l:ℂ))).mul (H l))
    by_cases hl : l=k
    · subst l
      simpa using T
    · simpa [hl] using T
  have P := tendsto_finset_prod Finset.univ (fun l _ => HP l)
  rw [Finset.prod_eq_single k] at P
  · simpa using P
  · intro l _ hl
    simp [hl]
  · simp

end MovingCenters


section CutSheets

namespace LoopCut
variable (p : LoopParams) (w : ℂ)

/-- Correct the actual local logarithm sheets at their three cut
junctions. The correction is a constant on each leg and determined
by the previous endpoint. -/
def cutShift (raw : LoopParams.Leg→ℝ→ℂ) (seed : ℂ) :
    LoopParams.Leg → ℂ
  | .low => seed-raw .low 0
  | .circ => seed-raw .low 0+raw .low 1-raw .circ 0
  | .up => seed-raw .low 0+raw .low 1-raw .circ 0+raw .circ 1-raw .up 0
  | .shut => seed-raw .low 0+raw .low 1-raw .circ 0+raw .circ 1-raw .up 0+
      raw .up 1-raw .shut 0

def cutVal (raw : LoopParams.Leg→ℝ→ℂ) (seed : ℂ) (l : LoopParams.Leg) (s : ℝ) : ℂ :=
  raw l s+cutShift raw seed l

theorem cutShift_exp (raw : LoopParams.Leg→ℝ→ℂ) (seed : ℂ)
    (he : ∀ l s,s∈Icc (0:ℝ) 1 → Complex.exp (raw l s)=p.relative w l s)
    (hseed : Complex.exp seed=p.relative w .low 0)
    (l : LoopParams.Leg) : Complex.exp (cutShift raw seed l)=1 := by
  have h0 (l : LoopParams.Leg) := he l 0 (show (0:ℝ)∈Icc 0 1 by norm_num)
  have h1 (l : LoopParams.Leg) := he l 1 (show (1:ℝ)∈Icc 0 1 by norm_num)
  have E1 : Complex.exp (raw .low 1)=Complex.exp (raw .circ 0) := by
    rw [h1,h0,p.relative_low_circ]
  have E2 : Complex.exp (raw .circ 1)=Complex.exp (raw .up 0) := by
    rw [h1,h0,p.relative_circ_up]
  have E3 : Complex.exp (raw .up 1)=Complex.exp (raw .shut 0) := by
    rw [h1,h0,p.relative_up_shut]
  have E0 : Complex.exp seed=Complex.exp (raw .low 0) := hseed.trans (h0 _).symm
  cases l <;> simp only [cutShift,Complex.exp_add,Complex.exp_sub] <;>
    rw [E0] <;> simp [E1,E2,E3,Complex.exp_ne_zero]

/-- Construct a legitimate global comparison lift from the local cut
sheets with specified outward value, rather than requiring a new
monodromy hypothesis on the two chambers. -/
def gluedLog (raw : LoopParams.Leg→ℝ→ℂ) (seed : ℂ)
    (hcont : ∀ l,ContinuousOn (raw l) (Icc (0:ℝ) 1))
    (he : ∀ l s,s∈Icc (0:ℝ) 1 → Complex.exp (raw l s)=p.relative w l s)
    (hseed : Complex.exp seed=p.relative w .low 0) : p.LoopLog w where
  val := cutVal raw seed
  continuous_lift l := (hcont l).add continuousOn_const
  exp_eq l s hs := by
    rw [cutVal,Complex.exp_add,he _ _ hs,cutShift_exp p w raw seed he hseed,mul_one]
  low_circ := by unfold cutVal cutShift; ring
  circ_up := by unfold cutVal cutShift; ring
  up_shut := by unfold cutVal cutShift; ring

theorem gluedLog_initial (raw : LoopParams.Leg→ℝ→ℂ) (seed : ℂ) hcont he hseed :
    (gluedLog p w raw seed hcont he hseed).val .low 0=seed := by
  simp [gluedLog,cutVal,cutShift]

theorem gluedLog_long_increment (raw : LoopParams.Leg→ℝ→ℂ) (seed : ℂ) hcont he hseed :
    (gluedLog p w raw seed hcont he hseed).longIncrement =
      (raw .low 1-raw .low 0)+(raw .circ 1-raw .circ 0)+(raw .up 1-raw .up 0) := by
  unfold LoopParams.LoopLog.longIncrement gluedLog cutVal cutShift
  ring

/-- The actual long increment of any transported lift is the sum of
three local cut-sheet increments; additive integer periods cancel. -/
theorem long_increment_eq_cutSum (L : p.LoopLog w)
    (raw : LoopParams.Leg→ℝ→ℂ)
    (hcont : ∀ l,ContinuousOn (raw l) (Icc (0:ℝ) 1))
    (he : ∀ l s,s∈Icc (0:ℝ) 1 → Complex.exp (raw l s)=p.relative w l s) :
    L.longIncrement =
      (raw .low 1-raw .low 0)+(raw .circ 1-raw .circ 0)+(raw .up 1-raw .up 0) := by
  have H (l : LoopParams.Leg) :=
    logarithm_lift_difference_const (L.val l) (raw l) (L.continuous_lift l) (hcont l)
      (fun t ht => (L.exp_eq l t ht).trans (he l t ht).symm)
      (show (1:ℝ)∈Icc 0 1 by norm_num) (show (0:ℝ)∈Icc 0 1 by norm_num)
  unfold LoopParams.LoopLog.longIncrement
  have A := H .low
  have B := H .circ
  have C := H .up
  rw [← L.low_circ] at B
  rw [← L.circ_up] at C
  linear_combination A+B+C

/-- Literal local cut sheet on the rotated slit plane. -/
def slitSheet (rot : LoopParams.Leg→ℂ) (l : LoopParams.Leg) (s : ℝ) : ℂ :=
  halfplaneLog (rot l) (p.relative w l s)

theorem slitSheet_continuous (rot : LoopParams.Leg→ℂ)
    (hslit : ∀ l s,s∈Icc (0:ℝ) 1 → rot l*p.relative w l s∈Complex.slitPlane) :
    ∀ l,ContinuousOn (slitSheet p w rot l) (Icc (0:ℝ) 1) := by
  intro l
  exact ((continuousOn_const.mul (p.continuous_relative w l).continuousOn).clog
    (hslit l)).sub continuousOn_const

theorem slitSheet_exp (rot : LoopParams.Leg→ℂ) (hrot : ∀ l,rot l≠0)
    (hslit : ∀ l s,s∈Icc (0:ℝ) 1 → rot l*p.relative w l s∈Complex.slitPlane) :
    ∀ l s,s∈Icc (0:ℝ) 1 → Complex.exp (slitSheet p w rot l s)=p.relative w l s := by
  intro l s hs
  unfold slitSheet halfplaneLog
  rw [Complex.exp_sub,Complex.exp_log (Complex.slitPlane_ne_zero (hslit l s hs)),
    Complex.exp_log (hrot l)]
  field_simp [hrot l]

def gluedSlitSheet (rot : LoopParams.Leg→ℂ) (hrot : ∀ l,rot l≠0)
    (hslit : ∀ l s,s∈Icc (0:ℝ) 1 → rot l*p.relative w l s∈Complex.slitPlane)
    (seed : ℂ) (hseed : Complex.exp seed=p.relative w .low 0) : p.LoopLog w :=
  gluedLog p w (slitSheet p w rot) seed (slitSheet_continuous p w rot hslit)
    (slitSheet_exp p w rot hrot hslit) hseed

end LoopCut

/-- Compare the two genuine chamber phases using the outward and return
endpoints of the same cut-sheet lift. The local branch ratio is now
computed, including the moving centers, not a coefficient premise. -/
theorem moving_center_limiting_phase_ratio
    {J : Type*} [Fintype J] [DecidableEq J]
    (t x : ℝ) (ht : 0<t) (htx : t<x)
    (eps : ℕ→ℝ) (he : ∀ n,0<eps n) (hlim : Tendsto eps atTop (𝓝 0))
    (powers : J→ℝ) (w : ℕ→J→ℂ) (w0 : J→ℂ) (k : J)
    (hk : ∀ n,w n k=(x:ℂ))
    (hw : ∀ l,Tendsto (fun n=>w n l) atTop (𝓝 (w0 l)))
    (hoff : ∀ l,l≠k → LoopParams.OffRealSegment t x (w0 l))
    (L : ∀ n l,(sequenceParams t x ht htx eps he n).LoopLog (w n l))
    (M : ℕ→J→ℂ) (etaOut etaReturn : ℂ)
    (ho : Tendsto (fun n => branchPhase powers (fun l => (L n l).val .low 0) (M n))
      atTop (𝓝 etaOut))
    (hr : Tendsto (fun n => branchPhase powers (fun l => (L n l).val .up 1) (M n))
      atTop (𝓝 etaReturn)) :
    etaReturn=etaOut*Complex.exp ((powers k:ℂ)*(2*Real.pi*Complex.I)) := by
  have H := ho.mul (moving_center_branch_multiplier_limit t x ht htx eps he hlim
    powers w w0 k hk hw hoff L)
  have E (n : ℕ) := branchPhase_return_ratio powers (fun l => (L n l).val .low 0)
    (fun l => (L n l).val .up 1) (M n) (fun l => (L n l).longIncrement)
    (fun l => by unfold LoopParams.LoopLog.longIncrement; ring)
  simp_rw [E,branchWeight] at hr
  exact tendsto_nhds_unique hr H

end CutSheets

section PhysicalCoordinates

namespace ExchangeCoords
variable (p : ExchangeParams)

/-- Physical-coordinate inverse for the return pass. -/
def returnParam (t : ℝ) : ℝ := (p.x-t)/(p.x-p.r)

/-- Physical-coordinate inverse for the final B pass. -/
def tailParam (t : ℝ) : ℝ := (t-p.r)/(p.R-p.r)

theorem returnParam_mem {t : ℝ} (ht : t∈Ioo p.r p.x) :
    returnParam p t∈Ioo (0:ℝ) 1 := by
  have H := sub_pos.mpr p.r_lt_x
  unfold returnParam
  constructor
  · exact div_pos (sub_pos.mpr ht.2) H
  · exact (div_lt_iff₀ H).mpr (by linarith [ht.1])

theorem tailParam_mem {t : ℝ} (ht : t∈Ioo p.r p.R) :
    tailParam p t∈Ioo (0:ℝ) 1 := by
  have H := sub_pos.mpr p.r_lt_R
  unfold tailParam
  constructor
  · exact div_pos (sub_pos.mpr ht.1) H
  · exact (div_lt_iff₀ H).mpr (by linarith [ht.2])

theorem return_physical (t : ℝ) : p.upper (returnParam p t)=ray p.eps t := by
  unfold ExchangeParams.upper returnParam
  congr 1
  unfold LoopParams.coord
  field_simp [sub_ne_zero.mpr p.r_lt_x.ne']
  ring

theorem tail_physical (t : ℝ) : p.tail (tailParam p t)=ray p.b t := by
  unfold ExchangeParams.tail tailParam
  congr 1
  unfold LoopParams.coord
  field_simp [sub_ne_zero.mpr p.r_lt_R.ne']
  ring

theorem return_tangent_rescale (t : ℝ) :
    ((p.x/(p.x-p.r):ℝ):ℂ)*p.tangent .up (returnParam p (p.x*t)) =
      -ray p.eps p.x := by
  unfold ExchangeParams.tangent ray
  push_cast
  have hn : (p.x:ℂ)-(p.r:ℂ)≠0 := by exact_mod_cast sub_ne_zero.mpr p.r_lt_x.ne'
  field_simp [hn]
  ring

theorem tail_tangent_rescale (t : ℝ) :
    ((p.R/(p.R-p.r):ℝ):ℂ)*p.tangent .tail (tailParam p (p.R*t)) =
      ray p.b p.R := by
  unfold ExchangeParams.tangent ray
  push_cast
  have hn : (p.R:ℂ)-(p.r:ℂ)≠0 := by exact_mod_cast sub_ne_zero.mpr p.r_lt_R.ne'
  field_simp [hn]
  ring

/-- The real comparison loop at t is literally a subpath of the
five-piece exchanged contour. -/
def comparisonLoop (t : ℝ) (ht : t∈Ioo p.r p.x) : LoopParams :=
  ⟨t,p.x,p.eps,p.r_pos.trans ht.1,ht.2,p.eps_pos⟩

theorem comparison_lower_eq (t : ℝ) (ht : t∈Ioo p.r p.x) (s : ℝ) :
    (comparisonLoop p t ht).lower s=p.lower (LoopParams.coord (t/p.x) 1 s) := by
  unfold comparisonLoop LoopParams.lower ExchangeParams.lower ray LoopParams.coord
  simp only
  push_cast
  have hx : (p.x:ℂ)≠0 := by exact_mod_cast p.x_pos.ne'
  field_simp [hx] <;> ring <;> simp

theorem comparison_circle_eq (t : ℝ) (ht : t∈Ioo p.r p.x) (s : ℝ) :
    (comparisonLoop p t ht).arc s=p.circle s := by
  rfl

theorem comparison_upper_eq (t : ℝ) (ht : t∈Ioo p.r p.x) (s : ℝ) :
    (comparisonLoop p t ht).upper s=p.upper (LoopParams.coord 0 (returnParam p t) s) := by
  unfold comparisonLoop LoopParams.upper ExchangeParams.upper ray LoopParams.coord returnParam
  simp only
  push_cast
  have hn : (p.x:ℂ)-(p.r:ℂ)≠0 := by exact_mod_cast sub_ne_zero.mpr p.r_lt_x.ne'
  field_simp [hn]
  ring

theorem comparison_lower_param_mem (t : ℝ) (ht : t∈Ioo p.r p.x)
    {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    LoopParams.coord (t/p.x) 1 s∈Icc (0:ℝ) 1 := by
  have h0 : 0<t/p.x := div_pos (p.r_pos.trans ht.1) p.x_pos
  have h1 : t/p.x<1 := (div_lt_iff₀ p.x_pos).mpr (by simpa using ht.2)
  have H := LoopParams.coord_between h1.le hs
  exact ⟨h0.le.trans H.1,H.2⟩

theorem comparison_upper_param_mem (t : ℝ) (ht : t∈Ioo p.r p.x)
    {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    LoopParams.coord 0 (returnParam p t) s∈Icc (0:ℝ) 1 := by
  have h := returnParam_mem p ht
  have H := LoopParams.coord_between h.1.le hs
  exact ⟨H.1,H.2.trans h.2.le⟩

end ExchangeCoords

theorem ray_off_segment_of_slope {t x m q : ℝ} (hm : m≠0) (hq : 0<q) :
    LoopParams.OffRealSegment t x (ray m q) := by
  exact Or.inr (Or.inr (by rw [ray_im]; exact mul_ne_zero hm hq.ne'))

theorem ray_tendsto {m q : ℕ→ℝ} {m0 q0 : ℝ}
    (hm : Tendsto m atTop (𝓝 m0)) (hq : Tendsto q atTop (𝓝 q0)) :
    Tendsto (fun n => ray (m n) (q n)) atTop (𝓝 (ray m0 q0)) := by
  unfold ray
  exact hq.ofReal.mul ((tendsto_const_nhds (x:=(1:ℂ))).add
    (hm.ofReal.mul tendsto_const_nhds))

/-- On the physical variables, the missing pieces of the normalized unit
interval eventually disappear for every interior parameter point. -/
theorem physical_domains_eventual (r : ℕ→ℝ) (hr : Tendsto r atTop (𝓝 0))
    (x R : ℝ) (hx : 0<x) (hR : 0<R) {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) :
    ∀ᶠ n in atTop, x*u∈Ioo (r n) x ∧ R*u∈Ioo (r n) R := by
  filter_upwards [hr.eventually_lt_const (mul_pos hx hu.1),
    hr.eventually_lt_const (mul_pos hR hu.1)] with n h1 h2
  exact ⟨⟨h1,by simpa using mul_lt_mul_of_pos_left hu.2 hx⟩,
    ⟨h2,by simpa using mul_lt_mul_of_pos_left hu.2 hR⟩⟩

/-- The B-tail comparison points truly depend on the shrinking
connector parameter in traversal coordinates. Their limits are points
on the original B ray and hence off the comparison interval. -/
theorem tail_point_limit (p : ℕ→ExchangeParams) (b R : ℝ)
    (hb : 0<b) (hR : 0<R)
    (hb' : ∀ n,(p n).b=b) (hR' : ∀ n,(p n).R=R)
    (hr : Tendsto (fun n=>(p n).r) atTop (𝓝 0))
    (t x : ℝ) {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) :
    Tendsto (fun n => (p n).tail u) atTop (𝓝 (ray b (R*u))) ∧
      LoopParams.OffRealSegment t x (ray b (R*u)) := by
  constructor
  · have H : Tendsto (fun n => LoopParams.coord ((p n).r) R u)
        atTop (𝓝 (R*u)) := by
      simpa [LoopParams.coord,mul_comm] using
        ((tendsto_const_nhds (x:=(1-u))).mul hr).add (tendsto_const_nhds (x:=u*R))
    have T := ray_tendsto (tendsto_const_nhds (x:=b)) H
    simpa [ExchangeParams.tail,hb',hR'] using T
  · exact ray_off_segment_of_slope hb.ne' (mul_pos hR hu.1)

end PhysicalCoordinates


section SheetLimits

/-- A nonzero point in the closed right half-plane remains in the
principal logarithm's slit plane, even when the limiting real part
vanishes (as occurs for a collapsing lower/upper pair difference). -/
theorem slit_of_nonneg_re {z : ℂ} (h : 0≤z.re) (hz : z≠0) :
    z∈Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hzre : z.re=0
  · right
    intro hzim
    exact hz (Complex.ext (by simpa using hzre) (by simpa using hzim))
  · exact Or.inl (lt_of_le_of_ne h (Ne.symm hzre))

theorem halfplaneLog_limit {rot z0 : ℂ} (hrot : rot≠0) (hz0 : z0≠0)
    (z : ℕ→ℂ) (hz : Tendsto z atTop (𝓝 z0))
    (hpos : ∀ᶠ n in atTop, 0<(rot*z n).re) :
    Tendsto (fun n => halfplaneLog rot (z n)) atTop (𝓝 (halfplaneLog rot z0)) := by
  have H := hz.const_mul rot
  have Hre := Complex.continuous_re.continuousAt.tendsto.comp H
  have h := ge_of_tendsto Hre (hpos.mono fun n hn => hn.le)
  have hs := slit_of_nonneg_re h (mul_ne_zero hrot hz0)
  exact (H.clog hs).sub tendsto_const_nhds

/-- Continuously transported cut sheet on a positive epsilon interval.
Its difference from the explicit half-plane sheet is one constant
integral period, and its limiting value exists at every noncolliding
limiting argument. -/
theorem transported_cut_sheet_limit (δ e0 : ℝ) (he0 : e0∈Ioo (0:ℝ) δ)
    (rot z0 : ℂ) (hrot : rot≠0) (hz0 : z0≠0)
    (z L : ℝ→ℂ)
    (hzcont : ContinuousOn z (Ioo (0:ℝ) δ))
    (hLcont : ContinuousOn L (Ioo (0:ℝ) δ))
    (hexp : ∀ e∈Ioo (0:ℝ) δ, Complex.exp (L e)=z e)
    (hpos : ∀ e∈Ioo (0:ℝ) δ, 0<(rot*z e).re)
    (eps : ℕ→ℝ) (he : ∀ n,0<eps n) (hlim : Tendsto eps atTop (𝓝 0))
    (hz : Tendsto (fun n=>z (eps n)) atTop (𝓝 z0)) :
    let shift := L e0-halfplaneLog rot (z e0)
    Complex.exp shift=1 ∧
      Tendsto (fun n=>L (eps n)) atTop (𝓝 (halfplaneLog rot z0+shift)) := by
  dsimp
  let sh := L e0-halfplaneLog rot (z e0)
  have hM : ContinuousOn (fun e=>halfplaneLog rot (z e)) (Ioo (0:ℝ) δ) :=
    halfplaneLog_continuousOn _ z rot hzcont hpos
  have H (e : ℝ) (he' : e∈Ioo (0:ℝ) δ) :
      L e-halfplaneLog rot (z e)=sh :=
    log_branch_difference_convex (convex_Ioo (𝕜:=ℝ) (0:ℝ) δ) L
      (fun e=>halfplaneLog rot (z e)) hLcont hM
      (fun e ht => (hexp e ht).trans (halfplaneLog_exp hrot (hpos e ht)).symm)
      he' he0
  constructor
  · rw [Complex.exp_sub,hexp e0 he0,halfplaneLog_exp hrot (hpos e0 he0)]
    exact div_self (by
      intro hz
      have HH := hpos e0 he0
      rw [hz,mul_zero,Complex.zero_re] at HH
      exact (lt_irrefl _ HH))
  · have hδ := he0.1.trans he0.2
    have HE : ∀ᶠ n in atTop, eps n∈Ioo (0:ℝ) δ :=
      (hlim.eventually_lt_const hδ).mono (fun n hn=>⟨he n,hn⟩)
    have HM := halfplaneLog_limit hrot hz0 (fun n=>z (eps n)) hz
      (HE.mono fun n hn=>hpos _ hn)
    refine (HM.add (tendsto_const_nhds (x:=sh))).congr' ?_
    filter_upwards [HE] with n hn
    exact ((eq_add_of_sub_eq (H (eps n) hn)).trans (add_comm _ _)).symm

/-- The limiting sheet is continuous throughout a fixed chamber:
its fixed shift is measured at any one positive epsilon chart. -/
theorem limiting_sheet_continuous {X : Type*} [TopologicalSpace X] {S : Set X}
    (rot : ℂ) (z0 zref Lref : X→ℂ)
    (hz0 : ContinuousOn z0 S) (hzref : ContinuousOn zref S)
    (hLref : ContinuousOn Lref S)
    (hpos0 : ∀ t∈S,0≤(rot*z0 t).re)
    (hn0 : ∀ t∈S,rot*z0 t≠0)
    (hposref : ∀ t∈S,0<(rot*zref t).re) :
    ContinuousOn (fun t=>halfplaneLog rot (z0 t)+
      (Lref t-halfplaneLog rot (zref t))) S := by
  have H : ContinuousOn (fun t=>halfplaneLog rot (z0 t)) S :=
    ((continuousOn_const.mul hz0).clog (fun t ht=>slit_of_nonneg_re
      (hpos0 t ht) (hn0 t ht))).sub continuousOn_const
  exact H.add (hLref.sub (halfplaneLog_continuousOn S zref rot hzref hposref))

theorem limiting_sheet_exp {rot z0 sh : ℂ} (hr : rot≠0) (hz : z0≠0)
    (hpos : 0≤(rot*z0).re) (hsh : Complex.exp sh=1) :
    Complex.exp (halfplaneLog rot z0+sh)=z0 := by
  rw [Complex.exp_add,hsh,mul_one,halfplaneLog,Complex.exp_sub,
    Complex.exp_log (mul_ne_zero hr hz),Complex.exp_log hr]
  field_simp [hr]

/-- Signed limiting pair differences are legitimate logarithm arguments.
The phase on the entire relabelled product chamber is now furnished
by the earlier sample-phase theorem. -/
theorem limiting_sheet_signed_exp {rot z0 sh ref : ℂ}
    (flip : Bool) (hr : rot≠0) (hz : z0≠0) (hpos : 0≤(rot*z0).re)
    (hsh : Complex.exp sh=1)
    (href : z0=(if flip then -1 else 1)*Complex.exp ref) :
    Complex.exp (halfplaneLog rot z0+sh) =
      (if flip then -1 else 1)*Complex.exp ref := by
  rw [limiting_sheet_exp hr hz hpos hsh,href]

end SheetLimits

section LimitKernels
open TypeAAV.ActualRadial

/-- Genuine rational kernel continuity at an interior noncollision
point, including the complete symmetrization of the row. -/
theorem averagedKernel_tendsto {A I : Type*}
    [Fintype A] [DecidableEq A] [DecidableEq I]
    (x : ℕ→I→ℂ) (x0 : I→ℂ) (y : ℕ→A→ℂ) (y0 : A→ℂ)
    (l : A→I)
    (hx : ∀ i,Tendsto (fun n=>x n i) atTop (𝓝 (x0 i)))
    (hy : ∀ i,Tendsto (fun n=>y n i) atTop (𝓝 (y0 i)))
    (hxy : ∀ i j,y0 i≠x0 j) :
    Tendsto (fun n=>kernelAverage (x n) (y n) l) atTop (𝓝 (kernelAverage x0 y0 l)) := by
  unfold kernelAverage kernelSum permKernel kernel TypeAAV.Radial.P
  apply Filter.Tendsto.div_const
  apply tendsto_finset_sum
  intro σ _
  apply tendsto_finset_prod
  intro i _
  exact ((hy i).sub (hx (l (σ i)))).inv₀ (sub_ne_zero.mpr (hxy i _))

theorem branchWeight_tendsto {J : Type*} [Fintype J] (powers : J→ℝ)
    (L : ℕ→J→ℂ) (L0 : J→ℂ)
    (h : ∀ l,Tendsto (fun n=>L n l) atTop (𝓝 (L0 l))) :
    Tendsto (fun n=>branchWeight powers (L n)) atTop (𝓝 (branchWeight powers L0)) := by
  unfold branchWeight
  apply tendsto_finset_prod
  intro l _
  exact Complex.continuous_exp.continuousAt.tendsto.comp ((h l).const_mul (powers l:ℂ))

/-- True pointwise convergence of the limiting period integrand:
branch factors, symmetric rational kernel and signed tangent product
are all genuine finite products. -/
theorem actual_kernel_point_limit {A I J : Type*}
    [Fintype A] [DecidableEq A] [DecidableEq I] [Fintype J]
    (powers : J→ℝ) (logs : ℕ→J→ℂ) (logs0 : J→ℂ)
    (x : ℕ→I→ℂ) (x0 : I→ℂ) (y tang : ℕ→A→ℂ) (y0 tang0 : A→ℂ)
    (l : A→I)
    (hL : ∀ j,Tendsto (fun n=>logs n j) atTop (𝓝 (logs0 j)))
    (hx : ∀ i,Tendsto (fun n=>x n i) atTop (𝓝 (x0 i)))
    (hy : ∀ i,Tendsto (fun n=>y n i) atTop (𝓝 (y0 i)))
    (hxy : ∀ i j,y0 i≠x0 j)
    (htang : ∀ i,Tendsto (fun n=>tang n i) atTop (𝓝 (tang0 i))) :
    Tendsto (fun n=>branchWeight powers (logs n)*kernelAverage (x n) (y n) l*
      ∏ i,tang n i) atTop
      (𝓝 (branchWeight powers logs0*kernelAverage x0 y0 l*∏ i,tang0 i)) :=
  ((branchWeight_tendsto powers logs logs0 hL).mul
    (averagedKernel_tendsto x x0 y y0 l hx hy hxy)).mul
      (tendsto_finset_prod Finset.univ (fun i _=>htang i))

/-- Explicit lower bound on the displaced straight A variables to each
of its two limiting real endpoints. -/
theorem displaced_endpoint_bounds (m x u : ℝ) (hx : 0<x) (hu : u∈Ioo (0:ℝ) 1) :
    x*(u*(1-u))≤‖ray m (x*u)‖ ∧
      x*(u*(1-u))≤‖ray m (x*u)-(x:ℂ)‖ := by
  have H1 := Complex.abs_re_le_norm (ray m (x*u))
  have H2 := Complex.abs_re_le_norm (ray m (x*u)-(x:ℂ))
  rw [ray_re,abs_of_pos (mul_pos hx hu.1)] at H1
  rw [Complex.sub_re,ray_re,Complex.ofReal_re,abs_of_nonpos
    (sub_nonpos.mpr (by simpa using mul_le_mul_of_nonneg_left hu.2.le hx.le))] at H2
  constructor
  · have H : u*(1-u)≤u := by nlinarith [sq_nonneg u]
    exact (mul_le_mul_of_nonneg_left H hx.le).trans H1
  · have H : u*(1-u)≤1-u := by nlinarith [sq_nonneg (1-u)]
    have E : x*(1-u) = -(x*u-x) := by ring
    rw [← E] at H2
    exact (mul_le_mul_of_nonneg_left H hx.le).trans H2

/-- A fixed nonreal puncture remains uniformly separated from either
displaced pass when the imaginary displacement is small. -/
theorem displaced_external_bound (m x u : ℝ) (w : ℂ)
    (hx : 0<x) (hu : u∈Icc (0:ℝ) 1)
    (hsmall : |m| * x ≤ |w.im| / 2) :
    |w.im| / 2≤‖ray m (x*u)-w‖ := by
  have H := Complex.abs_im_le_norm (ray m (x*u)-w)
  rw [Complex.sub_im,ray_im] at H
  have Htri : |w.im| ≤ |m*(x*u)-w.im| + |m*(x*u)| := by
    have K := abs_add_le (w.im-m*(x*u)) (m*(x*u))
    rw [show w.im-m*(x*u)+m*(x*u)=w.im by ring,abs_sub_comm] at K
    exact K
  have Ha : |m*(x*u)| ≤|m| * x := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg hx.le hu.1)]
    exact mul_le_mul_of_nonneg_left
      (by simpa using mul_le_mul_of_nonneg_left hu.2 hx.le) (abs_nonneg _)
  linarith

/-- Uniform endpoint separation on a fixed straight ray from every
puncture on a different slope. This includes the B-tail points in
physical coordinates and all fixed exterior rays. -/
theorem separated_ray_uniform_bound (b m r q : ℝ) (hm : b≠m) (hq : 0<q) :
    |m-b| * q/‖((b:ℂ)+Complex.I)‖ ≤ ‖ray b r-ray m q‖ := by
  have hrot : (b:ℂ)+Complex.I≠0 := by
    intro h
    have H := congrArg Complex.im h
    simp at H
  have H := Complex.abs_re_le_norm (((b:ℂ)+Complex.I)*(ray b r-ray m q))
  rw [norm_mul] at H
  have E : (((b:ℂ)+Complex.I)*(ray b r-ray m q)).re=(m-b)*q := by
    simp [Complex.mul_re,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
    ring
  rw [E,abs_mul,abs_of_pos hq] at H
  exact (div_le_iff₀ (norm_pos_iff.mpr hrot)).mpr (by simpa [mul_comm] using H)

end LimitKernels


section ActualSurvivingCell

/-- All surviving physical coordinates, including the two displaced
A passes and the unchanged original A and final B rays. -/
def survivingPoints {d j b : ℕ} (p : ExchangeParams) (u : Fin (j+1))
    (t : Chart d j b) : Fin (d+j) ⊕ Fin b → ℂ :=
  Sum.elim
    (fun i => ray (if group d j u i=0 then 0 else if group d j u i=1 then -p.eps else p.eps)
      (p.x*t (Sum.inl i)))
    (fun i => ray p.b (p.R*t (Sum.inr i)))

/-- Tangent product after rescaling to physical parameters. The minus
sign on the reverse pass is from the actual return derivative. -/
def survivingTangents {d j b : ℕ} (p : ExchangeParams) (u : Fin (j+1)) :
    Fin (d+j) ⊕ Fin b → ℂ :=
  Sum.elim
    (fun i => if group d j u i=0 then ray 0 p.x else
      if group d j u i=1 then ray (-p.eps) p.x else -ray p.eps p.x)
    (fun _ => ray p.b p.R)

/-- The only omitted initial segments in physical variables. Extending
by zero outside this set is exactly the limiting argument in the paper. -/
def survivingDomain {d j b : ℕ} (p : ExchangeParams) (u : Fin (j+1))
    (t : Chart d j b) : Prop :=
  (∀ i : Fin (d+j),group d j u i=2 → p.r<p.x*t (Sum.inl i)) ∧
  (∀ i : Fin b,p.r<p.R*t (Sum.inr i))

theorem survivingDomain_eventual {d j b : ℕ}
    (p : ℕ→ExchangeParams) (x R : ℝ)
    (hx : ∀ n,(p n).x=x) (hR : ∀ n,(p n).R=R)
    (hr : Tendsto (fun n=>(p n).r) atTop (𝓝 0))
    (u : Fin (j+1)) (t : Chart d j b)
    (ht : ∀ i,t i∈Ioo (0:ℝ) 1) :
    ∀ᶠ n in atTop, survivingDomain (p n) u t := by
  have hx0 : 0<x := (hx 0) ▸ (p 0).x_pos
  have hR0 : 0<R := (hR 0) ▸ (p 0).R_pos
  have HA (i : Fin (d+j)) : ∀ᶠ n in atTop,(p n).r<x*t (Sum.inl i) :=
    hr.eventually_lt_const (mul_pos hx0 (ht _).1)
  have HB (i : Fin b) : ∀ᶠ n in atTop,(p n).r<R*t (Sum.inr i) :=
    hr.eventually_lt_const (mul_pos hR0 (ht _).1)
  filter_upwards [Filter.eventually_all.mpr HA,Filter.eventually_all.mpr HB] with n ha hb
  exact ⟨fun i _=>by simpa [hx] using ha i,fun i=>by simpa [hR] using hb i⟩

theorem survivingPoints_limit {d j b : ℕ}
    (p : ℕ→ExchangeParams) (x R B : ℝ)
    (hx : ∀ n,(p n).x=x) (hR : ∀ n,(p n).R=R) (hB : ∀ n,(p n).b=B)
    (he : Tendsto (fun n=>(p n).eps) atTop (𝓝 0))
    (u : Fin (j+1)) (t : Chart d j b) (i : Fin (d+j) ⊕ Fin b) :
    Tendsto (fun n=>survivingPoints (p n) u t i) atTop
      (𝓝 (physicalPoints (x:ℂ) (ray B R) t i)) := by
  cases i with
  | inl i =>
    by_cases h0 : group d j u i=0
    · simpa [survivingPoints,physicalPoints,h0,hx,ray] using
        (tendsto_const_nhds (x:=((x:ℂ)*(t (Sum.inl i):ℂ))) (f:=(atTop : Filter ℕ)))
    · by_cases h1 : group d j u i=1
      · have H := ray_tendsto he.neg (tendsto_const_nhds (x:=x*t (Sum.inl i)))
        simpa [survivingPoints,physicalPoints,h0,h1,hx,ray] using H
      · have H := ray_tendsto he (tendsto_const_nhds (x:=x*t (Sum.inl i)))
        simpa [survivingPoints,physicalPoints,h0,h1,hx,ray] using H
  | inr i =>
    have H : ray B (R*t (Sum.inr i))=ray B R*(t (Sum.inr i):ℂ) := by
      unfold ray; push_cast; ring
    simpa [survivingPoints,physicalPoints,hB,hR,← H] using
      (tendsto_const_nhds (x:=ray B (R*t (Sum.inr i))) (f:=(atTop : Filter ℕ)))

theorem survivingTangents_limit {d j b : ℕ}
    (p : ℕ→ExchangeParams) (x R B : ℝ)
    (hx : ∀ n,(p n).x=x) (hR : ∀ n,(p n).R=R) (hB : ∀ n,(p n).b=B)
    (he : Tendsto (fun n=>(p n).eps) atTop (𝓝 0))
    (u : Fin (j+1)) (i : Fin (d+j) ⊕ Fin b) :
    Tendsto (fun n=>survivingTangents (p n) u i) atTop
      (𝓝 (rawTangent (d:=d) (b:=b) (x:ℂ) (ray B R) u i)) := by
  cases i with
  | inl i =>
    by_cases h0 : group d j u i=0
    · simpa [survivingTangents,rawTangent,h0,hx,ray] using
        (tendsto_const_nhds (x:=(x:ℂ)) (f:=(atTop : Filter ℕ)))
    · by_cases h1 : group d j u i=1
      · have H := ray_tendsto he.neg (tendsto_const_nhds (x:=x))
        simpa [survivingTangents,rawTangent,h0,h1,hx,ray] using H
      · have h2 : group d j u i=2 := by
          have h := (group d j u i).isLt
          apply Fin.ext
          have h0' : (group d j u i).val≠0 := by intro H; exact h0 (Fin.ext H)
          have h1' : (group d j u i).val≠1 := by intro H; exact h1 (Fin.ext H)
          omega
        have H := (ray_tendsto he (tendsto_const_nhds (x:=x))).neg
        simpa [survivingTangents,rawTangent,h0,h1,h2,hx,ray] using H
  | inr i =>
    simpa [survivingTangents,rawTangent,hB,hR] using
      (tendsto_const_nhds (x:=ray B R) (f:=(atTop : Filter ℕ)))

open TypeAAV.ActualRadial

/-- Actual zero-extended surviving kernel with the complete
symmetrized rational row, all branch factors and the genuine tangents. -/
def survivingKernel {d j b : ℕ} {I J : Type*} [Fintype J] [DecidableEq I]
    (p : ExchangeParams) (u : Fin (j+1)) (powers : J→ℝ)
    (x : I→ℂ) (l : Fin (d+j) ⊕ Fin b→I) (logs : J→ℂ)
    (t : Chart d j b) : ℂ := by
  classical
  exact if survivingDomain p u t then
    branchWeight powers logs*kernelAverage x (survivingPoints p u t) l*
      ∏ i,survivingTangents (d:=d) (b:=b) p u i
  else 0

/-- Pointwise convergence to the actual limit kernel after extending
by zero over the omitted initial segments. The subsequent chamber
phase factorization is the already verified local_kernel_phase. -/
theorem survivingKernel_pointwise_limit {d j b : ℕ} {I J : Type*}
    [Fintype J] [DecidableEq I]
    (p : ℕ→ExchangeParams) (x R B : ℝ)
    (hx : ∀ n,(p n).x=x) (hR : ∀ n,(p n).R=R) (hB : ∀ n,(p n).b=B)
    (he : Tendsto (fun n=>(p n).eps) atTop (𝓝 0))
    (hr : Tendsto (fun n=>(p n).r) atTop (𝓝 0))
    (u : Fin (j+1)) (t : Chart d j b) (ht : ∀ i,t i∈Ioo (0:ℝ) 1)
    (powers : J→ℝ) (z : I→ℂ) (l : Fin (d+j) ⊕ Fin b→I)
    (logs : ℕ→J→ℂ) (logs0 : J→ℂ)
    (hL : ∀ k,Tendsto (fun n=>logs n k) atTop (𝓝 (logs0 k)))
    (hxy : ∀ i k,physicalPoints (x:ℂ) (ray B R) t i≠z k) :
    Tendsto (fun n=>survivingKernel (p n) u powers z l (logs n) t) atTop
      (𝓝 (branchWeight powers logs0*kernelAverage z (physicalPoints (x:ℂ) (ray B R) t) l*
        ∏ i, rawTangent (d:=d) (b:=b) (x:ℂ) (ray B R) u i)) := by
  have H := actual_kernel_point_limit powers logs logs0 (fun _ : ℕ=>z) z
    (fun n=>survivingPoints (p n) u t) (fun n=>survivingTangents (d:=d) (b:=b) (p n) u)
    (physicalPoints (x:ℂ) (ray B R) t)
    (rawTangent (d:=d) (b:=b) (x:ℂ) (ray B R) u) l hL
    (fun _=>tendsto_const_nhds) (survivingPoints_limit p x R B hx hR hB he u t) hxy
    (survivingTangents_limit p x R B hx hR hB he u)
  refine H.congr' ?_
  filter_upwards [survivingDomain_eventual p x R hx hR hr u t ht] with n hn
  simp [survivingKernel,hn]

/-- The chamberwise pointwise limit is a scalar (the actual
branch-log sample) times the true ordered target kernel. -/
theorem survivingKernel_chamber_limit {d j b : ℕ} {I J : Type*}
    [Fintype J] [DecidableEq I]
    (p : ℕ→ExchangeParams) (x R B : ℝ)
    (hx : ∀ n,(p n).x=x) (hR : ∀ n,(p n).R=R) (hB : ∀ n,(p n).b=B)
    (he : Tendsto (fun n=>(p n).eps) atTop (𝓝 0))
    (hr : Tendsto (fun n=>(p n).r) atTop (𝓝 0))
    (ch : ChamberIndex d j) (t : Chart d j b) (ht : t∈chamberInterior (b:=b) ch.2)
    (powers : J→ℝ) (flip : J→Bool) (z : I→ℂ) (l : Fin (d+j) ⊕ Fin b→I)
    (logs : ℕ→J→ℂ) (L M : J→Chart d j b→ℂ)
    (hL : ∀ k,Tendsto (fun n=>logs n k) atTop (𝓝 (L k t)))
    (hxy : ∀ i k,physicalPoints (x:ℂ) (ray B R) t i≠z k)
    (hLc : ∀ k,ContinuousOn (L k) (chamberInterior (b:=b) ch.2))
    (hMc : ∀ k,ContinuousOn (M k) (chamberInterior (b:=b) ch.2))
    (hlogs : ∀ k v,v∈chamberInterior (b:=b) ch.2 → Complex.exp (L k v)=
      (if flip k then -1 else 1)*Complex.exp (M k v)) :
    Tendsto (fun n=>survivingKernel (p n) ch.1 powers z l (logs n) t) atTop
      (𝓝 ((orientation ch*samplePhase powers ch L M)*
        (branchWeight powers (fun k=>M k t)*
          kernelAverage z (physicalPoints (x:ℂ) (ray B R) (sortMap ch.2 t)) l*
          ∏ i,targetTangent (d:=d) (j:=j) (b:=b) (x:ℂ) (ray B R) i))) := by
  have H := survivingKernel_pointwise_limit p x R B hx hR hB he hr ch.1 t ht.1
    powers z l logs (fun k=>L k t) hL hxy
  rw [local_kernel_phase ch powers flip (x:ℂ) (ray B R) z l L M hLc hMc hlogs t ht] at H
  exact H

end ActualSurvivingCell


section ExchangeMatrix

open AVCheck.Uniqueness AVCheck.ActualHighExchangePath
local instance (L s : ℕ) : DecidableEq (Composition L s) := Classical.decEq _

theorem take_pair (pre post : List ℕ) (a d : ℕ) :
    (pair pre post a d).take pre.length=pre := by
  unfold pair
  rw [List.append_assoc,List.take_append_of_le_length (le_refl _),List.take_length]

theorem drop_pair (pre post : List ℕ) (a d : ℕ) :
    (pair pre post a d).drop pre.length=a::d::post := by
  unfold pair
  rw [List.append_assoc,List.drop_append_of_le_length (le_refl _),List.drop_length]
  rfl

theorem pair_eq_iff {pre post pre' post' : List ℕ} {a d a' d' : ℕ}
    (hlen : pre.length=pre'.length) :
    pair pre post a d=pair pre' post' a' d' ↔
      pre=pre' ∧ post=post' ∧ a=a' ∧ d=d' := by
  constructor
  · intro H
    have H1 := congrArg (List.take pre.length) H
    rw [take_pair,hlen,take_pair] at H1
    have H2 := congrArg (List.drop pre.length) H
    rw [drop_pair,hlen,drop_pair] at H2
    simp only [List.cons.injEq] at H2
    exact ⟨H1,H2.2.2,H2.1,H2.2.1⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    rfl

theorem valid_pair_decomposition {L s : ℕ} (l : List ℕ) (hl : Valid L s l)
    (i : ℕ) (hi : i+1<L) :
    ∃ pre post a d, pre.length=i ∧ l=pair pre post a d := by
  let pre := l.take i
  have hp : pre.length=i := by
    unfold pre
    rw [List.length_take,hl.1,min_eq_left (by omega)]
  have hlen : 2≤(l.drop i).length := by rw [List.length_drop,hl.1]; omega
  have H := List.take_append_drop i l
  cases he : l.drop i with
  | nil =>
    rw [he] at hlen
    simp at hlen
  | cons a tail =>
    cases tail with
    | nil =>
      rw [he] at hlen
      simp at hlen
    | cons d post =>
      exact ⟨pre,post,a,d,hp,by simpa [pre,pair,he] using H.symm⟩

/-- The actual adjacent row operator is constructed from the finite
composition list, not supplied as an arbitrary matrix with row data. -/
def adjacentRowValue (M : Exchange (K:=ℂ)) (L s i : ℕ)
    (v : List ℕ→ℂ) (l : List ℕ) : ℂ := by
  classical
  exact if Valid L s l then
    match l.drop i with
    | b::d::post => ∑ a∈Finset.range (b+d+1),
      M (l.take i) post (b+d) a b*v (pair (l.take i) post a (b+d-a))
    | _ => 0
  else 0

def actualAdjacentMap (M : Exchange (K:=ℂ)) (L s i : ℕ) :
    supported (K:=ℂ) L s →ₗ[ℂ] supported (K:=ℂ) L s where
  toFun v := ⟨adjacentRowValue M L s i v.val,by
    intro l hl
    simp [adjacentRowValue,hl]⟩
  map_add' v w := by
    apply Subtype.ext
    funext l
    classical
    change adjacentRowValue M L s i (v.val+w.val) l =
      adjacentRowValue M L s i v.val l+adjacentRowValue M L s i w.val l
    unfold adjacentRowValue
    split_ifs with h
    · cases hl : l.drop i with
      | nil => simp
      | cons b t =>
        cases t with
        | nil => simp
        | cons d post =>
          simp [Pi.add_apply,mul_add,Finset.sum_add_distrib]
    · simp
  map_smul' c v := by
    apply Subtype.ext
    funext l
    classical
    change adjacentRowValue M L s i (c • v.val) l =
      c*adjacentRowValue M L s i v.val l
    unfold adjacentRowValue
    split_ifs with h
    · cases hl : l.drop i with
      | nil => simp
      | cons b t =>
        cases t with
        | nil => simp
        | cons d post =>
          simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          ring
    · simp

theorem actualAdjacentMap_row (M : Exchange (K:=ℂ)) (L s : ℕ) :
    ActualExchangeRows L s M (actualAdjacentMap M L s) := by
  intro v pre post h b hb hw
  change adjacentRowValue M L s pre.length v.val (pair pre post b (h-b))=_
  rw [adjacentRowValue,if_pos hw,drop_pair,take_pair]
  change (∑ a∈Finset.range (b+(h-b)+1), M pre post (b+(h-b)) a b*v.val (pair pre post a (b+(h-b)-a)))=_
  rw [show b+(h-b)=h by omega]

/-- Target at every feasible adjacent b has precisely the same total
degree and length as the source composition. -/
def targetComposition {L s : ℕ} (pre post : List ℕ) (a d : ℕ)
    (hv : Valid L s (pair pre post a d)) (b : Fin (a+d+1)) :
    Composition L s where
  val := pair pre post b.val (a+d-b.val)
  property := by
    unfold Valid pair at *
    simp only [List.length_append,List.length_cons,List.length_nil,List.sum_append,
      List.sum_cons,List.sum_nil,add_zero] at *
    exact ⟨hv.1,by have hb := b.isLt; omega⟩

theorem pair_total_valid {L s : ℕ} {pre post : List ℕ} {a d h : ℕ}
    (hv : Valid L s (pair pre post a d)) (had : a+d=h) {b : ℕ} (hb : b≤h) :
    Valid L s (pair pre post b (h-b)) := by
  have H : h-a=d := by omega
  apply (valid_pair_total L s pre post h a b (by omega) hb).mp
  rw [H]
  exact hv

theorem supportedUnit_list_eval {L s : ℕ} (src : Composition L s) (l : List ℕ)
    (hl : Valid L s l) :
    (supportedUnit src).val l=(if l=src.val then 1 else 0) := by
  classical
  have H := supportedUnit_eval src (⟨l,hl⟩ : Composition L s)
  have E : (⟨l,hl⟩ : Composition L s)=src ↔ l=src.val :=
    ⟨fun h=>congrArg Subtype.val h,fun h=>Subtype.ext h⟩
  simpa only [E] using H

/-- The actual column is the finite combination of valid target
composition units, with the same coefficients as the transported
chamber integrals. -/
theorem actualAdjacentMap_column (M : Exchange (K:=ℂ)) {L s : ℕ}
    (pre post : List ℕ) (a d : ℕ) (hv : Valid L s (pair pre post a d)) :
    actualAdjacentMap M L s pre.length (supportedUnit (⟨pair pre post a d,hv⟩ : Composition L s)) =
      ∑ b : Fin (a+d+1), M pre post (a+d) a b.val •
        supportedUnit (targetComposition pre post a d hv b) := by
  classical
  apply Subtype.ext
  funext l
  by_cases hl : Valid L s l
  · have hi : pre.length+1<L := by
      have H := hv.1
      simp [pair] at H
      omega
    obtain ⟨pre',post',b,e,hpre',rfl⟩ := valid_pair_decomposition l hl pre.length hi
    have Hrow := actualAdjacentMap_row M L s
      (supportedUnit (⟨pair pre post a d,hv⟩ : Composition L s)) pre' post' (b+e) b
      (by omega) (by simpa only [show b+e-b=e by omega] using hl)
    simp only [show b+e-b=e by omega,hpre'] at Hrow
    rw [Hrow]
    let h := b+e
    let H := a+d
    have HrowEval (q : ℕ) (hq : q∈Finset.range (h+1)) :
      (supportedUnit (⟨pair pre post a d,hv⟩ : Composition L s)).val
        (pair pre' post' q (h-q)) =
      if pre'=pre ∧ post'=post ∧ q=a ∧ h-q=d then 1 else 0 := by
      rw [supportedUnit_list_eval _ _ (pair_total_valid hl (show b+e=h from rfl)
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)))]
      change (if pair pre' post' q (h-q)=pair pre post a d then 1 else 0)=_
      simp only [pair_eq_iff hpre']
    simp only [Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    have HcolEval (q : Fin (H+1)) :
      (supportedUnit (targetComposition pre post a d hv q)).val (pair pre' post' b e) =
      if pre'=pre ∧ post'=post ∧ b=q.val ∧ e=H-q.val then 1 else 0 := by
      rw [supportedUnit_list_eval _ _ hl]
      change (if pair pre' post' b e=pair pre post q.val (H-q.val) then 1 else 0)=_
      simp only [pair_eq_iff hpre']
    have E1 : (∑ q∈Finset.range (h+1), M pre' post' h q b *
          (supportedUnit (⟨pair pre post a d,hv⟩ : Composition L s)).val
            (pair pre' post' q (h-q))) =
        ∑ q∈Finset.range (h+1), M pre' post' h q b *
          (if pre'=pre ∧ post'=post ∧ q=a ∧ h-q=d then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [HrowEval q hq]
    change (∑ q∈Finset.range (h+1), M pre' post' h q b *
          (supportedUnit (⟨pair pre post a d,hv⟩ : Composition L s)).val
            (pair pre' post' q (h-q))) =
      ∑ q : Fin (H+1), M pre post H a q.val *
        (supportedUnit (targetComposition pre post a d hv q)).val (pair pre' post' b e)
    rw [E1]
    simp_rw [HcolEval]
    by_cases hp : pre'=pre
    · subst pre'
      by_cases hpost : post'=post
      · subst post'
        by_cases heq : h=H
        · have ha : a∈Finset.range (h+1) := Finset.mem_range.mpr (by dsimp [H] at heq; omega)
          have hb : b<H+1 := by dsimp [h] at heq; omega
          let q0 : Fin (H+1) := ⟨b,hb⟩
          rw [Finset.sum_eq_single a,Finset.sum_eq_single q0]
          · have hda : h-a=d := by dsimp [H] at heq; omega
            have heb : H-b=e := by dsimp [h] at heq; omega
            have Hd : H-a=d := by dsimp [H]; omega
            simp [hda,heb,Hd,heq,q0]
          · intro q _ hq
            have hneq : b≠q.val := by
              intro E
              exact hq (Fin.ext E.symm)
            simp [hneq]
          · simp
          · intro q _ hq
            simp [hq]
          · intro hn
            exact (hn ha).elim
        · have H1 (q : ℕ) (hq : q∈Finset.range (h+1)) :
            ¬(q=a ∧ h-q=d) := by
            intro HH
            have hq0 := Finset.mem_range.mp hq
            exact heq (by dsimp [H]; omega)
          have H2 (q : Fin (H+1)) : ¬(b=q.val ∧ e=H-q.val) := by
            intro HH
            have hq := q.isLt
            exact heq (by dsimp [h]; omega)
          rw [Finset.sum_eq_zero,Finset.sum_eq_zero]
          · intro q _
            simp [H2 q]
          · intro q hq
            simp [H1 q hq]
      · simp [hpost]
    · simp [hp]
  · have Hleft := (actualAdjacentMap M L s pre.length
      (supportedUnit (⟨pair pre post a d,hv⟩ : Composition L s))).property l hl
    rw [Hleft]
    simp only [Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    symm
    apply Finset.sum_eq_zero
    intro b _
    rw [(supportedUnit (targetComposition pre post a d hv b)).property l hl,mul_zero]

end ExchangeMatrix


section EndpointMatrix
open AVCheck.Uniqueness AVCheck.ActualHighExchangePath
open AVCheck.ActualSymmetricWeights AVCheck.ActualHighIdentification
open AVCheck.ActualTopSymbol AVCheck.ActualTransportODE
local instance (L s : ℕ) : DecidableEq (Composition L s) := Classical.decEq _

/-- Value of the actual target column at any row, extended by zero
outside the adjacent occupancy range. -/
def targetColumnValue {L s : ℕ} {Row : Type*}
    (columns : supported (K:=ℂ) L s →ₗ[ℂ] (Row→ℂ))
    (pre post : List ℕ) (a d : ℕ) (hv : Valid L s (pair pre post a d))
    (β : Row) (b : ℕ) : ℂ := by
  classical
  exact if hb : b<a+d+1 then columns (supportedUnit
    (targetComposition pre post a d hv ⟨b,hb⟩)) β else 0

theorem targetColumnValue_fin {L s : ℕ} {Row : Type*}
    (columns : supported (K:=ℂ) L s →ₗ[ℂ] (Row→ℂ))
    (pre post : List ℕ) (a d : ℕ) (hv : Valid L s (pair pre post a d))
    (β : Row) (b : Fin (a+d+1)) :
    targetColumnValue columns pre post a d hv β b.val =
      columns (supportedUnit (targetComposition pre post a d hv b)) β := by
  simp [targetColumnValue,b.isLt]

/-- Local analytic input from the actual shrinking-connector family:
a constant transported source splits into disappearing terms and
the j-chamber sums; each surviving sum has its computed scalar
multiple of the actual target integral as limit. No row or column
matrix identity is part of these data. -/
structure EndpointChamberLimit {L s : ℕ} {Row : Type*}
    (columns : supported (K:=ℂ) L s →ₗ[ℂ] (Row→ℂ))
    (ph : PhaseFamily) (pre post : List ℕ) (a d : ℕ)
    (hv : Valid L s (pair pre post a d)) (β : Row) (source : ℂ) where
  partials : Fin (a+1) → ℕ→ℂ
  disappearing : ℕ→ℂ
  vanishes : Tendsto disappearing atTop (𝓝 0)
  constant_split : ∀ n, source=disappearing n+∑ j,partials j n
  surviving_limit : ∀ j,Tendsto (partials j) atTop
    (𝓝 (exchangeCoefficient (ph pre post a d j.val)*
      targetColumnValue columns pre post a d hv β (d+j.val)))

/-- The analytic endpoint limit certifies the actual adjacent operator's
column, using the already proved finite composition row/column
identity. -/
theorem EndpointChamberLimit.column {L s : ℕ} {Row : Type*}
    (columns : supported (K:=ℂ) L s →ₗ[ℂ] (Row→ℂ))
    (ph : PhaseFamily) (pre post : List ℕ) (a d : ℕ)
    (hv : Valid L s (pair pre post a d)) (β : Row) (source : ℂ)
    (D : EndpointChamberLimit columns ph pre post a d hv β source) :
    source = columns (actualAdjacentMap (exchangeFromPhases ph) L s pre.length
      (supportedUnit (⟨pair pre post a d,hv⟩ : Composition L s))) β := by
  classical
  rw [transported_period_column_from_chambers pre post ph source D.partials
    (targetColumnValue columns pre post a d hv β) D.disappearing D.vanishes
    D.constant_split D.surviving_limit]
  rw [actualAdjacentMap_column]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [← Fin.sum_univ_eq_sum_range (fun b : ℕ =>
    exchangeFromPhases ph pre post (a+d) a b*
      targetColumnValue columns pre post a d hv β b) (a+d+1)]
  apply Finset.sum_congr rfl
  intro b _
  rw [targetColumnValue_fin columns pre post a d hv β b]

/-- The concrete columns of a period basis, viewed as rows in the
actual top-coordinate carrier. -/
def basisRows {n s : ℕ}
    (basis : supported (K:=ℂ) (n-1) (s+1) ≃ₗ[ℂ] TopCoords n s) :
    supported (K:=ℂ) (n-1) (s+1) →ₗ[ℂ] (Occ n (s+1)→ℂ) :=
  (TopCoords n s).subtype.comp basis.toLinearMap

theorem basisRows_apply {n s : ℕ}
    (basis : supported (K:=ℂ) (n-1) (s+1) ≃ₗ[ℂ] TopCoords n s)
    (v : supported (K:=ℂ) (n-1) (s+1)) (b : Occ n (s+1)) :
    basisRows basis v b=(basis v).val b := rfl

/-- Genuine finite piecewise transport now takes endpoint chamber
limits, rather than an assumed endpoint matrix. Initial and endpoint
columns are actual weighted integrals, so their coupling analyticity
is already proved by the R5 transport module. -/
def HighPiecewiseExchange_from_chamber_limits {n s : ℕ} {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (i : ℕ) (hi : i+1<n-1) (c : ℂ) (base : Fin n→ℂ)
    (basis : supported (K:=ℂ) (n-1) (s+1) ≃ₗ[ℂ] TopCoords n s)
    (ph : PhaseFamily)
    (paths : List (ConcreteRadialStage n)) (π : Equiv.Perm (Fin n))
    (joins : PositionsJoin paths base (base ∘ π.symm))
    (initial : Composition (n-1) (s+1)→WeightedPeriodEndpoint (Occ n (s+1)) X)
    (endpoint : Composition (n-1) (s+1)→WeightedPeriodEndpoint (Occ n (s+1)) Y)
    (hreal : ∀ a (r : ℝ),2<r →
      FollowsStages (r:ℂ) (paths.map (ConcreteRadialStage.operator s))
        ((initial a).value r) ((endpoint a).value r))
    (h0 : ∀ a,(initial a).value c=(basis (supportedUnit a)).val)
    (hlimit : ∀ (pre post : List ℕ) (a d : ℕ)
      (hv : Valid (n-1) (s+1) (pair pre post a d)),pre.length=i →
      ∀ β : Occ n (s+1),
      EndpointChamberLimit (basisRows basis) ph pre post a d hv β
        ((endpoint ⟨pair pre post a d,hv⟩).value c (permOcc π β))) :
    HighPiecewiseExchange n s c base basis
      (actualAdjacentMap (exchangeFromPhases ph) (n-1) (s+1) i) :=
  HighPiecewiseExchange.of_weightedEndpoints c base basis _ paths π joins
    initial endpoint hreal h0 (by
      intro a β
      obtain ⟨pre,post,k,d,hpre,ha⟩ := valid_pair_decomposition a.val a.property i hi
      have hv : Valid (n-1) (s+1) (pair pre post k d) := ha ▸ a.property
      have ea : a=(⟨pair pre post k d,hv⟩ : Composition (n-1) (s+1)) := Subtype.ext ha
      subst a
      have H := EndpointChamberLimit.column (basisRows basis) ph pre post k d hv β _
        (hlimit pre post k d hv hpre β)
      simpa [basisRows_apply,hpre] using H)

end EndpointMatrix


section EndpointDCT
open TypeAAV.ActualRadial

/-- Literal final endpoints: the common endpoint, the B endpoint,
the unchanged A endpoint, and the other straight-ray endpoints. -/
def finalPuncture {E : Type*} (x R B : ℝ) (m q : E→ℝ) :
    ExchangeParams.StagePuncture E→ℂ
  | Sum.inl false => 0
  | Sum.inl true => ray B R
  | Sum.inr none => ray 0 x
  | Sum.inr (some e) => ray (m e) (q e)

/-- Interior physical points in either target simplex avoid every
literal puncture. -/
theorem physicalPoints_avoid_punctures {d j b : ℕ} {E : Type*}
    (x R B : ℝ) (hx : 0<x) (hR : 0<R) (hB : 0<B)
    (m q : E→ℝ) (hm : ∀ e,m e≠0 ∧ m e≠B)
    (t : Chart d j b) (ht : ∀ i,t i∈Ioo (0:ℝ) 1)
    (i : Fin (d+j) ⊕ Fin b) (k : ExchangeParams.StagePuncture E) :
    physicalPoints (x:ℂ) (ray B R) t i≠finalPuncture x R B m q k := by
  have EA (i : Fin (d+j)) : physicalPoints (x:ℂ) (ray B R) t (Sum.inl i)=
      ray 0 (x*t (Sum.inl i)) := by simp [physicalPoints,ray]
  have EB (i : Fin b) : physicalPoints (x:ℂ) (ray B R) t (Sum.inr i)=
      ray B (R*t (Sum.inr i)) := by simp only [physicalPoints,Sum.elim_inr,ray]; push_cast; ring
  cases i with
  | inl i =>
    rw [EA]
    have h := ht (Sum.inl i)
    cases k with
    | inl k =>
      cases k
      · exact ray_nonzero (m:=0) (mul_pos hx h.1)
      · exact distinct_ray_disjoint hB.ne (mul_pos hx h.1)
    | inr k =>
      cases k with
      | none =>
        intro H
        have E := ray_injective 0 H
        nlinarith [mul_lt_mul_of_pos_left h.2 hx]
      | some e =>
        exact distinct_ray_disjoint (hm e).1.symm (mul_pos hx h.1)
  | inr i =>
    rw [EB]
    have h := ht (Sum.inr i)
    cases k with
    | inl k =>
      cases k
      · exact ray_nonzero (m:=B) (mul_pos hR h.1)
      · intro H
        have E := ray_injective B H
        nlinarith [mul_lt_mul_of_pos_left h.2 hR]
    | inr k =>
      cases k with
      | none => exact distinct_ray_disjoint hB.ne' (mul_pos hR h.1)
      | some e => exact distinct_ray_disjoint (hm e).2.symm (mul_pos hR h.1)

/-- Every limiting pair argument is nonzero at an actual chamber
interior, where all A positions and B positions have been ordered. -/
theorem physicalPoints_injective {d j b : ℕ} {u : Fin (j+1)} (σ : Shuffle d j u)
    (x R B : ℝ) (hx : 0<x) (hR : 0<R) (hB : 0<B)
    (t : Chart d j b) (ht : t∈chamberInterior (b:=b) σ) :
    Function.Injective (physicalPoints (x:ℂ) (ray B R) t) := by
  have HA : Function.Injective (t ∘ Sum.inl) := by
    intro i k h
    apply σ.val.symm.injective
    apply ht.2.1.injective
    simpa [Function.comp_def] using h
  have HB : Function.Injective (t ∘ Sum.inr) := ht.2.2.injective
  have EA (i : Fin (d+j)) : physicalPoints (x:ℂ) (ray B R) t (Sum.inl i)=
      ray 0 (x*t (Sum.inl i)) := by simp [physicalPoints,ray]
  have EB (i : Fin b) : physicalPoints (x:ℂ) (ray B R) t (Sum.inr i)=
      ray B (R*t (Sum.inr i)) := by simp only [physicalPoints,Sum.elim_inr,ray]; push_cast; ring
  intro i k H
  cases i with
  | inl i =>
    cases k with
    | inl k =>
      rw [EA,EA] at H
      exact congrArg Sum.inl (HA (mul_left_cancel₀ hx.ne' (ray_injective 0 H)))
    | inr k =>
      rw [EA,EB] at H
      exact (distinct_ray_disjoint hB.ne (mul_pos hx (ht.1 _).1) H).elim
  | inr i =>
    cases k with
    | inl k =>
      rw [EB,EA] at H
      exact (distinct_ray_disjoint hB.ne' (mul_pos hR (ht.1 _).1) H).elim
    | inr k =>
      rw [EB,EB] at H
      exact congrArg Sum.inr (HB (mul_left_cancel₀ hR.ne' (ray_injective B H)))

/-- Branch logarithm factors can be relabelled by any finite permutation
preserving their exponents. This makes the target branch weight
independent of the variable permutation used in an individual chamber. -/
theorem branchWeight_relabel {J : Type*} [Fintype J]
    (powers : J→ℝ) (L : J→ℂ) (σ : Equiv.Perm J)
    (hp : ∀ j,powers (σ j)=powers j) :
    branchWeight powers (L ∘ σ)=branchWeight powers L := by
  unfold branchWeight
  apply Fintype.prod_equiv σ
  intro j
  simp [Function.comp_def,hp]

/-- Entire actual partial exchange integral, from the zero-extended
surviving pieces, converges to the target ordered period multiplied
by the finite sum of the genuine chamber phases. This instantiates
the R5 DCT theorem with actual physical-point and tangent limits. -/
theorem actual_partial_exchange_limit {d j b : ℕ} {I J : Type*}
    [Fintype J] [DecidableEq I]
    (p : ℕ→ExchangeParams) (x R B : ℝ)
    (hx : ∀ n,(p n).x=x) (hR : ∀ n,(p n).R=R) (hB : ∀ n,(p n).b=B)
    (he : Tendsto (fun n=>(p n).eps) atTop (𝓝 0))
    (hr : Tendsto (fun n=>(p n).r) atTop (𝓝 0))
    (powers : J→ℝ) (z : I→ℂ) (l : Fin (d+j) ⊕ Fin b→I)
    (logs : ℕ→Fin (j+1)→Chart d j b→J→ℂ)
    (L M : ChamberIndex d j→J→Chart d j b→ℂ)
    (targetLogs : Chart d j b→J→ℂ)
    (flip : ChamberIndex d j→J→Bool)
    (reindex : ChamberIndex d j→Equiv.Perm J)
    (hreindex : ∀ ch k,powers (reindex ch k)=powers k)
    (hxy : ∀ t : Chart d j b, (∀ i,t i∈Ioo (0:ℝ) 1) →
      ∀ i k,physicalPoints (x:ℂ) (ray B R) t i≠z k)
    (hL : ∀ ch t,t∈chamberInterior (b:=b) ch.2 →
      ∀ k,Tendsto (fun n=>logs n ch.1 t k) atTop (𝓝 (L ch k t)))
    (hLc : ∀ ch k,ContinuousOn (L ch k) (chamberInterior (b:=b) ch.2))
    (hMc : ∀ ch k,ContinuousOn (M ch k) (chamberInterior (b:=b) ch.2))
    (hexp : ∀ ch k t,t∈chamberInterior (b:=b) ch.2 →
      Complex.exp (L ch k t)=(if flip ch k then -1 else 1)*Complex.exp (M ch k t))
    (hM : ∀ ch k t,M ch k t=targetLogs (sortMap ch.2 t) (reindex ch k))
    (γ : Fin (d+j) ⊕ Fin b→ℝ) (hγ : ∀ i,0<γ i) (C : ℝ)
    (hint : ∀ n u,IntegrableOn
      (fun t=>survivingKernel (p n) u powers z l (logs n u t) t) (rawRegion d j b u)
        (chartMeasure (Fin (d+j) ⊕ Fin b)))
    (hbound : ∀ n u (σ : Shuffle d j u),
      ∀ᵐ t ∂(chartMeasure (Fin (d+j) ⊕ Fin b)).restrict (shuffleChamber (b:=b) σ),
      ‖survivingKernel (p n) u powers z l (logs n u t) t‖ ≤
        C*∏ i,(t i*(1-t i))^min 0 (γ i-1)) :
    Tendsto (fun n => ∑ u,∫ t in rawRegion d j b u,
      survivingKernel (p n) u powers z l (logs n u t) t
        ∂(chartMeasure (Fin (d+j) ⊕ Fin b))) atTop
      (𝓝 (exchangeCoefficient (fun ch=>samplePhase powers ch (L ch) (M ch))*
        ∫ t in targetRegion d j b,
          branchWeight powers (targetLogs t)*kernelAverage z (physicalPoints (x:ℂ) (ray B R) t) l*
            ∏ i,targetTangent (d:=d) (j:=j) (b:=b) (x:ℂ) (ray B R) i
          ∂(chartMeasure (Fin (d+j) ⊕ Fin b)))) := by
  apply partial_exchange_limit _ _ _ γ hγ C hint hbound
  intro u σ
  filter_upwards [ae_chamberInterior (b:=b) σ] with t ht
  let ch : ChamberIndex d j := ⟨u,σ⟩
  have H := survivingKernel_chamber_limit p x R B hx hR hB he hr ch t ht powers
    (flip ch) z l (fun n=>logs n u t) (L ch) (M ch) (hL ch t ht) (hxy t ht.1)
    (hLc ch) (hMc ch) (hexp ch)
  have HH : (fun k=>M ch k t)=targetLogs (sortMap ch.2 t) ∘ reindex ch := by
    funext k
    exact hM ch k t
  rw [HH,branchWeight_relabel _ _ _ (hreindex ch)] at H
  exact H

end EndpointDCT


section VanishingPieces

/-- A variable on the shrinking semicircle or connector contributes
O(epsilon^c), even when its rational pole is at the shrinking
puncture. The estimate is a literal product of puncture powers and
the tangent, with one inverse distance. -/
theorem shrinking_puncture_tangent_bound {I : Type*} [Fintype I] [DecidableEq I]
    (c : ℝ) (hc : 0<c) (k label : I)
    (z logs : I→ℂ) (hL : ∀ i,Complex.exp (logs i)=z i)
    (ε A B C : ℝ) (he : 0<ε) (hA : 0<A) (hB : 0<B) (hC : 0≤C)
    (hlo : A*ε≤‖z label‖)
    (hnear : ‖z k‖≤B*ε) (hupper : ∀ i,‖z i‖≤B)
    (tangent : ℂ) (htang : ‖tangent‖≤C*ε) :
    ‖punctureKernel (fun _ : I=>c) label z logs*tangent‖ ≤
      ((B^c*(∏ _∈Finset.univ.erase k,B^c))*C/A)*ε^c := by
  classical
  rw [norm_mul,punctureKernel,norm_div,norm_prod]
  simp_rw [branch_power_norm _ _ (hL _) _]
  rw [← Finset.mul_prod_erase Finset.univ (fun i=>‖z i‖^c) (Finset.mem_univ k)]
  have hp := Real.rpow_le_rpow (norm_nonneg _) hnear hc.le
  rw [Real.mul_rpow hB.le he.le] at hp
  have Hprod : (∏ i∈Finset.univ.erase k,‖z i‖^c)≤
      ∏ _∈Finset.univ.erase k,B^c :=
    Finset.prod_le_prod (fun _ _=>Real.rpow_nonneg (norm_nonneg _) _)
      (fun i _=>Real.rpow_le_rpow (norm_nonneg _) (hupper i) hc.le)
  have haε : 0<A*ε := mul_pos hA he
  have hz : 0<‖z label‖ := haε.trans_le hlo
  have Hnum : ‖z k‖^c*(∏ i∈Finset.univ.erase k,‖z i‖^c) ≤
      B^c*ε^c*(∏ _∈Finset.univ.erase k,B^c) :=
    mul_le_mul hp Hprod (Finset.prod_nonneg (fun _ _=>Real.rpow_nonneg (norm_nonneg _) _))
      (mul_nonneg (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg he.le _))
  have Hnum0 : 0≤B^c*ε^c*(∏ _∈Finset.univ.erase k,B^c) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg he.le _))
      (Finset.prod_nonneg (fun _ _=>Real.rpow_nonneg hB.le _))
  calc
    _ ≤ (B^c*ε^c*(∏ _∈Finset.univ.erase k,B^c))/(A*ε)*(C*ε) := by
      apply mul_le_mul _ htang (norm_nonneg _)
        (div_nonneg Hnum0 haε.le)
      exact (div_le_div_of_nonneg_right Hnum hz.le).trans
        (div_le_div_of_nonneg_left Hnum0 haε hlo)
    _ = _ := by field_simp [hA.ne',he.ne']; ring

/-- No oscillatory cancellation is required to make a sector vanish:
one shrinking-variable O(epsilon^c) factor, multiplied by an
integrable majorant on the remaining product, suffices. -/
theorem vanishing_sector_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (c : ℝ) (hc : 0<c)
    (ε : ℕ→ℝ) (he : ∀ n,0≤ε n) (hlim : Tendsto ε atTop (𝓝 0))
    (F : ℕ→X→ℂ) (bound : X→ℝ)
    (hmeas : ∀ n,AEStronglyMeasurable (F n) μ)
    (hint : Integrable bound μ)
    (hbound : ∀ n,∀ᵐ t ∂μ, ‖F n t‖≤ε n^c*bound t) :
    Tendsto (fun n=>∫ t,F n t ∂μ) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n=>ε n^c) atTop (𝓝 0) := by
    have H := (Real.continuousAt_rpow_const 0 c (Or.inr hc.le)).tendsto.comp hlim
    simpa [Real.zero_rpow hc.ne'] using H
  have hI (n : ℕ) : Integrable (F n) μ := Integrable.mono' (hint.const_mul (ε n^c))
    (hmeas n) (hbound n)
  have H : ∀ n, ‖∫ t,F n t ∂μ‖≤ε n^c*(∫ t,bound t ∂μ) := by
    intro n
    calc
      _ ≤ ∫ t,‖F n t‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ t,ε n^c*bound t ∂μ :=
        integral_mono_ae (hI n).norm (hint.const_mul (ε n^c)) (hbound n)
      _ = _ := integral_const_mul _ _
  have Hlim := hpow.mul (tendsto_const_nhds (x:=∫ t,bound t ∂μ))
  rw [zero_mul] at Hlim
  exact squeeze_zero_norm H Hlim

end VanishingPieces

section GenuineTransportSystem
open AVCheck.Uniqueness AVCheck.ActualHighExchangePath AVCheck.ActualHighIdentification
open AVCheck.ActualTopSymbol AVCheck.ActualSymmetricWeights AVCheck.ActualTransportODE
local instance (L s : ℕ) : DecidableEq (Composition L s) := Classical.decEq _

/-- The complete high period system is constructed from the genuine
piecewise transports and the actual chamber phase family. No
ExchangeData or row-map hypothesis remains: those are proved by
the finite chamber census, winding ratio and composition row map. -/
def highPeriodSystem_from_chamber_transports (n s : ℕ) (c : ℝ) (hc : 0<c)
    (hnonint : ∀ k : ℤ,c≠(k:ℝ))
    (base : Fin n→ℂ) (regular : Function.Injective base)
    (ph : PhaseFamily)
    (hzero : ∀ pre post a d,ph pre post a d 0 (zeroChamber d)≠0)
    (hout : ∀ pre post h,2≤h → ph pre post h 0 1 outwardChamber≠0)
    (hret : ∀ pre post h,2≤h → ph pre post h 0 1 returnChamber =
      ph pre post h 0 1 outwardChamber*Complex.exp ((c:ℂ)*(2*Real.pi*Complex.I)))
    (basis : supported (K:=ℂ) (n-1) (s+1) ≃ₗ[ℂ] TopCoords n s)
    (paths : ∀ i,i+1<n-1 → HighPiecewiseExchange n s (c:ℂ) base basis
      (actualAdjacentMap (exchangeFromPhases ph) (n-1) (s+1) i)) :
    HighPeriodSystem n s (c:ℂ) :=
  highPeriodSystem_from_piecewise_transports n s (c:ℂ)
    (by simpa [AVCheck.ActualHorizontalTransport.rightHalfPlane] using hc)
    base regular (exchangeFromPhases ph)
    (exchangeFromPhases_data ph c hnonint hzero hout hret)
    (actualAdjacentMap (exchangeFromPhases ph) (n-1) (s+1))
    (actualAdjacentMap_row (exchangeFromPhases ph) (n-1) (s+1)) basis paths

end GenuineTransportSystem


section ActualKernelMajorant
open TypeAAV.ActualRadial
variable {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]

/-- Actual index set of all puncture and ordered pair-log factors. -/
abbrev PeriodFactors (pairs : Finset (A×A)) :=
  (A×I) ⊕ {p : A×A // p∈pairs}

def actualFactorPowers (pairs : Finset (A×A)) (c : ℝ) :
    PeriodFactors (I:=I) pairs→ℝ :=
  Sum.elim (fun _=>c) (fun _=>2*c)

def actualFactorLogs (pairs : Finset (A×A)) (L : A→I→ℂ) (LP : A×A→ℂ) :
    PeriodFactors (I:=I) pairs→ℂ :=
  Sum.elim (fun p=>L p.1 p.2) (fun p=>LP p.val)

/-- The actual complete branch product, when multiplied by one
rational row summand, is exactly the one-pole-per-variable period
kernel used by the endpoint estimates. -/
theorem actualFactorWeight_permKernel (pairs : Finset (A×A)) (c : ℝ)
    (x : I→ℂ) (y : A→ℂ) (l : A→I) (σ : Equiv.Perm A)
    (L : A→I→ℂ) (LP : A×A→ℂ) :
    branchWeight (actualFactorPowers (I:=I) pairs c) (actualFactorLogs pairs L LP) *
      permKernel x y l σ =
    (∏ i,punctureKernel (fun _ : I=>c) (l (σ i)) (fun k=>y i-x k) (L i))*
      ∏ p∈pairs,Complex.exp (((2*c:ℝ):ℂ)*LP p) := by
  classical
  unfold branchWeight actualFactorPowers actualFactorLogs permKernel kernel TypeAAV.Radial.P
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Function.comp_def]
  rw [Finset.univ_eq_attach pairs,Finset.prod_attach pairs (fun p : A×A=>Complex.exp (((2*c:ℝ):ℂ)*LP p))]
  simp only [punctureKernel,div_eq_mul_inv]
  rw [Finset.prod_mul_distrib]
  ring

def completeKernelBound (pairs : Finset (A×A)) (c : ℝ) (l : A→I)
    (D : A→ℝ) (B C : ℝ) : ℝ :=
  ((∑ σ : Equiv.Perm A, ∏ i,punctureBound (fun _ : I=>c) (l (σ i)) (D i) B)*
    (∏ _∈pairs,C^(2*c))) / ‖(Fintype.card (Equiv.Perm A):ℂ)‖

/-- Uniform modulus majorant of the actual symmetrized kernel,
not an abstract per-chamber bound. It holds for arbitrary legitimate
branch sheets, so transported integral periods do not affect it. -/
theorem completeKernel_majorant (pairs : Finset (A×A)) (c : ℝ) (hc : 0<c)
    (x : I→ℂ) (y : A→ℂ) (l : A→I)
    (L : A→I→ℂ) (LP : A×A→ℂ)
    (hL : ∀ i k,Complex.exp (L i k)=y i-x k)
    (hLP : ∀ p∈pairs,Complex.exp (LP p)=y p.1-y p.2)
    (t D : A→ℝ) (ht : ∀ i,t i∈Ioo (0:ℝ) 1)
    (B C : ℝ) (hD : ∀ i,0<D i) (hB : 0<B) (hC : 0<C)
    (hupper : ∀ i k,‖y i-x k‖≤B)
    (hlo : ∀ i k,D i*(t i*(1-t i))≤‖y i-x k‖)
    (hpair : ∀ p∈pairs,‖y p.1-y p.2‖≤C) :
    ‖branchWeight (actualFactorPowers (I:=I) pairs c) (actualFactorLogs pairs L LP) *
      kernelAverage x y l‖ ≤
    completeKernelBound pairs c l D B C * ∏ i,(t i*(1-t i))^min 0 (c-1) := by
  classical
  let W := branchWeight (actualFactorPowers (I:=I) pairs c) (actualFactorLogs pairs L LP)
  let P := ∏ p∈pairs,C^(2*c)
  let Q := ∏ i,(t i*(1-t i))^min 0 (c-1)
  let V (σ : Equiv.Perm A) := ∏ i,punctureBound (fun _ : I=>c) (l (σ i)) (D i) B
  have hP : 0≤P := Finset.prod_nonneg (fun _ _=>Real.rpow_nonneg hC.le _)
  have hQ : 0≤Q := Finset.prod_nonneg (fun i _=>Real.rpow_nonneg
    (mul_nonneg (ht i).1.le (sub_nonneg.mpr (ht i).2.le)) _)
  have hσ (σ : Equiv.Perm A) : ‖W*permKernel x y l σ‖≤V σ*Q*P := by
    unfold W
    rw [actualFactorWeight_permKernel,norm_mul,norm_prod,norm_prod]
    apply mul_le_mul
    · unfold V Q
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun i _=>
        punctureKernel_majorant (fun _ : I=>c) (fun _=>hc) (l (σ i))
          (fun k=>y i-x k) (L i) (hL i) (hD i) hB (ht i) (hupper i) (hlo i _))
    · unfold P
      apply Finset.prod_le_prod (fun _ _=>norm_nonneg _)
      intro p hp
      rw [branch_power_norm _ _ (hLP p hp)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hpair p hp) (by linarith)
    · exact Finset.prod_nonneg (fun _ _=>norm_nonneg _)
    · exact mul_nonneg (Finset.prod_nonneg (fun i _=>punctureBound_nonneg _ _ (hD i) hB)) hQ
  change ‖W*kernelAverage x y l‖≤completeKernelBound pairs c l D B C*Q
  unfold kernelAverage kernelSum
  rw [← mul_div_assoc,Finset.mul_sum,norm_div]
  calc
    _ ≤ (∑ σ : Equiv.Perm A,V σ*Q*P)/‖(Fintype.card (Equiv.Perm A):ℂ)‖ :=
      div_le_div_of_nonneg_right ((norm_sum_le _ _).trans
        (Finset.sum_le_sum (fun σ _=>hσ σ))) (norm_nonneg _)
    _ = _ := by
      unfold completeKernelBound
      rw [← Finset.sum_mul,← Finset.sum_mul]
      unfold V P
      ring

end ActualKernelMajorant


section ConcreteMajorants
open TypeAAV.ActualRadial

/-- The full actual zero-extended kernel majorant, obtained from the
proved one-pole-per-variable bound and a uniform tangent norm. -/
theorem survivingKernel_majorant {d j b : ℕ} {I : Type*}
    [Fintype I] [DecidableEq I]
    (p : ExchangeParams) (u : Fin (j+1)) (c : ℝ) (hc : 0<c)
    (pairs : Finset ((Fin (d+j) ⊕ Fin b)×(Fin (d+j) ⊕ Fin b)))
    (z : I→ℂ) (l : Fin (d+j) ⊕ Fin b→I)
    (t D : Chart d j b) (ht : ∀ i,t i∈Ioo (0:ℝ) 1)
    (L : (Fin (d+j) ⊕ Fin b)→I→ℂ) (LP : (Fin (d+j) ⊕ Fin b)×(Fin (d+j) ⊕ Fin b)→ℂ)
    (B C T : ℝ) (hD : ∀ i,0<D i) (hB : 0<B) (hC : 0<C) (hT : 0≤T)
    (hL : survivingDomain p u t → ∀ i k,Complex.exp (L i k)=survivingPoints p u t i-z k)
    (hLP : survivingDomain p u t → ∀ q∈pairs,Complex.exp (LP q)=
      survivingPoints p u t q.1-survivingPoints p u t q.2)
    (hu : survivingDomain p u t → ∀ i k,‖survivingPoints p u t i-z k‖≤B)
    (hl : survivingDomain p u t → ∀ i k,D i*(t i*(1-t i))≤‖survivingPoints p u t i-z k‖)
    (hq : survivingDomain p u t → ∀ q∈pairs,‖survivingPoints p u t q.1-survivingPoints p u t q.2‖≤C)
    (htang : ∀ i,‖survivingTangents (d:=d) (b:=b) p u i‖≤T) :
    ‖survivingKernel p u (actualFactorPowers (I:=I) pairs c) z l (actualFactorLogs pairs L LP) t‖ ≤
      (completeKernelBound pairs c l D B C*T^(d+j+b))*∏ i,(t i*(1-t i))^min 0 (c-1) := by
  classical
  have hconst : 0≤completeKernelBound pairs c l D B C := by
    unfold completeKernelBound
    exact div_nonneg (mul_nonneg (Finset.sum_nonneg (fun _ _=>Finset.prod_nonneg
      (fun i _=>punctureBound_nonneg _ _ (hD i) hB)))
      (Finset.prod_nonneg (fun _ _=>Real.rpow_nonneg hC.le _))) (norm_nonneg _)
  have hprod : 0≤∏ i,(t i*(1-t i))^min 0 (c-1) :=
    Finset.prod_nonneg (fun i _=>Real.rpow_nonneg (mul_nonneg (ht i).1.le
      (sub_nonneg.mpr (ht i).2.le)) _)
  by_cases hdom : survivingDomain p u t
  · rw [survivingKernel,if_pos hdom,norm_mul,norm_prod]
    have H := completeKernel_majorant pairs c hc z (survivingPoints p u t) l L LP
      (hL hdom) (hLP hdom) t D ht B C hD hB hC (hu hdom) (hl hdom) (hq hdom)
    have G : (∏ i,‖survivingTangents (d:=d) (b:=b) p u i‖)≤T^(d+j+b) := by
      calc
        _≤∏ _ : Fin (d+j) ⊕ Fin b,T := Finset.prod_le_prod (fun _ _=>norm_nonneg _)
          (fun i _=>htang i)
        _=_ := by simp
    calc
      _≤(completeKernelBound pairs c l D B C*∏ i,(t i*(1-t i))^min 0 (c-1))*T^(d+j+b) :=
        mul_le_mul H G (Finset.prod_nonneg (fun _ _=>norm_nonneg _)) (mul_nonneg hconst hprod)
      _=_ := by ring
  · rw [survivingKernel,if_neg hdom,norm_zero]
    exact mul_nonneg (mul_nonneg hconst (pow_nonneg hT _)) hprod

/-- Explicit integrability of the surviving kernel follows immediately
from this bound and the actual product endpoint majorant. -/
theorem survivingKernel_integrable {d j b : ℕ} {I : Type*}
    [Fintype I] [DecidableEq I]
    (p : ExchangeParams) (u : Fin (j+1)) (c : ℝ) (hc : 0<c)
    (pairs : Finset ((Fin (d+j) ⊕ Fin b)×(Fin (d+j) ⊕ Fin b)))
    (z : I→ℂ) (l : Fin (d+j) ⊕ Fin b→I)
    (logs : Chart d j b→PeriodFactors (I:=I) pairs→ℂ)
    (K : ℝ)
    (hmeas : AEStronglyMeasurable
      (fun t=>survivingKernel p u (actualFactorPowers (I:=I) pairs c) z l (logs t) t)
      ((chartMeasure (Fin (d+j) ⊕ Fin b)).restrict (rawRegion d j b u)))
    (hbound : ∀ᵐ t ∂(chartMeasure (Fin (d+j) ⊕ Fin b)).restrict (rawRegion d j b u),
      ‖survivingKernel p u (actualFactorPowers (I:=I) pairs c) z l (logs t) t‖ ≤
        K*∏ i,(t i*(1-t i))^min 0 (c-1)) :
    IntegrableOn (fun t=>survivingKernel p u (actualFactorPowers (I:=I) pairs c) z l (logs t) t)
      (rawRegion d j b u) (chartMeasure (Fin (d+j) ⊕ Fin b)) :=
  Integrable.mono' (((chart_endpoint_majorant (fun _ : Fin (d+j) ⊕ Fin b=>c)
      (fun _=>hc)).mono_measure Measure.restrict_le_self).const_mul K) hmeas hbound

/-- Literal shrinking-circle radius and tangent norm, including the
π factor of angular traversal. -/
theorem circle_distance_tangent (p : ExchangeParams) (v : ℝ) :
    ‖p.circle v-(p.x:ℂ)‖=p.eps*p.x ∧
      ‖p.tangent .circ v‖=p.eps*p.x*Real.pi := by
  constructor
  · exact p.loop.arc_difference_norm v
  · unfold ExchangeParams.tangent ExchangeParams.circleK
    simp [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.eps_pos,abs_of_pos p.x_pos,
      abs_of_pos Real.pi_pos,Complex.norm_exp,Complex.mul_re,mul_assoc]

/-- Literal shrinking connector distance from its limiting common
endpoint and its tangent length bound. -/
theorem connector_distance_tangent (p : ExchangeParams) (v : ℝ) (hv : v∈Icc (0:ℝ) 1) :
    p.r≤‖p.connector v‖ ∧ ‖p.connector v‖≤p.r*(1+p.b) ∧
      ‖p.tangent .connect v‖≤p.r*p.b := by
  have h1 := Complex.abs_re_le_norm (p.connector v)
  rw [p.connector_re,abs_of_pos p.r_pos] at h1
  have H := LoopParams.coord_between p.eps_lt_b.le hv
  have hp : 0≤p.r*LoopParams.coord p.eps p.b v :=
    mul_nonneg p.r_pos.le (p.eps_pos.le.trans H.1)
  refine ⟨h1,?_,?_⟩
  · unfold ExchangeParams.connector
    calc
      _≤‖(p.r:ℂ)‖+‖((p.r*LoopParams.coord p.eps p.b v:ℝ):ℂ)*Complex.I‖ := norm_add_le _ _
      _=p.r+p.r*LoopParams.coord p.eps p.b v := by
        simp [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.r_pos,abs_of_nonneg hp,abs_of_nonneg (p.eps_pos.le.trans H.1)]
      _≤p.r*(1+p.b) := by nlinarith [mul_le_mul_of_nonneg_left H.2 p.r_pos.le]
  · unfold ExchangeParams.tangent
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg p.r_pos.le (sub_nonneg.mpr p.eps_lt_b.le))]
    exact mul_le_mul_of_nonneg_left (by linarith [p.eps_pos]) p.r_pos.le

end ConcreteMajorants


section PhysicalUniformBounds

/-- Explicit uniform lower constants on all surviving physical
segments. The two constants may be chosen as the minimum of the
listed positive endpoint and separated-ray constants. -/
theorem surviving_distances_lower {d j b : ℕ} {E : Type*}
    (p : ExchangeParams) (u : Fin (j+1)) (t : Chart d j b)
    (ht : ∀ i,t i∈Ioo (0:ℝ) 1)
    (m q : E→ℝ) (hm : ∀ e,m e≠0 ∧ m e≠p.b) (hq : ∀ e,0<q e)
    (DA DB : ℝ) (hDA : 0<DA) (hDB : 0<DB)
    (hAx : DA≤p.x) (hBR : DB≤p.R)
    (hAB : DA≤p.b*p.R/2 ∧ p.eps*p.x≤p.b*p.R/2)
    (hAe : ∀ e,DA≤|m e*q e|/2 ∧ p.eps*p.x≤|m e*q e|/2)
    (hB0 : DB≤|0-p.b| * p.x/‖((p.b:ℂ)+Complex.I)‖)
    (hBe : ∀ e,DB≤|m e-p.b| * q e/‖((p.b:ℂ)+Complex.I)‖)
    (i : Fin (d+j) ⊕ Fin b) (k : ExchangeParams.StagePuncture E) :
    (Sum.elim (fun _=>DA) (fun _=>DB) i)*(t i*(1-t i)) ≤
      ‖survivingPoints p u t i-finalPuncture p.x p.R p.b m q k‖ := by
  cases i with
  | inl i =>
    let v := t (Sum.inl i)
    let slope := if group d j u i=0 then (0:ℝ) else if group d j u i=1 then -p.eps else p.eps
    have hsl : |slope|≤p.eps := by dsimp [slope]; split_ifs <;> simp [abs_of_pos p.eps_pos,p.eps_pos.le]
    have hv := ht (Sum.inl i)
    have hv01 : 0≤v*(1-v) := mul_nonneg hv.1.le (sub_nonneg.mpr hv.2.le)
    have hv1 : v*(1-v)≤1 := by nlinarith [sq_nonneg v]
    have hD : DA*(v*(1-v))≤DA := by nlinarith
    change DA*(v*(1-v))≤‖ray slope (p.x*v)-finalPuncture p.x p.R p.b m q k‖
    cases k with
    | inl k =>
      cases k
      · simp only [finalPuncture,sub_zero]
        exact (mul_le_mul_of_nonneg_right hAx hv01).trans
          (displaced_endpoint_bounds slope p.x v p.x_pos hv).1
      · have H := displaced_external_bound slope p.x v (ray p.b p.R) p.x_pos
          ⟨hv.1.le,hv.2.le⟩ (by
            rw [ray_im,abs_of_pos (mul_pos p.b_pos p.R_pos)]
            exact (mul_le_mul_of_nonneg_right hsl p.x_pos.le).trans hAB.2)
        rw [ray_im,abs_of_pos (mul_pos p.b_pos p.R_pos)] at H
        exact hD.trans (hAB.1.trans H)
    | inr k =>
      cases k with
      | none =>
        have H := (displaced_endpoint_bounds slope p.x v p.x_pos hv).2
        simpa [finalPuncture,ray] using (mul_le_mul_of_nonneg_right hAx hv01).trans H
      | some e =>
        have H := displaced_external_bound slope p.x v (ray (m e) (q e)) p.x_pos
          ⟨hv.1.le,hv.2.le⟩ (by rw [ray_im]; exact
            (mul_le_mul_of_nonneg_right hsl p.x_pos.le).trans (hAe e).2)
        rw [ray_im] at H
        exact hD.trans ((hAe e).1.trans H)
  | inr i =>
    let v := t (Sum.inr i)
    have hv := ht (Sum.inr i)
    have hv01 : 0≤v*(1-v) := mul_nonneg hv.1.le (sub_nonneg.mpr hv.2.le)
    have hv1 : v*(1-v)≤1 := by nlinarith [sq_nonneg v]
    have hD : DB*(v*(1-v))≤DB := by nlinarith
    change DB*(v*(1-v))≤‖ray p.b (p.R*v)-finalPuncture p.x p.R p.b m q k‖
    cases k with
    | inl k =>
      cases k
      · simp only [finalPuncture,sub_zero]
        exact (mul_le_mul_of_nonneg_right hBR hv01).trans
          (displaced_endpoint_bounds p.b p.R v p.R_pos hv).1
      · have H := Complex.abs_re_le_norm (ray p.b (p.R*v)-ray p.b p.R)
        rw [Complex.sub_re,ray_re,ray_re,abs_of_nonpos
          (sub_nonpos.mpr (by simpa using mul_le_mul_of_nonneg_left hv.2.le p.R_pos.le))] at H
        have E : p.R*(1-v)=-(p.R*v-p.R) := by ring
        rw [← E] at H
        have G : v*(1-v)≤1-v := by nlinarith [sq_nonneg (1-v)]
        exact (mul_le_mul_of_nonneg_right hBR hv01).trans
          ((mul_le_mul_of_nonneg_left G p.R_pos.le).trans H)
    | inr k =>
      cases k with
      | none =>
        exact hD.trans (hB0.trans (separated_ray_uniform_bound p.b 0 (p.R*v) p.x
          p.b_pos.ne' p.x_pos))
      | some e =>
        exact hD.trans ((hBe e).trans (separated_ray_uniform_bound p.b (m e) (p.R*v) (q e)
          (hm e).2.symm (hq e)))

theorem ray_norm_upper (m r : ℝ) : ‖ray m r‖ ≤ |r| * (1+|m|) := by
  unfold ray
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _≤‖(1:ℂ)‖+‖(m:ℂ)*Complex.I‖ := norm_add_le _ _
    _=_ := by simp [norm_mul,Complex.norm_real,Real.norm_eq_abs]

/-- All actual surviving point and tangent norms are uniformly bounded
on physical unit parameters. -/
theorem surviving_geometry_upper {d j b : ℕ} (p : ExchangeParams) (u : Fin (j+1))
    (t : Chart d j b) (ht : ∀ i,t i∈Ioo (0:ℝ) 1)
    (Q : ℝ) (hQ : 0≤Q) (hx : p.x≤Q) (hR : p.R≤Q) (hB : p.b≤Q)
    (i : Fin (d+j) ⊕ Fin b) :
    ‖survivingPoints p u t i‖≤Q*(1+Q) ∧
      ‖survivingTangents (d:=d) (b:=b) p u i‖≤Q*(1+Q) := by
  have hε := p.eps_lt_b.le.trans hB
  have rayB (m r : ℝ) (hm : |m|≤Q) (hr : |r|≤Q) :
      ‖ray m r‖≤Q*(1+Q) := (ray_norm_upper _ _).trans
    (mul_le_mul hr (add_le_add_left hm 1) (by positivity) hQ)
  cases i with
  | inl i =>
    have hxt : |p.x*t (Sum.inl i)|≤Q := by
      rw [abs_of_nonneg (mul_nonneg p.x_pos.le (ht _).1.le)]
      have H : p.x*t (Sum.inl i)≤p.x := by
        simpa using mul_le_mul_of_nonneg_left (ht (Sum.inl i)).2.le p.x_pos.le
      exact H.trans hx
    have hs : |p.x|≤Q := by simpa [abs_of_pos p.x_pos] using hx
    constructor
    · change ‖ray _ (p.x*t (Sum.inl i))‖≤_
      apply rayB _ _ _ hxt
      split_ifs <;> simp [hQ,abs_of_pos p.eps_pos,hε]
    · unfold survivingTangents
      simp only [Sum.elim_inl]
      split_ifs
      · exact rayB 0 p.x (by simpa using hQ) hs
      · exact rayB (-p.eps) p.x (by simpa [abs_of_pos p.eps_pos] using hε) hs
      · rw [norm_neg]
        exact rayB p.eps p.x (by simpa [abs_of_pos p.eps_pos] using hε) hs
  | inr i =>
    have hRt : |p.R*t (Sum.inr i)|≤Q := by
      rw [abs_of_nonneg (mul_nonneg p.R_pos.le (ht _).1.le)]
      have H : p.R*t (Sum.inr i)≤p.R := by
        simpa using mul_le_mul_of_nonneg_left (ht (Sum.inr i)).2.le p.R_pos.le
      exact H.trans hR
    exact ⟨rayB p.b _ (by simpa [abs_of_pos p.b_pos] using hB) hRt,
      rayB p.b p.R (by simpa [abs_of_pos p.b_pos] using hB)
        (by simpa [abs_of_pos p.R_pos] using hR)⟩

end PhysicalUniformBounds

end AVCheck.ActualExchangeLimit
