import AVCheck.ActualPeriods
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Prod
import Mathlib.Analysis.Convex.Basic

/-!
# The four-leg comparison loop in the direct-exchange proof

The loop follows the lower displaced ray A₋ from fixed parameter t to x,
then the actual right semicircle of radius εx about x, then the upper
displaced ray A₊ in reverse to t, and finally the vertical closing segment.
This is the point loop comparing the j=1 outward and return chambers.
No winding number is assigned by definition: we compute the increment of
every continuous logarithm lift of this actual loop.
-/

noncomputable section

open Complex Set Filter MeasureTheory
open scoped Topology BigOperators

namespace AVCheck.ActualContourTransport

open AVCheck.ActualPeriods
set_option maxHeartbeats 1000000

structure LoopParams where
  t : ℝ
  x : ℝ
  eps : ℝ
  t_pos : 0 < t
  t_lt_x : t < x
  eps_pos : 0 < eps

namespace LoopParams

variable (p : LoopParams)

theorem x_pos : 0 < p.x := p.t_pos.trans p.t_lt_x

def radius : ℝ := p.eps*p.x

theorem radius_pos : 0 < p.radius := mul_pos p.eps_pos p.x_pos

/-- Linear real coordinate along the two displaced passes. -/
def coord (a b s : ℝ) : ℝ := (1-s)*a+s*b

theorem coord_zero (a b : ℝ) : coord a b 0 = a := by simp [coord]

theorem coord_one (a b : ℝ) : coord a b 1 = b := by simp [coord]

theorem coord_between {a b s : ℝ} (hab : a ≤ b) (hs : s ∈ Icc (0:ℝ) 1) :
    coord a b s ∈ Icc a b := by
  constructor
  · unfold coord
    nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hab)]
  · unfold coord
    nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hab)]

theorem coord_between_reverse {a b s : ℝ} (hab : a ≤ b) (hs : s ∈ Icc (0:ℝ) 1) :
    coord b a s ∈ Icc a b := by
  have H := coord_between hab (s:=1-s) (by constructor <;> linarith [hs.1,hs.2])
  have E : coord a b (1-s) = coord b a s := by unfold coord; ring
  rw [E] at H
  exact H

theorem continuous_coord (a b : ℝ) : Continuous (coord a b) := by
  exact ((continuous_const.sub continuous_id).mul continuous_const).add
    (continuous_id.mul continuous_const)

/-- The lower pass goes from t to x on A₋. -/
def lower (s : ℝ) : ℂ :=
  (coord p.t p.x s : ℂ) * (1 - (p.eps : ℂ)*Complex.I)

/-- The angle of the right semicircle, from -π/2 to +π/2. -/
def angle (s : ℝ) : ℝ := Real.pi*(s-1/2)

/-- The literal right semicircle about x of radius ε x. -/
def arc (s : ℝ) : ℂ :=
  (p.x : ℂ) + (p.radius : ℂ)*Complex.exp ((angle s : ℂ)*Complex.I)

/-- Upper pass, traversed backwards from x to t on A₊. -/
def upper (s : ℝ) : ℂ :=
  (coord p.x p.t s : ℂ) * (1 + (p.eps : ℂ)*Complex.I)

/-- Vertical closing segment, from A₊(t) down to A₋(t). -/
def close (s : ℝ) : ℂ :=
  (p.t : ℂ) + ((p.eps*p.t*(1-2*s) : ℝ) : ℂ)*Complex.I

inductive Leg where
  | low | circ | up | shut
  deriving DecidableEq

def segment : Leg → ℝ → ℂ
  | .low => p.lower
  | .circ => p.arc
  | .up => p.upper
  | .shut => p.close

theorem continuous_lower : Continuous p.lower :=
  (Complex.continuous_ofReal.comp (continuous_coord _ _)).mul continuous_const

theorem continuous_upper : Continuous p.upper :=
  (Complex.continuous_ofReal.comp (continuous_coord _ _)).mul continuous_const

theorem continuous_angle : Continuous angle :=
  continuous_const.mul (continuous_id.sub continuous_const)

theorem continuous_arc : Continuous p.arc :=
  continuous_const.add (continuous_const.mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_angle).mul continuous_const)))

theorem continuous_close : Continuous p.close := by
  unfold close
  continuity

theorem continuous_segment (l : Leg) : Continuous (p.segment l) := by
  cases l
  · exact p.continuous_lower
  · exact p.continuous_arc
  · exact p.continuous_upper
  · exact p.continuous_close

theorem lower_re (s : ℝ) : (p.lower s).re = coord p.t p.x s := by
  simp [lower,Complex.mul_re,Complex.sub_re,Complex.mul_im]

theorem lower_im (s : ℝ) : (p.lower s).im = -(p.eps * coord p.t p.x s) := by
  simp [lower,Complex.mul_im,Complex.sub_im,Complex.mul_re]
  ring

theorem upper_re (s : ℝ) : (p.upper s).re = coord p.x p.t s := by
  simp [upper,Complex.mul_re,Complex.add_re,Complex.mul_im]

theorem upper_im (s : ℝ) : (p.upper s).im = p.eps * coord p.x p.t s := by
  simp [upper,Complex.mul_im,Complex.add_im,Complex.mul_re]
  ring

theorem close_re (s : ℝ) : (p.close s).re = p.t := by
  simp [close,Complex.add_re,Complex.mul_re]

theorem close_im (s : ℝ) : (p.close s).im = p.eps*p.t*(1-2*s) := by
  simp [close,Complex.add_im,Complex.mul_im]

theorem angle_zero : angle 0 = -(Real.pi/2) := by unfold angle; ring

theorem angle_one : angle 1 = Real.pi/2 := by unfold angle; ring

theorem arc_zero : p.arc 0 = (p.x : ℂ) - (p.radius : ℂ)*Complex.I := by
  unfold arc
  rw [angle_zero]
  have E : Complex.exp (((-(Real.pi/2) : ℝ) : ℂ)*Complex.I) = -Complex.I := by
    convert Complex.exp_neg_pi_div_two_mul_I using 2
    push_cast
    ring
  rw [E]
  ring

theorem arc_one : p.arc 1 = (p.x : ℂ) + (p.radius : ℂ)*Complex.I := by
  unfold arc
  rw [angle_one]
  have E : Complex.exp (((Real.pi/2 : ℝ) : ℂ)*Complex.I) = Complex.I := by
    convert Complex.exp_pi_div_two_mul_I using 2
    push_cast
    rfl
  rw [E]

/-- Exact joint endpoints; these are not postulated braid relations. -/
theorem lower_one_arc_zero : p.lower 1 = p.arc 0 := by
  rw [arc_zero,lower,coord_one,radius]
  push_cast
  ring

theorem arc_one_upper_zero : p.arc 1 = p.upper 0 := by
  rw [arc_one,upper,coord_zero,radius]
  push_cast
  ring

theorem upper_one_close_zero : p.upper 1 = p.close 0 := by
  rw [upper,coord_one,close]
  push_cast
  ring

theorem close_one_lower_zero : p.close 1 = p.lower 0 := by
  rw [close,lower,coord_zero]
  push_cast
  ring

theorem angle_in_halfcircle {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    angle s ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by
  unfold angle
  constructor
  · nlinarith [mul_nonneg Real.pi_pos.le hs.1]
  · nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hs.2)]

theorem arc_difference (s : ℝ) :
    p.arc s - (p.x : ℂ) =
      (p.radius : ℂ)*Complex.exp ((angle s : ℂ)*Complex.I) := by
  unfold arc
  ring

theorem arc_difference_norm (s : ℝ) :
    ‖p.arc s - (p.x : ℂ)‖ = p.radius := by
  rw [p.arc_difference s,norm_mul,Complex.norm_of_nonneg p.radius_pos.le,Complex.norm_exp]
  simp [Complex.mul_re]

theorem arc_difference_re_nonneg {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    0 ≤ (p.arc s - (p.x : ℂ)).re := by
  rw [arc_difference,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.exp_re,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
    sub_zero,zero_add,Complex.ofReal_re,Complex.ofReal_im,sub_self,Real.exp_zero,one_mul,mul_one]
  have H := Real.cos_nonneg_of_mem_Icc (angle_in_halfcircle hs)
  simpa using mul_nonneg p.radius_pos.le H

/-- All three long legs avoid the principal logarithm cut relative to
the puncture x. -/
theorem lower_slit {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    p.lower s-(p.x : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  right
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero,p.lower_im]
  have H := coord_between p.t_lt_x.le hs
  exact neg_ne_zero.mpr (mul_pos p.eps_pos (p.t_pos.trans_le H.1)).ne'

theorem upper_slit {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    p.upper s-(p.x : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  right
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero,p.upper_im]
  have H := coord_between_reverse p.t_lt_x.le hs
  exact (mul_pos p.eps_pos (p.t_pos.trans_le H.1)).ne'

theorem arc_slit {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    p.arc s-(p.x : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  have hr := p.arc_difference_re_nonneg hs
  by_cases h : 0 < (p.arc s-(p.x : ℂ)).re
  · exact Or.inl h
  · right
    intro hi
    have hz : p.arc s-(p.x : ℂ) = 0 := Complex.ext
      (by simp only [Complex.zero_re]; linarith)
      (by simpa using hi)
    have := p.arc_difference_norm s
    rw [hz,norm_zero] at this
    linarith [p.radius_pos]

/-- The closing segment instead has a branch on the oppositely rotated
slit plane, because its real coordinate stays strictly left of x. -/
theorem close_neg_slit (s : ℝ) :
    -(p.close s-(p.x : ℂ)) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  rw [Complex.neg_re,Complex.sub_re,Complex.ofReal_re,p.close_re]
  linarith [p.t_lt_x]

/-- Every point of the actual comparison loop lies in the narrow
rectangle t≤Re≤x+εx, |Im|≤εx. -/
theorem segment_rectangle (l : Leg) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    p.t ≤ (p.segment l s).re ∧
    (p.segment l s).re ≤ p.x+p.radius ∧
    |(p.segment l s).im| ≤ p.radius := by
  cases l with
  | low =>
    simp only [segment,p.lower_re,p.lower_im]
    have H := coord_between p.t_lt_x.le hs
    have hco : 0 ≤ coord p.t p.x s := p.t_pos.le.trans H.1
    rw [abs_neg,abs_of_nonneg (mul_nonneg p.eps_pos.le hco)]
    exact ⟨H.1,by linarith [H.2,p.radius_pos],
      mul_le_mul_of_nonneg_left H.2 p.eps_pos.le⟩
  | up =>
    simp only [segment,p.upper_re,p.upper_im]
    have H := coord_between_reverse p.t_lt_x.le hs
    have hco : 0 ≤ coord p.x p.t s := p.t_pos.le.trans H.1
    rw [abs_of_nonneg (mul_nonneg p.eps_pos.le hco)]
    exact ⟨H.1,by linarith [H.2,p.radius_pos],
      mul_le_mul_of_nonneg_left H.2 p.eps_pos.le⟩
  | circ =>
    simp only [segment]
    have Hr := p.arc_difference_re_nonneg hs
    have H1 := Complex.abs_re_le_norm (p.arc s-(p.x : ℂ))
    have H2 := Complex.abs_im_le_norm (p.arc s-(p.x : ℂ))
    simp only [Complex.sub_re,Complex.ofReal_re] at Hr
    rw [p.arc_difference_norm,Complex.sub_re,Complex.ofReal_re,
      abs_of_nonneg Hr] at H1
    rw [p.arc_difference_norm,Complex.sub_im,Complex.ofReal_im,sub_zero] at H2
    exact ⟨by linarith [p.t_lt_x],by linarith,H2⟩
  | shut =>
    simp only [segment,p.close_re,p.close_im]
    have H : |1-2*s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.2],by linarith [hs.1]⟩
    rw [abs_mul,abs_of_nonneg (mul_nonneg p.eps_pos.le p.t_pos.le)]
    exact ⟨le_refl _,by linarith [p.t_lt_x,p.radius_pos],
      (mul_le_mul_of_nonneg_left H (mul_nonneg p.eps_pos.le p.t_pos.le)).trans
        (by rw [mul_one]; exact mul_le_mul_of_nonneg_left p.t_lt_x.le p.eps_pos.le)⟩

/-- The point path relative to a fixed puncture or fixed integration point. -/
def relative (w : ℂ) (l : Leg) (s : ℝ) : ℂ := p.segment l s - w

theorem continuous_relative (w : ℂ) (l : Leg) :
    Continuous (p.relative w l) := (p.continuous_segment l).sub continuous_const

theorem relative_low_circ (w : ℂ) :
    p.relative w .low 1 = p.relative w .circ 0 := by
  simp [relative,segment,p.lower_one_arc_zero]

theorem relative_circ_up (w : ℂ) :
    p.relative w .circ 1 = p.relative w .up 0 := by
  simp [relative,segment,p.arc_one_upper_zero]

theorem relative_up_shut (w : ℂ) :
    p.relative w .up 1 = p.relative w .shut 0 := by
  simp [relative,segment,p.upper_one_close_zero]

theorem relative_shut_low (w : ℂ) :
    p.relative w .shut 1 = p.relative w .low 0 := by
  simp [relative,segment,p.close_one_lower_zero]

/-- A legitimate continuously transported logarithm along the actual
four pieces. Continuity and matching of lifts are the usual analytic
continuation relation; no increment or winding is assumed. -/
structure LoopLog (w : ℂ) where
  val : Leg → ℝ → ℂ
  continuous_lift : ∀ l, ContinuousOn (val l) (Icc (0:ℝ) 1)
  exp_eq : ∀ l s, s ∈ Icc (0:ℝ) 1 →
    Complex.exp (val l s) = p.relative w l s
  low_circ : val .low 1 = val .circ 0
  circ_up : val .circ 1 = val .up 0
  up_shut : val .up 1 = val .shut 0

def LoopLog.increment {w : ℂ} (L : p.LoopLog w) : ℂ :=
  L.val .shut 1 - L.val .low 0

theorem LoopLog.increment_sum {w : ℂ} (L : p.LoopLog w) :
    L.increment = (L.val .low 1-L.val .low 0) +
      (L.val .circ 1-L.val .circ 0) +
      (L.val .up 1-L.val .up 0) +
      (L.val .shut 1-L.val .shut 0) := by
  unfold LoopLog.increment
  rw [← L.low_circ,← L.circ_up,← L.up_shut]
  ring

/-- On a path segment contained in a fixed rotated logarithm slit plane,
the increment of every continuous lift equals the increment of the
ordinary principal logarithm of the rotated segment. -/
theorem logarithm_increment_on_rotated_slitPlane (path L : ℝ → ℂ) (rot : ℂ)
    (hrot : rot ≠ 0)
    (hp : ContinuousOn path (Icc (0:ℝ) 1))
    (hL : ContinuousOn L (Icc (0:ℝ) 1))
    (hslit : ∀ t ∈ Icc (0:ℝ) 1, rot*path t ∈ Complex.slitPlane)
    (he : ∀ t ∈ Icc (0:ℝ) 1, Complex.exp (L t) = path t) :
    L 1-L 0 = Complex.log (rot*path 1)-Complex.log (rot*path 0) := by
  let M (t : ℝ) : ℂ := Complex.log (rot*path t)-Complex.log rot
  have hM : ContinuousOn M (Icc (0:ℝ) 1) :=
    ((continuousOn_const.mul hp).clog hslit).sub continuousOn_const
  have heM (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Complex.exp (M t) = path t := by
    unfold M
    rw [Complex.exp_sub,Complex.exp_log (Complex.slitPlane_ne_zero (hslit t ht)),
      Complex.exp_log hrot]
    field_simp
  have H := logarithm_lift_difference_const L M hL hM
    (fun t ht => (he t ht).trans (heM t ht).symm)
    (show (1:ℝ) ∈ Icc 0 1 by norm_num)
    (show (0:ℝ) ∈ Icc 0 1 by norm_num)
  calc
    L 1-L 0 = (L 1-M 1)-(L 0-M 0)+(M 1-M 0) := by ring
    _ = M 1-M 0 := by rw [H,sub_self,zero_add]
    _ = _ := by unfold M; ring

theorem LoopLog.leg_increment {w : ℂ} (L : p.LoopLog w) (l : Leg)
    (rot : ℂ) (hrot : rot ≠ 0)
    (hslit : ∀ s ∈ Icc (0:ℝ) 1, rot*p.relative w l s ∈ Complex.slitPlane) :
    L.val l 1-L.val l 0 =
      Complex.log (rot*p.relative w l 1)-Complex.log (rot*p.relative w l 0) :=
  logarithm_increment_on_rotated_slitPlane _ _ rot hrot
    (p.continuous_relative w l).continuousOn (L.continuous_lift l) hslit (L.exp_eq l)

/-- Principal-log branch comparison above and below the negative real cut. -/
theorem log_neg_of_im_pos (z : ℂ) (hz : 0 < z.im) :
    Complex.log (-z) = Complex.log z - (Real.pi : ℂ)*Complex.I := by
  simp only [Complex.log,norm_neg,Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz]
  push_cast
  ring

theorem log_neg_of_im_neg (z : ℂ) (hz : z.im < 0) :
    Complex.log (-z) = Complex.log z + (Real.pi : ℂ)*Complex.I := by
  simp only [Complex.log,norm_neg,Complex.arg_neg_eq_arg_add_pi_of_im_neg hz]
  push_cast
  ring

theorem upper_endpoint_im_pos : 0 < (p.upper 1-(p.x : ℂ)).im := by
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero,p.upper_im,coord_one]
  exact mul_pos p.eps_pos p.t_pos

theorem lower_endpoint_im_neg : (p.lower 0-(p.x : ℂ)).im < 0 := by
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero,p.lower_im,coord_zero]
  exact neg_neg_of_pos (mul_pos p.eps_pos p.t_pos)

/-- Direct winding computation for the moved puncture x: the three long
legs use the unrotated branch, the closing segment uses the opposite
branch, and the branch transition crosses the negative real cut exactly
once upward in argument. -/
theorem loop_winding_one (L : p.LoopLog (p.x : ℂ)) :
    L.increment = 2*(Real.pi : ℂ)*Complex.I := by
  have Hlow := LoopLog.leg_increment p L .low 1 one_ne_zero
    (by intro s hs; simpa [relative,segment] using p.lower_slit hs)
  have Hcirc := LoopLog.leg_increment p L .circ 1 one_ne_zero
    (by intro s hs; simpa [relative,segment] using p.arc_slit hs)
  have Hup := LoopLog.leg_increment p L .up 1 one_ne_zero
    (by intro s hs; simpa [relative,segment] using p.upper_slit hs)
  have Hclose := LoopLog.leg_increment p L .shut (-1) (neg_ne_zero.mpr one_ne_zero)
    (by intro s hs; simpa [relative,segment] using p.close_neg_slit s)
  simp only [one_mul,neg_one_mul,relative,segment] at Hlow Hcirc Hup Hclose
  rw [L.increment_sum,Hlow,Hcirc,Hup,Hclose,
    p.lower_one_arc_zero,p.arc_one_upper_zero,p.close_one_lower_zero,← p.upper_one_close_zero,
    log_neg_of_im_neg _ p.lower_endpoint_im_neg,
    log_neg_of_im_pos _ p.upper_endpoint_im_pos]
  ring

/-- An explicit legitimate lift exists. The closing leg uses the branch
log(-z)+πi, which matches the upper endpoint of the principal branch. -/
def referenceLiftVal : Leg → ℝ → ℂ
  | .low => fun s => Complex.log (p.relative (p.x:ℂ) .low s)
  | .circ => fun s => Complex.log (p.relative (p.x:ℂ) .circ s)
  | .up => fun s => Complex.log (p.relative (p.x:ℂ) .up s)
  | .shut => fun s => Complex.log (-(p.relative (p.x:ℂ) .shut s)) + (Real.pi:ℂ)*Complex.I

theorem referenceLift_continuous (l : Leg) :
    ContinuousOn (p.referenceLiftVal l) (Icc (0:ℝ) 1) := by
  cases l
  · exact (p.continuous_relative _ _).continuousOn.clog (fun _ hs => p.lower_slit hs)
  · exact (p.continuous_relative _ _).continuousOn.clog (fun _ hs => p.arc_slit hs)
  · exact (p.continuous_relative _ _).continuousOn.clog (fun _ hs => p.upper_slit hs)
  · have hslit (s : ℝ) (_ : s ∈ Icc (0:ℝ) 1) :
        -p.relative (p.x:ℂ) .shut s ∈ Complex.slitPlane := p.close_neg_slit s
    exact ((p.continuous_relative (p.x:ℂ) .shut).continuousOn.neg.clog hslit).add continuousOn_const

theorem referenceLift_exp (l : Leg) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    Complex.exp (p.referenceLiftVal l s) = p.relative (p.x:ℂ) l s := by
  cases l with
  | low =>
    exact Complex.exp_log (Complex.slitPlane_ne_zero (p.lower_slit hs))
  | circ =>
    exact Complex.exp_log (Complex.slitPlane_ne_zero (p.arc_slit hs))
  | up =>
    exact Complex.exp_log (Complex.slitPlane_ne_zero (p.upper_slit hs))
  | shut =>
    have hs' : -p.relative (p.x:ℂ) .shut s ∈ Complex.slitPlane := p.close_neg_slit s
    simp only [referenceLiftVal]
    rw [Complex.exp_add,Complex.exp_pi_mul_I,Complex.exp_log (Complex.slitPlane_ne_zero hs')]
    ring

def referenceLift : p.LoopLog (p.x : ℂ) where
  val := p.referenceLiftVal
  continuous_lift := p.referenceLift_continuous
  exp_eq := p.referenceLift_exp
  low_circ := by simp only [referenceLiftVal]; rw [p.relative_low_circ]
  circ_up := by simp only [referenceLiftVal]; rw [p.relative_circ_up]
  up_shut := by
    simp only [referenceLiftVal]
    rw [← p.relative_up_shut]
    have hi : 0 < (p.relative (p.x:ℂ) .up 1).im := p.upper_endpoint_im_pos
    rw [log_neg_of_im_pos _ hi]
    ring

theorem referenceLift_increment :
    p.referenceLift.increment = 2*(Real.pi : ℂ)*Complex.I :=
  p.loop_winding_one p.referenceLift

/-- A fixed rotated slit-plane branch for all four actual legs forces
the other logarithm's increment to vanish. -/
theorem loop_winding_zero_of_rotated_slitPlane {w : ℂ} (L : p.LoopLog w)
    (rot : ℂ) (hrot : rot ≠ 0)
    (hslit : ∀ l s, s ∈ Icc (0:ℝ) 1 → rot*p.relative w l s ∈ Complex.slitPlane) :
    L.increment = 0 := by
  rw [L.increment_sum,
    LoopLog.leg_increment p L .low rot hrot (hslit .low),
    LoopLog.leg_increment p L .circ rot hrot (hslit .circ),
    LoopLog.leg_increment p L .up rot hrot (hslit .up),
    LoopLog.leg_increment p L .shut rot hrot (hslit .shut),
    p.relative_low_circ,p.relative_circ_up,p.relative_up_shut,p.relative_shut_low]
  ring

/-- A point lying outside the narrow rectangle has a rotated half-plane
branch for all four legs. The rotation is independent of path parameter. -/
theorem rotated_slit_of_rectangle_gap (w : ℂ)
    (hgap : w.re < p.t ∨ p.x+p.radius < w.re ∨ p.radius < |w.im|) :
    ∃ rot : ℂ, rot ≠ 0 ∧
      ∀ l s, s ∈ Icc (0:ℝ) 1 → rot*p.relative w l s ∈ Complex.slitPlane := by
  rcases hgap with hleft | hright | him
  · refine ⟨1,one_ne_zero,?_⟩
    intro l s hs
    rw [Complex.mem_slitPlane_iff]
    left
    simp only [one_mul,relative,Complex.sub_re]
    exact sub_pos.mpr (hleft.trans_le (p.segment_rectangle l hs).1)
  · refine ⟨-1,neg_ne_zero.mpr one_ne_zero,?_⟩
    intro l s hs
    rw [Complex.mem_slitPlane_iff]
    left
    simp only [neg_one_mul,relative,Complex.neg_re,Complex.sub_re]
    linarith [(p.segment_rectangle l hs).2.1]
  · by_cases h : 0 ≤ w.im
    · rw [abs_of_nonneg h] at him
      refine ⟨Complex.I,Complex.I_ne_zero,?_⟩
      intro l s hs
      rw [Complex.mem_slitPlane_iff]
      left
      simp only [relative,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.sub_im,
        zero_mul,one_mul,zero_sub]
      have H := (abs_le.mp (p.segment_rectangle l hs).2.2).2
      linarith
    · rw [abs_of_neg (lt_of_not_ge h)] at him
      refine ⟨-Complex.I,neg_ne_zero.mpr Complex.I_ne_zero,?_⟩
      intro l s hs
      rw [Complex.mem_slitPlane_iff]
      left
      simp only [relative,Complex.mul_re,Complex.neg_re,Complex.neg_im,
        Complex.I_re,Complex.I_im,Complex.sub_im,neg_zero,zero_mul,neg_one_mul,
        zero_sub,neg_neg]
      have H := (abs_le.mp (p.segment_rectangle l hs).2.2).1
      linarith

theorem other_point_winding_zero (w : ℂ)
    (hgap : w.re < p.t ∨ p.x+p.radius < w.re ∨ p.radius < |w.im|)
    (L : p.LoopLog w) : L.increment = 0 := by
  obtain ⟨rot,hrot,hslit⟩ := p.rotated_slit_of_rectangle_gap w hgap
  exact p.loop_winding_zero_of_rotated_slitPlane L rot hrot hslit

/-- The rotated slit-plane branch itself gives a legitimate log lift along
the entire four-leg loop, so zero-increment loops are also witnessed. -/
def rotatedReference (w rot : ℂ) (hrot : rot ≠ 0)
    (hslit : ∀ l s, s ∈ Icc (0:ℝ) 1 → rot*p.relative w l s ∈ Complex.slitPlane) :
    p.LoopLog w where
  val l s := Complex.log (rot*p.relative w l s)-Complex.log rot
  continuous_lift l :=
    ((continuousOn_const.mul (p.continuous_relative w l).continuousOn).clog
      (hslit l)).sub continuousOn_const
  exp_eq l s hs := by
    rw [Complex.exp_sub,Complex.exp_log (Complex.slitPlane_ne_zero (hslit l s hs)),
      Complex.exp_log hrot]
    field_simp
  low_circ := by rw [p.relative_low_circ]
  circ_up := by rw [p.relative_circ_up]
  up_shut := by rw [p.relative_up_shut]

theorem exists_other_point_zero_lift (w : ℂ)
    (hgap : w.re < p.t ∨ p.x+p.radius < w.re ∨ p.radius < |w.im|) :
    ∃ L : p.LoopLog w, L.increment = 0 := by
  obtain ⟨rot,hrot,hslit⟩ := p.rotated_slit_of_rectangle_gap w hgap
  exact ⟨p.rotatedReference w rot hrot hslit,
    p.other_point_winding_zero w hgap _⟩

/-- This means a point lies off the compact real segment [t,x] used in
the manuscript's branch comparison. -/
def OffRealSegment (t x : ℝ) (w : ℂ) : Prop :=
  w.re < t ∨ x < w.re ∨ w.im ≠ 0

/-- For every point off the limiting compact segment the exact loop
rectangle excludes that point for sufficiently small positive epsilon. -/
theorem off_segment_small_radius (t x : ℝ) (ht : 0 < t) (htx : t < x)
    (w : ℂ) (hoff : OffRealSegment t x w) :
    ∃ delta > 0, ∀ eps, 0 < eps → eps < delta →
      w.re < t ∨ x+eps*x < w.re ∨ eps*x < |w.im| := by
  have hx : 0 < x := ht.trans htx
  rcases hoff with hleft | hright | him
  · exact ⟨1,one_pos,fun eps _ _ => Or.inl hleft⟩
  · refine ⟨(w.re-x)/x,div_pos (sub_pos.mpr hright) hx,?_⟩
    intro eps _ he
    right
    left
    have H := (lt_div_iff₀ hx).mp he
    linarith
  · refine ⟨|w.im|/x,div_pos (abs_pos.mpr him) hx,?_⟩
    intro eps _ he
    right
    right
    exact (lt_div_iff₀ hx).mp he

/-- A single sufficiently small epsilon works for any finite set of
other punctures and fixed integration points, by taking the minimum
of their actual positive gaps. -/
theorem finite_off_segment_small_radius (t x : ℝ) (ht : 0 < t) (htx : t < x)
    (others : Finset ℂ) (hoff : ∀ w ∈ others, OffRealSegment t x w) :
    ∃ delta > 0, ∀ eps, 0 < eps → eps < delta →
      ∀ w ∈ others, w.re < t ∨ x+eps*x < w.re ∨ eps*x < |w.im| := by
  classical
  induction others using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert w ws hw ih =>
    obtain ⟨d1,hd1,H1⟩ := off_segment_small_radius t x ht htx w (hoff w (Finset.mem_insert_self _ _))
    obtain ⟨d2,hd2,H2⟩ := ih (fun z hz => hoff z (Finset.mem_insert_of_mem hz))
    refine ⟨min d1 d2,lt_min hd1 hd2,?_⟩
    intro eps he he' z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact H1 eps he (he'.trans_le (min_le_left _ _))
    · exact H2 eps he (he'.trans_le (min_le_right _ _)) z hz

/-- The direct exchange loop winds once about x and zero about every
other fixed point in a finite family of points off the real segment. -/
theorem finite_other_points_zero_small_eps (t x : ℝ) (ht : 0 < t) (htx : t < x)
    (others : Finset ℂ) (hoff : ∀ w ∈ others, OffRealSegment t x w) :
    ∃ delta > 0, ∀ eps (he : 0 < eps), eps < delta →
      ∀ w ∈ others, ∀ L : (LoopParams.mk t x eps ht htx he).LoopLog w,
        L.increment = 0 := by
  obtain ⟨delta,hd,H⟩ := finite_off_segment_small_radius t x ht htx others hoff
  refine ⟨delta,hd,?_⟩
  intro eps he he' w hw L
  exact (LoopParams.mk t x eps ht htx he).other_point_winding_zero w (H eps he he' w hw) L

/-- Any positive point on a different unit ray is actually off the
compact interval [t,x], after rotating the selected ray to the real axis. -/
theorem other_ray_off_segment (t x : ℝ) (ht : 0 < t)
    (a : ℂ) (ha : ‖a‖ = 1) (hne : a ≠ 1) (rho : ℝ) (hr : 0 < rho) :
    OffRealSegment t x ((rho : ℂ)*a) := by
  by_cases hi : a.im = 0
  · have H := norm_unit_coords ha
    rw [hi,mul_zero,add_zero] at H
    have Hr : (a.re-1)*(a.re+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp Hr with ho | hm
    · exfalso
      apply hne
      apply Complex.ext
      · simp only [Complex.one_re]; linarith
      · simpa using hi
    · have hneg : a.re = -1 := by linarith
      left
      rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hneg,mul_neg_one]
      linarith
  · right
    right
    rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact mul_ne_zero hr.ne' hi

theorem common_endpoint_off_segment (t x : ℝ) (ht : 0 < t) :
    OffRealSegment t x 0 := Or.inl (by simpa using ht)

/-- A fixed-labelled puncture equal to x has its actual loop increment 2πi. -/
theorem loop_winding_one_of_eq {w : ℂ} (hw : w = (p.x : ℂ))
    (L : p.LoopLog w) : L.increment = 2*(Real.pi : ℂ)*Complex.I := by
  subst w
  exact p.loop_winding_one L

/-- Product of actual branch factors at the beginning of the closed point
loop. This includes every puncture power and every pair power involving
the point moved around x. -/
def branchProductStart {J : Type*} [Fintype J] (powers : J → ℝ) (w : J → ℂ)
    (L : ∀ j, p.LoopLog (w j)) : ℂ :=
  ∏ j, Complex.exp ((powers j : ℂ)*(L j).val .low 0)

def branchProductEnd {J : Type*} [Fintype J] (powers : J → ℝ) (w : J → ℂ)
    (L : ∀ j, p.LoopLog (w j)) : ℂ :=
  ∏ j, Complex.exp ((powers j : ℂ)*(L j).val .shut 1)

/-- For the actual contour, all branch factors except that of x return to
their initial branch. The power of x acquires precisely exp(2πi*c), even
when other powers include the pair exponents 2c. -/
theorem branch_product_winding_phase {J : Type*} [Fintype J] [DecidableEq J]
    (powers : J → ℝ) (w : J → ℂ) (k : J) (hk : w k = (p.x:ℂ))
    (hgap : ∀ j, j ≠ k →
      (w j).re < p.t ∨ p.x+p.radius < (w j).re ∨ p.radius < |(w j).im|)
    (L : ∀ j, p.LoopLog (w j)) :
    p.branchProductEnd powers w L =
      p.branchProductStart powers w L *
        Complex.exp ((powers k : ℂ)*(2*Real.pi*Complex.I)) := by
  have Hinc (j : J) : (L j).val .shut 1 =
      (L j).val .low 0 + (if j=k then 2*(Real.pi:ℂ)*Complex.I else 0) := by
    by_cases hj : j=k
    · subst j
      have H := p.loop_winding_one_of_eq hk (L k)
      unfold LoopLog.increment at H
      rw [if_pos rfl]
      linear_combination H
    · rw [if_neg hj,add_zero]
      have H := p.other_point_winding_zero (w j) (hgap j hj) (L j)
      exact sub_eq_zero.mp H
  unfold branchProductEnd branchProductStart
  simp_rw [Hinc,mul_add,Complex.exp_add]
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single k]
  · rw [if_pos rfl]
  · intro j _ hj
    simp [hj]
  · intro hk'
    exact (hk' (Finset.mem_univ k)).elim

/-- The short closing piece has actual Euclidean displacement at most
epsilon*t from its limiting position on the original ray. -/
theorem close_displacement_bound {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ‖p.close s-(p.t:ℂ)‖ ≤ p.eps*p.t := by
  have E : p.close s-(p.t:ℂ) = ((p.eps*p.t*(1-2*s) : ℝ):ℂ)*Complex.I := by
    unfold close
    ring
  rw [E,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_of_nonneg (mul_nonneg p.eps_pos.le p.t_pos.le)]
  have H : |1-2*s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.2],by linarith [hs.1]⟩
  simpa using mul_le_mul_of_nonneg_left H (mul_nonneg p.eps_pos.le p.t_pos.le)

/-- Around any point different from the limiting t, rotate by the
conjugate of t-w.  The limiting difference is strictly positive real. -/
theorem closing_center_slit (w : ℂ) (hw : (p.t : ℂ) ≠ w) :
    (starRingEnd ℂ) ((p.t : ℂ)-w)*((p.t : ℂ)-w) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]
  exact Or.inl (Complex.normSq_pos.mpr (sub_ne_zero.mpr hw))

/-- Uniformly small epsilon makes the entire vertical closer lie in that
fixed rotated slit plane. -/
theorem close_rotated_slit_small (w : ℂ)
    (hsmall : p.eps*(‖(starRingEnd ℂ) ((p.t:ℂ)-w)‖*p.t) <
      Complex.normSq ((p.t:ℂ)-w)) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (starRingEnd ℂ) ((p.t:ℂ)-w)*p.relative w .shut s ∈ Complex.slitPlane := by
  let z := (p.t:ℂ)-w
  let rot := (starRingEnd ℂ) z
  have E : rot*p.relative w .shut s =
      (Complex.normSq z : ℂ)+rot*(p.close s-(p.t:ℂ)) := by
    rw [Complex.normSq_eq_conj_mul_self]
    change rot*(p.close s-w) = rot*z+rot*(p.close s-(p.t:ℂ))
    unfold z
    ring
  have B : ‖rot*(p.close s-(p.t:ℂ))‖ ≤ ‖rot‖*(p.eps*p.t) := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (p.close_displacement_bound hs) (norm_nonneg _)
  have H := Complex.abs_re_le_norm (rot*(p.close s-(p.t:ℂ)))
  have H' := neg_abs_le (rot*(p.close s-(p.t:ℂ))).re
  change rot*p.relative w .shut s ∈ Complex.slitPlane
  rw [Complex.mem_slitPlane_iff,E,Complex.add_re,Complex.ofReal_re]
  left
  change p.eps*(‖rot‖*p.t) < Complex.normSq z at hsmall
  have Heq : ‖rot‖*(p.eps*p.t) = p.eps*(‖rot‖*p.t) := by ring
  linarith

def LoopLog.longIncrement {w : ℂ} (L : p.LoopLog w) : ℂ :=
  L.val .up 1-L.val .low 0

def LoopLog.closingIncrement {w : ℂ} (L : p.LoopLog w) : ℂ :=
  L.val .shut 1-L.val .shut 0

theorem LoopLog.increment_decompose {w : ℂ} (L : p.LoopLog w) :
    L.increment = L.longIncrement+L.closingIncrement := by
  unfold LoopLog.increment LoopLog.longIncrement LoopLog.closingIncrement
  rw [L.up_shut]
  ring

end LoopParams

/-- A collapsing family with fixed real t,x and varying positive epsilon. -/
def sequenceParams (t x : ℝ) (ht : 0 < t) (htx : t < x) (eps : ℕ → ℝ)
    (he : ∀ n, 0 < eps n) (n : ℕ) : LoopParams :=
  ⟨t,x,eps n,ht,htx,he n⟩

/-- Both endpoints of the actual vertical closer converge to t, not to
the moved puncture x. -/
theorem closing_path_point_tendsto (t x : ℝ) (ht : 0 < t) (htx : t < x)
    (eps : ℕ → ℝ) (he : ∀ n, 0 < eps n)
    (hlim : Tendsto eps atTop (𝓝 0)) (s : ℝ) :
    Tendsto (fun n => (sequenceParams t x ht htx eps he n).close s)
      atTop (𝓝 (t:ℂ)) := by
  have H0 : Tendsto (fun n => eps n*t*(1-2*s)) atTop (𝓝 (0:ℝ)) := by
    simpa using (hlim.mul (tendsto_const_nhds (x:=t))).mul
      (tendsto_const_nhds (x:=(1-2*s)))
  have H1 : Tendsto (fun n => ((eps n*t*(1-2*s) : ℝ):ℂ)) atTop (𝓝 (0:ℂ)) := by
    simpa only [Function.comp_apply,Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousAt (x:=0)).tendsto.comp H0
  simpa [sequenceParams,LoopParams.close] using
    (tendsto_const_nhds (x:=(t:ℂ))).add (H1.mul (tendsto_const_nhds (x:=Complex.I)))

/-- No residual logarithmic increment survives on the artificial closing
segment as epsilon→0, for every fixed point w distinct from t. This
discharges the short-connector phase limit in the exchange argument. -/
theorem closing_increment_tendsto_zero (t x : ℝ) (ht : 0 < t) (htx : t < x)
    (eps : ℕ → ℝ) (he : ∀ n, 0 < eps n)
    (hlim : Tendsto eps atTop (𝓝 0)) (w : ℂ) (hw : (t:ℂ) ≠ w)
    (L : ∀ n, (sequenceParams t x ht htx eps he n).LoopLog w) :
    Tendsto (fun n => (L n).closingIncrement) atTop (𝓝 0) := by
  let z := (t:ℂ)-w
  let rot := (starRingEnd ℂ) z
  have hz : z ≠ 0 := sub_ne_zero.mpr hw
  have hrot : rot ≠ 0 := by simpa [rot] using hz
  have hc : rot*((t:ℂ)-w) ∈ Complex.slitPlane :=
    (sequenceParams t x ht htx eps he 0).closing_center_slit w hw
  have Hlim (s : ℝ) : Tendsto
      (fun n => rot*((sequenceParams t x ht htx eps he n).relative w .shut s))
        atTop (𝓝 (rot*((t:ℂ)-w))) :=
    tendsto_const_nhds.mul ((closing_path_point_tendsto t x ht htx eps he hlim s).sub
      tendsto_const_nhds)
  have H0 := (Hlim 0).clog hc
  have H1 := (Hlim 1).clog hc
  have HH := H1.sub H0
  rw [sub_self] at HH
  let delta := Complex.normSq z/(‖rot‖*t)
  have hd : 0 < delta := div_pos (Complex.normSq_pos.mpr hz)
    (mul_pos (norm_pos_iff.mpr hrot) ht)
  refine HH.congr' ?_
  filter_upwards [hlim.eventually_lt_const hd] with n hn
  have hs : eps n*(‖rot‖*t) < Complex.normSq z :=
    (lt_div_iff₀ (mul_pos (norm_pos_iff.mpr hrot) ht)).mp hn
  let q := sequenceParams t x ht htx eps he n
  have H := LoopParams.LoopLog.leg_increment q (L n) .shut rot hrot
    (fun s his => q.close_rotated_slit_small w hs his)
  exact H.symm

/-- The unclosed outward-to-return path's log increment converges to
2πi for the moved puncture x. The short closing piece vanishes in the
limit and is not silently discarded. -/
theorem long_increment_tendsto_one (t x : ℝ) (ht : 0 < t) (htx : t < x)
    (eps : ℕ → ℝ) (he : ∀ n, 0 < eps n)
    (hlim : Tendsto eps atTop (𝓝 0))
    (L : ∀ n, (sequenceParams t x ht htx eps he n).LoopLog (x:ℂ)) :
    Tendsto (fun n => (L n).longIncrement) atTop (𝓝 (2*(Real.pi:ℂ)*Complex.I)) := by
  have hw : (t:ℂ) ≠ (x:ℂ) := by exact_mod_cast htx.ne
  have H := closing_increment_tendsto_zero t x ht htx eps he hlim (x:ℂ) hw L
  have HH := (tendsto_const_nhds (x:=2*(Real.pi:ℂ)*Complex.I)).sub H
  rw [sub_zero] at HH
  refine HH.congr' (Eventually.of_forall (fun n => ?_))
  have Hdec := (L n).increment_decompose
  rw [(sequenceParams t x ht htx eps he n).loop_winding_one (L n)] at Hdec
  exact sub_eq_of_eq_add Hdec

/-- Every other fixed point off the comparison segment has long-path log
increment tending to zero. -/
theorem long_increment_tendsto_zero (t x : ℝ) (ht : 0 < t) (htx : t < x)
    (eps : ℕ → ℝ) (he : ∀ n, 0 < eps n)
    (hlim : Tendsto eps atTop (𝓝 0)) (w : ℂ)
    (hoff : LoopParams.OffRealSegment t x w)
    (L : ∀ n, (sequenceParams t x ht htx eps he n).LoopLog w) :
    Tendsto (fun n => (L n).longIncrement) atTop (𝓝 0) := by
  have hw : (t:ℂ) ≠ w := by
    rintro rfl
    rcases hoff with h | h | h
    · simp at h
    · exact (not_lt_of_ge htx.le) (by simpa using h)
    · exact h (by simp)
  have H := closing_increment_tendsto_zero t x ht htx eps he hlim w hw L
  obtain ⟨delta,hd,hgap⟩ := LoopParams.off_segment_small_radius t x ht htx w hoff
  have HH := (tendsto_const_nhds (x:=(0:ℂ))).sub H
  rw [sub_self] at HH
  refine HH.congr' ?_
  filter_upwards [hlim.eventually_lt_const hd] with n hn
  have Hdec := (L n).increment_decompose
  rw [(sequenceParams t x ht htx eps he n).other_point_winding_zero w
    (hgap (eps n) (he n) hn) (L n)] at Hdec
  exact sub_eq_of_eq_add Hdec



/-- Exact branch multiplier in the limit comparing the two unclosed
pass contributions. Every fixed pair point and other puncture contributes
limit 1; the moved puncture contributes exp(2πi times its exponent). -/
theorem direct_exchange_branch_multiplier_limit
    {J : Type*} [Fintype J] [DecidableEq J]
    (t x : ℝ) (ht : 0 < t) (htx : t < x)
    (eps : ℕ → ℝ) (he : ∀ n, 0 < eps n)
    (hlim : Tendsto eps atTop (𝓝 0))
    (powers : J → ℝ) (w : J → ℂ) (k : J) (hk : w k = (x:ℂ))
    (hoff : ∀ j, j ≠ k → LoopParams.OffRealSegment t x (w j))
    (L : ∀ n j, (sequenceParams t x ht htx eps he n).LoopLog (w j)) :
    Tendsto
      (fun n => ∏ j, Complex.exp ((powers j : ℂ)*(L n j).longIncrement))
      atTop (𝓝 (Complex.exp ((powers k : ℂ)*(2*Real.pi*Complex.I)))) := by
  have Hel (j : J) : Tendsto (fun n => (L n j).longIncrement)
      atTop (𝓝 (if j=k then 2*(Real.pi:ℂ)*Complex.I else 0)) := by
    by_cases hj : j=k
    · subst j
      rw [if_pos rfl]
      have HH (w0 : ℂ) (hw0 : w0=(x:ℂ))
          (L0 : ∀ n, (sequenceParams t x ht htx eps he n).LoopLog w0) :
          Tendsto (fun n => (L0 n).longIncrement)
            atTop (𝓝 (2*(Real.pi:ℂ)*Complex.I)) := by
        subst w0
        exact long_increment_tendsto_one t x ht htx eps he hlim L0
      exact HH (w k) hk (fun n => L n k)
    · rw [if_neg hj]
      exact long_increment_tendsto_zero t x ht htx eps he hlim (w j) (hoff j hj)
        (fun n => L n j)
  have HP (j : J) : Tendsto
      (fun n => Complex.exp ((powers j : ℂ)*(L n j).longIncrement)) atTop
      (𝓝 (if j=k then Complex.exp ((powers k : ℂ)*(2*Real.pi*Complex.I)) else 1)) := by
    have H := (Complex.continuous_exp.continuousAt.tendsto).comp
      ( (tendsto_const_nhds (x:=(powers j:ℂ))).mul (Hel j))
    by_cases hj : j=k
    · subst j
      simp only [if_pos rfl] at H ⊢
      exact H
    · simpa [hj] using H
  have Hprod := tendsto_finset_prod Finset.univ (fun j _ => HP j)
  rw [Finset.prod_eq_single k] at Hprod
  · simpa using Hprod
  · intro j _ hj
    simp [hj]
  · intro hh
    exact (hh (Finset.mem_univ k)).elim

/-- If the outward chamber coefficient tends to eta, the two opposite
orientations have the nonzero limit eta*(1-exp(2πi*c)) at every real
nonintegral c. The branch multiplier here comes from the actual compared
point-loop, not from an assumed braid coefficient. -/
theorem direct_exchange_two_chamber_cancellation
    {J : Type*} [Fintype J] [DecidableEq J]
    (t x : ℝ) (ht : 0 < t) (htx : t < x)
    (eps : ℕ → ℝ) (he : ∀ n, 0 < eps n)
    (hlim : Tendsto eps atTop (𝓝 0))
    (powers : J → ℝ) (w : J → ℂ) (k : J) (hk : w k = (x:ℂ))
    (hoff : ∀ j, j ≠ k → LoopParams.OffRealSegment t x (w j))
    (L : ∀ n j, (sequenceParams t x ht htx eps he n).LoopLog (w j))
    (outward : ℕ → ℂ) (eta : ℂ) (hout : Tendsto outward atTop (𝓝 eta))
    (heta : eta ≠ 0) (hc : ∀ m : ℤ, powers k ≠ (m:ℝ)) :
    Tendsto (fun n => outward n - outward n *
        ∏ j, Complex.exp ((powers j : ℂ)*(L n j).longIncrement))
      atTop (𝓝 (eta*(1-Complex.exp ((powers k : ℂ)*(2*Real.pi*Complex.I))))) ∧
    eta*(1-Complex.exp ((powers k : ℂ)*(2*Real.pi*Complex.I))) ≠ 0 := by
  constructor
  · have H := hout.sub (hout.mul (direct_exchange_branch_multiplier_limit
      t x ht htx eps he hlim powers w k hk hoff L))
    convert H using 1
    ring
  · apply mul_ne_zero heta
    intro hz
    have hh : Complex.exp ((powers k : ℂ)*(2*Real.pi*Complex.I)) = 1 :=
      (sub_eq_zero.mp hz).symm
    obtain ⟨m,hm⟩ := Complex.exp_eq_one_iff.mp hh
    have hn : (2*(Real.pi : ℂ)*Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    have E : (powers k : ℂ) = (m : ℂ) := mul_right_cancel₀ hn hm
    exact hc m (by exact_mod_cast E)

section InnerScaling

/-- Actual pairs of inner variables, in the orientation y_a-y_b with a<b. -/
def innerPairs (k : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2)

def reverseInnerPairs (k : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter (fun p : Fin k × Fin k => p.2 < p.1)

theorem innerPairs_card_double (k : ℕ) :
    2*(innerPairs k).card = k*(k-1) := by
  classical
  have He : reverseInnerPairs k = (innerPairs k).image Prod.swap := by
    ext p
    rw [Finset.mem_image]
    simp only [reverseInnerPairs,innerPairs,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro hp
      refine ⟨p.swap,?_,?_⟩
      · exact hp
      · exact Prod.swap_swap p
    · rintro ⟨q,hq,rfl⟩
      exact hq
  have Hcard : (reverseInnerPairs k).card = (innerPairs k).card := by
    rw [He,Finset.card_image_of_injective]
    exact fun _ _ h => by
      have H := congrArg Prod.swap h
      simpa using H
  have Hd : Disjoint (innerPairs k) (reverseInnerPairs k) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp [innerPairs] at hq1
    simp [reverseInnerPairs] at hq2
    exact (lt_asymm hq1) hq2
  have Hsplit : (innerPairs k) ∪ (reverseInnerPairs k) =
      (Finset.univ : Finset (Fin k)).offDiag := by
    ext q
    simp only [Finset.mem_union,innerPairs,reverseInnerPairs,Finset.mem_offDiag,
      Finset.mem_filter,Finset.mem_univ,true_and]
    exact ne_iff_lt_or_gt.symm
  have HS := congrArg Finset.card Hsplit
  rw [Finset.card_union_of_disjoint Hd,Hcard,Finset.offDiag_card] at HS
  simp only [Finset.card_univ,Fintype.card_fin] at HS
  rw [Nat.mul_sub_left_distrib,Nat.mul_one]
  omega

/-- The doubled number of inner pairs yields exactly c*k*(k-1),
not a factor-of-two discrepancy in the exponent. -/
theorem inner_pair_exponent (k : ℕ) (c : ℝ) :
    (2*c)*(innerPairs k).card = c*k*(k-1) := by
  cases k with
  | zero => simp [innerPairs]
  | succ k =>
    have H : (2:ℝ)*((innerPairs (k+1)).card : ℝ) = (k+1)*k := by
      exact_mod_cast (show 2*(innerPairs (k+1)).card = (k+1)*k by
        simpa using innerPairs_card_double (k+1))
    push_cast
    nlinarith [congrArg (fun y : ℝ => c*y) H]

/-- Exact branch scaling for positive real dilation. -/
theorem log_branch_scale (eps gamma : ℝ) (he : 0 < eps) (L : ℂ) :
    Complex.exp ((gamma:ℂ)*((Real.log eps:ℂ)+L)) =
      (eps^gamma : ℝ)*Complex.exp ((gamma:ℂ)*L) := by
  rw [mul_add,Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_mul,← Complex.ofReal_exp,Real.rpow_def_of_pos he]
  congr 1
  ring

/-- Finite product version of the scaling identity, using the actual sum
of exponents of precisely those factors that scale. -/
theorem scaled_log_product {I : Type*} (s : Finset I) (eps : ℝ) (he : 0 < eps)
    (gamma : I → ℝ) (L : I → ℂ) :
    (∏ i ∈ s, Complex.exp ((gamma i:ℂ)*((Real.log eps:ℂ)+L i))) =
      (eps^(∑ i ∈ s, gamma i):ℝ)*(∏ i ∈ s, Complex.exp ((gamma i:ℂ)*L i)) := by
  simp_rw [log_branch_scale eps _ he]
  rw [Finset.prod_mul_distrib,← Complex.ofReal_prod,← Real.rpow_sum_of_pos he gamma s]

/-- Only the inner variables assigned the shrinking puncture carry scaled
simple pole denominators. Their count is h'. -/
theorem scaled_marked_poles {I : Type*} (mark : Finset I)
    (eps : ℂ) (z : I → ℂ) :
    (∏ i ∈ mark, (eps*z i)⁻¹) =
      (eps^mark.card)⁻¹ * (∏ i ∈ mark, (z i)⁻¹) := by
  simp_rw [mul_inv_rev]
  rw [Finset.prod_mul_distrib,Finset.prod_const,← inv_pow]
  ring

/-- All inner factors that remain after dividing out the explicit
epsilon power.  The residual R contains outer factors and every
nonshrinking denominator, left untouched in this identity. -/
def normalizedInnerBlock (k : ℕ) (gamma0 gamma1 c : ℝ)
    (L0 L1 : Fin k → ℂ) (LP : Fin k × Fin k → ℂ)
    (marked : Finset (Fin k)) (z : Fin k → ℂ) (R : ℂ) : ℂ :=
  (∏ i, Complex.exp ((gamma0:ℂ)*L0 i)) *
  (∏ i, Complex.exp ((gamma1:ℂ)*L1 i)) *
  (∏ p ∈ innerPairs k, Complex.exp (((2*c:ℝ):ℂ)*LP p)) *
  (∏ i ∈ marked, (z i)⁻¹)*R

/-- The literal scaled inner factors. There are k path differentials
(each contributes epsilon), puncture powers for 0 and x1, pair powers
for the inner pairs, and h' simple poles at the shrinking puncture. -/
def scaledInnerBlock (k : ℕ) (eps gamma0 gamma1 c : ℝ)
    (L0 L1 : Fin k → ℂ) (LP : Fin k × Fin k → ℂ)
    (marked : Finset (Fin k)) (z : Fin k → ℂ) (R : ℂ) : ℂ :=
  ((eps:ℂ)^k) *
  (∏ i, Complex.exp ((gamma0:ℂ)*((Real.log eps:ℂ)+L0 i))) *
  (∏ i, Complex.exp ((gamma1:ℂ)*((Real.log eps:ℂ)+L1 i))) *
  (∏ p ∈ innerPairs k, Complex.exp (((2*c:ℝ):ℂ)*((Real.log eps:ℂ)+LP p))) *
  (∏ i ∈ marked, ((eps:ℂ)*z i)⁻¹)*R

/-- The manuscript's baseline exponent k(γ0+γ1)+c*k*(k-1). -/
def innerScaleExponent (k : ℕ) (gamma0 gamma1 c : ℝ) : ℝ :=
  k*(gamma0+gamma1)+c*k*(k-1)

theorem inner_scale_exponent_identity (k : ℕ) (gamma0 gamma1 c : ℝ) :
    (k:ℝ)*gamma0 + (k:ℝ)*gamma1 + (2*c)*(innerPairs k).card =
      innerScaleExponent k gamma0 gamma1 c := by
  rw [inner_pair_exponent]
  unfold innerScaleExponent
  ring

/-- The exact factor in the appendix after dividing each column by its
baseline power of epsilon: epsilon^(k-h').  The identities do not
replace the integral or assume its vanishing. -/
theorem scaled_inner_block_identity (k : ℕ) (eps gamma0 gamma1 c : ℝ)
    (he : 0 < eps)
    (L0 L1 : Fin k → ℂ) (LP : Fin k × Fin k → ℂ)
    (marked : Finset (Fin k)) (z : Fin k → ℂ) (R : ℂ) :
    scaledInnerBlock k eps gamma0 gamma1 c L0 L1 LP marked z R /
      (eps^(innerScaleExponent k gamma0 gamma1 c) : ℝ) =
      ((eps:ℂ)^(k-marked.card))*
        normalizedInnerBlock k gamma0 gamma1 c L0 L1 LP marked z R := by
  have H0 := scaled_log_product (Finset.univ : Finset (Fin k)) eps he
    (fun _ => gamma0) L0
  have H1 := scaled_log_product (Finset.univ : Finset (Fin k)) eps he
    (fun _ => gamma1) L1
  have HP := scaled_log_product (innerPairs k) eps he (fun _ => 2*c) LP
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H0 H1 HP
  rw [mul_comm ((innerPairs k).card:ℝ) (2*c)] at HP
  unfold scaledInnerBlock
  rw [H0,H1,HP,scaled_marked_poles]
  have hbase : (eps^((k:ℝ)*gamma0):ℝ)*(eps^((k:ℝ)*gamma1):ℝ)*
      (eps^((2*c)*(innerPairs k).card):ℝ) = eps^(innerScaleExponent k gamma0 gamma1 c) := by
    rw [← Real.rpow_add he,← Real.rpow_add he,inner_scale_exponent_identity]
  have hbaseC := congrArg Complex.ofReal hbase
  push_cast at hbaseC
  have hpow : (eps:ℂ)^k * ((eps:ℂ)^marked.card)⁻¹ = (eps:ℂ)^(k-marked.card) := by
    have Hle : marked.card ≤ k := by simpa using Finset.card_le_univ marked
    have Hk : k = (k-marked.card)+marked.card := by omega
    calc
      (eps:ℂ)^k * ((eps:ℂ)^marked.card)⁻¹ =
        (eps:ℂ)^((k-marked.card)+marked.card) * ((eps:ℂ)^marked.card)⁻¹ :=
          congrArg (fun j : ℕ => (eps:ℂ)^j * ((eps:ℂ)^marked.card)⁻¹) Hk
      _ = _ := by
        rw [pow_add]
        field_simp [show (eps:ℂ) ≠ 0 by exact_mod_cast he.ne']
  have hE : ((eps^innerScaleExponent k gamma0 gamma1 c:ℝ):ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos he _).ne'
  unfold normalizedInnerBlock
  calc
    _ = ((eps:ℂ)^k*((eps:ℂ)^marked.card)⁻¹) *
      (((eps^((k:ℝ)*gamma0):ℝ):ℂ)*((eps^((k:ℝ)*gamma1):ℝ):ℂ)*
        ((eps^((2*c)*(innerPairs k).card):ℝ):ℂ) /
        ((eps^innerScaleExponent k gamma0 gamma1 c:ℝ):ℂ)) *
      ((∏ i, Complex.exp ((gamma0:ℂ)*L0 i)) *
      (∏ i, Complex.exp ((gamma1:ℂ)*L1 i)) *
      (∏ p ∈ innerPairs k, Complex.exp (((2*c:ℝ):ℂ)*LP p)) *
      (∏ i ∈ marked, (z i)⁻¹)*R) := by ring
    _ = _ := by rw [hpow,hbaseC,div_self hE,mul_one]

/-- Actual marked inner variables are a subset of all variables with
label x1. Hence a row with h<k necessarily has h'<k. -/
theorem inner_marked_count_lt {I : Type*} [DecidableEq I] {n k h : ℕ}
    (label : Fin n → I) (x1 : I) (inner : Finset (Fin n))
    (hrow : (Finset.univ.filter (fun i => label i = x1)).card = h)
    (hh : h < k) :
    (inner.filter (fun i => label i = x1)).card < k := by
  have H : inner.filter (fun i => label i = x1) ⊆
      Finset.univ.filter (fun i => label i = x1) := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  exact (Finset.card_le_card H).trans_lt (hrow ▸ hh)

/-- The extra positive power epsilon^(k-h') kills the chamber integral
under the actual product endpoint estimate, even without pointwise
convergence of the normalized residual. This proves the analytic
vanishing step once the row count gives h'<k. -/
theorem inner_power_chamber_vanish {n k h' : ℕ} (hh : h' < k)
    (gamma : Fin n → ℝ) (hg : ∀ i, 0 < gamma i)
    (chamber : Set (Fin n → ℝ)) (B : ℝ)
    (eps : ℕ → ℝ) (he0 : ∀ m, 0 < eps m) (he1 : ∀ m, eps m ≤ 1)
    (helim : Tendsto eps atTop (𝓝 0))
    (F : ℕ → (Fin n → ℝ) → ℂ)
    (hmeas : ∀ m, AEStronglyMeasurable (F m) ((cubeMeasure n).restrict chamber))
    (hbound : ∀ m, ∀ᵐ t ∂((cubeMeasure n).restrict chamber),
      ‖F m t‖ ≤ B * ∏ i, (t i*(1-t i))^min 0 (gamma i-1)) :
    Tendsto (fun m => ∫ t in chamber, ((eps m:ℂ)^(k-h')) * F m t ∂(cubeMeasure n))
      atTop (𝓝 0) := by
  let mu := (cubeMeasure n).restrict chamber
  let bound (t : Fin n → ℝ) : ℝ := B*∏ i, (t i*(1-t i))^min 0 (gamma i-1)
  have Hbound : Integrable bound mu :=
    (endpoint_product_chamber_integrable gamma hg chamber).const_mul _
  have HFmeas (m : ℕ) : AEStronglyMeasurable
      (fun t => ((eps m:ℂ)^(k-h'))*F m t) mu :=
    aestronglyMeasurable_const.mul (hmeas m)
  have Hmod (m : ℕ) (t : Fin n → ℝ) :
      ‖((eps m:ℂ)^(k-h'))*F m t‖ = (eps m)^(k-h')*‖F m t‖ := by
    rw [norm_mul,norm_pow,Complex.norm_of_nonneg (he0 m).le]
  have HFbound (m : ℕ) : ∀ᵐ t ∂mu, ‖((eps m:ℂ)^(k-h'))*F m t‖ ≤ bound t := by
    filter_upwards [hbound m] with t ht
    rw [Hmod]
    have Hpow : (eps m)^(k-h') ≤ 1 := pow_le_one₀ (he0 m).le (he1 m)
    exact (mul_le_of_le_one_left (norm_nonneg _) Hpow).trans ht
  have Hpowlim : Tendsto (fun m => (eps m)^(k-h')) atTop (𝓝 0) := by
    simpa [zero_pow (show k-h' ≠ 0 by omega)] using helim.pow (k-h')
  have Hall : ∀ᵐ t ∂mu, ∀ m, ‖F m t‖ ≤ bound t := ae_all_iff.2 hbound
  have Hflim : ∀ᵐ t ∂mu, Tendsto (fun m => ((eps m:ℂ)^(k-h'))*F m t) atTop (𝓝 0) := by
    filter_upwards [Hall] with t hh'
    apply squeeze_zero_norm (a:=fun m => (eps m)^(k-h')*bound t)
    · intro m
      rw [Hmod]
      exact mul_le_mul_of_nonneg_left (hh' m) (pow_nonneg (he0 m).le _)
    · simpa using Hpowlim.mul (tendsto_const_nhds (x:=bound t))
  have H := tendsto_integral_of_dominated_convergence (μ:=mu)
    (F:=fun m t => ((eps m:ℂ)^(k-h'))*F m t) (f:=fun _ => (0:ℂ))
    bound HFmeas Hbound HFbound Hflim
  simpa using H

/-- Apply the vanishing theorem to the actual literal scaled block
integral divided by its baseline exponent. The marked set gives h',
and the normalized residual is the exact explicit finite product. -/
theorem scaled_inner_block_chamber_vanish {n k : ℕ}
    (gamma : Fin n → ℝ) (hg : ∀ i, 0 < gamma i)
    (chamber : Set (Fin n → ℝ)) (B : ℝ)
    (gamma0 gamma1 c : ℝ) (marked : Finset (Fin k)) (hm : marked.card < k)
    (eps : ℕ → ℝ) (he0 : ∀ m, 0 < eps m) (he1 : ∀ m, eps m ≤ 1)
    (helim : Tendsto eps atTop (𝓝 0))
    (L0 L1 : ℕ → (Fin n → ℝ) → Fin k → ℂ)
    (LP : ℕ → (Fin n → ℝ) → Fin k × Fin k → ℂ)
    (z : ℕ → (Fin n → ℝ) → Fin k → ℂ)
    (R : ℕ → (Fin n → ℝ) → ℂ)
    (hmeas : ∀ m, AEStronglyMeasurable
      (fun t => normalizedInnerBlock k gamma0 gamma1 c (L0 m t) (L1 m t)
        (LP m t) marked (z m t) (R m t)) ((cubeMeasure n).restrict chamber))
    (hbound : ∀ m, ∀ᵐ t ∂((cubeMeasure n).restrict chamber),
      ‖normalizedInnerBlock k gamma0 gamma1 c (L0 m t) (L1 m t)
        (LP m t) marked (z m t) (R m t)‖ ≤
          B*∏ i, (t i*(1-t i))^min 0 (gamma i-1)) :
    Tendsto (fun m => ∫ t in chamber,
      scaledInnerBlock k (eps m) gamma0 gamma1 c (L0 m t) (L1 m t)
        (LP m t) marked (z m t) (R m t) /
        (eps m^(innerScaleExponent k gamma0 gamma1 c):ℝ)
      ∂(cubeMeasure n)) atTop (𝓝 0) := by
  have H := inner_power_chamber_vanish hm gamma hg chamber B eps he0 he1 helim
    (fun m t => normalizedInnerBlock k gamma0 gamma1 c (L0 m t) (L1 m t)
        (LP m t) marked (z m t) (R m t)) hmeas hbound
  convert H using 1
  funext m
  apply integral_congr_ae
  filter_upwards [] with t
  exact scaled_inner_block_identity k (eps m) gamma0 gamma1 c (he0 m)
    (L0 m t) (L1 m t) (LP m t) marked (z m t) (R m t)

end InnerScaling

section DiagonalCollapse

/-- A concrete local logarithm sheet at nonzero z0, chosen to tend to a
specified logarithm L. The principal log is applied only to the factor
approaching 1. -/
def nearLog (z0 L z : ℂ) : ℂ := L + Complex.log (z/z0)

theorem nearLog_exp {z0 L z : ℂ} (hz0 : z0 ≠ 0) (hz : z ≠ 0)
    (hL : Complex.exp L = z0) : Complex.exp (nearLog z0 L z) = z := by
  rw [nearLog,Complex.exp_add,hL,Complex.exp_log (div_ne_zero hz hz0)]
  field_simp

theorem nearLog_tendsto {z0 L : ℂ} (hz0 : z0 ≠ 0) {f : ℕ → ℂ}
    (h : Tendsto f atTop (𝓝 z0)) :
    Tendsto (fun n => nearLog z0 L (f n)) atTop (𝓝 L) := by
  have H : Tendsto (fun n => f n/z0) atTop (𝓝 (1:ℂ)) := by
    simpa [div_self hz0] using h.div_const z0
  have Hlog := H.clog (by simp [Complex.mem_slitPlane_iff] : (1:ℂ) ∈ Complex.slitPlane)
  simpa [nearLog,Complex.log_one] using (tendsto_const_nhds (x:=L)).add Hlog

/-- The corresponding local real-exponent branch power. -/
def nearPower (gamma : ℝ) (z0 L z : ℂ) : ℂ :=
  Complex.exp ((gamma:ℂ)*nearLog z0 L z)

theorem nearPower_tendsto (gamma : ℝ) {z0 L : ℂ} (hz0 : z0 ≠ 0)
    {f : ℕ → ℂ} (h : Tendsto f atTop (𝓝 z0)) :
    Tendsto (fun n => nearPower gamma z0 L (f n)) atTop
      (𝓝 (Complex.exp ((gamma:ℂ)*L))) :=
  Complex.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x:=(gamma:ℂ))).mul (nearLog_tendsto hz0 h))

theorem collapsing_difference_tendsto (v u : ℂ) (eps : ℕ → ℝ)
    (he : Tendsto eps atTop (𝓝 0)) :
    Tendsto (fun n => v-(eps n:ℂ)*u) atTop (𝓝 v) := by
  have H : Tendsto (fun n => (eps n : ℂ)) atTop (𝓝 (0:ℂ)) := by
    simpa using (Complex.continuous_ofReal.continuousAt (x:=0)).tendsto.comp he
  simpa using (tendsto_const_nhds (x:=v)).sub (H.mul (tendsto_const_nhds (x:=u)))

theorem distant_inner_difference_tendsto (v u : ℂ) (eps : ℕ → ℝ)
    (he : Tendsto eps atTop (𝓝 0)) :
    Tendsto (fun n => (eps n:ℂ)*u-v) atTop (𝓝 (-v)) := by
  have H := (collapsing_difference_tendsto v u eps he).neg
  convert H using 1
  funext n
  ring

/-- Inner variables see each distant puncture as a fixed scalar factor
at minus that puncture. No denominator involving the distant puncture
is present when all k inner labels equal x1 (the diagonal case h=k). -/
def distantInnerFactors {I : Type*} [Fintype I] {k : ℕ}
    (gamma : I → ℝ) (puncture : I → ℂ) (u : Fin k → ℂ)
    (L : Fin k → I → ℂ) (eps : ℝ) : ℂ :=
  ∏ a, ∏ j, nearPower (gamma j) (-puncture j) (L a j) ((eps:ℂ)*u a-puncture j)

theorem distant_inner_factors_tendsto {I : Type*} [Fintype I] {k : ℕ}
    (gamma : I → ℝ) (puncture : I → ℂ) (hz : ∀ j, puncture j ≠ 0)
    (u : Fin k → ℂ) (L : Fin k → I → ℂ) (eps : ℕ → ℝ)
    (he : Tendsto eps atTop (𝓝 0)) :
    Tendsto (fun n => distantInnerFactors gamma puncture u L (eps n)) atTop
      (𝓝 (∏ a, ∏ j, Complex.exp ((gamma j:ℂ)*L a j))) := by
  unfold distantInnerFactors
  apply tendsto_finset_prod
  intro a ha
  apply tendsto_finset_prod
  intro j hj
  exact nearPower_tendsto _ (neg_ne_zero.mpr (hz j))
    (distant_inner_difference_tendsto _ _ eps he)

/-- Logs over the same nonzero point have equal real parts, so the
branch-change factors with real exponents are phases of absolute value one. -/
theorem same_exp_re {L M : ℂ} (h : Complex.exp L = Complex.exp M) : L.re = M.re := by
  apply Real.exp_injective
  simpa only [Complex.norm_exp] using congrArg norm h

theorem log_phase_norm (gamma : ℝ) {L M : ℂ} (h : Complex.exp L = Complex.exp M) :
    ‖Complex.exp ((gamma:ℂ)*(L-M))‖ = 1 := by
  rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.sub_re,same_exp_re h,sub_self,mul_zero,Real.exp_zero]

/-- The exact relative phase when the moving puncture and all k inner
pair differences coalesce at the same outer point. -/
def collapsePhase {k : ℕ} (gamma1 c : ℝ) (L0 L1 : ℂ) (LP : Fin k → ℂ) : ℂ :=
  Complex.exp ((gamma1:ℂ)*(L1-L0)) *
    ∏ i, Complex.exp (((2*c:ℝ):ℂ)*(LP i-L0))

theorem collapsePhase_norm {k : ℕ} (gamma1 c : ℝ) (L0 L1 : ℂ)
    (LP : Fin k → ℂ) (h1 : Complex.exp L1 = Complex.exp L0)
    (hP : ∀ i, Complex.exp (LP i) = Complex.exp L0) :
    ‖collapsePhase gamma1 c L0 L1 LP‖ = 1 := by
  rw [collapsePhase,norm_mul,norm_prod,log_phase_norm _ h1]
  simp_rw [log_phase_norm _ (hP _)]
  simp

/-- Exact outer exponent in the diagonal limit: gamma0+gamma1+2ck.
Different legitimate limiting logarithms contribute just the explicit
unit phase. -/
theorem collapse_outer_factorization {k : ℕ} (gamma0 gamma1 c : ℝ)
    (L0 L1 : ℂ) (LP : Fin k → ℂ) :
    Complex.exp ((gamma0:ℂ)*L0) * Complex.exp ((gamma1:ℂ)*L1) *
      (∏ i, Complex.exp (((2*c:ℝ):ℂ)*LP i)) =
    collapsePhase gamma1 c L0 L1 LP *
      Complex.exp (((gamma0+gamma1+2*c*k:ℝ):ℂ)*L0) := by
  have H1 : Complex.exp ((gamma1:ℂ)*L1) =
      Complex.exp ((gamma1:ℂ)*(L1-L0))*Complex.exp ((gamma1:ℂ)*L0) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have HP (i : Fin k) : Complex.exp (((2*c:ℝ):ℂ)*LP i) =
      Complex.exp (((2*c:ℝ):ℂ)*(LP i-L0))*Complex.exp (((2*c:ℝ):ℂ)*L0) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [H1]
  simp_rw [HP]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← Complex.exp_nat_mul]
  unfold collapsePhase
  calc
    _ = (Complex.exp ((gamma1:ℂ)*(L1-L0)) *
        ∏ i, Complex.exp (((2*c:ℝ):ℂ)*(LP i-L0))) *
      (Complex.exp ((gamma0:ℂ)*L0)*Complex.exp ((gamma1:ℂ)*L0)*
        Complex.exp ((k:ℂ)*(((2*c:ℝ):ℂ)*L0))) := by ring
    _ = _ := by
      rw [← Complex.exp_add,← Complex.exp_add]
      congr 2
      push_cast
      ring

/-- Actual factor at an outer variable v from x0=0, the shrinking x1=εb,
and the k scaled inner variables ε*u_i. -/
def collapsingOuterFactor {k : ℕ} (gamma0 gamma1 c : ℝ)
    (v b : ℂ) (u : Fin k → ℂ) (L0 L1 : ℂ) (LP : Fin k → ℂ) (eps : ℝ) : ℂ :=
  Complex.exp ((gamma0:ℂ)*L0) *
    nearPower gamma1 v L1 (v-(eps:ℂ)*b) *
      (∏ i, nearPower (2*c) v (LP i) (v-(eps:ℂ)*u i))

/-- Pointwise convergence of the actual outer factor to the reduced
system's common-endpoint exponent, times the precise branch phase. -/
theorem collapsing_outer_factor_tendsto {k : ℕ} (gamma0 gamma1 c : ℝ)
    (v b : ℂ) (hv : v ≠ 0) (u : Fin k → ℂ)
    (L0 L1 : ℂ) (LP : Fin k → ℂ) (eps : ℕ → ℝ)
    (he : Tendsto eps atTop (𝓝 0)) :
    Tendsto (fun n => collapsingOuterFactor gamma0 gamma1 c v b u L0 L1 LP (eps n))
      atTop (𝓝 (collapsePhase gamma1 c L0 L1 LP *
        Complex.exp (((gamma0+gamma1+2*c*k:ℝ):ℂ)*L0))) := by
  have H1 := nearPower_tendsto gamma1 (L:=L1) hv
    (collapsing_difference_tendsto v b eps he)
  have HP : Tendsto (fun n => ∏ i, nearPower (2*c) v (LP i) (v-(eps n:ℂ)*u i))
      atTop (𝓝 (∏ i, Complex.exp (((2*c:ℝ):ℂ)*LP i))) := by
    apply tendsto_finset_prod
    intro i hi
    exact nearPower_tendsto (2*c) hv (collapsing_difference_tendsto v (u i) eps he)
  rw [← collapse_outer_factorization]
  exact ((tendsto_const_nhds (x:=Complex.exp ((gamma0:ℂ)*L0))).mul H1).mul HP

/-- Several outer variables simultaneously acquire the new exponent.
The phase factor is a product of unit phases determined only by
puncture and pair logarithms, not by the row label assignments. -/
theorem all_collapsing_outer_factors_tendsto {k m : ℕ}
    (gamma0 gamma1 c : ℝ) (v : Fin m → ℂ) (hv : ∀ j, v j ≠ 0)
    (b : ℂ) (u : Fin k → ℂ)
    (L0 L1 : Fin m → ℂ) (LP : Fin m → Fin k → ℂ)
    (eps : ℕ → ℝ) (he : Tendsto eps atTop (𝓝 0)) :
    Tendsto (fun n => ∏ j, collapsingOuterFactor gamma0 gamma1 c
        (v j) b u (L0 j) (L1 j) (LP j) (eps n))
      atTop (𝓝 ((∏ j, collapsePhase gamma1 c (L0 j) (L1 j) (LP j)) *
        ∏ j, Complex.exp (((gamma0+gamma1+2*c*k:ℝ):ℂ)*L0 j))) := by
  rw [← Finset.prod_mul_distrib]
  apply tendsto_finset_prod
  intro j hj
  exact collapsing_outer_factor_tendsto gamma0 gamma1 c (v j) b (hv j) u
    (L0 j) (L1 j) (LP j) eps he

/-- With fixed branch logs the diagonal limit is the product of the
inner block, the distant-puncture factor, and the outer kernel with
increased common-endpoint exponent. rowOther only collects unaffected
outer rational factors/weights, so the phase does not involve that row. -/
theorem diagonal_limit_pointwise {I : Type*} [Fintype I] {k m : ℕ}
    (gamma0 gamma1 c : ℝ) (b : ℂ) (u : Fin k → ℂ)
    (gamma : I → ℝ) (far : I → ℂ) (hfar : ∀ j, far j ≠ 0)
    (LF : Fin k → I → ℂ) (v : Fin m → ℂ) (hv : ∀ j, v j ≠ 0)
    (L0 L1 : Fin m → ℂ) (LP : Fin m → Fin k → ℂ)
    (eps : ℕ → ℝ) (he : Tendsto eps atTop (𝓝 0))
    (inner rowOther : ℂ) :
    Tendsto (fun n => inner*distantInnerFactors gamma far u LF (eps n)*
      (∏ j, collapsingOuterFactor gamma0 gamma1 c
        (v j) b u (L0 j) (L1 j) (LP j) (eps n))*rowOther)
      atTop (𝓝 (inner*(∏ a, ∏ j, Complex.exp ((gamma j:ℂ)*LF a j))*
        (∏ j, collapsePhase gamma1 c (L0 j) (L1 j) (LP j))*
        ((∏ j, Complex.exp (((gamma0+gamma1+2*c*k:ℝ):ℂ)*L0 j))*rowOther))) := by
  have HF := distant_inner_factors_tendsto gamma far hfar u LF eps he
  have HO := all_collapsing_outer_factors_tendsto gamma0 gamma1 c v hv b u
    L0 L1 LP eps he
  have H := ((tendsto_const_nhds (x:=inner)).mul HF).mul HO
  have HH := H.mul (tendsto_const_nhds (x:=rowOther))
  convert HH using 1
  ring

end DiagonalCollapse


section ChamberSeparation

/-- On a convex parameter chamber two legitimate continuous log sheets
differ by a constant integral period, not a phase depending on the
integration variables. We restrict the already verified lift-uniqueness
argument to an actual straight path between any two chamber points. -/
theorem log_branch_difference_convex {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] {S : Set E} (hS : Convex ℝ S)
    (L M : E → ℂ) (hL : ContinuousOn L S) (hM : ContinuousOn M S)
    (he : ∀ t ∈ S, Complex.exp (L t) = Complex.exp (M t))
    {u v : E} (hu : u ∈ S) (hv : v ∈ S) :
    L u-M u = L v-M v := by
  let path (s : ℝ) : E := (1-s) • u + s • v
  have hcont : Continuous path :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hmap : MapsTo path (Icc (0:ℝ) 1) S := by
    intro s hs
    exact hS hu hv (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have H := logarithm_lift_difference_const (fun s => L (path s))
    (fun s => M (path s)) (hL.comp hcont.continuousOn hmap)
    (hM.comp hcont.continuousOn hmap)
    (fun s hs => he _ (hmap hs))
    (show (0:ℝ) ∈ Icc 0 1 by norm_num) (show (1:ℝ) ∈ Icc 0 1 by norm_num)
  simpa [path] using H

/-- A general chamber of unit parameters with prescribed strict order
relations. Taking ord i j for "same arc and earlier" gives exactly the
product of ordered simplices used in the appendix. -/
def unitChamber {n : ℕ} (ord : Fin n → Fin n → Prop) : Set (Fin n → ℝ) :=
  {t | (∀ i, t i ∈ Ioo (0:ℝ) 1) ∧ ∀ i j, ord i j → t i < t j}

theorem strict_positive_combo {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b=1) (hx : 0<x) (hy : 0<y) : 0 < a*x+b*y := by
  by_cases h : a=0
  · subst a
    simp only [zero_mul,zero_add] at *
    rw [hab]
    simpa using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm h)) hx)
      (mul_nonneg hb hy.le)

/-- Product simplex chambers and the chambers produced by shuffles are
convex (hence the preceding branch constancy applies on them). -/
theorem unitChamber_convex {n : ℕ} (ord : Fin n → Fin n → Prop) :
    Convex ℝ (unitChamber ord) := by
  intro u hu v hv a b ha hb hab
  constructor
  · intro i
    have h1 := hu.1 i
    have h2 := hv.1 i
    change a*u i + b*v i ∈ Ioo (0:ℝ) 1
    constructor
    · exact strict_positive_combo ha hb hab h1.1 h2.1
    · have H := strict_positive_combo ha hb hab
        (sub_pos.mpr h1.2) (sub_pos.mpr h2.2)
      nlinarith
  · intro i j hij
    change a*u i+b*v i < a*u j+b*v j
    have H := strict_positive_combo ha hb hab
      (sub_pos.mpr (hu.2 i j hij)) (sub_pos.mpr (hv.2 i j hij))
    nlinarith

/-- The exact collapse phase is constant over a chamber whenever the
limiting log sheets are continuous there and exponentiate to the same
outer variables.  All log sheets/exponents are independent of the row's
rational-factor labels. -/
theorem collapsePhase_constant_on_chamber {n k : ℕ}
    (ord : Fin n → Fin n → Prop) (gamma1 c : ℝ)
    (L0 L1 : (Fin n → ℝ) → ℂ) (LP : Fin k → (Fin n → ℝ) → ℂ)
    (h0 : ContinuousOn L0 (unitChamber ord))
    (h1 : ContinuousOn L1 (unitChamber ord))
    (hP : ∀ i, ContinuousOn (LP i) (unitChamber ord))
    (he1 : ∀ t ∈ unitChamber ord, Complex.exp (L1 t) = Complex.exp (L0 t))
    (heP : ∀ i t, t ∈ unitChamber ord → Complex.exp (LP i t) = Complex.exp (L0 t))
    {u v : Fin n → ℝ} (hu : u ∈ unitChamber ord) (hv : v ∈ unitChamber ord) :
    collapsePhase gamma1 c (L0 u) (L1 u) (fun i => LP i u) =
      collapsePhase gamma1 c (L0 v) (L1 v) (fun i => LP i v) := by
  have E1 := log_branch_difference_convex (unitChamber_convex ord)
    L1 L0 h1 h0 he1 hu hv
  have EP (i : Fin k) := log_branch_difference_convex (unitChamber_convex ord)
    (LP i) L0 (hP i) h0 (heP i) hu hv
  unfold collapsePhase
  rw [E1]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [EP]

/-- Actual Fubini separation of a product of an inner and an outer
chamber integral once the diagonal limit factors through them. -/
theorem separated_chamber_integral {k m : ℕ}
    (innerCh : Set (Fin k → ℝ)) (outerCh : Set (Fin m → ℝ))
    (C : ℂ) (inner : (Fin k → ℝ) → ℂ) (outer : (Fin m → ℝ) → ℂ) :
    (∫ xy : (Fin k → ℝ) × (Fin m → ℝ), C*inner xy.1*outer xy.2
      ∂(((cubeMeasure k).restrict innerCh).prod ((cubeMeasure m).restrict outerCh))) =
    C*(∫ x in innerCh, inner x ∂(cubeMeasure k))*
      (∫ y in outerCh, outer y ∂(cubeMeasure m)) := by
  haveI : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) 1)) := ⟨by simp⟩
  haveI : IsFiniteMeasure (cubeMeasure k) := by unfold cubeMeasure; infer_instance
  haveI : IsFiniteMeasure (cubeMeasure m) := by unfold cubeMeasure; infer_instance
  rw [integral_prod_mul (fun x => C*inner x) outer,integral_const_mul]

/-- Finite diagonal-block integral convergence followed by Fubini.
The dominating function is the explicit product of endpoint majorants
on the two chambers; the pointwise limit is the factored kernel. -/
theorem diagonal_separated_integral_limit {k m : ℕ}
    (gammaI : Fin k → ℝ) (gammaO : Fin m → ℝ)
    (hgI : ∀ i, 0 < gammaI i) (hgO : ∀ i, 0 < gammaO i)
    (innerCh : Set (Fin k → ℝ)) (outerCh : Set (Fin m → ℝ))
    (C : ℂ) (B : ℝ)
    (inner : (Fin k → ℝ) → ℂ) (outer : (Fin m → ℝ) → ℂ)
    (F : ℕ → ((Fin k → ℝ) × (Fin m → ℝ)) → ℂ)
    (hmeas : ∀ n, AEStronglyMeasurable (F n)
      (((cubeMeasure k).restrict innerCh).prod ((cubeMeasure m).restrict outerCh)))
    (hbound : ∀ n, ∀ᵐ xy ∂(((cubeMeasure k).restrict innerCh).prod ((cubeMeasure m).restrict outerCh)),
      ‖F n xy‖ ≤ B*(∏ i, (xy.1 i*(1-xy.1 i))^min 0 (gammaI i-1))*
        (∏ j, (xy.2 j*(1-xy.2 j))^min 0 (gammaO j-1)))
    (hlim : ∀ᵐ xy ∂(((cubeMeasure k).restrict innerCh).prod ((cubeMeasure m).restrict outerCh)),
      Tendsto (fun n => F n xy) atTop (𝓝 (C*inner xy.1*outer xy.2))) :
    Tendsto (fun n => ∫ xy, F n xy
      ∂(((cubeMeasure k).restrict innerCh).prod ((cubeMeasure m).restrict outerCh)))
      atTop (𝓝 (C*(∫ x in innerCh, inner x ∂(cubeMeasure k))*
        (∫ y in outerCh, outer y ∂(cubeMeasure m)))) := by
  let mu := ((cubeMeasure k).restrict innerCh).prod ((cubeMeasure m).restrict outerCh)
  let bnd (xy : (Fin k → ℝ) × (Fin m → ℝ)) : ℝ :=
    B*(∏ i, (xy.1 i*(1-xy.1 i))^min 0 (gammaI i-1))*
      (∏ j, (xy.2 j*(1-xy.2 j))^min 0 (gammaO j-1))
  have HI := (endpoint_product_chamber_integrable gammaI hgI innerCh).const_mul B
  have HO := endpoint_product_chamber_integrable gammaO hgO outerCh
  have HB : Integrable bnd mu := Integrable.mul_prod HI HO
  have H := tendsto_integral_of_dominated_convergence (μ:=mu)
    (F:=F) (f:=fun xy => C*inner xy.1*outer xy.2)
    bnd hmeas HB hbound hlim
  exact (separated_chamber_integral innerCh outerCh C inner outer) ▸ H

end ChamberSeparation

end AVCheck.ActualContourTransport
