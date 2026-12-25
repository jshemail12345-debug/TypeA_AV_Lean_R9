import AVCheck.ActualHorizontalTransport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Actual adjacent braid contour motion

We use real-coordinate rays, exactly as in the Appendix: the two adjacent
ray slopes are 0 and b>0. The new lower ray travels along the five literal
pieces (lower pass, right semicircle, upper return, connector, B-tail).
The ordered family of rays is first shortened, then rotated by slope
interpolation, and finally extended one piece at a time. All geometric
claims below are about these paths, not abstract assumed braid relations.
-/
noncomputable section
open Complex Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AVCheck.ActualMovingContour
open AVCheck.ActualContourTransport
open AVCheck.ActualHorizontalTransport
open AVCheck.ActualPeriods
set_option maxHeartbeats 1000000

def ray (m r : ℝ) : ℂ := (r : ℂ)*(1+(m:ℂ)*Complex.I)

@[simp] theorem ray_re (m r : ℝ) : (ray m r).re = r := by simp [ray,Complex.mul_re,Complex.add_re]
@[simp] theorem ray_im (m r : ℝ) : (ray m r).im = m*r := by
  simp [ray,Complex.mul_im,Complex.add_im,Complex.mul_re]; ring
@[simp] theorem ray_zero (m : ℝ) : ray m 0 = 0 := by simp [ray]
theorem ray_injective (m : ℝ) : Function.Injective (ray m) := by
  intro r s h
  simpa using congrArg Complex.re h

theorem ray_nonzero {m r : ℝ} (hr : 0<r) : ray m r ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this; linarith

theorem distinct_ray_disjoint {m l r s : ℝ} (h : m ≠ l) (hr : 0<r) :
    ray m r ≠ ray l s := by
  intro E
  have E1 := congrArg Complex.re E
  have E2 := congrArg Complex.im E
  simp at E1 E2
  subst s
  exact h (mul_right_cancel₀ hr.ne' E2)

/-- Real-coordinate lengths and slopes of the actual exchanged path. The
connector coordinate r may be chosen equal to ε as in the manuscript. -/
structure ExchangeParams where
  x : ℝ
  r : ℝ
  eps : ℝ
  b : ℝ
  R : ℝ
  r_pos : 0 < r
  r_lt_x : r < x
  r_lt_R : r < R
  eps_pos : 0 < eps
  eps_lt_b : eps < b

namespace ExchangeParams
variable (p : ExchangeParams)
theorem x_pos : 0<p.x := p.r_pos.trans p.r_lt_x
theorem b_pos : 0<p.b := p.eps_pos.trans p.eps_lt_b
theorem R_pos : 0<p.R := p.r_pos.trans p.r_lt_R

def loop : LoopParams := ⟨p.r,p.x,p.eps,p.r_pos,p.r_lt_x,p.eps_pos⟩

inductive Piece where
  | low | circ | up | connect | tail
  deriving DecidableEq, Fintype

def lower (u : ℝ) : ℂ := ray (-p.eps) (p.x*u)
def circle (u : ℝ) : ℂ := p.loop.arc u
def upper (u : ℝ) : ℂ := ray p.eps (LoopParams.coord p.x p.r u)
def connector (u : ℝ) : ℂ :=
  (p.r:ℂ) + ((p.r*LoopParams.coord p.eps p.b u:ℝ):ℂ)*Complex.I
def tail (u : ℝ) : ℂ := ray p.b (LoopParams.coord p.r p.R u)

def piece : Piece → ℝ → ℂ
  | .low => p.lower
  | .circ => p.circle
  | .up => p.upper
  | .connect => p.connector
  | .tail => p.tail

@[simp] theorem lower_re (u : ℝ) : (p.lower u).re = p.x*u := by simp [lower]
@[simp] theorem lower_im (u : ℝ) : (p.lower u).im = -p.eps*(p.x*u) := by simp [lower]
@[simp] theorem upper_re (u : ℝ) : (p.upper u).re = LoopParams.coord p.x p.r u := by simp [upper]
@[simp] theorem upper_im (u : ℝ) : (p.upper u).im = p.eps*LoopParams.coord p.x p.r u := by simp [upper]
@[simp] theorem connector_re (u : ℝ) : (p.connector u).re = p.r := by simp [connector,Complex.add_re,Complex.mul_re]
@[simp] theorem connector_im (u : ℝ) : (p.connector u).im = p.r*LoopParams.coord p.eps p.b u := by
  simp [connector,Complex.add_im,Complex.mul_im]
@[simp] theorem tail_re (u : ℝ) : (p.tail u).re = LoopParams.coord p.r p.R u := by simp [tail]
@[simp] theorem tail_im (u : ℝ) : (p.tail u).im = p.b*LoopParams.coord p.r p.R u := by simp [tail]

@[simp] theorem lower_zero : p.lower 0 = 0 := by simp [lower]
theorem lower_one_circle_zero : p.lower 1 = p.circle 0 := by
  rw [lower,mul_one,circle,LoopParams.arc_zero]
  simp [ray,loop,LoopParams.radius]
  ring
theorem circle_one_upper_zero : p.circle 1 = p.upper 0 := by
  rw [circle,LoopParams.arc_one,upper,LoopParams.coord_zero]
  simp [ray,loop,LoopParams.radius]
  ring
theorem upper_one_connector_zero : p.upper 1 = p.connector 0 := by
  rw [upper,LoopParams.coord_one,connector,LoopParams.coord_zero]
  simp [ray]
  ring
theorem connector_one_tail_zero : p.connector 1 = p.tail 0 := by
  rw [connector,LoopParams.coord_one,tail,LoopParams.coord_zero]
  simp [ray]
  ring
@[simp] theorem tail_one : p.tail 1 = ray p.b p.R := by simp [tail,LoopParams.coord_one]

theorem continuous_ray (m : ℝ) : Continuous (ray m) := by unfold ray; continuity
theorem continuous_piece (j : Piece) : Continuous (p.piece j) := by
  cases j
  · exact (continuous_ray _).comp (continuous_const.mul continuous_id)
  · exact p.loop.continuous_arc
  · exact (continuous_ray _).comp (LoopParams.continuous_coord _ _)
  · change Continuous p.connector; unfold connector LoopParams.coord; continuity
  · exact (continuous_ray _).comp (LoopParams.continuous_coord _ _)

/-- Strictness in the interior of a nonconstant oriented straight segment. -/
theorem coord_open {a b u : ℝ} (hab : a<b) (hu : u∈Ioo (0:ℝ) 1) :
    LoopParams.coord a b u ∈ Ioo a b := by
  constructor
  · unfold LoopParams.coord
    nlinarith [mul_pos hu.1 (sub_pos.mpr hab)]
  · unfold LoopParams.coord
    nlinarith [mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr hab)]

theorem coord_open_reverse {a b u : ℝ} (hab : a<b) (hu : u∈Ioo (0:ℝ) 1) :
    LoopParams.coord b a u ∈ Ioo a b := by
  have H := coord_open hab (u:=1-u) (by constructor <;> linarith [hu.1,hu.2])
  have E : LoopParams.coord a b (1-u) = LoopParams.coord b a u := by unfold LoopParams.coord; ring
  rwa [E] at H

theorem coord_injective {a b : ℝ} (h : a≠b) :
    Function.Injective (LoopParams.coord a b) := by
  intro u v H
  have E : (b-a)*(u-v)=0 := by unfold LoopParams.coord at H; linarith [H]
  rcases mul_eq_zero.mp E with E|E
  · exact (h (sub_eq_zero.mp E).symm).elim
  · exact sub_eq_zero.mp E

/-- Coordinate expressions for the actual right semicircle. -/
theorem circle_re (u : ℝ) :
    (p.circle u).re = p.x + p.eps*p.x*Real.cos (LoopParams.angle u) := by
  simp [circle,LoopParams.arc,loop,LoopParams.radius,Complex.exp_re,Complex.mul_re,
    Complex.mul_im,Complex.add_re]
theorem circle_im (u : ℝ) :
    (p.circle u).im = p.eps*p.x*Real.sin (LoopParams.angle u) := by
  simp [circle,LoopParams.arc,loop,LoopParams.radius,Complex.exp_im,Complex.mul_re,
    Complex.mul_im,Complex.add_im]

theorem circle_re_ge {u : ℝ} (hu : u∈Icc (0:ℝ) 1) : p.x ≤ (p.circle u).re := by
  have H := p.loop.arc_difference_re_nonneg hu
  simpa [circle,loop,Complex.sub_re] using H

theorem circle_re_gt {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) : p.x < (p.circle u).re := by
  rw [p.circle_re]
  have H : LoopParams.angle u ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := by
    constructor <;> unfold LoopParams.angle <;>
      nlinarith [mul_pos Real.pi_pos hu.1,mul_pos Real.pi_pos (sub_pos.mpr hu.2)]
  have Hc := Real.cos_pos_of_mem_Ioo H
  exact lt_add_of_pos_right _ (mul_pos (mul_pos p.eps_pos p.x_pos) Hc)

theorem circle_im_bounds (u : ℝ) :
    -(p.eps*p.x) ≤ (p.circle u).im ∧ (p.circle u).im ≤ p.eps*p.x := by
  rw [p.circle_im]
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_sin (LoopParams.angle u)) (mul_nonneg p.eps_pos.le p.x_pos.le)],
    by nlinarith [mul_le_mul_of_nonneg_left (Real.sin_le_one (LoopParams.angle u)) (mul_nonneg p.eps_pos.le p.x_pos.le)]⟩

theorem circle_injective : Set.InjOn p.circle (Icc (0:ℝ) 1) := by
  intro u hu v hv H
  have E := congrArg Complex.im H
  rw [p.circle_im,p.circle_im] at E
  have E' := mul_left_cancel₀ (mul_pos p.eps_pos p.x_pos).ne' E
  have E'' := Real.strictMonoOn_sin.injOn (LoopParams.angle_in_halfcircle hu)
    (LoopParams.angle_in_halfcircle hv) E'
  unfold LoopParams.angle at E''
  nlinarith [Real.pi_pos]

theorem piece_injective (j : Piece) : Set.InjOn (p.piece j) (Icc (0:ℝ) 1) := by
  intro u hu v hv H
  cases j
  · have E := congrArg Complex.re H
    change (p.lower u).re=(p.lower v).re at E
    simp only [p.lower_re] at E
    exact mul_left_cancel₀ p.x_pos.ne' E
  · exact p.circle_injective hu hv H
  · have E := congrArg Complex.re H
    change (p.upper u).re=(p.upper v).re at E
    simp only [p.upper_re] at E
    exact coord_injective p.r_lt_x.ne' E
  · have E := congrArg Complex.im H
    change (p.connector u).im=(p.connector v).im at E
    simp only [p.connector_im] at E
    exact coord_injective p.eps_lt_b.ne (mul_left_cancel₀ p.r_pos.ne' E)
  · have E := congrArg Complex.re H
    change (p.tail u).re=(p.tail v).re at E
    simp only [p.tail_re] at E
    exact coord_injective p.r_lt_R.ne E

/-- Distinct ray arcs remain in a narrow slope wedge. This controls every
other original ray simultaneously, including during partial extension. -/
theorem piece_wedge (j : Piece) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    0 ≤ (p.piece j u).re ∧
    -p.eps*(p.piece j u).re ≤ (p.piece j u).im ∧
    (p.piece j u).im ≤ p.b*(p.piece j u).re := by
  cases j
  · simp only [piece,p.lower_re,p.lower_im,le_refl,true_and]
    have H := mul_nonneg p.x_pos.le hu.1
    exact ⟨H,mul_le_mul_of_nonneg_right (by linarith [p.eps_pos,p.b_pos]) H⟩
  · have H := p.circle_im_bounds u
    have Hre := p.circle_re_ge hu
    change 0 ≤ (p.circle u).re ∧ -p.eps*(p.circle u).re ≤ (p.circle u).im ∧
      (p.circle u).im ≤ p.b*(p.circle u).re
    refine ⟨p.x_pos.le.trans Hre,?_,?_⟩
    · exact (by nlinarith [mul_le_mul_of_nonneg_left Hre p.eps_pos.le] : (-p.eps)*(p.circle u).re ≤ -(p.eps*p.x)).trans H.1
    · exact H.2.trans (by nlinarith [mul_le_mul_of_nonneg_left Hre p.eps_pos.le,
        mul_le_mul_of_nonneg_right p.eps_lt_b.le (p.x_pos.le.trans Hre)])
  · simp only [piece,p.upper_re,p.upper_im]
    have H := LoopParams.coord_between_reverse p.r_lt_x.le hu
    have HP := p.r_pos.le.trans H.1
    exact ⟨HP,mul_le_mul_of_nonneg_right (by linarith [p.eps_pos]) HP,
      mul_le_mul_of_nonneg_right p.eps_lt_b.le HP⟩
  · simp only [piece,p.connector_re,p.connector_im]
    have H := LoopParams.coord_between p.eps_lt_b.le hu
    refine ⟨p.r_pos.le,?_,?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left H.1 p.r_pos.le,mul_pos p.eps_pos p.r_pos]
    · nlinarith [mul_le_mul_of_nonneg_left H.2 p.r_pos.le]
  · simp only [piece,p.tail_re,p.tail_im,le_refl,and_true]
    have H := LoopParams.coord_between p.r_lt_R.le hu
    have HP := p.r_pos.le.trans H.1
    exact ⟨HP,mul_le_mul_of_nonneg_right (by linarith [p.eps_pos,p.b_pos]) HP⟩

theorem other_ray_disjoint (j : Piece) {u m q : ℝ} (hu : u∈Icc (0:ℝ) 1)
    (hq : 0<q) (hm : m < -p.eps ∨ p.b < m) :
    p.piece j u ≠ ray m q := by
  intro E
  obtain ⟨h0,h1,h2⟩ := p.piece_wedge j hu
  rw [E,ray_re,ray_im] at h1 h2
  rcases hm with hm|hm
  · exact (not_lt_of_ge h1) (mul_lt_mul_of_pos_right hm hq)
  · exact (not_lt_of_ge h2) (mul_lt_mul_of_pos_right hm hq)

/-- The second exchanged path is the original horizontal ray A, with its
true endpoint x. It is disjoint from every point of Lε except the common
endpoint, as the semicircle passes strictly to the right of x. -/
theorem horizontal_ray_disjoint (j : Piece) {u q : ℝ} (hu : u∈Icc (0:ℝ) 1)
    (hq : q∈Ioc (0:ℝ) p.x) : p.piece j u ≠ ray 0 q := by
  intro E
  have Er := congrArg Complex.re E
  have Ei := congrArg Complex.im E
  cases j
  · simp only [piece,p.lower_re,ray_re] at Er
    simp only [piece,p.lower_im,ray_im,zero_mul] at Ei
    rw [Er] at Ei
    nlinarith [mul_pos p.eps_pos hq.1]
  · change (p.circle u).re = _ at Er
    change (p.circle u).im = _ at Ei
    rw [ray_re] at Er
    rw [ray_im,zero_mul] at Ei
    have Hre := p.circle_re_ge hu
    have P : p.circle u = (p.x:ℂ) := by
      apply Complex.ext
      · simp; linarith [hq.2]
      · simpa using Ei
    have Hnorm := p.loop.arc_difference_norm u
    change ‖p.circle u-(p.x:ℂ)‖ = p.eps*p.x at Hnorm
    rw [P,sub_self,norm_zero] at Hnorm
    linarith [mul_pos p.eps_pos p.x_pos]
  · simp only [piece,p.upper_im,ray_im,zero_mul] at Ei
    have H := LoopParams.coord_between_reverse p.r_lt_x.le hu
    nlinarith [mul_le_mul_of_nonneg_left H.1 p.eps_pos.le,mul_pos p.eps_pos p.r_pos]
  · simp only [piece,p.connector_im,ray_im,zero_mul] at Ei
    have H := LoopParams.coord_between p.eps_lt_b.le hu
    nlinarith [mul_le_mul_of_nonneg_left H.1 p.r_pos.le,mul_pos p.eps_pos p.r_pos]
  · simp only [piece,p.tail_im,ray_im,zero_mul] at Ei
    have H := LoopParams.coord_between p.r_lt_R.le hu
    nlinarith [mul_le_mul_of_nonneg_left H.1 p.b_pos.le,mul_pos p.b_pos p.r_pos]


/-- The five-piece contour has no self-intersection: the only common point
of two different closed pieces is their prescribed joint endpoint. -/
def pieceNumber : Piece → ℕ
  | .low => 0 | .circ => 1 | .up => 2 | .connect => 3 | .tail => 4

theorem pieceNumber_injective : Function.Injective pieceNumber := by
  intro i j h
  cases i <;> cases j <;> simp [pieceNumber] at h <;> rfl

theorem low_re_closed {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    (p.lower u).re ∈ Icc 0 p.x := by
  rw [p.lower_re]
  exact ⟨mul_nonneg p.x_pos.le hu.1,by simpa using mul_le_mul_of_nonneg_left hu.2 p.x_pos.le⟩

theorem upper_re_closed {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    (p.upper u).re ∈ Icc p.r p.x := by
  rw [p.upper_re]; exact LoopParams.coord_between_reverse p.r_lt_x.le hu

theorem tail_re_closed {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    (p.tail u).re ∈ Icc p.r p.R := by
  rw [p.tail_re]; exact LoopParams.coord_between p.r_lt_R.le hu

theorem connector_im_closed {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    (p.connector u).im ∈ Icc (p.r*p.eps) (p.r*p.b) := by
  rw [p.connector_im]
  have H := LoopParams.coord_between p.eps_lt_b.le hu
  exact ⟨mul_le_mul_of_nonneg_left H.1 p.r_pos.le,mul_le_mul_of_nonneg_left H.2 p.r_pos.le⟩

theorem low_circle_joint {u v : ℝ} (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1)
    (he : p.lower u = p.circle v) : u=1 ∧ v=0 := by
  have E := congrArg Complex.re he
  have H := p.circle_re_ge hv
  have Hl := p.low_re_closed hu
  rw [p.lower_re] at E Hl
  have hu1 : u=1 := by
    have he1 : p.x*u=p.x*1 := by nlinarith [Hl.2]
    exact mul_left_cancel₀ p.x_pos.ne' he1
  subst u
  rw [p.lower_one_circle_zero] at he
  exact ⟨rfl,(p.circle_injective (by norm_num) hv he).symm⟩

theorem low_upper_disjoint {u v : ℝ} (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1) :
    p.lower u ≠ p.upper v := by
  intro e
  have E := congrArg Complex.im e
  simp only [p.lower_im,p.upper_im] at E
  have Hl := p.low_re_closed hu
  have Hr := p.upper_re_closed hv
  rw [p.lower_re] at Hl
  rw [p.upper_re] at Hr
  nlinarith [mul_nonneg p.eps_pos.le Hl.1,mul_le_mul_of_nonneg_left Hr.1 p.eps_pos.le,
    mul_pos p.eps_pos p.r_pos]

theorem low_connector_disjoint {u v : ℝ} (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1) :
    p.lower u ≠ p.connector v := by
  intro e
  have E := congrArg Complex.im e
  rw [p.lower_im] at E
  have Hl := p.low_re_closed hu
  rw [p.lower_re] at Hl
  have Hr := p.connector_im_closed hv
  nlinarith [mul_nonneg p.eps_pos.le Hl.1,mul_pos p.r_pos p.eps_pos,Hr.1]

theorem low_tail_disjoint {u v : ℝ} (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1) :
    p.lower u ≠ p.tail v := by
  intro e
  have E := congrArg Complex.im e
  simp only [p.lower_im,p.tail_im] at E
  have Hl := p.low_re_closed hu
  rw [p.lower_re] at Hl
  have Hr := p.tail_re_closed hv
  rw [p.tail_re] at Hr
  nlinarith [mul_nonneg p.eps_pos.le Hl.1,mul_le_mul_of_nonneg_left Hr.1 p.b_pos.le,
    mul_pos p.b_pos p.r_pos]

theorem circle_upper_joint {u v : ℝ} (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1)
    (he : p.circle u = p.upper v) : u=1 ∧ v=0 := by
  have E := congrArg Complex.re he
  have Hc := p.circle_re_ge hu
  have Hr := p.upper_re_closed hv
  rw [p.upper_re] at E Hr
  have Ev : LoopParams.coord p.x p.r v = LoopParams.coord p.x p.r 0 := by
    rw [LoopParams.coord_zero]; linarith [Hr.2]
  have Hv := coord_injective p.r_lt_x.ne' Ev
  subst v
  rw [← p.circle_one_upper_zero] at he
  exact ⟨p.circle_injective hu (by norm_num) he,rfl⟩

theorem circle_connector_disjoint {u v : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    p.circle u ≠ p.connector v := by
  intro e
  have E := congrArg Complex.re e
  rw [p.connector_re] at E
  linarith [p.circle_re_ge hu,p.r_lt_x]

theorem circle_tail_disjoint {u v : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    p.circle u ≠ p.tail v := by
  intro e
  have Er := congrArg Complex.re e
  have Ei := congrArg Complex.im e
  rw [p.tail_re] at Er
  rw [p.tail_im] at Ei
  have Hre := p.circle_re_ge hu
  rw [Er] at Hre
  have Hi := (p.circle_im_bounds u).2
  rw [Ei] at Hi
  nlinarith [mul_le_mul_of_nonneg_left Hre p.b_pos.le,
    mul_pos (sub_pos.mpr p.eps_lt_b) p.x_pos]

theorem upper_connector_joint {u v : ℝ} (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1)
    (he : p.upper u = p.connector v) : u=1 ∧ v=0 := by
  have Er := congrArg Complex.re he
  simp only [p.upper_re,p.connector_re] at Er
  have Eu : LoopParams.coord p.x p.r u = LoopParams.coord p.x p.r 1 := by
    rwa [LoopParams.coord_one]
  have Hu := coord_injective p.r_lt_x.ne' Eu
  subst u
  rw [p.upper_one_connector_zero] at he
  exact ⟨rfl,(p.piece_injective .connect (by norm_num) hv he).symm⟩

theorem upper_tail_disjoint {u v : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    p.upper u ≠ p.tail v := by
  intro e
  have Er := congrArg Complex.re e
  have Ei := congrArg Complex.im e
  simp only [p.upper_re,p.tail_re] at Er
  simp only [p.upper_im,p.tail_im] at Ei
  rw [← Er] at Ei
  have H := p.upper_re_closed hu
  rw [p.upper_re] at H
  have Hpos := p.r_pos.trans_le H.1
  nlinarith [mul_pos (sub_pos.mpr p.eps_lt_b) Hpos]

theorem connector_tail_joint {u v : ℝ} (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1)
    (he : p.connector u = p.tail v) : u=1 ∧ v=0 := by
  have Er := congrArg Complex.re he
  simp only [p.connector_re,p.tail_re] at Er
  have Ev : LoopParams.coord p.r p.R v=LoopParams.coord p.r p.R 0 := by
    rw [LoopParams.coord_zero]; exact Er.symm
  have Hv := coord_injective p.r_lt_R.ne Ev
  subst v
  rw [← p.connector_one_tail_zero] at he
  exact ⟨p.piece_injective .connect hu (by norm_num) he,rfl⟩

/-- Complete pairwise closed-piece intersection classification in traversal
order; no hidden joint or self-crossing exists. -/
theorem ordered_piece_intersection (i j : Piece) {u v : ℝ}
    (hij : pieceNumber i < pieceNumber j) (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1)
    (he : p.piece i u = p.piece j v) :
    pieceNumber i + 1 = pieceNumber j ∧ u=1 ∧ v=0 := by
  cases i <;> cases j <;> simp [pieceNumber] at hij ⊢
  · exact p.low_circle_joint hu hv he
  · exact (p.low_upper_disjoint hu hv he).elim
  · exact (p.low_connector_disjoint hu hv he).elim
  · exact (p.low_tail_disjoint hu hv he).elim
  · exact p.circle_upper_joint hu hv he
  · exact (p.circle_connector_disjoint hu he)
  · exact (p.circle_tail_disjoint hu he)
  · exact p.upper_connector_joint hu hv he
  · exact (p.upper_tail_disjoint hu he)
  · exact p.connector_tail_joint hu hv he

theorem different_piece_interior_disjoint (i j : Piece) (hne : i≠j)
    {u v : ℝ} (hu : u∈Ioo (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1) :
    p.piece i u ≠ p.piece j v := by
  intro E
  have Hne : pieceNumber i ≠ pieceNumber j := fun h => hne (pieceNumber_injective h)
  rcases lt_or_gt_of_ne Hne with h|h
  · have H := p.ordered_piece_intersection i j h ⟨hu.1.le,hu.2.le⟩ hv E
    linarith [H.2.1,hu.2]
  · have H := p.ordered_piece_intersection j i h hv ⟨hu.1.le,hu.2.le⟩ E.symm
    linarith [H.2.2,hu.1]

theorem piece_zero_only_beginning (i : Piece) {u : ℝ} (hu : u∈Icc (0:ℝ) 1)
    (he : p.piece i u=0) : i=.low ∧ u=0 := by
  cases i
  · refine ⟨rfl,?_⟩
    exact p.piece_injective .low hu (by norm_num) (he.trans p.lower_zero.symm)
  · have H := congrArg Complex.re he
    change (p.circle u).re=0 at H
    linarith [p.circle_re_ge hu,p.x_pos]
  · have H := congrArg Complex.re he
    change (p.upper u).re=0 at H
    linarith [(p.upper_re_closed hu).1,p.r_pos]
  · have H := congrArg Complex.re he
    change (p.connector u).re=0 at H
    rw [p.connector_re] at H
    linarith [p.r_pos]
  · have H := congrArg Complex.re he
    change (p.tail u).re=0 at H
    linarith [(p.tail_re_closed hu).1,p.r_pos]

end ExchangeParams

section StraightStages

/-- Simultaneous straight-ray shortening/extension as positive linear
interpolation of real-coordinate lengths. -/
def lengthStage (m L0 L1 τ u : ℝ) := ray m (LoopParams.coord L0 L1 τ*u)

/-- At common positive short length δ, interpolate slopes, keeping their
angular order. This is exactly the second stage of the manuscript. -/
def slopeStage (m0 m1 δ τ u : ℝ) := ray (LoopParams.coord m0 m1 τ) (δ*u)

theorem coord_pos {a b t : ℝ} (ha : 0<a) (hb : 0<b) (ht : t∈Icc (0:ℝ) 1) :
    0 < LoopParams.coord a b t := by
  rcases le_total a b with h|h
  · exact ha.trans_le (LoopParams.coord_between h ht).1
  · exact hb.trans_le (LoopParams.coord_between_reverse h ht).1

theorem coord_strict_order {a b c d t : ℝ} (h0 : a<c) (h1 : b<d)
    (ht : t∈Icc (0:ℝ) 1) :
    LoopParams.coord a b t < LoopParams.coord c d t := by
  have H : LoopParams.coord 0 0 t < LoopParams.coord (c-a) (d-b) t := by
    simpa [LoopParams.coord] using coord_pos (sub_pos.mpr h0) (sub_pos.mpr h1) ht
  unfold LoopParams.coord at H ⊢
  linarith

theorem lengthStage_disjoint {m l L0 L1 M0 M1 τ u v : ℝ}
    (hne : m≠l) (h0 : 0<L0) (h1 : 0<L1) (ht : τ∈Icc (0:ℝ) 1)
    (hu : 0<u) : lengthStage m L0 L1 τ u ≠ lengthStage l M0 M1 τ v :=
  distinct_ray_disjoint hne (mul_pos (coord_pos h0 h1 ht) hu)

theorem slopeStage_disjoint {m0 m1 l0 l1 δ τ u v : ℝ}
    (h0 : m0<l0) (h1 : m1<l1) (hδ : 0<δ) (ht : τ∈Icc (0:ℝ) 1)
    (hu : 0<u) : slopeStage m0 m1 δ τ u ≠ slopeStage l0 l1 δ τ v :=
  distinct_ray_disjoint (coord_strict_order h0 h1 ht).ne (mul_pos hδ hu)

@[simp] theorem lengthStage_start (m L0 L1 u : ℝ) :
    lengthStage m L0 L1 0 u = ray m (L0*u) := by simp [lengthStage,LoopParams.coord_zero]
@[simp] theorem lengthStage_end (m L0 L1 u : ℝ) :
    lengthStage m L0 L1 1 u = ray m (L1*u) := by simp [lengthStage,LoopParams.coord_one]
@[simp] theorem slopeStage_start (m0 m1 δ u : ℝ) :
    slopeStage m0 m1 δ 0 u = ray m0 (δ*u) := by simp [slopeStage,LoopParams.coord_zero]
@[simp] theorem slopeStage_end (m0 m1 δ u : ℝ) :
    slopeStage m0 m1 δ 1 u = ray m1 (δ*u) := by simp [slopeStage,LoopParams.coord_one]

/-- Choose one common positive shortening length smaller than every ray
endpoint and the connector coordinate. -/
theorem exists_common_short_length {J : Type*} [Fintype J]
    (L : J → ℝ) (hL : ∀ j, 0<L j) {r : ℝ} (hr : 0<r) :
    ∃ δ, 0<δ ∧ δ<r ∧ ∀ j, δ<L j := by
  classical
  let S := insert r (Finset.univ.image L)
  let a := S.min' (by simp [S])
  have Ha : a∈S := Finset.min'_mem _ _
  have ha : 0<a := by
    change a∈insert r (Finset.univ.image L) at Ha
    rcases Finset.mem_insert.mp Ha with H|H
    · rwa [H]
    · rcases Finset.mem_image.mp H with ⟨j,_,H⟩
      rw [← H]; exact hL j
  refine ⟨a/2,by linarith,?_,fun j => ?_⟩
  · have H : a≤r := Finset.min'_le _ _ (by simp [S])
    linarith
  · have H : a≤L j := Finset.min'_le _ _ (by simp [S])
    linarith

/-- The original ordered ray slopes can be changed exactly at the two
adjacent labels. The new slopes −ε and 0 are ordered among all other
unchanged slopes by their actual geometric separation. -/
def exchangedSlope {J : Type*} [DecidableEq J] (m : J→ℝ) (i j : J) (eps : ℝ) (k : J) : ℝ :=
  if k=i then -eps else if k=j then 0 else m k

theorem exchangedSlope_order {J : Type*} [LinearOrder J] (m : J→ℝ)
    (i j : J) (hij : i<j) (hadj : ∀ k, ¬(i<k ∧ k<j))
    (hm : StrictMono m) (_hi : m i=0) (hj : 0<m j) (eps : ℝ) (heps : 0<eps)
    (hsep : ∀ k < i, m k < -eps) :
    StrictMono (exchangedSlope m i j eps) := by
  intro a b hab
  by_cases hai : a=i
  · subst a
    by_cases hbj : b=j
    · subst b
      simp [exchangedSlope,hij.ne',heps]
    · have hja : j<b := by
        rcases lt_trichotomy b j with h|h|h
        · exact (hadj b ⟨hab,h⟩).elim
        · exact (hbj h).elim
        · exact h
      have hh := hm hja
      simp [exchangedSlope,hab.ne',hbj]
      linarith
  · by_cases haj : a=j
    · subst a
      have hbi : b≠i := (hij.trans hab).ne'
      have hh := hm hab
      simp [exchangedSlope,hij.ne',hbi,hab.ne']
      linarith
    · by_cases hbi : b=i
      · subst b
        simp [exchangedSlope,hai,haj]
        exact hsep a hab
      · by_cases hbj : b=j
        · subst b
          have h : a < i := by
            rcases lt_trichotomy a i with h|h|h
            · exact h
            · exact (hai h).elim
            · exact (hadj a ⟨h,hab⟩).elim
          have H := hsep a h
          simp [exchangedSlope,hai,haj,hij.ne']
          linarith
        · simpa [exchangedSlope,hai,haj,hbi,hbj] using hm hab

/-- A literal family of moving rays, with ordered labels, stays an
embedded star at every shortening and rotating time. -/
theorem all_rays_lengthStage_disjoint {J : Type*} [LinearOrder J]
    (m L0 L1 : J→ℝ) (hm : StrictMono m) (h0 : ∀ j, 0<L0 j) (h1 : ∀ j, 0<L1 j)
    {i j : J} (hij : i≠j) {τ u v : ℝ} (ht : τ∈Icc (0:ℝ) 1) (hu : 0<u) :
    lengthStage (m i) (L0 i) (L1 i) τ u ≠ lengthStage (m j) (L0 j) (L1 j) τ v :=
  lengthStage_disjoint (hm.injective.ne hij) (h0 i) (h1 i) ht hu

theorem all_rays_slopeStage_disjoint {J : Type*} [LinearOrder J]
    (m0 m1 : J→ℝ) (h0 : StrictMono m0) (h1 : StrictMono m1)
    {δ τ u v : ℝ} (hδ : 0<δ) (ht : τ∈Icc (0:ℝ) 1) (hu : 0<u)
    {i j : J} (hij : i≠j) :
    slopeStage (m0 i) (m1 i) δ τ u ≠ slopeStage (m0 j) (m1 j) δ τ v := by
  apply distinct_ray_disjoint _ (mul_pos hδ hu)
  rcases lt_or_gt_of_ne hij with h|h
  · exact (coord_strict_order (h0 h) (h1 h) ht).ne
  · exact (coord_strict_order (h0 h) (h1 h) ht).ne'

end StraightStages

section SmoothPieces
namespace ExchangeParams
variable (p : ExchangeParams)

def circleK : ℂ := (Real.pi:ℂ)*Complex.I

def tangent (j : Piece) (u : ℝ) : ℂ :=
  match j with
  | .low => ray (-p.eps) p.x
  | .circ => (p.eps*p.x:ℝ)*(Complex.exp ((LoopParams.angle u:ℂ)*Complex.I))*circleK
  | .up => ray p.eps (p.r-p.x)
  | .connect => (p.r*(p.b-p.eps):ℝ)*Complex.I
  | .tail => ray p.b (p.R-p.r)

def acceleration (j : Piece) (u : ℝ) : ℂ :=
  if j=.circ then p.tangent j u *circleK else 0

theorem hasDerivAt_ofReal (u : ℝ) : HasDerivAt (fun a : ℝ => (a:ℂ)) 1 u := by
  simpa using (Complex.ofRealCLM.hasDerivAt (x:=u))

theorem hasDerivAt_coord (a b u : ℝ) :
    HasDerivAt (LoopParams.coord a b) (b-a) u := by
  have H := (((hasDerivAt_id' u).const_mul (b-a)).const_add a)
  have E : LoopParams.coord a b = (fun x => a + (b-a)*x) := by
    funext x; unfold LoopParams.coord; ring
  rw [E]
  simpa using H

theorem hasDerivAt_ray_coord (m a b u : ℝ) :
    HasDerivAt (fun s => ray m (LoopParams.coord a b s)) (ray m (b-a)) u := by
  have H := ((hasDerivAt_coord a b u).ofReal_comp).mul_const (1+(m:ℂ)*Complex.I)
  exact H

theorem circleExp_derivative (u : ℝ) :
    HasDerivAt (fun v => Complex.exp ((LoopParams.angle v:ℂ)*Complex.I))
      (Complex.exp ((LoopParams.angle u:ℂ)*Complex.I)*circleK) u := by
  have Hangle : HasDerivAt LoopParams.angle Real.pi u := by
    change HasDerivAt (fun v => Real.pi*(v-1/2)) Real.pi u
    simpa using ((hasDerivAt_id' u).sub_const (1/2:ℝ)).const_mul Real.pi
  have H := Hangle.ofReal_comp.mul_const Complex.I
  have G := (Complex.hasDerivAt_exp ((LoopParams.angle u:ℂ)*Complex.I)).hasFDerivAt.restrictScalars ℝ
  simpa [Function.comp_def,circleK,mul_comm] using G.comp_hasDerivAt u H

theorem piece_hasDerivAt (j : Piece) (u : ℝ) :
    HasDerivAt (p.piece j) (p.tangent j u) u := by
  cases j
  · have H : HasDerivAt (fun v => p.x*v) p.x u := by
      simpa using (hasDerivAt_id' u).const_mul p.x
    exact H.ofReal_comp.mul_const (1+((-p.eps:ℝ):ℂ)*Complex.I)
  · have H := ((circleExp_derivative u).const_mul ((p.eps*p.x:ℝ):ℂ)).const_add (p.x:ℂ)
    convert H using 1 <;> simp [piece,circle,LoopParams.arc,loop,LoopParams.radius,tangent,mul_assoc]
  · exact hasDerivAt_ray_coord p.eps p.x p.r u
  · have H := (hasDerivAt_coord p.eps p.b u).const_mul p.r
    exact (H.ofReal_comp.mul_const Complex.I).const_add (p.r:ℂ)
  · exact hasDerivAt_ray_coord p.b p.r p.R u

theorem tangent_hasDerivAt (j : Piece) (u : ℝ) :
    HasDerivAt (p.tangent j) (p.acceleration j u) u := by
  cases j
  · exact hasDerivAt_const u (ray (-p.eps) p.x)
  · have H := ((circleExp_derivative u).const_mul ((p.eps*p.x:ℝ):ℂ)).mul_const circleK
    convert H using 1 <;> simp [tangent,acceleration,mul_assoc]
  · exact hasDerivAt_const u (ray p.eps (p.r-p.x))
  · exact hasDerivAt_const u (((p.r*(p.b-p.eps):ℝ):ℂ)*Complex.I)
  · exact hasDerivAt_const u (ray p.b (p.R-p.r))

theorem tangent_continuous (j : Piece) : Continuous (p.tangent j) :=
  continuous_iff_continuousAt.mpr (fun u => (p.tangent_hasDerivAt j u).continuousAt)

theorem tangent_nonzero (j : Piece) (u : ℝ) : p.tangent j u ≠ 0 := by
  cases j
  · exact ray_nonzero p.x_pos
  · exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos p.eps_pos p.x_pos).ne')
      (Complex.exp_ne_zero _)) (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero)
  · intro e
    have H := congrArg Complex.re e
    change (ray p.eps (p.r-p.x)).re=0 at H
    simp at H
    linarith [p.r_lt_x]
  · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos p.r_pos (sub_pos.mpr p.eps_lt_b)).ne') Complex.I_ne_zero
  · exact ray_nonzero (sub_pos.mpr p.r_lt_R)

/-- Smooth extension of one literal piece from its fixed left endpoint;
its speed is zero at the left endpoint, so it matches completed pieces. -/
def grow (j : Piece) (τ u : ℝ) := p.piece j (τ*u)
def growTangent (j : Piece) (τ u : ℝ) := (τ:ℂ)*p.tangent j (τ*u)
def growVelocity (j : Piece) (τ u : ℝ) := (u:ℂ)*p.tangent j (τ*u)
def growMixed (j : Piece) (τ u : ℝ) :=
  p.tangent j (τ*u) + ((τ*u:ℝ):ℂ)*p.acceleration j (τ*u)

theorem grow_hasDerivAt_tau (j : Piece) (τ u : ℝ) :
    HasDerivAt (fun a => p.grow j a u) (p.growVelocity j τ u) τ := by
  have H := (p.piece_hasDerivAt j (τ*u)).scomp τ ((hasDerivAt_id' τ).mul_const u)
  simpa [grow,growVelocity,real_smul] using H

theorem grow_hasDerivAt_u (j : Piece) (τ u : ℝ) :
    HasDerivAt (fun v => p.grow j τ v) (p.growTangent j τ u) u := by
  have H := (p.piece_hasDerivAt j (τ*u)).scomp u ((hasDerivAt_id' u).const_mul τ)
  simpa [grow,growTangent,real_smul] using H

theorem grow_mixed_tau (j : Piece) (τ u : ℝ) :
    HasDerivAt (fun a => p.growTangent j a u) (p.growMixed j τ u) τ := by
  have H := (p.tangent_hasDerivAt j (τ*u)).scomp τ ((hasDerivAt_id' τ).mul_const u)
  have E := (hasDerivAt_ofReal τ).mul H
  convert E using 1 <;> simp [growTangent,growMixed,real_smul,Complex.ofReal_mul] <;> ring

theorem grow_mixed_u (j : Piece) (τ u : ℝ) :
    HasDerivAt (fun v => p.growVelocity j τ v) (p.growMixed j τ u) u := by
  have H := (p.tangent_hasDerivAt j (τ*u)).scomp u ((hasDerivAt_id' u).const_mul τ)
  have E := (hasDerivAt_ofReal u).mul H
  convert E using 1 <;> simp [growVelocity,growMixed,real_smul,Complex.ofReal_mul] <;> ring

@[simp] theorem grow_zero_left (j : Piece) (τ : ℝ) : p.grow j τ 0 = p.piece j 0 := by simp [grow]
@[simp] theorem grow_left_velocity (j : Piece) (τ : ℝ) : p.growVelocity j τ 0 = 0 := by simp [growVelocity]
@[simp] theorem grow_complete (j : Piece) (u : ℝ) : p.grow j 1 u = p.piece j u := by simp [grow]
@[simp] theorem grow_empty (j : Piece) (u : ℝ) : p.grow j 0 u = p.piece j 0 := by simp [grow]

theorem grow_tangent_nonzero (j : Piece) {τ : ℝ} (hτ : 0<τ) (u : ℝ) :
    p.growTangent j τ u ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr hτ.ne') (p.tangent_nonzero j (τ*u))

theorem grow_local_injectivity (j : Piece) {τ : ℝ} (hτ : τ∈Ioc (0:ℝ) 1) :
    Set.InjOn (p.grow j τ) (Icc (0:ℝ) 1) := by
  intro u hu v hv h
  have Ht : ∀ w∈Icc (0:ℝ) 1, τ*w∈Icc (0:ℝ) 1 := by
    intro w hw
    exact ⟨mul_nonneg hτ.1.le hw.1,(by simpa using (mul_le_mul_of_nonneg_left hw.2 hτ.1.le).trans (by simpa using hτ.2))⟩
  exact mul_left_cancel₀ hτ.1.ne' (p.piece_injective j (Ht u hu) (Ht v hv) h)

/-- During extension, the active segment meets the earlier full segment
only when they are consecutive and both at their shared corner. -/
theorem growing_piece_against_completed (i j : Piece) {τ u v : ℝ}
    (hij : pieceNumber i < pieceNumber j) (hτ : τ∈Ioc (0:ℝ) 1)
    (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1)
    (H : p.piece i u=p.grow j τ v) :
    pieceNumber i+1=pieceNumber j ∧ u=1 ∧ v=0 := by
  have Ht : τ*v∈Icc (0:ℝ) 1 := ⟨mul_nonneg hτ.1.le hv.1,(by simpa using (mul_le_mul_of_nonneg_left hv.2 hτ.1.le).trans (by simpa using hτ.2))⟩
  have He := p.ordered_piece_intersection i j hij hu Ht H
  exact ⟨He.1,He.2.1,(mul_eq_zero.mp He.2.2).resolve_left hτ.1.ne'⟩

theorem growing_piece_against_other_ray (j : Piece) {τ u m q : ℝ}
    (hτ : τ∈Icc (0:ℝ) 1) (hu : u∈Icc (0:ℝ) 1)
    (hq : 0<q) (hm : m< -p.eps ∨ p.b<m) :
    p.grow j τ u ≠ ray m q :=
  p.other_ray_disjoint j ⟨mul_nonneg hτ.1 hu.1,(by simpa using (mul_le_mul_of_nonneg_left hu.2 hτ.1).trans (by simpa using hτ.2))⟩ hq hm

theorem growing_piece_against_horizontal (j : Piece) {τ u q : ℝ}
    (hτ : τ∈Icc (0:ℝ) 1) (hu : u∈Icc (0:ℝ) 1) (hq : q∈Ioc (0:ℝ) p.x) :
    p.grow j τ u ≠ ray 0 q :=
  p.horizontal_ray_disjoint j ⟨mul_nonneg hτ.1 hu.1,(by simpa using (mul_le_mul_of_nonneg_left hu.2 hτ.1).trans (by simpa using hτ.2))⟩ hq

/-- The first growing segment at τ=δ/x is exactly the final shortened,
rotated ray, and extends to the complete first segment. -/
theorem grow_low_short_start (δ u : ℝ) :
    p.grow .low (δ/p.x) u = ray (-p.eps) (δ*u) := by
  unfold grow piece lower
  congr 1
  field_simp [p.x_pos.ne']

end ExchangeParams
end SmoothPieces


section EndpointCharts

/-- At a regular endpoint, the actual chord to a coinciding puncture has
a positive linear lower bound. For a distinct puncture continuity supplies
a positive constant bound, which is stronger. -/
theorem regular_endpoint_distance (f : ℝ→ℂ) (a : ℝ) (q v : ℂ)
    (hf : HasDerivAt f v a) (hv : v≠0) :
    ∃ K δ : ℝ, 0<K ∧ 0<δ ∧ ∀ t, t≠a → |t-a|<δ →
      K*|t-a| ≤ ‖f t-q‖ := by
  by_cases he : f a=q
  · have hn := norm_pos_iff.mpr hv
    have HS : Tendsto (fun t => ‖slope f a t‖) (𝓝[≠] a) (𝓝 ‖v‖) :=
      (hasDerivAt_iff_tendsto_slope.mp hf).norm
    have H : ∀ᶠ t in 𝓝[≠] a, ‖v‖/2 < ‖slope f a t‖ :=
      HS.eventually (eventually_gt_nhds (by linarith : ‖v‖/2 < ‖v‖))
    obtain ⟨δ,hδ,Hδ⟩ := Metric.mem_nhdsWithin_iff.mp H
    refine ⟨‖v‖/2,δ,by linarith,hδ,?_⟩
    intro t ht ht'
    have HT : t ∈ Metric.ball a δ ∩ {a}ᶜ := by
      constructor
      · rwa [Metric.mem_ball,Real.dist_eq]
      · simpa using ht
    have hbound := Hδ HT
    change ‖v‖/2 < ‖slope f a t‖ at hbound
    rw [slope_def_module,norm_smul,norm_inv,Real.norm_eq_abs,he] at hbound
    have hpos : 0 < |t-a| := abs_pos.mpr (sub_ne_zero.mpr ht)
    have E : ‖v‖/2 < ‖f t-q‖/|t-a| := by
      simpa [div_eq_mul_inv,mul_comm] using hbound
    exact (lt_div_iff₀ hpos).mp E |>.le
  · have hn : 0 < ‖f a-q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    have H : ContinuousAt (fun t => ‖f t-q‖) a :=
      (hf.continuousAt.sub continuousAt_const).norm
    have H' : ∀ᶠ t in 𝓝 a, ‖f a-q‖/2 < ‖f t-q‖ :=
      H.tendsto.eventually (eventually_gt_nhds (by linarith : ‖f a-q‖/2 < ‖f a-q‖))
    obtain ⟨δ,hδ,Hδ⟩ := Metric.eventually_nhds_iff.mp H'
    refine ⟨‖f a-q‖/2,min δ 1,by linarith,lt_min hδ (by norm_num),?_⟩
    intro t _ ht
    have HD : dist t a < δ := by
      rw [Real.dist_eq]
      exact ht.trans_le (min_le_left _ _)
    have Hdist := Hδ HD
    have ht1 := ht.trans_le (min_le_right _ _)
    nlinarith [mul_le_mul_of_nonneg_left ht1.le (show 0 ≤ ‖f a-q‖/2 by positivity)]

/-- Literal t(1-t) endpoint majorant for any regular smooth piece away
from punctures in its interior. This creates the lower-bound part of
KernelChart, rather than assuming it. -/
theorem smooth_piece_distance_chart (f : ℝ→ℂ) (q v0 v1 : ℂ)
    (hf : Continuous f) (h0 : HasDerivAt f v0 0) (h1 : HasDerivAt f v1 1)
    (hv0 : v0≠0) (hv1 : v1≠0) (hinterior : ∀ t∈Ioo (0:ℝ) 1, f t≠q) :
    ∃ A:ℝ, 0<A ∧ ∀ t∈Ioo (0:ℝ) 1, A*(t*(1-t)) ≤ ‖f t-q‖ := by
  obtain ⟨K0,d0,hK0,hd0,H0⟩ := regular_endpoint_distance f 0 q v0 h0 hv0
  obtain ⟨K1,d1,hK1,hd1,H1⟩ := regular_endpoint_distance f 1 q v1 h1 hv1
  let δ := min (min d0 d1) (1/4)
  have hd : 0<δ := lt_min (lt_min hd0 hd1) (by norm_num)
  have hd' : δ ≤ 1/4 := min_le_right _ _
  have hd0' : δ ≤ d0 := (min_le_left _ _).trans (min_le_left _ _)
  have hd1' : δ ≤ d1 := (min_le_left _ _).trans (min_le_right _ _)
  have Hcont : Continuous (fun t => ‖f t-q‖) := (hf.sub continuous_const).norm
  obtain ⟨s,hs,Hs⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc δ (1-δ)).Nonempty from ⟨δ,le_rfl,by linarith⟩) Hcont.continuousOn
  have hs' : s∈Ioo (0:ℝ) 1 := ⟨hd.trans_le hs.1,by linarith [hs.2]⟩
  have Hm : 0 < ‖f s-q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hinterior s hs'))
  let A := min (min K0 K1) ‖f s-q‖
  have hA : 0<A := lt_min (lt_min hK0 hK1) Hm
  have HA0 : A≤K0 := (min_le_left _ _).trans (min_le_left _ _)
  have HA1 : A≤K1 := (min_le_left _ _).trans (min_le_right _ _)
  have HAm : A≤‖f s-q‖ := min_le_right _ _
  refine ⟨A,hA,fun t ht => ?_⟩
  have Ht0 : 0≤t*(1-t) := mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)
  have Ht1 : t*(1-t)≤t := by nlinarith [sq_nonneg t]
  have Ht2 : t*(1-t)≤1-t := by nlinarith [sq_nonneg (1-t)]
  by_cases htL : t<δ
  · have E := H0 t ht.1.ne' (by simpa [abs_of_pos ht.1] using htL.trans_le hd0')
    rw [sub_zero,abs_of_pos ht.1] at E
    exact ((mul_le_mul_of_nonneg_right HA0 Ht0).trans
      (mul_le_mul_of_nonneg_left Ht1 hK0.le)).trans E
  · by_cases htR : 1-δ<t
    · have E := H1 t ht.2.ne (by rw [abs_of_neg (sub_neg.mpr ht.2)]; linarith [hd1'])
      rw [abs_of_neg (sub_neg.mpr ht.2)] at E
      linarith [(mul_le_mul_of_nonneg_right HA1 Ht0).trans
        (mul_le_mul_of_nonneg_left Ht2 hK1.le)]
    · have Hmiddle := Hs (show t∈Icc δ (1-δ) from ⟨le_of_not_gt htL,le_of_not_gt htR⟩)
      have Ht : t*(1-t) ≤ 1 := Ht1.trans ht.2.le
      calc
        A*(t*(1-t)) ≤ ‖f s-q‖*(t*(1-t)) := mul_le_mul_of_nonneg_right HAm Ht0
        _ ≤ ‖f s-q‖ := by simpa using mul_le_mul_of_nonneg_left Ht Hm.le
        _ ≤ ‖f t-q‖ := Hmiddle

namespace ExchangeParams
variable (p : ExchangeParams)

/-- For each actual exchanged segment, distance to an arbitrary puncture
not in its interior has the exact regular lower-bound form needed by R4. -/
theorem actual_piece_distance_chart (j : Piece) (q : ℂ)
    (hinterior : ∀ t∈Ioo (0:ℝ) 1, p.piece j t≠q) :
    ∃ A:ℝ, 0<A ∧ ∀ t∈Ioo (0:ℝ) 1, A*(t*(1-t))≤‖p.piece j t-q‖ :=
  smooth_piece_distance_chart (p.piece j) q (p.tangent j 0) (p.tangent j 1)
    (p.continuous_piece j) (p.piece_hasDerivAt j 0) (p.piece_hasDerivAt j 1)
    (p.tangent_nonzero j 0) (p.tangent_nonzero j 1) hinterior

theorem actual_growing_piece_distance_chart (j : Piece) (q : ℂ) {τ : ℝ}
    (hτ : 0<τ) (hinterior : ∀ t∈Ioo (0:ℝ) 1, p.grow j τ t≠q) :
    ∃ A:ℝ, 0<A ∧ ∀ t∈Ioo (0:ℝ) 1, A*(t*(1-t))≤‖p.grow j τ t-q‖ :=
  smooth_piece_distance_chart (p.grow j τ) q (p.growTangent j τ 0) (p.growTangent j τ 1)
    ((p.continuous_piece j).comp (continuous_const.mul continuous_id))
    (p.grow_hasDerivAt_u j τ 0) (p.grow_hasDerivAt_u j τ 1)
    (p.grow_tangent_nonzero j hτ 0) (p.grow_tangent_nonzero j hτ 1) hinterior

/-- All correct puncture distances for a growing piece: common endpoint,
current moving endpoint, horizontal endpoint and every other external ray
endpoint are excluded from its open interior. -/
theorem growing_piece_puncture_avoidance (j : Piece) {τ u : ℝ}
    (hτ : τ∈Ioc (0:ℝ) 1) (hu : u∈Ioo (0:ℝ) 1) :
    p.grow j τ u≠0 ∧ p.grow j τ u≠p.grow j τ 1 ∧
    p.grow j τ u≠ray 0 p.x ∧
    ∀ m q, 0<q → (m< -p.eps ∨ p.b<m) → p.grow j τ u≠ray m q := by
  have Hτ : τ∈Icc (0:ℝ) 1 := ⟨hτ.1.le,hτ.2⟩
  have Hu : u∈Icc (0:ℝ) 1 := ⟨hu.1.le,hu.2.le⟩
  refine ⟨?_,?_,p.growing_piece_against_horizontal j Hτ Hu ⟨p.x_pos,le_rfl⟩,?_⟩
  · intro e
    have Ht : τ*u∈Icc (0:ℝ) 1 := ⟨mul_nonneg hτ.1.le hu.1.le,by
      exact (mul_le_mul_of_nonneg_left hu.2.le hτ.1.le).trans (by simpa using hτ.2)⟩
    have H := p.piece_zero_only_beginning j Ht e
    exact (mul_pos hτ.1 hu.1).ne' H.2
  · intro e
    have H := p.grow_local_injectivity j hτ Hu (by norm_num) e
    linarith [hu.2]
  · exact fun m q hq hm => p.growing_piece_against_other_ray j Hτ Hu hq hm

/-- A completed earlier piece avoids the later moving endpoint; this
follows from the explicit intersection classification, not from presumed
validity of the motion. -/
theorem completed_piece_avoids_growing_endpoint (i j : Piece) {τ u : ℝ}
    (hij : pieceNumber i < pieceNumber j) (hτ : τ∈Ioc (0:ℝ) 1)
    (hu : u∈Ioo (0:ℝ) 1) :
    p.piece i u≠p.grow j τ 1 := by
  intro h
  have H := p.growing_piece_against_completed i j hij hτ ⟨hu.1.le,hu.2.le⟩ (by norm_num) h
  linarith [H.2.1,hu.2]

end ExchangeParams

/-- A genuine finite smooth-piece chart: upper bounds are supplied by
compactness, lower bounds by the preceding endpoint estimate for each
coordinate. Thus all geometric inequalities of the period chart follow
from smooth regular pieces avoiding punctures in the interior. -/
theorem finite_piece_kernel_chart {I : Type*} [Fintype I] {n : ℕ}
    (path : Fin n → ℝ→ℂ) (puncture : I→ℂ) (label : Fin n → I)
    (pairs : Finset (Fin n × Fin n))
    (hcont : ∀ i, Continuous (path i))
    (v0 v1 : Fin n→ℂ)
    (h0 : ∀ i, HasDerivAt (path i) (v0 i) 0)
    (h1 : ∀ i, HasDerivAt (path i) (v1 i) 1)
    (hv0 : ∀ i, v0 i≠0) (hv1 : ∀ i, v1 i≠0)
    (havoid : ∀ i j t, t∈Ioo (0:ℝ) 1 → path i t≠puncture j) :
    ∃ A : Fin n→ℝ, ∃ B C : ℝ, (∀ i, 0<A i) ∧ 0<B ∧ 0<C ∧
      ∀ (t : Fin n→ℝ) (logs : Fin n→I→ℂ) (pairLogs : Fin n×Fin n→ℂ),
      (∀ i, t i∈Ioo (0:ℝ) 1) →
      (∀ i j, Complex.exp (logs i j)=path i (t i)-puncture j) →
      (∀ q∈pairs, Complex.exp (pairLogs q)=path q.1 (t q.1)-path q.2 (t q.2)) →
      KernelChart label pairs (fun i j => path i (t i)-puncture j) logs
        (fun q => path q.1 (t q.1)-path q.2 (t q.2)) pairLogs t A B C := by
  classical
  choose A hA HA using fun i : Fin n => smooth_piece_distance_chart (path i) (puncture (label i))
    (v0 i) (v1 i) (hcont i) (h0 i) (h1 i) (hv0 i) (hv1 i)
    (fun t ht => havoid i (label i) t ht)
  have Hbound : ∀ i, ∃ M:ℝ, 0≤M ∧ ∀ t∈Icc (0:ℝ) 1, ‖path i t‖≤M := by
    intro i
    obtain ⟨u,hu,Hu⟩ := isCompact_Icc.exists_isMaxOn
      (show (Icc (0:ℝ) 1).Nonempty from ⟨0,by norm_num⟩) ((hcont i).norm.continuousOn)
    exact ⟨‖path i u‖,norm_nonneg _,Hu⟩
  choose M hM HM using Hbound
  let D := 1+∑ i, M i
  let P := 1+∑ j, ‖puncture j‖
  have hD : 0<D := by unfold D; linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => hM i)]
  have hP : 0<P := by unfold P; positivity
  have HD : ∀ i t, t∈Icc (0:ℝ) 1 → ‖path i t‖≤D := by
    intro i t ht
    have Hsum : M i ≤ ∑ j, M j := Finset.single_le_sum (fun j _ => hM j) (Finset.mem_univ _)
    exact (HM i t ht).trans (by unfold D; linarith)
  have HP : ∀ j, ‖puncture j‖≤P := by
    intro j
    have Hsum : ‖puncture j‖ ≤ ∑ j, ‖puncture j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (puncture j)) (Finset.mem_univ _)
    unfold P; linarith
  refine ⟨A,D+P,D+D,hA,by positivity,by positivity,?_⟩
  intro t logs pairLogs ht hl hp
  refine ⟨ht,hl,hp,?_,fun i => HA i (t i) (ht i),?_⟩
  · intro i j
    exact (norm_sub_le _ _).trans (add_le_add (HD i _ ⟨(ht i).1.le,(ht i).2.le⟩) (HP j))
  · intro q _
    exact (norm_sub_le _ _).trans (add_le_add (HD q.1 _ ⟨(ht q.1).1.le,(ht q.1).2.le⟩)
      (HD q.2 _ ⟨(ht q.2).1.le,(ht q.2).2.le⟩))

end EndpointCharts


section PiecewiseFlux

/-- Exactly the parameter subdivision used in a concatenation of m smooth
pieces. Clipping to the actual fiber endpoints allows adjacent collisions
to lie in the middle of any piece. -/
def clippedCut (m : ℕ) (a b : ℝ) (k : ℕ) : ℝ :=
  max a (min b ((k:ℝ)/(m:ℝ)))

theorem clippedCut_mono (m : ℕ) (a b : ℝ) : Monotone (clippedCut m a b) := by
  intro k l H
  unfold clippedCut
  exact max_le_max_left _ (min_le_min_left _ (div_le_div_of_nonneg_right (by exact_mod_cast H) (by positivity)))

theorem clippedCut_zero {m : ℕ} {a b : ℝ} (ha : 0≤a) : clippedCut m a b 0=a := by
  unfold clippedCut
  simp only [Nat.cast_zero,zero_div]
  exact max_eq_left ((min_le_right _ _).trans ha)

theorem clippedCut_end {m : ℕ} (hm : 0<m) {a b : ℝ} (hab : a≤b) (hb : b≤1) :
    clippedCut m a b m=b := by
  unfold clippedCut
  rw [div_self (by exact_mod_cast hm.ne'),min_eq_left hb,max_eq_right hab]

/-- A nonempty clipped interval is genuinely inside one smooth piece. -/
theorem clippedCut_open_subset {m k : ℕ} {a b t : ℝ}
    (ht : t∈Ioo (clippedCut m a b k) (clippedCut m a b (k+1))) (hab : a≤b) :
    t∈Ioo ((k:ℝ)/m) (((k+1:ℕ):ℝ)/m) := by
  have hta : a<t := (le_max_left _ _).trans_lt ht.1
  have htb : t<b := ht.2.trans_le (max_le hab (min_le_left _ _))
  have Hleft : min b ((k:ℝ)/m)<t := (le_max_right _ _).trans_lt ht.1
  have Hright : t<max a (min b (((k+1:ℕ):ℝ)/m)) := ht.2
  rcases le_total ((k:ℝ)/m) b with h|h
  · rw [min_eq_right h] at Hleft
    refine ⟨Hleft,?_⟩
    rcases le_total a (min b (((k+1:ℕ):ℝ)/m)) with ha|ha
    · rw [max_eq_right ha] at Hright
      exact Hright.trans_le (min_le_right _ _)
    · rw [max_eq_left ha] at Hright
      exact False.elim ((not_lt_of_ge hta.le) Hright)
  · rw [min_eq_left h] at Hleft
    exact False.elim ((not_lt_of_ge htb.le) Hleft)

/-- Fundamental theorem over the actual finite subdivision, including
corners. The derivative may fail to exist at every cut: internal boundary
values cancel exactly, with no derivative assumption there. -/
theorem piecewise_fiber_integral_zero (P D : ℝ→ℂ) (a b : ℝ) (m : ℕ)
    (hm : 0<m) (ha : 0≤a) (hb : b≤1) (hab : a≤b)
    (hcont : ContinuousOn P (Icc a b))
    (hderiv : ∀ k < m, ∀ t∈Ioo (clippedCut m a b k) (clippedCut m a b (k+1)),
      HasDerivAt P (D t) t)
    (hInt : IntegrableOn D (Ioo a b)) (hends : P a=P b) :
    ∫ t in Ioo a b, D t = 0 := by
  let T := clippedCut m a b
  have Hmono : Monotone T := clippedCut_mono m a b
  have H0 : T 0=a := clippedCut_zero ha
  have Hm : T m=b := clippedCut_end hm hab hb
  have HS : ∀ k < m, Icc (T k) (T (k+1)) ⊆ Icc a b := by
    intro k hk
    have Hl : a≤T k := by rw [← H0]; exact Hmono (Nat.zero_le _)
    have Hr : T (k+1)≤b := by rw [← Hm]; exact Hmono (by omega)
    exact Icc_subset_Icc Hl Hr
  have HSo : ∀ k < m, Ioo (T k) (T (k+1)) ⊆ Ioo a b := by
    intro k hk t ht
    have Hl : a≤T k := by rw [← H0]; exact Hmono (Nat.zero_le _)
    have Hr : T (k+1)≤b := by rw [← Hm]; exact Hmono (by omega)
    exact ⟨Hl.trans_lt ht.1,ht.2.trans_le Hr⟩
  have HInt : ∀ k < m, IntervalIntegrable D volume (T k) (T (k+1)) := by
    intro k hk
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (Hmono (Nat.le_succ k))).2 (hInt.mono_set (HSo k hk))
  have Hftc : ∀ k < m, ∫ x in T k..T (k+1), D x = P (T (k+1))-P (T k) := by
    intro k hk
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (Hmono (Nat.le_succ _))
      (hcont.mono (HS k hk)) (hderiv k hk) (HInt k hk)
  have Hsplit := intervalIntegral.sum_integral_adjacent_intervals_Ico (a:=T) (f:=D) (μ:=volume)
    (m:=0) (n:=m) (Nat.zero_le m) (fun k hk => HInt k hk.2)
  rw [Nat.Ico_zero_eq_range,H0,Hm] at Hsplit
  have Htel : ∑ k∈Finset.range m, (P (T (k+1))-P (T k)) = P (T m)-P (T 0) :=
    corner_boundary_cancellation m (fun k => P (T k)) (fun k => P (T (k+1))) (by simp)
  rw [Hm,H0,hends,sub_self] at Htel
  have E : ∫ t in a..b, D t = 0 := by
    rw [← Hsplit,Finset.sum_congr rfl (fun k hk => Hftc k (Finset.mem_range.mp hk)),Htel]
  rwa [intervalIntegral.integral_of_le hab,integral_Ioc_eq_integral_Ioo] at E

/-- Genuine coordinate-wise divergence cancellation on the whole ordered
chamber, allowing any number of smooth pieces in each variable. Unlike
the smooth-fiber theorem, derivatives are not required at corners. -/
theorem integrated_piecewise_coordinate_flux_zero {n : ℕ}
    (ord : Fin (n+1)→Fin (n+1)→Prop) [∀ i j, Decidable (ord i j)]
    (i : Fin (n+1)) (hi : ¬ord i i) (m : ℕ) (hm : 0<m)
    (P D : (Fin (n+1)→ℝ)→ℂ)
    (hInt : IntegrableOn D (unitChamber ord) (cubeMeasure (n+1)))
    (hboundary : ∀ v : Fin n→ℝ, otherValid ord i (i.insertNth (α:=fun _ => ℝ) 0 v) →
      let a := lowerEndpoint ord i (i.insertNth (α:=fun _ => ℝ) 0 v)
      let b := upperEndpoint ord i (i.insertNth (α:=fun _ => ℝ) 0 v)
      ContinuousOn (fun u => P (i.insertNth (α:=fun _ => ℝ) u v)) (Icc a b) ∧
      (∀ k < m, ∀ u∈Ioo (clippedCut m a b k) (clippedCut m a b (k+1)),
        HasDerivAt (fun u => P (i.insertNth (α:=fun _ => ℝ) u v)) (D (i.insertNth (α:=fun _ => ℝ) u v)) u) ∧
      IntegrableOn (fun u => D (i.insertNth (α:=fun _ => ℝ) u v)) (Ioo a b) ∧
      P (i.insertNth (α:=fun _ => ℝ) a v)=P (i.insertNth (α:=fun _ => ℝ) b v)) :
    ∫ t in unitChamber ord, D t ∂(cubeMeasure (n+1))=0 := by
  classical
  rw [chamber_coordinate_fubini ord i hi D hInt]
  apply integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro v
  dsimp only [Pi.zero_apply]
  let t := i.insertNth (α:=fun _ => ℝ) (0:ℝ) v
  let a := lowerEndpoint ord i t
  let b := upperEndpoint ord i t
  by_cases hv : otherValid ord i t
  · rw [if_pos hv]
    obtain ⟨hcont,hderiv,hint,hends⟩ := hboundary v hv
    have ha : 0≤a := Finset.le_max' _ _ (by simp [a,lowerEndpoint,lowerEndpoints])
    have hb : b≤1 := Finset.min'_le _ _ (by simp [b,upperEndpoint,upperEndpoints])
    by_cases hab : a≤b
    · exact piecewise_fiber_integral_zero _ _ a b m hm ha hb hab hcont hderiv hint hends
    · rw [show Ioo (lowerEndpoint ord i t) (upperEndpoint ord i t)=∅ from
          Ioo_eq_empty (not_lt_of_ge (le_of_not_ge hab)),Measure.restrict_empty,integral_zero_measure]
  · rw [if_neg hv]

end PiecewiseFlux


section LocalBranches
namespace ExchangeParams
variable (p : ExchangeParams)

theorem low_re_open {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) : (p.lower u).re∈Ioo 0 p.x := by
  rw [lower_re]
  exact ⟨mul_pos p.x_pos hu.1,by simpa using mul_lt_mul_of_pos_left hu.2 p.x_pos⟩

theorem upper_re_open {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) : (p.upper u).re∈Ioo p.r p.x := by
  rw [upper_re]; exact coord_open_reverse p.r_lt_x hu

theorem tail_re_start_open {u : ℝ} (hu : u∈Ioc (0:ℝ) 1) : p.r < (p.tail u).re := by
  rw [tail_re]
  unfold LoopParams.coord
  nlinarith [mul_pos hu.1 (sub_pos.mpr p.r_lt_R)]

theorem connector_im_open {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) :
    (p.r*p.eps)<(p.connector u).im ∧ (p.connector u).im < p.r*p.b := by
  rw [connector_im]
  have H := coord_open p.eps_lt_b hu
  exact ⟨mul_lt_mul_of_pos_left H.1 p.r_pos,mul_lt_mul_of_pos_left H.2 p.r_pos⟩

/-- Fixed rotated right half-planes for secants on one smooth piece. -/
def tangentRotation : Piece → ℂ
  | .low => 1 | .circ => -Complex.I | .up => -1 | .connect => -Complex.I | .tail => 1

theorem coord_strictMono {a b : ℝ} (h : a<b) : StrictMono (LoopParams.coord a b) := by
  intro u v huv
  unfold LoopParams.coord
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr huv)]

theorem coord_strictAnti {a b : ℝ} (h : b<a) : StrictAnti (LoopParams.coord a b) := by
  intro u v huv
  unfold LoopParams.coord
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr huv)]

theorem same_piece_secant_positive (j : Piece) {u v : ℝ}
    (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1) (huv : u<v) :
    0 < (tangentRotation j*(p.piece j v-p.piece j u)).re := by
  cases j
  · simp [tangentRotation,piece,Complex.sub_re]
    exact mul_lt_mul_of_pos_left huv p.x_pos
  · simp [tangentRotation,piece,Complex.neg_re,Complex.mul_re,Complex.sub_im,Complex.sub_re]
    rw [circle_im,circle_im]
    have Hangle : LoopParams.angle u < LoopParams.angle v := by
      unfold LoopParams.angle
      nlinarith [mul_pos Real.pi_pos (sub_pos.mpr huv)]
    have H := Real.strictMonoOn_sin (LoopParams.angle_in_halfcircle hu)
      (LoopParams.angle_in_halfcircle hv) Hangle
    linarith [mul_lt_mul_of_pos_left H (mul_pos p.eps_pos p.x_pos)]
  · simp [tangentRotation,piece,Complex.neg_re,Complex.sub_re]
    exact coord_strictAnti p.r_lt_x huv
  · simp [tangentRotation,piece,Complex.neg_re,Complex.mul_re,Complex.sub_im,Complex.sub_re]
    exact mul_lt_mul_of_pos_left (coord_strictMono p.eps_lt_b huv) p.r_pos
  · simp [tangentRotation,piece,Complex.sub_re]
    exact coord_strictMono p.r_lt_R huv

/-- Fixed right-half-plane rotations for secants between any two different
literal pieces, in traversal order. -/
def pairRotation (p : ExchangeParams) : Piece → Piece → ℂ
  | .low,.circ => 1
  | .low,_ => -Complex.I
  | .circ,.tail => -(p.b:ℂ)-Complex.I
  | .circ,_ => -1
  | .up,.connect => -1
  | .up,.tail => -(p.b:ℂ)-Complex.I
  | .connect,.tail => 1
  | _,_ => 1

theorem ordered_piece_secant_positive (i j : Piece) {u v : ℝ}
    (hij : pieceNumber i < pieceNumber j)
    (hu : u∈Ioo (0:ℝ) 1) (hv : v∈Ioc (0:ℝ) 1) :
    0 < (p.pairRotation i j*(p.piece j v-p.piece i u)).re := by
  have hc : v∈Icc (0:ℝ) 1 := ⟨hv.1.le,hv.2⟩
  have Hl := p.low_re_open hu
  rw [p.lower_re] at Hl
  have Hup := p.upper_re_open hu
  rw [p.upper_re] at Hup
  have Hr := p.tail_re_closed hc
  rw [p.tail_re] at Hr
  have Hc := p.connector_im_closed hc
  rw [p.connector_im] at Hc
  have Huv := p.upper_re_closed hc
  rw [p.upper_re] at Huv
  cases i <;> cases j <;> simp [pieceNumber] at hij
  · change 0 < (1*(p.circle v-p.lower u)).re
    simp [Complex.sub_re]
    linarith [p.circle_re_ge hc,Hl.2]
  · simp [pairRotation,piece,Complex.neg_re,Complex.mul_re,Complex.sub_im,Complex.sub_re]
    nlinarith [mul_pos p.eps_pos Hl.1,
      mul_le_mul_of_nonneg_left Huv.1 p.eps_pos.le,mul_pos p.eps_pos p.r_pos]
  · simp [pairRotation,piece,Complex.neg_re,Complex.mul_re,Complex.sub_im,Complex.sub_re]
    nlinarith [mul_pos p.eps_pos Hl.1,Hc.1,mul_pos p.r_pos p.eps_pos]
  · simp [pairRotation,piece,Complex.neg_re,Complex.mul_re,Complex.sub_im,Complex.sub_re]
    nlinarith [mul_pos p.eps_pos Hl.1,mul_le_mul_of_nonneg_left Hr.1 p.b_pos.le,mul_pos p.b_pos p.r_pos]
  · simp [pairRotation,piece,Complex.neg_re,Complex.sub_re]
    linarith [p.circle_re_gt hu,Huv.2]
  · simp [pairRotation,piece,Complex.neg_re,Complex.sub_re]
    linarith [p.circle_re_gt hu,p.r_lt_x]
  · simp [pairRotation,piece,Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im]
    have Hre := p.circle_re_gt hu
    have Him := (p.circle_im_bounds u).2
    nlinarith [mul_lt_mul_of_pos_left Hre p.b_pos,mul_pos (sub_pos.mpr p.eps_lt_b) p.x_pos]
  · simp [pairRotation,piece,Complex.neg_re,Complex.sub_re]
    linarith [Hup.1]
  · simp [pairRotation,piece,Complex.mul_re,Complex.sub_re,Complex.sub_im]
    nlinarith [mul_pos (sub_pos.mpr p.eps_lt_b) (p.r_pos.trans Hup.1)]
  · simp [pairRotation,piece,Complex.sub_re]
    simpa using p.tail_re_start_open hv

/-- The common endpoint has positive real-coordinate secants on every
open piece. -/
theorem piece_re_positive (j : Piece) {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) :
    0 < (p.piece j u).re := by
  have hc : u∈Icc (0:ℝ) 1 := ⟨hu.1.le,hu.2.le⟩
  cases j
  · exact (p.low_re_open hu).1
  · exact p.x_pos.trans_le (p.circle_re_ge hc)
  · exact p.r_pos.trans_le (p.upper_re_closed hc).1
  · change 0<(p.connector u).re; rw [p.connector_re]; exact p.r_pos
  · exact p.r_pos.trans_le (p.tail_re_closed hc).1

/-- Positive right half-plane relative to any endpoint on an external
ray; the rotation is independent of its real-coordinate length. -/
theorem external_endpoint_halfplane (j : Piece) {u m q : ℝ}
    (hu : u∈Ioo (0:ℝ) 1) (hm : m< -p.eps ∨ p.b<m) :
    0 < ((if m< -p.eps then -(m:ℂ)-Complex.I else (m:ℂ)+Complex.I)*
      (p.piece j u-ray m q)).re := by
  have Hre := p.piece_re_positive j hu
  obtain ⟨_,Hlow,Hhigh⟩ := p.piece_wedge j (show u∈Icc (0:ℝ) 1 from ⟨hu.1.le,hu.2.le⟩)
  rcases hm with hm|hm
  · simp [if_pos hm,Complex.mul_re,Complex.sub_re,Complex.sub_im]
    nlinarith [mul_lt_mul_of_pos_right hm Hre]
  · have hn : ¬m< -p.eps := by linarith [p.b_pos,p.eps_pos]
    simp [if_neg hn,Complex.mul_re,Complex.sub_re,Complex.sub_im]
    nlinarith [mul_lt_mul_of_pos_right hm Hre]

def horizontalRotation : Piece→ℂ
  | .low => Complex.I | .circ => 1 | _ => -Complex.I

theorem horizontal_endpoint_halfplane (j : Piece) {u q : ℝ}
    (hu : u∈Ioo (0:ℝ) 1) (hq : q≤p.x) :
    0 < (horizontalRotation j*(p.piece j u-ray 0 q)).re := by
  have hc : u∈Icc (0:ℝ) 1 := ⟨hu.1.le,hu.2.le⟩
  cases j
  · simp [horizontalRotation,piece,Complex.mul_re,Complex.sub_im,Complex.sub_re]
    exact mul_pos p.eps_pos (mul_pos p.x_pos hu.1)
  · simp [horizontalRotation,piece,Complex.sub_re]
    linarith [p.circle_re_gt hu]
  · simp [horizontalRotation,piece,Complex.neg_re,Complex.mul_re,Complex.sub_im,Complex.sub_re]
    exact mul_pos p.eps_pos (p.r_pos.trans (by simpa using (p.upper_re_open hu).1))
  · simp [horizontalRotation,piece,Complex.neg_re,Complex.mul_re,Complex.sub_im,Complex.sub_re]
    exact mul_pos p.r_pos (p.eps_pos.trans (coord_open p.eps_lt_b hu).1)
  · simp [horizontalRotation,piece,Complex.neg_re,Complex.mul_re,Complex.sub_im,Complex.sub_re]
    exact mul_pos p.b_pos (p.r_pos.trans_le (by simpa using (p.tail_re_closed hc).1))

end ExchangeParams

/-- The actual branch on a rotated half-plane, with an explicit choice
of logarithm rather than an assumed lift. -/
def halfplaneLog (rot z : ℂ) := Complex.log (rot*z)-Complex.log rot

theorem halfplaneLog_exp {rot z : ℂ} (hrot : rot≠0) (hpos : 0<(rot*z).re) :
    Complex.exp (halfplaneLog rot z)=z := by
  have hz : rot*z≠0 := Complex.slitPlane_ne_zero (Or.inl hpos)
  rw [halfplaneLog,Complex.exp_sub,Complex.exp_log hz,Complex.exp_log hrot]
  field_simp

theorem halfplaneLog_im_bound (rot z : ℂ) : |(halfplaneLog rot z).im| ≤ 2*Real.pi := by
  rw [halfplaneLog,Complex.sub_im]
  exact abs_le.mpr ⟨by linarith [Complex.neg_pi_lt_log_im (rot*z),Complex.log_im_le_pi rot],
    by linarith [Complex.log_im_le_pi (rot*z),Complex.neg_pi_lt_log_im rot]⟩

theorem halfplaneLog_continuousOn {X : Type*} [TopologicalSpace X] (s : Set X)
    (F : X→ℂ) (rot : ℂ) (hF : ContinuousOn F s) (hpos : ∀ t∈s, 0<(rot*F t).re) :
    ContinuousOn (fun t => halfplaneLog rot (F t)) s :=
  ((continuousOn_const.mul hF).clog (fun t ht => Or.inl (hpos t ht))).sub continuousOn_const

end LocalBranches


section PieceAnalytic

/-- Any fixed regular piece chart with actual positive-half-plane rotations
has a genuine period integral holomorphic in Re c>0. The logarithm sheets
can be shifted by arbitrary constant periods; all R4 chart inequalities
and measurability hypotheses are established here. -/
theorem regular_piece_integral_holomorphic {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (path tangent : Fin n→ℝ→ℂ) (puncture : I→ℂ) (label : Fin n→I)
    (pairs : Finset (Fin n×Fin n)) (ord : Fin n→Fin n→Prop)
    (pr : Fin n→I→ℂ) (qr : Fin n×Fin n→ℂ)
    (sp : Fin n→I→ℂ) (sq : Fin n×Fin n→ℂ)
    (hsp : ∀ i j, Complex.exp (sp i j)=1) (hsq : ∀ p∈pairs, Complex.exp (sq p)=1)
    (hcont : ∀ i, Continuous (path i)) (htcont : ∀ i, Continuous (tangent i))
    (hder : ∀ i u, HasDerivAt (path i) (tangent i u) u)
    (hreg : ∀ i u, tangent i u≠0)
    (havoid : ∀ i j t, t∈Ioo (0:ℝ) 1 → path i t≠puncture j)
    (hp : ∀ t∈unitChamber ord, ∀ i j, 0<(pr i j*(path i (t i)-puncture j)).re)
    (hq : ∀ t∈unitChamber ord, ∀ p∈pairs, 0<(qr p*(path p.1 (t p.1)-path p.2 (t p.2))).re) :
    let z := fun (t : Fin n→ℝ) i j => path i (t i)-puncture j
    let w := fun (t : Fin n→ℝ) (p : Fin n×Fin n) => path p.1 (t p.1)-path p.2 (t p.2)
    let L := fun t i j => halfplaneLog (pr i j) (z t i j)+sp i j
    let LP := fun t p => halfplaneLog (qr p) (w t p)+sq p
    let amp := fun (t : Fin n→ℝ) => ∏ i, tangent i (t i)
    AnalyticOnNhd ℂ (fun c => ∫ t in unitChamber ord,
      weightedExp (amp t*rationalPoleProduct label (z t)) (periodLogSum (L t) pairs (LP t)) c
      ∂(cubeMeasure n)) rightHalfPlane := by
  classical
  let s := unitChamber ord
  let z := fun (t : Fin n→ℝ) i j => path i (t i)-puncture j
  let w := fun (t : Fin n→ℝ) (p : Fin n×Fin n) => path p.1 (t p.1)-path p.2 (t p.2)
  let L := fun t i j => halfplaneLog (pr i j) (z t i j)+sp i j
  let LP := fun t p => halfplaneLog (qr p) (w t p)+sq p
  let amp := fun (t : Fin n→ℝ) => ∏ i, tangent i (t i)
  obtain ⟨A,B,C,hA,hB,hC,Hchart⟩ := finite_piece_kernel_chart path puncture label pairs hcont
    (fun i => tangent i 0) (fun i => tangent i 1) (fun i => hder i 0) (fun i => hder i 1)
    (fun i => hreg i 0) (fun i => hreg i 1) havoid
  have Hz : ∀ i j, Continuous (fun t => z t i j) :=
    fun i j => ((hcont i).comp (continuous_apply i)).sub continuous_const
  have Hw : ∀ p, Continuous (fun t => w t p) := fun p =>
    ((hcont p.1).comp (continuous_apply p.1)).sub ((hcont p.2).comp (continuous_apply p.2))
  have HL : ∀ i j, ContinuousOn (fun t => L t i j) s := fun i j =>
    (halfplaneLog_continuousOn s _ _ (Hz i j).continuousOn
      (fun t ht => hp t ht i j)).add continuousOn_const
  have HLP : ∀ p∈pairs, ContinuousOn (fun t => LP t p) s := fun p hmem =>
    (halfplaneLog_continuousOn s _ _ (Hw p).continuousOn
      (fun t ht => hq t ht p hmem)).add continuousOn_const
  have hexp : ∀ t∈s, ∀ i j, Complex.exp (L t i j)=z t i j := by
    intro t ht i j
    have h := hp t ht i j
    have hrot : pr i j≠0 := by intro E; rw [E,zero_mul,Complex.zero_re] at h; exact (lt_irrefl _ h)
    rw [show L t i j=halfplaneLog (pr i j) (z t i j)+sp i j from rfl,Complex.exp_add,hsp,
      mul_one,halfplaneLog_exp hrot h]
  have hexpp : ∀ t∈s, ∀ p∈pairs, Complex.exp (LP t p)=w t p := by
    intro t ht p hmem
    have h := hq t ht p hmem
    have hrot : qr p≠0 := by intro E; rw [E,zero_mul,Complex.zero_re] at h; exact (lt_irrefl _ h)
    rw [show LP t p=halfplaneLog (qr p) (w t p)+sq p from rfl,Complex.exp_add,hsq p hmem,
      mul_one,halfplaneLog_exp hrot h]
  let P := 2*Real.pi + ∑ i : Fin n, ∑ j : I, |(sp i j).im|
  let Q := 2*Real.pi + ∑ p∈pairs, |(sq p).im|
  have hP : 0≤P := by unfold P; positivity
  have hQ : 0≤Q := by unfold Q; positivity
  have Hp : ∀ t i j, |(L t i j).im|≤P := by
    intro t i j
    have h1 : |(sp i j).im| ≤ ∑ j, |(sp i j).im| :=
      Finset.single_le_sum (f:=fun j => |(sp i j).im|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
    have h2 : (∑ j, |(sp i j).im|) ≤ ∑ i : Fin n, ∑ j : I, |(sp i j).im| :=
      Finset.single_le_sum (f:=fun i : Fin n => ∑ j : I, |(sp i j).im|) (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ _)
    exact (abs_add_le _ _).trans (add_le_add (halfplaneLog_im_bound _ _) (h1.trans h2))
  have Hq : ∀ t p, p∈pairs → |(LP t p).im|≤Q := by
    intro t p hm
    have h1 : |(sq p).im| ≤ ∑ p∈pairs, |(sq p).im| :=
      Finset.single_le_sum (f:=fun p => |(sq p).im|) (fun _ _ => abs_nonneg _) hm
    exact (abs_add_le _ _).trans (add_le_add (halfplaneLog_im_bound _ _) h1)
  have hK : ContinuousOn (fun t => rationalPoleProduct label (z t)) s := by
    unfold rationalPoleProduct
    exact continuousOn_finset_prod _ (fun i _ => (Hz i (label i)).continuousOn.inv₀
      (fun t ht => sub_ne_zero.mpr (havoid i (label i) (t i) (ht.1 i))))
  have hlogSum : ContinuousOn (fun t => periodLogSum (L t) pairs (LP t)) s := by
    unfold periodLogSum
    exact (continuousOn_finset_sum _ (fun i _ => continuousOn_finset_sum _ (fun j _ => HL i j))).add
      (continuousOn_const.mul (continuousOn_finset_sum _ HLP))
  have hamp : Continuous amp := continuous_finset_prod _ (fun i _ => (htcont i).comp (continuous_apply i))
  have Hbound : ∀ i, ∃ M:ℝ, 0≤M ∧ ∀ u∈Icc (0:ℝ) 1, ‖tangent i u‖≤M := by
    intro i
    obtain ⟨u,hu,H⟩ := isCompact_Icc.exists_isMaxOn
      (show (Icc (0:ℝ) 1).Nonempty from ⟨0,by norm_num⟩) (htcont i).norm.continuousOn
    exact ⟨_,norm_nonneg _,H⟩
  choose M hM HM using Hbound
  let T := ∏ i, M i
  have hT : 0≤T := Finset.prod_nonneg (fun i _ => hM i)
  change AnalyticOnNhd ℂ (fun c => ∫ t in s,
    weightedExp (amp t*rationalPoleProduct label (z t)) (periodLogSum (L t) pairs (LP t)) c
    ∂(cubeMeasure n)) rightHalfPlane
  apply actual_period_kernel_holomorphic label pairs s A B C P Q T hA hB hC hP hQ hT z L w LP amp
  · filter_upwards [ae_restrict_mem (μ:=cubeMeasure n) (unitChamber_measurable ord)] with t ht
    refine ⟨Hchart t (L t) (LP t) ht.1 (hexp t ht) (hexpp t ht),Hp t,fun p hm => Hq t p hm,?_⟩
    unfold amp T
    rw [norm_prod]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => HM i (t i) ⟨(ht.1 i).1.le,(ht.1 i).2.le⟩)
  · exact hK.aestronglyMeasurable (unitChamber_measurable ord)
  · exact hlogSum.aestronglyMeasurable (unitChamber_measurable ord)
  · exact hamp.continuousOn.aestronglyMeasurable (unitChamber_measurable ord)

end PieceAnalytic


namespace ExchangeParams
variable (p : ExchangeParams)

/-- The current exchange stage consists of all completed pieces and one
nondegenerately growing piece. Punctures are exactly 0, the moving tip,
the retained horizontal endpoint and the other straight ray endpoints. -/
structure GrowthStage (E : Type*) where
  active : Piece
  τ : ℝ
  hτ : τ∈Ioc (0:ℝ) 1
  slope : E→ℝ
  length : E→ℝ
  length_pos : ∀ e, 0<length e
  external : ∀ e, slope e< -p.eps ∨ p.b<slope e
  slope_inj : Function.Injective slope

abbrev StagePuncture (E : Type*) := Bool ⊕ Option E

namespace GrowthStage
variable {p : ExchangeParams} {E : Type*} (S : p.GrowthStage E)

def scale (j : Piece) := if j=S.active then S.τ else 1
def valid (j : Piece) := pieceNumber j ≤ pieceNumber S.active
def path (j : Piece) (u : ℝ) := p.piece j (S.scale j*u)
def tangent (j : Piece) (u : ℝ) := (S.scale j:ℂ)*p.tangent j (S.scale j*u)
def tip := p.piece S.active S.τ
def puncture : StagePuncture E→ℂ
  | Sum.inl false => 0
  | Sum.inl true => S.tip
  | Sum.inr none => ray 0 p.x
  | Sum.inr (some e) => ray (S.slope e) (S.length e)

theorem scale_pos (j : Piece) : 0<S.scale j := by
  unfold scale; split <;> first | exact S.hτ.1 | norm_num
theorem scale_le_one (j : Piece) : S.scale j≤1 := by
  unfold scale; split <;> first | exact S.hτ.2 | norm_num

theorem scaled_mem_open (j : Piece) {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) :
    S.scale j*u∈Ioo (0:ℝ) 1 := by
  refine ⟨mul_pos (S.scale_pos j) hu.1,?_⟩
  have h : S.scale j*u < S.scale j := by simpa using mul_lt_mul_of_pos_left hu.2 (S.scale_pos j)
  exact h.trans_le (S.scale_le_one j)

theorem path_continuous (j : Piece) : Continuous (S.path j) :=
  (p.continuous_piece j).comp (continuous_const.mul continuous_id)

theorem tangent_continuous (j : Piece) : Continuous (S.tangent j) :=
  continuous_const.mul ((p.tangent_continuous j).comp (continuous_const.mul continuous_id))

theorem path_hasDerivAt (j : Piece) (u : ℝ) :
    HasDerivAt (S.path j) (S.tangent j u) u :=
  p.grow_hasDerivAt_u j (S.scale j) u

theorem tangent_nonzero (j : Piece) (u : ℝ) : S.tangent j u≠0 :=
  p.grow_tangent_nonzero j (S.scale_pos j) u

def punctureRotation (j : Piece) : StagePuncture E→ℂ
  | Sum.inl false => 1
  | Sum.inl true => if j=S.active then -(tangentRotation j) else -(p.pairRotation j S.active)
  | Sum.inr none => horizontalRotation j
  | Sum.inr (some e) => if S.slope e < -p.eps then -(S.slope e:ℂ)-Complex.I else (S.slope e:ℂ)+Complex.I

theorem punctureRotation_positive (j : Piece) (hj : S.valid j)
    (q : StagePuncture E) {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) :
    0 < (S.punctureRotation j q*(S.path j u-S.puncture q)).re := by
  have H := S.scaled_mem_open j hu
  cases q with
  | inl b =>
    cases b
    · simpa [punctureRotation,puncture,path] using p.piece_re_positive j H
    · by_cases h : j=S.active
      · subst j
        have Hτ : S.τ*u<S.τ := by simpa using mul_lt_mul_of_pos_left hu.2 S.hτ.1
        have Hsec := p.same_piece_secant_positive S.active
          (show S.τ*u∈Icc (0:ℝ) 1 from ⟨(mul_pos S.hτ.1 hu.1).le,
            Hτ.le.trans S.hτ.2⟩)
          ⟨S.hτ.1.le,S.hτ.2⟩ Hτ
        have E : -(tangentRotation S.active)*(p.piece S.active (S.τ*u)-p.piece S.active S.τ) =
          tangentRotation S.active*(p.piece S.active S.τ-p.piece S.active (S.τ*u)) := by ring
        rw [show S.punctureRotation S.active (Sum.inl true)=-(tangentRotation S.active) by simp [punctureRotation],
          show S.path S.active u=p.piece S.active (S.τ*u) by simp [path,scale],
          show S.puncture (Sum.inl true)=p.piece S.active S.τ from rfl,E]
        exact Hsec
      · have Hlt : pieceNumber j < pieceNumber S.active :=
          lt_of_le_of_ne hj (fun e => h (pieceNumber_injective e))
        have Hsec := p.ordered_piece_secant_positive j S.active Hlt H S.hτ
        have E : -(p.pairRotation j S.active)*(p.piece j (S.scale j*u)-p.piece S.active S.τ) =
          p.pairRotation j S.active*(p.piece S.active S.τ-p.piece j (S.scale j*u)) := by ring
        simpa only [punctureRotation,puncture,if_neg h,path,tip,E] using Hsec
  | inr o =>
    cases o with
    | none => exact p.horizontal_endpoint_halfplane j H le_rfl
    | some e => exact p.external_endpoint_halfplane j H (S.external e)

def pairRotation (_S : p.GrowthStage E) (j k : Piece) :=
  if j=k then -(tangentRotation j) else -(p.pairRotation j k)

theorem pairRotation_positive (j k : Piece) {u v : ℝ}
    (hjk : pieceNumber j≤pieceNumber k) (hu : u∈Ioo (0:ℝ) 1) (hv : v∈Ioo (0:ℝ) 1)
    (horder : j=k → u<v) :
    0 < (S.pairRotation j k*(S.path j u-S.path k v)).re := by
  have Hu := S.scaled_mem_open j hu
  have Hv := S.scaled_mem_open k hv
  by_cases h : j=k
  · subst k
    have Hsec := p.same_piece_secant_positive j ⟨Hu.1.le,Hu.2.le⟩ ⟨Hv.1.le,Hv.2.le⟩
      (mul_lt_mul_of_pos_left (horder rfl) (S.scale_pos j))
    have E : -(tangentRotation j)*(S.path j u-S.path j v) =
      tangentRotation j*(S.path j v-S.path j u) := by ring
    rw [show S.pairRotation j j=-(tangentRotation j) by simp [pairRotation],E]
    exact Hsec
  · have Hlt := lt_of_le_of_ne hjk (fun E => h (pieceNumber_injective E))
    have Hsec := p.ordered_piece_secant_positive j k Hlt Hu ⟨Hv.1,Hv.2.le⟩
    have E : -(p.pairRotation j k)*(S.path j u-S.path k v) =
      p.pairRotation j k*(S.path k v-S.path j u) := by ring
    rw [show S.pairRotation j k=-(p.pairRotation j k) by simp [pairRotation,h],E]
    exact Hsec

/-- The genuine cell of the moving path: variables are assigned to
nondecreasing pieces, and are ordered inside each individual piece. -/
def cellOrder {n : ℕ} (pieceOf : Fin n→Piece) (i j : Fin n) : Prop :=
  i<j ∧ pieceOf i=pieceOf j

/-- Literal piece cell integral, at the current active growth stage.
Its actual puncture and pair logarithms, tangent amplitude, and geometric
bounds are all instantiated in the preceding theorems. Arbitrary constant
sheet shifts permit the transported logs on each chamber. -/
theorem cell_integral_holomorphic [Fintype E] [DecidableEq E] {n : ℕ}
    (pieceOf : Fin n→Piece) (label : Fin n→StagePuncture E)
    (hvalid : ∀ i, S.valid (pieceOf i)) (hordered : Monotone (pieceNumber ∘ pieceOf))
    (pairs : Finset (Fin n×Fin n)) (hpairs : ∀ q∈pairs, q.1<q.2)
    (sp : Fin n→StagePuncture E→ℂ) (sq : Fin n×Fin n→ℂ)
    (hsp : ∀ i j, Complex.exp (sp i j)=1) (hsq : ∀ q∈pairs, Complex.exp (sq q)=1) :
    let y := fun (t : Fin n→ℝ) i => S.path (pieceOf i) (t i)
    let z := fun t i j => y t i-S.puncture j
    let w := fun t (q : Fin n×Fin n) => y t q.1-y t q.2
    let L := fun t i j => halfplaneLog (S.punctureRotation (pieceOf i) j) (z t i j)+sp i j
    let LP := fun t q => halfplaneLog (S.pairRotation (pieceOf q.1) (pieceOf q.2)) (w t q)+sq q
    let amp := fun (t : Fin n→ℝ) => ∏ i, S.tangent (pieceOf i) (t i)
    AnalyticOnNhd ℂ (fun c => ∫ t in unitChamber (cellOrder pieceOf),
      weightedExp (amp t*rationalPoleProduct label (z t)) (periodLogSum (L t) pairs (LP t)) c
      ∂(cubeMeasure n)) rightHalfPlane := by
  apply regular_piece_integral_holomorphic (fun i => S.path (pieceOf i))
    (fun i => S.tangent (pieceOf i)) S.puncture label pairs (cellOrder pieceOf)
    (fun i => S.punctureRotation (pieceOf i)) (fun q => S.pairRotation (pieceOf q.1) (pieceOf q.2))
    sp sq hsp hsq (fun i => S.path_continuous _) (fun i => S.tangent_continuous _)
    (fun i => S.path_hasDerivAt _) (fun i => S.tangent_nonzero _)
  · intro i j u hu e
    have H := S.punctureRotation_positive (pieceOf i) (hvalid i) j hu
    rw [e,sub_self,mul_zero,Complex.zero_re] at H
    exact lt_irrefl _ H
  · intro t ht i j
    exact S.punctureRotation_positive (pieceOf i) (hvalid i) j (ht.1 i)
  · intro t ht q hq
    refine S.pairRotation_positive (pieceOf q.1) (pieceOf q.2) (hordered (hpairs q hq).le)
      (ht.1 q.1) (ht.1 q.2) ?_
    intro e
    exact ht.2 q.1 q.2 ⟨hpairs q hq,e⟩

end GrowthStage
end ExchangeParams


namespace ExchangeParams
namespace GrowthStage
variable {p : ExchangeParams} {E : Type*} [DecidableEq E] (S : p.GrowthStage E)

abbrev Slot (E : Type*) := Piece ⊕ Option E

def straightSlope : Option E→ℝ
  | none => 0 | some e => S.slope e
def straightLength : Option E→ℝ
  | none => p.x | some e => S.length e

theorem straightLength_pos (o : Option E) : 0<S.straightLength o := by
  cases o
  · exact p.x_pos
  · exact S.length_pos _

theorem straightSlope_injective : Function.Injective S.straightSlope := by
  intro o q H
  cases o <;> cases q
  · rfl
  · change 0=S.slope _ at H
    rename_i e
    rcases S.external e with h|h <;> linarith [p.eps_pos,p.b_pos]
  · change S.slope _=0 at H
    rename_i e
    rcases S.external e with h|h <;> linarith [p.eps_pos,p.b_pos]
  · exact congrArg some (S.slope_inj H)

def slotPath : Slot E→ℝ→ℂ
  | Sum.inl j => S.path j
  | Sum.inr o => fun u => ray (S.straightSlope o) (S.straightLength o*u)
def slotTangent : Slot E→ℝ→ℂ
  | Sum.inl j => S.tangent j
  | Sum.inr o => fun _ => ray (S.straightSlope o) (S.straightLength o)

def slotValid : Slot E→Prop
  | Sum.inl j => S.valid j
  | Sum.inr _ => True

theorem slotPath_continuous (j : Slot E) : Continuous (S.slotPath j) := by
  cases j
  · exact S.path_continuous _
  · exact (continuous_ray _).comp (continuous_const.mul continuous_id)

theorem slotTangent_continuous (j : Slot E) : Continuous (S.slotTangent j) := by
  cases j
  · exact S.tangent_continuous _
  · exact continuous_const

theorem slotPath_hasDerivAt (j : Slot E) (u : ℝ) :
    HasDerivAt (S.slotPath j) (S.slotTangent j u) u := by
  cases j with
  | inl j => exact S.path_hasDerivAt j u
  | inr o =>
    have H : HasDerivAt (fun v => S.straightLength o*v) (S.straightLength o) u := by
      simpa using (hasDerivAt_id' u).const_mul (S.straightLength o)
    exact H.ofReal_comp.mul_const (1+(S.straightSlope o:ℂ)*Complex.I)

theorem slotTangent_nonzero (j : Slot E) (u : ℝ) : S.slotTangent j u≠0 := by
  cases j with
  | inl j => exact S.tangent_nonzero j u
  | inr o => exact ray_nonzero (S.straightLength_pos o)

/-- For different straight rays the rotated half-plane is determined by
the difference of their slopes, independent of either radial length. -/
def rayRayRotation (m l : ℝ) : ℂ :=
  if l<m then -(l:ℂ)-Complex.I else (l:ℂ)+Complex.I

theorem rayRayRotation_positive {m l r s : ℝ} (h : m≠l) (hr : 0<r) :
    0 < (rayRayRotation m l*(ray m r-ray l s)).re := by
  rcases lt_or_gt_of_ne h with h|h
  · simp [rayRayRotation,if_neg (not_lt_of_ge h.le),Complex.mul_re,Complex.sub_re,Complex.sub_im]
    nlinarith [mul_pos (sub_pos.mpr h) hr]
  · simp [rayRayRotation,if_pos h,Complex.mul_re,Complex.sub_re,Complex.sub_im]
    nlinarith [mul_pos (sub_pos.mpr h) hr]

def pieceRayRotation (j : Piece) (o : Option E) : ℂ :=
  match o with
  | none => horizontalRotation j
  | some e => if S.slope e < -p.eps then -(S.slope e:ℂ)-Complex.I else (S.slope e:ℂ)+Complex.I

theorem pieceRayRotation_positive (j : Piece) (o : Option E) {u v : ℝ}
    (hu : u∈Ioo (0:ℝ) 1) (hv : v≤1) :
    0 < (S.pieceRayRotation j o*(S.path j u-ray (S.straightSlope o) (S.straightLength o*v))).re := by
  have H := S.scaled_mem_open j hu
  cases o with
  | none => exact p.horizontal_endpoint_halfplane j H (by
      change p.x*v≤p.x; simpa using mul_le_mul_of_nonneg_left hv p.x_pos.le)
  | some e => exact p.external_endpoint_halfplane j H (S.external e)

/-- The moving tip stays in the same strict separated half-plane relative
to every interior point of a straight ray, including when a smooth
piece has just reached its final endpoint. -/
theorem tip_rayRotation_positive (o : Option E) {v : ℝ} (hv : v∈Ioo (0:ℝ) 1) :
    0 < (S.pieceRayRotation S.active o*(S.tip-ray (S.straightSlope o) (S.straightLength o*v))).re := by
  have hclosed : S.τ∈Icc (0:ℝ) 1 := ⟨S.hτ.1.le,S.hτ.2⟩
  cases o with
  | none =>
    cases hj : S.active with
    | low =>
      simp [pieceRayRotation,tip,hj,horizontalRotation,piece,straightSlope,straightLength,
        Complex.mul_re,Complex.sub_im,Complex.sub_re]
      exact mul_pos p.eps_pos (mul_pos p.x_pos S.hτ.1)
    | circ =>
      simp [pieceRayRotation,tip,hj,horizontalRotation,piece,straightSlope,straightLength,Complex.sub_re]
      have H := p.circle_re_ge hclosed
      linarith [mul_lt_mul_of_pos_left hv.2 p.x_pos]
    | up =>
      simp [pieceRayRotation,tip,hj,horizontalRotation,piece,straightSlope,straightLength,
        Complex.neg_re,Complex.mul_re,Complex.sub_im]
      exact mul_pos p.eps_pos (p.r_pos.trans_le (LoopParams.coord_between_reverse p.r_lt_x.le hclosed).1)
    | connect =>
      simp [pieceRayRotation,tip,hj,horizontalRotation,piece,straightSlope,straightLength,
        Complex.neg_re,Complex.mul_re,Complex.sub_im]
      exact mul_pos p.r_pos (p.eps_pos.trans_le (LoopParams.coord_between p.eps_lt_b.le hclosed).1)
    | tail =>
      simp [pieceRayRotation,tip,hj,horizontalRotation,piece,straightSlope,straightLength,
        Complex.neg_re,Complex.mul_re,Complex.sub_im]
      exact mul_pos p.b_pos (p.r_pos.trans_le (LoopParams.coord_between p.r_lt_R.le hclosed).1)
  | some e =>
    have hRe : 0 < (S.tip).re := by
      cases hj : S.active with
      | low => simp [tip,piece,hj]; exact mul_pos p.x_pos S.hτ.1
      | circ => exact p.x_pos.trans_le (by simpa [tip,hj,piece] using p.circle_re_ge hclosed)
      | up => exact p.r_pos.trans_le (by simpa [tip,hj,piece] using (p.upper_re_closed hclosed).1)
      | connect => simpa [tip,hj,piece] using p.r_pos
      | tail => exact p.r_pos.trans_le (by simpa [tip,hj,piece] using (p.tail_re_closed hclosed).1)
    obtain ⟨_,Hlow,Hhigh⟩ := p.piece_wedge S.active hclosed
    change -p.eps*(S.tip).re≤(S.tip).im at Hlow
    change (S.tip).im≤p.b*(S.tip).re at Hhigh
    rcases S.external e with hm|hm
    · simp [pieceRayRotation,straightSlope,straightLength,if_pos hm,Complex.mul_re,
        Complex.sub_re,Complex.sub_im]
      nlinarith [mul_lt_mul_of_pos_right hm hRe]
    · have hn : ¬S.slope e < -p.eps := by linarith [p.b_pos,p.eps_pos]
      simp [pieceRayRotation,straightSlope,straightLength,if_neg hn,Complex.mul_re,
        Complex.sub_re,Complex.sub_im]
      nlinarith [mul_lt_mul_of_pos_right hm hRe]

def slotPunctureRotation (j : Slot E) (q : StagePuncture E) :=
  match j with
  | Sum.inl j => S.punctureRotation j q
  | Sum.inr o => match q with
      | Sum.inl false => (1:ℂ)
      | Sum.inl true => -(S.pieceRayRotation S.active o)
      | Sum.inr v => if o=v then -1 else rayRayRotation (S.straightSlope o) (S.straightSlope v)

theorem slotPunctureRotation_positive (j : Slot E) (hj : S.slotValid j)
    (q : StagePuncture E) {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) :
    0 < (S.slotPunctureRotation j q*(S.slotPath j u-S.puncture q)).re := by
  cases j with
  | inl j => exact S.punctureRotation_positive j hj q hu
  | inr o =>
    cases q with
    | inl b =>
      cases b
      · simpa [slotPunctureRotation,slotPath,puncture] using mul_pos (S.straightLength_pos o) hu.1
      · have H := S.tip_rayRotation_positive o hu
        change 0 < (-(S.pieceRayRotation S.active o)*
          (ray (S.straightSlope o) (S.straightLength o*u)-S.tip)).re
        convert H using 2 <;> ring
    | inr v =>
      have E : S.puncture (Sum.inr v)=ray (S.straightSlope v) (S.straightLength v) := by cases v <;> rfl
      by_cases h : o=v
      · subst v
        rw [E]
        simp [slotPunctureRotation,slotPath,Complex.neg_re,Complex.sub_re]
        linarith [mul_lt_mul_of_pos_left hu.2 (S.straightLength_pos o)]
      · rw [E]
        simpa [slotPunctureRotation,slotPath,h] using
          rayRayRotation_positive (S.straightSlope_injective.ne h) (mul_pos (S.straightLength_pos o) hu.1)

def slotPairRotation (j k : Slot E) : ℂ :=
  match j,k with
  | Sum.inl j,Sum.inl k => S.pairRotation j k
  | Sum.inl j,Sum.inr o => S.pieceRayRotation j o
  | Sum.inr o,Sum.inl j => -(S.pieceRayRotation j o)
  | Sum.inr o,Sum.inr q => if o=q then -1 else rayRayRotation (S.straightSlope o) (S.straightSlope q)

def slotOrdered : Slot E→Slot E→Prop
  | Sum.inl i,Sum.inl j => pieceNumber i≤pieceNumber j
  | _,_ => True

theorem slotPairRotation_positive (j k : Slot E) {u v : ℝ}
    (hjk : slotOrdered j k) (hu : u∈Ioo (0:ℝ) 1) (hv : v∈Ioo (0:ℝ) 1)
    (horder : j=k → u<v) :
    0 < (S.slotPairRotation j k*(S.slotPath j u-S.slotPath k v)).re := by
  cases j with
  | inl j =>
    cases k with
    | inl k => exact S.pairRotation_positive j k hjk hu hv (fun h => horder (congrArg Sum.inl h))
    | inr o => exact S.pieceRayRotation_positive j o hu hv.2.le
  | inr o =>
    cases k with
    | inl j =>
      have H := S.pieceRayRotation_positive j o hv hu.2.le
      change 0 < (-(S.pieceRayRotation j o)*
        (ray (S.straightSlope o) (S.straightLength o*u)-S.path j v)).re
      convert H using 2 <;> ring
    | inr q =>
      by_cases h : o=q
      · subst q
        simp [slotPairRotation,slotPath,Complex.neg_re,Complex.sub_re]
        exact mul_lt_mul_of_pos_left (horder rfl) (S.straightLength_pos o)
      · simpa [slotPairRotation,slotPath,h] using
          rayRayRotation_positive (S.straightSlope_injective.ne h) (mul_pos (S.straightLength_pos o) hu.1)

def mixedCellOrder {n : ℕ} (slotOf : Fin n→Slot E) (i j : Fin n) : Prop :=
  i<j ∧ slotOf i=slotOf j

/-- The genuine arbitrary cell in the full moving star, including
variables on the retained horizontal arc and every other straight ray.
All branches, compactness bounds, endpoint lower bounds and amplitude
regularity follow from the explicit geometric data. -/
theorem mixed_cell_integral_holomorphic [Fintype E] {n : ℕ}
    (slotOf : Fin n→Slot E) (label : Fin n→StagePuncture E)
    (hvalid : ∀ i, S.slotValid (slotOf i)) (hordered : ∀ i j, i<j → slotOrdered (slotOf i) (slotOf j))
    (pairs : Finset (Fin n×Fin n)) (hpairs : ∀ q∈pairs, q.1<q.2)
    (sp : Fin n→StagePuncture E→ℂ) (sq : Fin n×Fin n→ℂ)
    (hsp : ∀ i j, Complex.exp (sp i j)=1) (hsq : ∀ q∈pairs, Complex.exp (sq q)=1) :
    let y := fun (t : Fin n→ℝ) i => S.slotPath (slotOf i) (t i)
    let z := fun t i j => y t i-S.puncture j
    let w := fun t (q : Fin n×Fin n) => y t q.1-y t q.2
    let L := fun t i j => halfplaneLog (S.slotPunctureRotation (slotOf i) j) (z t i j)+sp i j
    let LP := fun t q => halfplaneLog (S.slotPairRotation (slotOf q.1) (slotOf q.2)) (w t q)+sq q
    let amp := fun (t : Fin n→ℝ) => ∏ i, S.slotTangent (slotOf i) (t i)
    AnalyticOnNhd ℂ (fun c => ∫ t in unitChamber (mixedCellOrder slotOf),
      weightedExp (amp t*rationalPoleProduct label (z t)) (periodLogSum (L t) pairs (LP t)) c
      ∂(cubeMeasure n)) rightHalfPlane := by
  apply regular_piece_integral_holomorphic (fun i => S.slotPath (slotOf i))
    (fun i => S.slotTangent (slotOf i)) S.puncture label pairs (mixedCellOrder slotOf)
    (fun i => S.slotPunctureRotation (slotOf i)) (fun q => S.slotPairRotation (slotOf q.1) (slotOf q.2))
    sp sq hsp hsq (fun i => S.slotPath_continuous _) (fun i => S.slotTangent_continuous _)
    (fun i => S.slotPath_hasDerivAt _) (fun i => S.slotTangent_nonzero _)
  · intro i j u hu e
    have H := S.slotPunctureRotation_positive (slotOf i) (hvalid i) j hu
    rw [e,sub_self,mul_zero,Complex.zero_re] at H
    exact lt_irrefl _ H
  · intro t ht i j
    exact S.slotPunctureRotation_positive (slotOf i) (hvalid i) j (ht.1 i)
  · intro t ht q hq
    refine S.slotPairRotation_positive (slotOf q.1) (slotOf q.2) (hordered _ _ (hpairs q hq))
      (ht.1 q.1) (ht.1 q.2) ?_
    intro e
    exact ht.2 q.1 q.2 ⟨hpairs q hq,e⟩

end GrowthStage
end ExchangeParams


namespace ExchangeParams
namespace GrowthStage
variable {p : ExchangeParams} {E : Type*} [DecidableEq E] (S : p.GrowthStage E)

/-- Actual τ-dependent positions, velocities, tangents and mixed derivatives
for the complete star while one piece grows. Every previously completed
piece and every other straight arc is fixed. -/
def movingPath (j : Slot E) (τ u : ℝ) : ℂ :=
  if j=Sum.inl S.active then p.grow S.active τ u else S.slotPath j u
def movingTangent (j : Slot E) (τ u : ℝ) : ℂ :=
  if j=Sum.inl S.active then p.growTangent S.active τ u else S.slotTangent j u
def movingVelocity (j : Slot E) (τ u : ℝ) : ℂ :=
  if j=Sum.inl S.active then p.growVelocity S.active τ u else 0
def movingMixed (j : Slot E) (τ u : ℝ) : ℂ :=
  if j=Sum.inl S.active then p.growMixed S.active τ u else 0

theorem movingPath_at_stage (j : Slot E) (u : ℝ) :
    S.movingPath j S.τ u=S.slotPath j u := by
  by_cases h : j=Sum.inl S.active
  · subst j; simp [movingPath,slotPath,path,scale,grow]
  · simp [movingPath,h]

theorem movingTangent_at_stage (j : Slot E) (u : ℝ) :
    S.movingTangent j S.τ u=S.slotTangent j u := by
  by_cases h : j=Sum.inl S.active
  · subst j; simp [movingTangent,slotTangent,tangent,scale,growTangent]
  · simp [movingTangent,h]

theorem movingPath_tau (j : Slot E) (τ u : ℝ) :
    HasDerivAt (fun a => S.movingPath j a u) (S.movingVelocity j τ u) τ := by
  by_cases h : j=Sum.inl S.active
  · simpa [movingPath,movingVelocity,h] using p.grow_hasDerivAt_tau S.active τ u
  · simpa [movingPath,movingVelocity,h] using hasDerivAt_const τ (S.slotPath j u)

theorem movingPath_u (j : Slot E) (τ u : ℝ) :
    HasDerivAt (fun a => S.movingPath j τ a) (S.movingTangent j τ u) u := by
  by_cases h : j=Sum.inl S.active
  · simpa [movingPath,movingTangent,h] using p.grow_hasDerivAt_u S.active τ u
  · simpa [movingPath,movingTangent,h] using S.slotPath_hasDerivAt j u

theorem movingMixed_tau (j : Slot E) (τ u : ℝ) :
    HasDerivAt (fun a => S.movingTangent j a u) (S.movingMixed j τ u) τ := by
  by_cases h : j=Sum.inl S.active
  · simpa [movingTangent,movingMixed,h] using p.grow_mixed_tau S.active τ u
  · simpa [movingTangent,movingMixed,h] using hasDerivAt_const τ (S.slotTangent j u)

theorem movingMixed_u (j : Slot E) (τ u : ℝ) :
    HasDerivAt (fun a => S.movingVelocity j τ a) (S.movingMixed j τ u) u := by
  by_cases h : j=Sum.inl S.active
  · simpa [movingVelocity,movingMixed,h] using p.grow_mixed_u S.active τ u
  · simpa [movingVelocity,movingMixed,h] using hasDerivAt_const u (0:ℂ)

def movingPuncture (q : StagePuncture E) (τ : ℝ) : ℂ :=
  if q=Sum.inl true then p.piece S.active τ else S.puncture q
def movingPunctureVelocity (q : StagePuncture E) (τ : ℝ) : ℂ :=
  if q=Sum.inl true then p.tangent S.active τ else 0

theorem movingPuncture_at_stage (q : StagePuncture E) : S.movingPuncture q S.τ=S.puncture q := by
  by_cases h : q=Sum.inl true
  · subst q; simp [movingPuncture,puncture,tip]
  · simp [movingPuncture,h]

theorem movingPuncture_tau (q : StagePuncture E) (τ : ℝ) :
    HasDerivAt (S.movingPuncture q) (S.movingPunctureVelocity q τ) τ := by
  by_cases h : q=Sum.inl true
  · simpa [movingPuncture,movingPunctureVelocity,h] using p.piece_hasDerivAt S.active τ
  · have E : S.movingPuncture q = (fun _ : ℝ => S.puncture q) := by funext a; simp [movingPuncture,h]
    rw [E]
    simpa [movingPunctureVelocity,h] using hasDerivAt_const τ (S.puncture q)

theorem moving_left_velocity (j : Slot E) (τ : ℝ) : S.movingVelocity j τ 0=0 := by
  by_cases h : j=Sum.inl S.active <;> simp [movingVelocity,h]

/-- The explicit moving-star path data meet all chain-rule hypotheses
of R4's actual moving-contour identity at every parameter point. -/
theorem actual_motion_total_derivative {n : ℕ}
    (slotOf : Fin n→Slot E) (H : (Fin n→ℂ)→ℂ) (D : (Fin n→ℂ)→L[ℂ]ℂ)
    (τ : ℝ) (t : Fin n→ℝ) (hH : HasFDerivAt H D (fun i => S.movingPath (slotOf i) τ (t i))) :
    let y := fun i => S.movingPath (slotOf i)
    let tan := fun i => S.movingTangent (slotOf i)
    let vel := fun i => S.movingVelocity (slotOf i)
    let mix := fun i => S.movingMixed (slotOf i) τ (t i)
    HasDerivAt (fun a => pulledKernel H y tan a t)
      (∑ i, fluxDerivative D (H (fun j => y j τ (t j)))
        (fun j => tan j τ (t j)) (fun j => vel j τ (t j)) mix i) τ ∧
    (∀ i, HasDerivAt (coordinatePrimitive H y tan vel τ t i)
      (fluxDerivative D (H (fun j => y j τ (t j)))
        (fun j => tan j τ (t j)) (fun j => vel j τ (t j)) mix i) (t i)) :=
  moving_contour_total_derivative H D _ _ _ τ t _ hH
    (fun i => S.movingPath_tau _ _ _) (fun i => S.movingPath_u _ _ _)
    (fun i => S.movingMixed_tau _ _ _) (fun i => S.movingMixed_u _ _ _)

/-- The literal puncture and pair distances differentiate with exactly the
differences of the actual velocities, including motion of the puncture
at the tip. -/
def movingDistances {n : ℕ} (slotOf : Fin n→Slot E) (t : Fin n→ℝ) (τ : ℝ)
    (i : Fin n) (q : StagePuncture E) :=
  S.movingPath (slotOf i) τ (t i)-S.movingPuncture q τ

def movingPairs {n : ℕ} (slotOf : Fin n→Slot E) (t : Fin n→ℝ) (τ : ℝ)
    (q : Fin n×Fin n) :=
  S.movingPath (slotOf q.1) τ (t q.1)-S.movingPath (slotOf q.2) τ (t q.2)

theorem movingDistances_derivative {n : ℕ} (slotOf : Fin n→Slot E) (t : Fin n→ℝ)
    (i : Fin n) (q : StagePuncture E) (τ : ℝ) :
    HasDerivAt (fun a => S.movingDistances slotOf t a i q)
      (S.movingVelocity (slotOf i) τ (t i)-S.movingPunctureVelocity q τ) τ :=
  (S.movingPath_tau _ _ _).sub (S.movingPuncture_tau q τ)

theorem movingPairs_derivative {n : ℕ} (slotOf : Fin n→Slot E) (t : Fin n→ℝ)
    (q : Fin n×Fin n) (τ : ℝ) :
    HasDerivAt (fun a => S.movingPairs slotOf t a q)
      (S.movingVelocity (slotOf q.1) τ (t q.1)-S.movingVelocity (slotOf q.2) τ (t q.2)) τ :=
  (S.movingPath_tau _ _ _).sub (S.movingPath_tau _ _ _)

end GrowthStage
end ExchangeParams

/-- Actual rotated branch derivative along a real smooth contour motion. -/
theorem halfplaneLog_real_derivative (z : ℝ→ℂ) (rot shift : ℂ) (a : ℝ) (v : ℂ)
    (hz : HasDerivAt z v a) (hpos : 0<(rot*z a).re) :
    HasDerivAt (fun t => halfplaneLog rot (z t)+shift) (v/z a) a := by
  have hrot : rot≠0 := by intro h; rw [h,zero_mul,Complex.zero_re] at hpos; exact lt_irrefl _ hpos
  have hza : z a≠0 := by intro h; rw [h,mul_zero,Complex.zero_re] at hpos; exact lt_irrefl _ hpos
  have H := (Complex.hasDerivAt_log (Or.inl hpos)).hasFDerivAt.restrictScalars ℝ
  have HD := H.comp_hasDerivAt a (hz.const_mul rot)
  have E : (rot*v)*(rot*z a)⁻¹=v/z a := by field_simp; ring
  have HH : HasDerivAt (fun t => Complex.log (rot*z t)) (v/z a) a := by
    have E' : rot*v*((z a)⁻¹*rot⁻¹)=v/z a := by field_simp; ring
    simpa [Function.comp_def,E,E'] using HD
  exact (HH.sub_const (Complex.log rot)).add_const shift

namespace ExchangeParams
namespace GrowthStage
variable {p : ExchangeParams} {E : Type*} [DecidableEq E] (S : p.GrowthStage E)

/-- The actual chosen logarithm of each puncture distance along every
regular moving cell has the required derivative, without an assumed
branch derivative or any artificial pole cutoff. -/
theorem moving_puncture_log_derivative {n : ℕ} (slotOf : Fin n→Slot E)
    (hvalid : ∀ i, S.slotValid (slotOf i))
    (t : Fin n→ℝ) (ht : ∀ i, t i∈Ioo (0:ℝ) 1)
    (i : Fin n) (q : StagePuncture E) (shift : ℂ) :
    HasDerivAt (fun a => halfplaneLog (S.slotPunctureRotation (slotOf i) q)
      (S.movingDistances slotOf t a i q)+shift)
      ((S.movingVelocity (slotOf i) S.τ (t i)-S.movingPunctureVelocity q S.τ)/
        S.movingDistances slotOf t S.τ i q) S.τ := by
  apply halfplaneLog_real_derivative _ _ _ _ _ (S.movingDistances_derivative slotOf t i q S.τ)
  rw [movingDistances,S.movingPath_at_stage,S.movingPuncture_at_stage]
  exact S.slotPunctureRotation_positive _ (hvalid i) q (ht i)

/-- The actual pair branch derivative, with all ordering and separation
data supplied by the literal mixed contour chamber. -/
theorem moving_pair_log_derivative {n : ℕ} (slotOf : Fin n→Slot E)
    (t : Fin n→ℝ) (ht : t∈unitChamber (mixedCellOrder slotOf))
    (q : Fin n×Fin n) (hq : q.1<q.2)
    (hord : slotOrdered (slotOf q.1) (slotOf q.2)) (shift : ℂ) :
    HasDerivAt (fun a => halfplaneLog (S.slotPairRotation (slotOf q.1) (slotOf q.2))
      (S.movingPairs slotOf t a q)+shift)
      ((S.movingVelocity (slotOf q.1) S.τ (t q.1)-S.movingVelocity (slotOf q.2) S.τ (t q.2))/
        S.movingPairs slotOf t S.τ q) S.τ := by
  apply halfplaneLog_real_derivative _ _ _ _ _ (S.movingPairs_derivative slotOf t q S.τ)
  rw [movingPairs,S.movingPath_at_stage,S.movingPath_at_stage]
  exact S.slotPairRotation_positive _ _ hord (ht.1 _) (ht.1 _) (fun e => ht.2 _ _ ⟨hq,e⟩)

end GrowthStage
end ExchangeParams


namespace ExchangeParams
namespace GrowthStage
variable {p : ExchangeParams} {E : Type*} [DecidableEq E] [Fintype E] (S : p.GrowthStage E)

/-- Actual normalized finite-product integrand of a moving cell. Both
the puncture and pair branches are the explicit rotated logarithms,
with arbitrary constant sheet changes. -/
def movingCellKernel {n : ℕ} (slotOf : Fin n→Slot E) (label : Fin n→StagePuncture E)
    (pairs : Finset (Fin n×Fin n)) (c : ℝ) (t : Fin n→ℝ)
    (sp : Fin n→StagePuncture E→ℂ) (sq : Fin n×Fin n→ℂ) (a : ℝ) : ℂ :=
  periodKernel (fun _ => c) label (S.movingDistances slotOf t a)
    (fun i j => halfplaneLog (S.slotPunctureRotation (slotOf i) j) (S.movingDistances slotOf t a i j)+sp i j)
    c pairs (fun q => halfplaneLog (S.slotPairRotation (slotOf q.1) (slotOf q.2)) (S.movingPairs slotOf t a q)+sq q)

/-- At positive stages the local logarithms really exponentiate to the
actual differences on an open time neighborhood. The full product
identity therefore holds locally, sufficient for true differentiation. -/
theorem movingCellKernel_local_exponents {n : ℕ} (slotOf : Fin n→Slot E)
    (hvalid : ∀ i, S.slotValid (slotOf i)) (label : Fin n→StagePuncture E)
    (pairs : Finset (Fin n×Fin n)) (c : ℝ) (t : Fin n→ℝ)
    (ht : t∈unitChamber (mixedCellOrder slotOf))
    (hpairs : ∀ q∈pairs, q.1<q.2) (hord : ∀ q∈pairs, slotOrdered (slotOf q.1) (slotOf q.2))
    (sp : Fin n→StagePuncture E→ℂ) (sq : Fin n×Fin n→ℂ)
    (hsp : ∀ i j, Complex.exp (sp i j)=1) (hsq : ∀ q∈pairs, Complex.exp (sq q)=1) :
    let logs := fun a i j => halfplaneLog (S.slotPunctureRotation (slotOf i) j)
      (S.movingDistances slotOf t a i j)+sp i j
    let pairLogs := fun a (q : Fin n×Fin n) => halfplaneLog
      (S.slotPairRotation (slotOf q.1) (slotOf q.2)) (S.movingPairs slotOf t a q)+sq q
    S.movingCellKernel slotOf label pairs c t sp sq =ᶠ[𝓝 S.τ]
      (fun a => ∏ q : PeriodFactorIndex (StagePuncture E) n pairs,
        Complex.exp ((factorExponent label c q:ℂ)*factorDistance (logs a) (pairLogs a) q)) := by
  dsimp only
  have HP : ∀ᶠ a in 𝓝 S.τ, ∀ i j,
      Complex.exp (halfplaneLog (S.slotPunctureRotation (slotOf i) j)
        (S.movingDistances slotOf t a i j)+sp i j)=S.movingDistances slotOf t a i j := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    let rot := S.slotPunctureRotation (slotOf i) j
    have H : 0<(rot*S.movingDistances slotOf t S.τ i j).re := by
      rw [movingDistances,S.movingPath_at_stage,S.movingPuncture_at_stage]
      exact S.slotPunctureRotation_positive _ (hvalid i) j (ht.1 i)
    have HC : ContinuousAt (fun a => (rot*S.movingDistances slotOf t a i j).re) S.τ :=
      Complex.continuous_re.continuousAt.comp
        (continuousAt_const.mul (S.movingDistances_derivative slotOf t i j S.τ).continuousAt)
    filter_upwards [HC.tendsto.eventually (eventually_gt_nhds H)] with a ha
    have Hrot : rot≠0 := by intro e; rw [e,zero_mul,Complex.zero_re] at H; exact lt_irrefl _ H
    change Complex.exp (halfplaneLog rot _ + sp i j) = _
    rw [Complex.exp_add,hsp i j,mul_one,halfplaneLog_exp Hrot ha]
  -- The absorbed-pole product identity needs only the puncture logs;
  -- actual pair logs are kept literally as in periodKernel.
  filter_upwards [HP] with a ha
  exact periodKernel_as_factor_exp_product label c _ _ pairs _ ha

/-- Explicit moving-cell kernel derivative and uniform bound for real c>2,
using the actual pointwise puncture and pair velocity differences. Neither
differentiability nor boundedness of a reciprocal distance is assumed. -/
theorem movingCellKernel_derivative_bound {n : ℕ} (slotOf : Fin n→Slot E)
    (hvalid : ∀ i, S.slotValid (slotOf i)) (label : Fin n→StagePuncture E)
    (pairs : Finset (Fin n×Fin n)) (c : ℝ) (hc : 2<c) (t : Fin n→ℝ)
    (ht : t∈unitChamber (mixedCellOrder slotOf))
    (hpairs : ∀ q∈pairs, q.1<q.2) (hord : ∀ q∈pairs, slotOrdered (slotOf q.1) (slotOf q.2))
    (sp : Fin n→StagePuncture E→ℂ) (sq : Fin n×Fin n→ℂ)
    (hsp : ∀ i j, Complex.exp (sp i j)=1) (hsq : ∀ q∈pairs, Complex.exp (sq q)=1)
    (B V : ℝ)
    (hdist : ∀ q : PeriodFactorIndex (StagePuncture E) n pairs,
      ‖factorDistance (S.movingDistances slotOf t S.τ) (S.movingPairs slotOf t S.τ) q‖≤B)
    (hvel : ∀ q : PeriodFactorIndex (StagePuncture E) n pairs,
      ‖factorDistance (fun i j => S.movingVelocity (slotOf i) S.τ (t i)-S.movingPunctureVelocity j S.τ)
        (fun r => S.movingVelocity (slotOf r.1) S.τ (t r.1)-S.movingVelocity (slotOf r.2) S.τ (t r.2)) q‖≤V) :
    let Dst := fun a (q : PeriodFactorIndex (StagePuncture E) n pairs) =>
      factorDistance (S.movingDistances slotOf t a) (S.movingPairs slotOf t a) q
    let vel := fun (q : PeriodFactorIndex (StagePuncture E) n pairs) =>
      factorDistance (fun i j => S.movingVelocity (slotOf i) S.τ (t i)-S.movingPunctureVelocity j S.τ)
        (fun r => S.movingVelocity (slotOf r.1) S.τ (t r.1)-S.movingVelocity (slotOf r.2) S.τ (t r.2)) q
    let L := fun a (q : PeriodFactorIndex (StagePuncture E) n pairs) =>
      factorDistance (fun i j => halfplaneLog (S.slotPunctureRotation (slotOf i) j)
        (S.movingDistances slotOf t a i j)+sp i j)
        (fun r => halfplaneLog (S.slotPairRotation (slotOf r.1) (slotOf r.2)) (S.movingPairs slotOf t a r)+sq r) q
    let F := fun q a => Complex.exp ((factorExponent label c q:ℂ)*L a q)
    let D := fun q => F q S.τ*((factorExponent label c q:ℂ)*(vel q/Dst S.τ q))
    let M := fun (q : PeriodFactorIndex (StagePuncture E) n pairs) => B^(factorExponent label c q)
    let N := fun (q : PeriodFactorIndex (StagePuncture E) n pairs) => factorExponent label c q*B^(factorExponent label c q-1)*V
    HasDerivAt (S.movingCellKernel slotOf label pairs c t sp sq)
      (∑ q, (∏ r∈Finset.univ.erase q,F r S.τ)*D q) S.τ ∧
    ‖∑ q, (∏ r∈Finset.univ.erase q,F r S.τ)*D q‖ ≤ ∑ q, (∏ r∈Finset.univ.erase q,M r)*N q := by
  dsimp only
  let Z := fun a (q : PeriodFactorIndex (StagePuncture E) n pairs) =>
    factorDistance (S.movingDistances slotOf t a) (S.movingPairs slotOf t a) q
  let vel := fun (q : PeriodFactorIndex (StagePuncture E) n pairs) =>
    factorDistance (fun i j => S.movingVelocity (slotOf i) S.τ (t i)-S.movingPunctureVelocity j S.τ)
      (fun r => S.movingVelocity (slotOf r.1) S.τ (t r.1)-S.movingVelocity (slotOf r.2) S.τ (t r.2)) q
  let L := fun a (q : PeriodFactorIndex (StagePuncture E) n pairs) =>
    factorDistance (fun i j => halfplaneLog (S.slotPunctureRotation (slotOf i) j)
      (S.movingDistances slotOf t a i j)+sp i j)
      (fun r => halfplaneLog (S.slotPairRotation (slotOf r.1) (slotOf r.2)) (S.movingPairs slotOf t a r)+sq r) q
  have Hder : ∀ q, HasDerivAt (fun a => L a q) (vel q/Z S.τ q) S.τ := by
    intro q
    cases q with
    | inl q => exact S.moving_puncture_log_derivative slotOf hvalid t ht.1 q.1 q.2 (sp q.1 q.2)
    | inr q => exact S.moving_pair_log_derivative slotOf t ht q.1 (hpairs q.1 q.2) (hord q.1 q.2) (sq q.1)
  have Hexp : ∀ q, Complex.exp (L S.τ q)=Z S.τ q := by
    intro q
    cases q with
    | inl q =>
      have H := S.slotPunctureRotation_positive (slotOf q.1) (hvalid q.1) q.2 (ht.1 q.1)
      have hrot : S.slotPunctureRotation (slotOf q.1) q.2≠0 := by intro e; rw [e,zero_mul,Complex.zero_re] at H; exact lt_irrefl _ H
      change Complex.exp (halfplaneLog _ (S.movingDistances slotOf t S.τ q.1 q.2)+sp q.1 q.2)=_
      rw [Complex.exp_add,hsp,mul_one,halfplaneLog_exp hrot (by
        rw [movingDistances,S.movingPath_at_stage,S.movingPuncture_at_stage]; exact H)]
      rfl
    | inr q =>
      have H := S.slotPairRotation_positive _ _ (hord q.1 q.2) (ht.1 q.1.1) (ht.1 q.1.2)
        (fun e => ht.2 _ _ ⟨hpairs q.1 q.2,e⟩)
      have hrot : S.slotPairRotation (slotOf q.1.1) (slotOf q.1.2)≠0 := by intro e; rw [e,zero_mul,Complex.zero_re] at H; exact lt_irrefl _ H
      change Complex.exp (halfplaneLog _ (S.movingPairs slotOf t S.τ q.1)+sq q.1)=_
      rw [Complex.exp_add,hsq q.1 q.2,mul_one,halfplaneLog_exp hrot (by
        rw [movingPairs,S.movingPath_at_stage,S.movingPath_at_stage]; exact H)]
      rfl
  let F := fun q a => Complex.exp ((factorExponent label c q:ℂ)*L a q)
  let D := fun q => F q S.τ*((factorExponent label c q:ℂ)*(vel q/Z S.τ q))
  let M := fun (q : PeriodFactorIndex (StagePuncture E) n pairs) => B^(factorExponent label c q)
  let N := fun (q : PeriodFactorIndex (StagePuncture E) n pairs) => factorExponent label c q*B^(factorExponent label c q-1)*V
  have HD : ∀ q, HasDerivAt (F q) (D q) S.τ := fun q =>
    branchPower_real_hasDerivAt (fun a => L a q) (fun a => Z a q) S.τ (vel q) _ (Hder q)
  have HF : ∀ q, ‖F q S.τ‖≤M q := by
    intro q
    change ‖Complex.exp ((factorExponent label c q:ℂ)*L S.τ q)‖≤_
    rw [branch_power_norm _ _ (Hexp q)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hdist q) (by linarith [factorExponent_gt_one label hc q])
  have HF' : ∀ q, ‖D q‖≤N q := fun q =>
    branchPower_real_derivative_bound (Hexp q) (factorExponent_gt_one label hc q) (hdist q) (hvel q)
  have H := finite_product_real_derivative_bound Finset.univ F D S.τ M N
    (fun q _ => HD q) (fun q _ => HF q) (fun q _ => HF' q)
  refine ⟨H.1.congr_of_eventuallyEq (S.movingCellKernel_local_exponents slotOf hvalid label pairs c t ht hpairs hord sp sq hsp hsq),H.2⟩

end GrowthStage
end ExchangeParams


namespace ExchangeParams
namespace GrowthStage
variable {p : ExchangeParams} {E : Type*} [DecidableEq E] (S : p.GrowthStage E)

theorem movingPuncture_continuous (q : StagePuncture E) :
    Continuous (S.movingPuncture q) :=
  continuous_iff_continuousAt.mpr (fun a => (S.movingPuncture_tau q a).continuousAt)

theorem movingPunctureVelocity_continuous (q : StagePuncture E) :
    Continuous (S.movingPunctureVelocity q) := by
  by_cases h : q=Sum.inl true
  · have H : S.movingPunctureVelocity q=p.tangent S.active := by funext a; simp [movingPunctureVelocity,h]
    rw [H]; exact p.tangent_continuous _
  · have H : S.movingPunctureVelocity q=(fun _ : ℝ=>0) := by funext a; simp [movingPunctureVelocity,h]
    rw [H]; exact continuous_const

/-- All actual moving punctures remain distinct throughout the complete
growth stage. The only excluded case is starting the very first piece
at length zero; that stage actually begins at δ/x>0. Later zero-length
initial pieces have nonzero tips at the previous joint. -/
theorem movingPuncture_injective {a : ℝ} (ha : a∈Icc (0:ℝ) 1)
    (hstart : S.active≠.low ∨ 0<a) :
    Function.Injective (fun q => S.movingPuncture q a) := by
  have Htip : p.piece S.active a ≠ 0 := by
    intro h
    have H := p.piece_zero_only_beginning S.active ha h
    rcases hstart with h|h
    · exact h H.1
    · linarith [H.2]
  have Hray : ∀ o : Option E, p.piece S.active a ≠ ray (S.straightSlope o) (S.straightLength o) := by
    intro o
    cases o with
    | none => exact p.horizontal_ray_disjoint S.active ha ⟨p.x_pos,le_rfl⟩
    | some e => exact p.other_ray_disjoint S.active ha (S.length_pos e) (S.external e)
  have Hray0 : ∀ o : Option E, ray (S.straightSlope o) (S.straightLength o)≠0 :=
    fun o => ray_nonzero (S.straightLength_pos o)
  have Hstatic : ∀ o : Option E, S.movingPuncture (Sum.inr o) a=ray (S.straightSlope o) (S.straightLength o) := by
    intro o; cases o <;> rfl
  have Hbase : S.movingPuncture (Sum.inl false) a=0 := rfl
  have Hmove : S.movingPuncture (Sum.inl true) a=p.piece S.active a := rfl
  intro i j e
  cases i with
  | inl i =>
    cases i <;> cases j with
    | inl j => cases j <;> first | rfl | simp only [Hbase,Hmove] at e; exact (Htip e).elim |
          simp only [Hbase,Hmove] at e; exact (Htip e.symm).elim
    | inr j =>
      simp only [Hbase,Hmove,Hstatic] at e
      first | exact (Hray0 j e.symm).elim | exact (Hray j e).elim
  | inr i =>
    cases j with
    | inl j =>
      cases j <;> simp only [Hbase,Hmove,Hstatic] at e
      · exact (Hray0 i e).elim
      · exact (Hray i e.symm).elim
    | inr j =>
      change S.movingPuncture (Sum.inr i) a=S.movingPuncture (Sum.inr j) a at e
      rw [Hstatic,Hstatic] at e
      by_cases h : i=j
      · subst j; rfl
      · exact (distinct_ray_disjoint (S.straightSlope_injective.ne h) (S.straightLength_pos i) e).elim

end GrowthStage
end ExchangeParams

end AVCheck.ActualMovingContour
