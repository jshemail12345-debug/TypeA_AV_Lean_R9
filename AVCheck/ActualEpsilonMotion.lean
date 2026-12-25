import AVCheck.ActualMovingChart
import AVCheck.ActualCanonicalExchangeInitial

/-! The actual deformation varying the gap epsilon with the two
punctures and all exterior rays fixed. Connector coordinate equals
epsilon, as in the manuscript. Every smooth piece is differentiated
in both coordinates and uses one coherent logarithm sheet. -/
namespace AVCheck.ActualEpsilonMotion
noncomputable section
open Set Filter Complex
open scoped Topology BigOperators
open AVCheck.ActualMovingContour AVCheck.ActualContourTransport
open AVCheck.ActualMovingContour.ExchangeParams AVCheck.ActualMovingContour.ExchangeParams.GrowthStage
open AVCheck.ActualMovingCells AVCheck.ActualMovingCells.GrowthStage
open AVCheck.ActualMovingChart AVCheck.ActualMovingHorizontal
open AVCheck.ActualHorizontalTransport AVCheck.ActualPeriods TypeAAV.ActualRadial
set_option maxHeartbeats 350000
set_option linter.unusedSectionVars false

/-- Positive gap interval and exterior angular separation for all
gaps in that interval. No moving puncture is introduced. -/
structure EpsilonFamily (E : Type*) where
  x : ℝ
  R : ℝ
  b : ℝ
  δ : ℝ
  δpos : 0 < δ
  δx : δ ≤ x
  δR : δ ≤ R
  δb : δ ≤ b
  slope : E→ℝ
  length : E→ℝ
  length_pos : ∀ e,0 < length e
  external : ∀ e,slope e ≤ -δ ∨ b < slope e
  slope_inj : Function.Injective slope

namespace EpsilonFamily
variable {E : Type*} (F : EpsilonFamily E)
variable [DecidableEq E]

def interval : Set ℝ := Ioo 0 F.δ

theorem interval_nonempty : F.interval.Nonempty := ⟨F.δ/2,by
  constructor <;> linarith [F.δpos]⟩

def params (e : ℝ) (he : e∈F.interval) : ExchangeParams where
  x := F.x
  r := e
  eps := e
  b := F.b
  R := F.R
  r_pos := he.1
  r_lt_x := he.2.trans_le F.δx
  r_lt_R := he.2.trans_le F.δR
  eps_pos := he.1
  eps_lt_b := he.2.trans_le F.δb

def stage (e : ℝ) (he : e∈F.interval) : (F.params e he).GrowthStage E where
  active := .tail
  τ := 1
  hτ := by norm_num
  slope := F.slope
  length := F.length
  length_pos := F.length_pos
  external := fun q => (F.external q).imp (fun h => h.trans_lt (neg_lt_neg he.2)) id
  slope_inj := F.slope_inj

def refE : ℝ := F.δ/2

theorem refE_mem : F.refE∈F.interval := ⟨by unfold refE; linarith [F.δpos],by unfold refE; linarith [F.δpos]⟩

def reference : (F.params F.refE F.refE_mem).GrowthStage E := F.stage F.refE F.refE_mem

def xPoint : StagePuncture E→ℂ
  | Sum.inl false => 0
  | Sum.inl true => ray F.b F.R
  | Sum.inr none => ray 0 F.x
  | Sum.inr (some q) => ray (F.slope q) (F.length q)

def epsCurve (j : Piece) (e u : ℝ) : ℂ :=
  match j with
  | .low => ray (-e) (F.x*u)
  | .circ => (F.x:ℂ)+((e*F.x:ℝ):ℂ)*Complex.exp ((LoopParams.angle u:ℂ)*Complex.I)
  | .up => ray e (LoopParams.coord F.x e u)
  | .connect => (e:ℂ)+((e*LoopParams.coord e F.b u:ℝ):ℂ)*Complex.I
  | .tail => ray F.b (LoopParams.coord e F.R u)

def epsTangent (j : Piece) (e u : ℝ) : ℂ :=
  match j with
  | .low => ray (-e) F.x
  | .circ => ((e*F.x:ℝ):ℂ)*Complex.exp ((LoopParams.angle u:ℂ)*Complex.I)*circleK
  | .up => ray e (e-F.x)
  | .connect => ((e*(F.b-e):ℝ):ℂ)*Complex.I
  | .tail => ray F.b (F.R-e)

def epsVelocity (j : Piece) (e u : ℝ) : ℂ :=
  match j with
  | .low => -((F.x*u:ℝ):ℂ)*Complex.I
  | .circ => (F.x:ℂ)*Complex.exp ((LoopParams.angle u:ℂ)*Complex.I)
  | .up => (u:ℂ)*(1+(e:ℂ)*Complex.I)+(LoopParams.coord F.x e u:ℂ)*Complex.I
  | .connect => 1+((LoopParams.coord e F.b u + e*(1-u):ℝ):ℂ)*Complex.I
  | .tail => ray F.b (1-u)

def epsMixed (j : Piece) (e u : ℝ) : ℂ :=
  match j with
  | .low => -(F.x:ℂ)*Complex.I
  | .circ => (F.x:ℂ)*Complex.exp ((LoopParams.angle u:ℂ)*Complex.I)*circleK
  | .up => 1+((2*e-F.x:ℝ):ℂ)*Complex.I
  | .connect => ((F.b-2*e:ℝ):ℂ)*Complex.I
  | .tail => ray F.b (-1)

theorem coord_first_derivative (a b u : ℝ) :
    HasDerivAt (fun e => LoopParams.coord e b u) (1-u) a := by
  unfold LoopParams.coord
  simpa using (((hasDerivAt_id' a).const_mul (1-u)).add_const (u*b))

theorem coord_second_derivative (a b u : ℝ) :
    HasDerivAt (fun e => LoopParams.coord a e u) u b := by
  unfold LoopParams.coord
  simpa [mul_comm] using (((hasDerivAt_id' b).const_mul u).const_add ((1-u)*a))

theorem epsCurve_eq_piece (e : ℝ) (he : e∈F.interval) (j : Piece) (u : ℝ) :
    F.epsCurve j e u = (F.params e he).piece j u := by
  cases j <;> simp [epsCurve,params,ExchangeParams.piece,ExchangeParams.lower,ExchangeParams.circle,
    ExchangeParams.upper,ExchangeParams.connector,ExchangeParams.tail,ExchangeParams.loop,
    LoopParams.arc,LoopParams.radius]

theorem epsTangent_eq_piece (e : ℝ) (he : e∈F.interval) (j : Piece) (u : ℝ) :
    F.epsTangent j e u = (F.params e he).tangent j u := by
  cases j <;> rfl

theorem epsCurve_u (e : ℝ) (he : e∈F.interval) (j : Piece) (u : ℝ) :
    HasDerivAt (F.epsCurve j e) (F.epsTangent j e u) u := by
  rw [funext (F.epsCurve_eq_piece e he j),F.epsTangent_eq_piece e he j]
  exact (F.params e he).piece_hasDerivAt j u

theorem epsCurve_e (j : Piece) (e u : ℝ) :
    HasDerivAt (fun z=>F.epsCurve j z u) (F.epsVelocity j e u) e := by
  cases j
  · unfold epsCurve epsVelocity ray
    have h := (((hasDerivAt_id' e).neg.ofReal_comp).mul_const Complex.I).const_add 1
    convert h.const_mul ((F.x*u:ℝ):ℂ) using 1 <;> push_cast <;> ring
  · unfold epsCurve epsVelocity
    have h := (((hasDerivAt_id' e).const_mul F.x).ofReal_comp.mul_const
      (Complex.exp ((LoopParams.angle u:ℂ)*Complex.I))).const_add (F.x:ℂ)
    convert h using 1 <;> push_cast <;> first | (funext q; ring) | ring
  · unfold epsCurve epsVelocity ray
    have h1 := (coord_second_derivative F.x e u).ofReal_comp
    have h2 := (((hasDerivAt_id' e).ofReal_comp).mul_const Complex.I).const_add 1
    convert h1.mul h2 using 1 <;> push_cast <;> ring
  · unfold epsCurve epsVelocity
    have h1 := (hasDerivAt_id' e).mul (coord_first_derivative e F.b u)
    have h2 := h1.ofReal_comp.mul_const Complex.I
    convert (hasDerivAt_id' e).ofReal_comp.add h2 using 1 <;> push_cast <;> ring
  · unfold epsCurve epsVelocity ray
    exact (coord_first_derivative e F.R u).ofReal_comp.mul_const (1+(F.b:ℂ)*Complex.I)

theorem epsTangent_e (j : Piece) (e u : ℝ) :
    HasDerivAt (fun z=>F.epsTangent j z u) (F.epsMixed j e u) e := by
  cases j
  · unfold epsTangent epsMixed ray
    have h := (((hasDerivAt_id' e).neg.ofReal_comp).mul_const Complex.I).const_add 1
    convert h.const_mul (F.x:ℂ) using 1 <;> push_cast <;> ring
  · unfold epsTangent epsMixed
    have h := (((hasDerivAt_id' e).const_mul F.x).ofReal_comp.mul_const
      (Complex.exp ((LoopParams.angle u:ℂ)*Complex.I))).mul_const circleK
    convert h using 1 <;> push_cast <;> first | (funext q; ring) | ring
  · unfold epsTangent epsMixed ray
    have h1 := ((hasDerivAt_id' e).sub_const F.x).ofReal_comp
    have h2 := (((hasDerivAt_id' e).ofReal_comp).mul_const Complex.I).const_add 1
    convert h1.mul h2 using 1 <;> push_cast <;> ring
  · unfold epsTangent epsMixed
    have h1 := (hasDerivAt_id' e).mul ((hasDerivAt_id' e).const_sub F.b)
    convert h1.ofReal_comp.mul_const Complex.I using 1 <;> push_cast <;> ring
  · unfold epsTangent epsMixed ray
    convert (((hasDerivAt_id' e).const_sub F.R).ofReal_comp).mul_const
      (1+(F.b:ℂ)*Complex.I) using 1 <;> push_cast <;> ring

theorem epsVelocity_u (j : Piece) (e u : ℝ) :
    HasDerivAt (F.epsVelocity j e) (F.epsMixed j e u) u := by
  cases j
  · unfold epsVelocity epsMixed
    have h := (((hasDerivAt_id' u).const_mul F.x).neg.ofReal_comp).mul_const Complex.I
    convert h using 1 <;> push_cast <;> ring
  · unfold epsVelocity epsMixed
    convert (circleExp_derivative u).const_mul (F.x:ℂ) using 1 <;> ring
  · unfold epsVelocity epsMixed
    have h1 := ((hasDerivAt_id' u).ofReal_comp).mul_const (1+(e:ℂ)*Complex.I)
    have h2 := (hasDerivAt_coord F.x e u).ofReal_comp.mul_const Complex.I
    convert h1.add h2 using 1 <;> push_cast <;> ring
  · unfold epsVelocity epsMixed
    have h1 := (hasDerivAt_coord e F.b u).add
      (((hasDerivAt_id' u).const_sub 1).const_mul e)
    convert (h1.ofReal_comp.mul_const Complex.I).const_add 1 using 1 <;> push_cast <;> ring
  · unfold epsVelocity epsMixed ray
    exact ((hasDerivAt_id' u).const_sub 1).ofReal_comp.mul_const (1+(F.b:ℂ)*Complex.I)

/-- Literal variable and exterior paths on each slot of the complete
five-piece system. Exterior slots have zero epsilon velocity. -/
def epsSlotPath (j : Slot E) (e u : ℝ) : ℂ :=
  match j with
  | Sum.inl q => F.epsCurve q e u
  | Sum.inr none => ray 0 (F.x*u)
  | Sum.inr (some q) => ray (F.slope q) (F.length q*u)

def epsSlotTangent (j : Slot E) (e u : ℝ) : ℂ :=
  match j with
  | Sum.inl q => F.epsTangent q e u
  | Sum.inr none => ray 0 F.x
  | Sum.inr (some q) => ray (F.slope q) (F.length q)

def epsSlotVelocity (j : Slot E) (e u : ℝ) : ℂ :=
  match j with
  | Sum.inl q => F.epsVelocity q e u
  | Sum.inr _ => 0

def epsSlotMixed (j : Slot E) (e u : ℝ) : ℂ :=
  match j with
  | Sum.inl q => F.epsMixed q e u
  | Sum.inr _ => 0

theorem stage_scale_one (e : ℝ) (he : e∈F.interval) (j : Piece) :
    (F.stage e he).scale j=1 := by
  simp [stage,scale]

theorem epsSlotPath_eq_stage (e : ℝ) (he : e∈F.interval) (j : Slot E) (u : ℝ) :
    F.epsSlotPath j e u=(F.stage e he).slotPath j u := by
  cases j with
  | inl j => simp [epsSlotPath,slotPath,path,F.stage_scale_one e he j,F.epsCurve_eq_piece e he]
  | inr o => cases o <;> rfl

theorem epsSlotTangent_eq_stage (e : ℝ) (he : e∈F.interval) (j : Slot E) (u : ℝ) :
    F.epsSlotTangent j e u=(F.stage e he).slotTangent j u := by
  cases j with
  | inl j => simp [epsSlotTangent,slotTangent,ExchangeParams.GrowthStage.tangent,
      F.stage_scale_one e he j,F.epsTangent_eq_piece e he]
  | inr o => cases o <;> rfl

theorem epsSlotPath_u (e : ℝ) (he : e∈F.interval) (j : Slot E) (u : ℝ) :
    HasDerivAt (F.epsSlotPath j e) (F.epsSlotTangent j e u) u := by
  rw [funext (F.epsSlotPath_eq_stage e he j),F.epsSlotTangent_eq_stage e he j]
  exact (F.stage e he).slotPath_hasDerivAt j u

theorem epsSlotPath_e (j : Slot E) (e u : ℝ) :
    HasDerivAt (fun z=>F.epsSlotPath j z u) (F.epsSlotVelocity j e u) e := by
  cases j with
  | inl j => exact F.epsCurve_e j e u
  | inr o => cases o <;> exact hasDerivAt_const _ _

theorem epsSlotTangent_e (j : Slot E) (e u : ℝ) :
    HasDerivAt (fun z=>F.epsSlotTangent j z u) (F.epsSlotMixed j e u) e := by
  cases j with
  | inl j => exact F.epsTangent_e j e u
  | inr o => cases o <;> exact hasDerivAt_const _ _

theorem epsSlotVelocity_u (j : Slot E) (e u : ℝ) :
    HasDerivAt (F.epsSlotVelocity j e) (F.epsSlotMixed j e u) u := by
  cases j with
  | inl j => exact F.epsVelocity_u j e u
  | inr o => exact hasDerivAt_const _ _

theorem xPoint_eq_stage (e : ℝ) (he : e∈F.interval) (q : StagePuncture E) :
    F.xPoint q=(F.stage e he).puncture q := by
  cases q with
  | inl b => cases b <;> simp [xPoint,puncture,tip,stage,params,ExchangeParams.piece,tail,LoopParams.coord]
  | inr o => cases o <;> rfl

theorem xPoint_injective : Function.Injective F.xPoint := by
  have H : F.xPoint=(F.reference).puncture := funext (F.xPoint_eq_stage F.refE F.refE_mem)
  rw [H]
  have h := (F.reference).movingPuncture_injective (show (1:ℝ)∈Icc (0:ℝ) 1 by norm_num)
    (Or.inr (by norm_num))
  have hE : (fun q=>(F.reference).movingPuncture q 1) = F.reference.puncture := by
    funext q
    exact (F.reference).movingPuncture_at_stage q
  rw [hE] at h
  exact h

theorem epsCurve_joint_continuous (j : Piece) :
    Continuous (fun z : ℝ×ℝ => F.epsCurve j z.1 z.2) := by
  cases j <;> unfold epsCurve ray LoopParams.coord LoopParams.angle <;> dsimp <;> fun_prop

theorem epsTangent_joint_continuous (j : Piece) :
    Continuous (fun z : ℝ×ℝ => F.epsTangent j z.1 z.2) := by
  cases j <;> unfold epsTangent ray LoopParams.angle circleK <;> dsimp <;> fun_prop

theorem epsVelocity_joint_continuous (j : Piece) :
    Continuous (fun z : ℝ×ℝ => F.epsVelocity j z.1 z.2) := by
  cases j <;> unfold epsVelocity ray LoopParams.coord LoopParams.angle <;> dsimp <;> fun_prop

theorem epsMixed_joint_continuous (j : Piece) :
    Continuous (fun z : ℝ×ℝ => F.epsMixed j z.1 z.2) := by
  cases j <;> unfold epsMixed ray LoopParams.angle circleK <;> dsimp <;> fun_prop

theorem epsSlotPath_joint_continuous (j : Slot E) :
    Continuous (fun z : ℝ×ℝ => F.epsSlotPath j z.1 z.2) := by
  cases j with
  | inl j => exact F.epsCurve_joint_continuous j
  | inr o => cases o <;> unfold epsSlotPath ray <;> dsimp <;> fun_prop

theorem epsSlotTangent_joint_continuous (j : Slot E) :
    Continuous (fun z : ℝ×ℝ => F.epsSlotTangent j z.1 z.2) := by
  cases j with
  | inl j => exact F.epsTangent_joint_continuous j
  | inr o => cases o <;> exact continuous_const

theorem epsSlotVelocity_joint_continuous (j : Slot E) :
    Continuous (fun z : ℝ×ℝ => F.epsSlotVelocity j z.1 z.2) := by
  cases j with
  | inl j => exact F.epsVelocity_joint_continuous j
  | inr o => exact continuous_const

theorem epsSlotMixed_joint_continuous (j : Slot E) :
    Continuous (fun z : ℝ×ℝ => F.epsSlotMixed j z.1 z.2) := by
  cases j with
  | inl j => exact F.epsMixed_joint_continuous j
  | inr o => exact continuous_const


/-- All four internal geometric joins hold even as polynomial
identities of the real epsilon parameter. Their epsilon velocities
therefore also agree. -/
theorem epsPiece_joint (k : ℕ) (hk : k<4) (e : ℝ) :
    F.epsCurve (pieceAt k) e 1=F.epsCurve (pieceAt (k+1)) e 0 := by
  have h0 : Complex.exp (((LoopParams.angle 0:ℝ):ℂ)*Complex.I) = -Complex.I := by
    rw [LoopParams.angle_zero]
    convert Complex.exp_neg_pi_div_two_mul_I using 2
    push_cast
    ring
  have h1 : Complex.exp (((LoopParams.angle 1:ℝ):ℂ)*Complex.I) = Complex.I := by
    rw [LoopParams.angle_one]
    convert Complex.exp_pi_div_two_mul_I using 2
    push_cast
    rfl
  interval_cases k <;> simp [pieceAt,epsCurve,ray,h0,h1,LoopParams.coord_zero,LoopParams.coord_one] <;> ring

theorem epsPiece_velocity_joint (k : ℕ) (hk : k<4) (e : ℝ) :
    F.epsVelocity (pieceAt k) e 1=F.epsVelocity (pieceAt (k+1)) e 0 := by
  have h := F.epsCurve_e (pieceAt k) e 1
  have h' := F.epsCurve_e (pieceAt (k+1)) e 0
  have H : (fun e=>F.epsCurve (pieceAt k) e 1) = fun e=>F.epsCurve (pieceAt (k+1)) e 0 :=
    funext (F.epsPiece_joint k hk)
  rw [H] at h
  exact h.unique h'

theorem epsSlot_joint (a : ArcLabel E) {k : ℕ} (hk : k+1<arcPieces F.reference a) (e : ℝ) :
    F.epsSlotPath (slotAt F.reference a k) e 1 =
      F.epsSlotPath (slotAt F.reference a (k+1)) e 0 := by
  cases a with
  | none =>
    change k+1<5 at hk
    exact F.epsPiece_joint k (by omega) e
  | some q => simp [arcPieces] at hk

theorem epsSlot_velocity_joint (a : ArcLabel E) {k : ℕ} (hk : k+1<arcPieces F.reference a) (e : ℝ) :
    F.epsSlotVelocity (slotAt F.reference a k) e 1 =
      F.epsSlotVelocity (slotAt F.reference a (k+1)) e 0 := by
  cases a with
  | none =>
    change k+1<5 at hk
    exact F.epsPiece_velocity_joint k (by omega) e
  | some q => simp [arcPieces] at hk

def epsArcPath (a : ArcLabel E) (e u : ℝ) : ℂ :=
  F.epsSlotPath (slotAt F.reference a (arcIndex F.reference a u)) e (arcLocal F.reference a u)

def epsArcVelocity (a : ArcLabel E) (e u : ℝ) : ℂ :=
  F.epsSlotVelocity (slotAt F.reference a (arcIndex F.reference a u)) e (arcLocal F.reference a u)

theorem epsArcPath_stage (e : ℝ) (he : e∈F.interval) (a : ArcLabel E) (u : ℝ) :
    F.epsArcPath a e u=arcPath (F.stage e he) a u := by
  unfold epsArcPath arcPath
  rw [F.epsSlotPath_eq_stage e he]
  rfl

theorem epsArcPath_on_closed_cell (a : ArcLabel E) {k : ℕ} (hk : k<arcPieces F.reference a)
    (e : ℝ) {u : ℝ} (hu : u∈Icc (k:ℝ) (k+1:ℝ)) :
    F.epsArcPath a e u=F.epsSlotPath (slotAt F.reference a k) e (u-k) := by
  rcases lt_or_eq_of_le hu.2 with H|H
  · simp [epsArcPath,arcLocal,arcIndex_on_cell F.reference a hk ⟨hu.1,H⟩]
  · subst u
    rw [epsArcPath,arcLocal,arcIndex_at_joint F.reference a hk]
    by_cases hl : k+1<arcPieces F.reference a
    · have E : min (k+1) (arcPieces F.reference a-1)=k+1 := min_eq_left (by omega)
      rw [E]
      push_cast
      simp only [sub_self]
      have He : (k:ℝ)+1-k=1 := by ring
      rw [He,F.epsSlot_joint a hl e]
    · have E : min (k+1) (arcPieces F.reference a-1)=k := by omega
      rw [E]

theorem epsArcVelocity_on_closed_cell (a : ArcLabel E) {k : ℕ} (hk : k<arcPieces F.reference a)
    (e : ℝ) {u : ℝ} (hu : u∈Icc (k:ℝ) (k+1:ℝ)) :
    F.epsArcVelocity a e u=F.epsSlotVelocity (slotAt F.reference a k) e (u-k) := by
  rcases lt_or_eq_of_le hu.2 with H|H
  · simp [epsArcVelocity,arcLocal,arcIndex_on_cell F.reference a hk ⟨hu.1,H⟩]
  · subst u
    rw [epsArcVelocity,arcLocal,arcIndex_at_joint F.reference a hk]
    by_cases hl : k+1<arcPieces F.reference a
    · have E : min (k+1) (arcPieces F.reference a-1)=k+1 := min_eq_left (by omega)
      rw [E]
      push_cast
      simp only [sub_self]
      have He : (k:ℝ)+1-k=1 := by ring
      rw [He,F.epsSlot_velocity_joint a hl e]
    · have E : min (k+1) (arcPieces F.reference a-1)=k := by omega
      rw [E]

/-- Gluing the finite family of actual closed-parameter cells gives
global joint continuity in epsilon and the contour coordinate. -/
theorem epsArcPath_joint_continuous (a : ArcLabel E) :
    ContinuousOn (fun z : ℝ×ℝ => F.epsArcPath a z.1 z.2)
      (univ ×ˢ Icc (0:ℝ) (arcPieces F.reference a:ℝ)) := by
  let f := fun z : ℝ×ℝ => F.epsArcPath a z.1 z.2
  let m := arcPieces F.reference a
  have Hpiece : ∀ k < m, ContinuousOn f (univ ×ˢ Icc (k:ℝ) (k+1:ℝ)) := by
    intro k hk
    exact ((F.epsSlotPath_joint_continuous (slotAt F.reference a k)).comp
      (continuous_fst.prodMk (continuous_snd.sub continuous_const))).continuousOn.congr
        (fun z hz => F.epsArcPath_on_closed_cell a hk z.1 hz.2)
  have H : ∀ M ≤ m, ContinuousOn f (univ ×ˢ Icc (0:ℝ) (M:ℝ)) := by
    intro M hM
    induction M with
    | zero =>
      have Hsub : (univ:Set ℝ)×ˢ Icc (0:ℝ) ((0:ℕ):ℝ) ⊆ univ×ˢ Icc (0:ℝ) (0+1:ℝ) := by
        intro z hz
        have H0 : z.2=0 := by simpa using hz.2
        exact ⟨mem_univ _,by simp [H0]⟩
      apply (Hpiece 0 (arcPieces_pos F.reference a)).mono
      simpa using Hsub
    | succ j ih =>
      have E : (univ:Set ℝ)×ˢ Icc (0:ℝ) (↑(j+1):ℝ) =
          (univ×ˢ Icc 0 (j:ℝ))∪(univ×ˢ Icc (j:ℝ) ((j:ℝ)+1)) := by
        push_cast
        ext z
        simp only [mem_prod,mem_univ,true_and,mem_Icc,mem_union]
        constructor
        · rintro ⟨h0,h1⟩
          rcases le_total z.2 (j:ℝ) with h|h
          · exact Or.inl ⟨h0,h⟩
          · exact Or.inr ⟨h,h1⟩
        · rintro (⟨h0,h1⟩|⟨h0,h1⟩) <;> constructor <;> linarith [show 0≤(j:ℝ) by positivity]
      rw [E]
      exact (ih (Nat.le_of_succ_le hM)).union_isClosed (isClosed_univ.prod isClosed_Icc)
        (isClosed_univ.prod isClosed_Icc) (Hpiece j (Nat.lt_of_succ_le hM))
  exact H m le_rfl

def epsDomain {n : ℕ} (a : Fin n→ArcLabel E) : Set (ℝ×(Fin n→ℝ)) :=
  F.interval ×ˢ globalChamber (fun i=>arcPieces F.reference (a i)) (arcOrder a)

theorem epsDomain_convex {n : ℕ} (a : Fin n→ArcLabel E) : Convex ℝ (F.epsDomain a) :=
  (convex_Ioo _ _).prod (globalChamber_convex _ _)

def epsGlobalPunctureDistance {n : ℕ} (a : Fin n→ArcLabel E)
    (z : ℝ×(Fin n→ℝ)) (i : Fin n) (q : StagePuncture E) : ℂ :=
  F.epsArcPath (a i) z.1 (z.2 i)-F.xPoint q

def epsGlobalPairDistance {n : ℕ} (a : Fin n→ArcLabel E)
    (z : ℝ×(Fin n→ℝ)) (q : Fin n×Fin n) : ℂ :=
  F.epsArcPath (a q.1) z.1 (z.2 q.1)-F.epsArcPath (a q.2) z.1 (z.2 q.2)

theorem epsGlobalPath_continuousOn {n : ℕ} (a : Fin n→ArcLabel E) (i : Fin n) :
    ContinuousOn (fun z : ℝ×(Fin n→ℝ) => F.epsArcPath (a i) z.1 (z.2 i)) (F.epsDomain a) := by
  let P : (ℝ×(Fin n→ℝ))→ℝ×ℝ := fun z => (z.1,z.2 i)
  have hP : Continuous P := continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)
  have HM : MapsTo P (F.epsDomain a) (univ×ˢ Icc (0:ℝ) (arcPieces F.reference (a i):ℝ)) := by
    intro z hz
    exact ⟨mem_univ _,⟨(hz.2.1 i).1.le,(hz.2.1 i).2.le⟩⟩
  have hC : ContinuousOn (fun z : ℝ×ℝ=>F.epsArcPath (a i) z.1 z.2)
      (univ×ˢ Icc (0:ℝ) (arcPieces F.reference (a i):ℝ)) := F.epsArcPath_joint_continuous (a i)
  have hPc : ContinuousOn P (F.epsDomain a) := hP.continuousOn
  change ContinuousOn ((fun z : ℝ×ℝ=>F.epsArcPath (a i) z.1 z.2) ∘ P) (F.epsDomain a)
  exact hC.comp hPc HM

theorem epsGlobalChamber_at_stage {n : ℕ} (a : Fin n→ArcLabel E) {z : ℝ×(Fin n→ℝ)}
    (hz : z∈F.epsDomain a) :
    z.2∈globalChamber (fun i=>arcPieces (F.stage z.1 hz.1) (a i)) (arcOrder a) := by
  have H : (fun i=>arcPieces (F.stage z.1 hz.1) (a i)) =
    (fun i=>arcPieces F.reference (a i)) := by
    funext i
    cases a i <;> rfl
  rw [H]
  exact hz.2

theorem epsGlobalPuncture_nonzero {n : ℕ} (a : Fin n→ArcLabel E) {z : ℝ×(Fin n→ℝ)}
    (hz : z∈F.epsDomain a) (i : Fin n) (q : StagePuncture E) :
    F.epsGlobalPunctureDistance a z i q≠0 := by
  unfold epsGlobalPunctureDistance
  rw [F.epsArcPath_stage z.1 hz.1,F.xPoint_eq_stage z.1 hz.1]
  exact sub_ne_zero.mpr (arcPath_avoids_puncture (F.stage z.1 hz.1) (a i) q
    ((F.epsGlobalChamber_at_stage a hz).1 i))

theorem epsGlobalPair_nonzero {n : ℕ} (a : Fin n→ArcLabel E) {z : ℝ×(Fin n→ℝ)}
    (hz : z∈F.epsDomain a) (q : Fin n×Fin n) (hq : q.1<q.2) :
    F.epsGlobalPairDistance a z q≠0 := by
  unfold epsGlobalPairDistance
  rw [F.epsArcPath_stage z.1 hz.1,F.epsArcPath_stage z.1 hz.1]
  exact sub_ne_zero.mpr (global_pair_nonzero (F.stage z.1 hz.1) a (F.epsGlobalChamber_at_stage a hz) hq)

/-- A genuinely continuous joint branch exists for the full epsilon
family, not merely a principal logarithm chosen separately on each
contour. It may later be aligned to a given reference contour. -/
theorem epsilon_global_period_log_sheets {n : ℕ} (a : Fin n→ArcLabel E)
    (pairs : Finset (Fin n×Fin n)) (hpairs : ∀ q∈pairs, q.1<q.2) :
    ∃ L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ,
    ∃ LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ,
      (∀ i j, ContinuousOn (fun z => L z i j) (F.epsDomain a)) ∧
      (∀ q∈pairs, ContinuousOn (fun z => LP z q) (F.epsDomain a)) ∧
      (∀ z∈F.epsDomain a, ∀ i j, Complex.exp (L z i j)=F.epsGlobalPunctureDistance a z i j) ∧
      (∀ z∈F.epsDomain a, ∀ q∈pairs, Complex.exp (LP z q)=F.epsGlobalPairDistance a z q) := by
  classical
  have HP : ∀ i j, ∃ L : (ℝ×(Fin n→ℝ))→ℂ, ContinuousOn L (F.epsDomain a) ∧
      ∀ z∈F.epsDomain a, Complex.exp (L z)=F.epsGlobalPunctureDistance a z i j := by
    intro i j
    exact exists_log_lift_convex_any (F.epsDomain_convex a) _
      ((F.epsGlobalPath_continuousOn a i).sub continuousOn_const)
      (fun z hz=>F.epsGlobalPuncture_nonzero a hz i j)
  have HQ : ∀ q : Fin n×Fin n, ∃ L : (ℝ×(Fin n→ℝ))→ℂ,
      q∈pairs → ContinuousOn L (F.epsDomain a) ∧ ∀ z∈F.epsDomain a,
      Complex.exp (L z)=F.epsGlobalPairDistance a z q := by
    intro q
    by_cases hq : q∈pairs
    · obtain ⟨L,HL,HE⟩ := exists_log_lift_convex_any (F.epsDomain_convex a) _
        ((F.epsGlobalPath_continuousOn a q.1).sub (F.epsGlobalPath_continuousOn a q.2))
        (fun z hz=>F.epsGlobalPair_nonzero a hz q (hpairs q hq))
      exact ⟨L,fun _=>⟨HL,HE⟩⟩
    · exact ⟨fun _=>0,fun h=>(hq h).elim⟩
  choose L hL hE using HP
  choose LP hLP using HQ
  exact ⟨fun z i j=>L i j z,fun z q=>LP q z,hL,fun q hq=>(hLP q hq).1,
    fun z hz i j=>hE i j z hz,fun z hz q hq=>(hLP q hq).2 z hz⟩

theorem epsGlobalChamber_nonempty {n : ℕ} (a : Fin n→ArcLabel E) :
    (globalChamber (fun i=>arcPieces F.reference (a i)) (arcOrder a)).Nonempty := by
  refine ⟨AVCheck.ActualExchangeChambers.orderedPoint,?_⟩
  constructor
  · intro i
    have h:=AVCheck.ActualExchangeChambers.orderedPoint_mem i
    exact ⟨h.1,h.2.trans_le (by exact_mod_cast (arcPieces_pos F.reference (a i)))⟩
  · intro i j hij
    exact AVCheck.ActualExchangeChambers.orderedPoint_strict hij.1

/-- The coherent lift can be made to agree on the entire ordered
chamber with any prescribed reference branch at a single positive
epsilon, not merely with a branch value at a chosen point. -/
theorem epsilon_log_lift_aligned {n : ℕ} (a : Fin n→ArcLabel E)
    (e0 : ℝ) (he0 : e0∈F.interval)
    (d : (ℝ×(Fin n→ℝ))→ℂ)
    (hd : ContinuousOn d (F.epsDomain a)) (hnz : ∀ z∈F.epsDomain a,d z≠0)
    (b : (Fin n→ℝ)→ℂ)
    (hb : ContinuousOn b (globalChamber (fun i=>arcPieces F.reference (a i)) (arcOrder a)))
    (hexp : ∀ t∈globalChamber (fun i=>arcPieces F.reference (a i)) (arcOrder a),
      Complex.exp (b t)=d (e0,t)) :
    ∃ G : (ℝ×(Fin n→ℝ))→ℂ, ContinuousOn G (F.epsDomain a) ∧
      (∀ z∈F.epsDomain a,Complex.exp (G z)=d z) ∧
      ∀ t∈globalChamber (fun i=>arcPieces F.reference (a i)) (arcOrder a),G (e0,t)=b t := by
  let C := globalChamber (fun i=>arcPieces F.reference (a i)) (arcOrder a)
  obtain ⟨s,hs⟩ := F.epsGlobalChamber_nonempty a
  obtain ⟨A,hA,hAE⟩ := exists_log_lift_convex_any (F.epsDomain_convex a) d hd hnz
  let shift := b s-A (e0,s)
  have Hs : Complex.exp shift=1 := by
    unfold shift
    rw [Complex.exp_sub,hexp s hs,hAE (e0,s) ⟨he0,hs⟩,
      div_self (hnz (e0,s) ⟨he0,hs⟩)]
  refine ⟨fun z=>A z+shift,hA.add continuousOn_const,?_,?_⟩
  · intro z hz
    rw [Complex.exp_add,hAE z hz,Hs,mul_one]
  · intro t ht
    have hmap : MapsTo (fun v : Fin n→ℝ => (e0,v)) C (F.epsDomain a) := fun _ hv=>⟨he0,hv⟩
    have hAC : ContinuousOn (fun v : Fin n→ℝ => A (e0,v)) C :=
      hA.comp' (continuous_const.prodMk continuous_id).continuousOn hmap
    have H := log_branch_difference_convex (globalChamber_convex _ _) b
      (fun v=>A (e0,v)) hb hAC
      (fun v hv=>(hexp v hv).trans (hAE _ (hmap hv)).symm) ht hs
    dsimp [shift]
    linear_combination -H

/-- Aligned simultaneous sheets, retaining all the prescribed
reference branches (one sheet per puncture and pair, independently
of the row labels). -/
theorem epsilon_global_period_log_sheets_aligned {n : ℕ} (a : Fin n→ArcLabel E)
    (pairs : Finset (Fin n×Fin n)) (hpairs : ∀ q∈pairs,q.1<q.2)
    (e0 : ℝ) (he0 : e0∈F.interval)
    (B : (Fin n→ℝ)→Fin n→StagePuncture E→ℂ) (BP : (Fin n→ℝ)→(Fin n×Fin n)→ℂ)
    (hB : ∀ i j,ContinuousOn (fun t=>B t i j)
      (globalChamber (fun i=>arcPieces F.reference (a i)) (arcOrder a)))
    (hBP : ∀ q∈pairs,ContinuousOn (fun t=>BP t q)
      (globalChamber (fun i=>arcPieces F.reference (a i)) (arcOrder a)))
    (hE : ∀ t∈globalChamber (fun i=>arcPieces F.reference (a i)) (arcOrder a),∀ i j,
      Complex.exp (B t i j)=F.epsGlobalPunctureDistance a (e0,t) i j)
    (hEP : ∀ t∈globalChamber (fun i=>arcPieces F.reference (a i)) (arcOrder a),∀ q∈pairs,
      Complex.exp (BP t q)=F.epsGlobalPairDistance a (e0,t) q) :
    ∃ L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ,
    ∃ LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ,
      (∀ i j, ContinuousOn (fun z => L z i j) (F.epsDomain a)) ∧
      (∀ q∈pairs, ContinuousOn (fun z => LP z q) (F.epsDomain a)) ∧
      (∀ z∈F.epsDomain a, ∀ i j, Complex.exp (L z i j)=F.epsGlobalPunctureDistance a z i j) ∧
      (∀ z∈F.epsDomain a, ∀ q∈pairs, Complex.exp (LP z q)=F.epsGlobalPairDistance a z q) ∧
      (∀ t∈globalChamber (fun i=>arcPieces F.reference (a i)) (arcOrder a),∀ i j,L (e0,t) i j=B t i j) ∧
      (∀ t∈globalChamber (fun i=>arcPieces F.reference (a i)) (arcOrder a),∀ q∈pairs,LP (e0,t) q=BP t q) := by
  classical
  have H1 (i : Fin n) (j : StagePuncture E) := F.epsilon_log_lift_aligned a e0 he0
    (fun z=>F.epsGlobalPunctureDistance a z i j) ((F.epsGlobalPath_continuousOn a i).sub continuousOn_const)
    (fun _ hz=>F.epsGlobalPuncture_nonzero a hz i j) (fun t=>B t i j) (hB i j) (fun t ht=>hE t ht i j)
  choose G hGc hGe hGa using H1
  have H2 : ∀ q : Fin n×Fin n, ∃ P : (ℝ×(Fin n→ℝ))→ℂ, q∈pairs →
      ContinuousOn P (F.epsDomain a) ∧ (∀ z∈F.epsDomain a,Complex.exp (P z)=F.epsGlobalPairDistance a z q) ∧
      ∀ t∈globalChamber (fun i=>arcPieces F.reference (a i)) (arcOrder a),P (e0,t)=BP t q := by
    intro q
    by_cases hq : q∈pairs
    · obtain ⟨P,hPc,hPe,hPa⟩ := F.epsilon_log_lift_aligned a e0 he0
        (fun z=>F.epsGlobalPairDistance a z q)
        ((F.epsGlobalPath_continuousOn a q.1).sub (F.epsGlobalPath_continuousOn a q.2))
        (fun _ hz=>F.epsGlobalPair_nonzero a hz q (hpairs q hq)) (fun t=>BP t q) (hBP q hq)
        (fun t ht=>hEP t ht q hq)
      exact ⟨P,fun _=>⟨hPc,hPe,hPa⟩⟩
    · exact ⟨fun _=>0,fun h=>(hq h).elim⟩
  choose P hP using H2
  exact ⟨fun z i j=>G i j z,fun z q=>P q z,hGc,fun q hq=>(hP q hq).1,
    fun z hz i j=>hGe i j z hz,fun z hz q hq=>(hP q hq).2.1 z hz,
    fun t ht i j=>hGa i j t ht,fun t ht q hq=>(hP q hq).2.2 t ht⟩

variable [Fintype E] {n : ℕ}

def epsChart (a : Fin n→ArcLabel E) (k : cellOf F.reference a)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ) :
    MovingCell n (StagePuncture E) where
  x _ q := F.xPoint q
  xVel _ _ := 0
  y i := F.epsSlotPath (slotOf F.reference a k i)
  tan i := F.epsSlotTangent (slotOf F.reference a k i)
  vel i := F.epsSlotVelocity (slotOf F.reference a k i)
  mixed i := F.epsSlotMixed (slotOf F.reference a k i)
  logs e t := L (e,cellTranslate k t)
  pairLogs e t q := LP (e,cellTranslate k t) q+(Real.pi:ℂ)*Complex.I

theorem epsChart_position (a : Fin n→ArcLabel E) (k : cellOf F.reference a)
    (e : ℝ) (t : Fin n→ℝ) (i : Fin n) (hi : t i∈Ioo (0:ℝ) 1) :
    F.epsArcPath (a i) e (cellTranslate k t i)=F.epsSlotPath (slotOf F.reference a k i) e (t i) := by
  have H : cellTranslate k t i∈Icc ((k i).val:ℝ) ((k i).val+1:ℝ) := by
    rw [cellTranslate_apply]
    exact ⟨by linarith [hi.1],by linarith [hi.2]⟩
  rw [F.epsArcPath_on_closed_cell _ (k i).isLt e H,cellTranslate_apply,add_sub_cancel_right]
  rfl

theorem epsChart_domain (a : Fin n→ArcLabel E) (k : cellOf F.reference a)
    (hk : admissibleCell (arcOrder a) k) (e : ℝ) (he : e∈F.interval)
    (t : Fin n→ℝ) (ht : t∈unitChamber (mixedCellOrder (slotOf F.reference a k))) :
    (e,cellTranslate k t)∈F.epsDomain a :=
  ⟨he,(openCell_subset_boundaryDomain F.reference a k hk ht).2⟩

theorem epsChart_regular (a : Fin n→ArcLabel E) (k : cellOf F.reference a)
    (hk : admissibleCell (arcOrder a) k)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
    (hL : ∀ i j, ContinuousOn (fun z => L z i j) (F.epsDomain a))
    (hLP : ∀ q∈orderedPairs n, ContinuousOn (fun z => LP z q) (F.epsDomain a))
    (hexp : ∀ z∈F.epsDomain a, ∀ i j, Complex.exp (L z i j)=F.epsGlobalPunctureDistance a z i j)
    (hexpp : ∀ z∈F.epsDomain a, ∀ q∈orderedPairs n, Complex.exp (LP z q)=F.epsGlobalPairDistance a z q)
    (tau : ℝ) (htau : tau∈F.interval) (t : Fin n→ℝ)
    (ht : t∈unitChamber (mixedCellOrder (slotOf F.reference a k))) :
    (F.epsChart a k L LP).Regular tau t := by
  classical
  let C := F.epsChart a k L LP
  let D := F.interval ×ˢ unitChamber (mixedCellOrder (slotOf F.reference a k))
  let f : ℝ×(Fin n→ℝ) → ℝ×(Fin n→ℝ) := fun z => (z.1,cellTranslate k z.2)
  have hD : IsOpen D := (show IsOpen F.interval from isOpen_Ioo).prod (unitChamber_open_local _)
  have hmap : MapsTo f D (F.epsDomain a) := fun z hz => F.epsChart_domain a k hk z.1 hz.1 z.2 hz.2
  have hfc : Continuous f := continuous_fst.prodMk ((cellTranslate_continuous k).comp continuous_snd)
  have hpos (z : ℝ×(Fin n→ℝ)) (hz : z∈D) (i : Fin n) :
      F.epsArcPath (a i) z.1 (cellTranslate k z.2 i)=C.values z.1 z.2 i :=
    F.epsChart_position a k z.1 z.2 i (hz.2.1 i)
  have hp (z : ℝ×(Fin n→ℝ)) (hz : z∈D) (i : Fin n) (j : StagePuncture E) :
      Complex.exp (C.logs z.1 z.2 i j)=C.values z.1 z.2 i-C.x z.1 j := by
    change Complex.exp (L (f z) i j)=_
    rw [hexp _ (hmap hz)]
    unfold epsGlobalPunctureDistance
    rw [hpos z hz i]
    rfl
  have hq (z : ℝ×(Fin n→ℝ)) (hz : z∈D) (q : Fin n×Fin n) (hq : q∈orderedPairs n) :
      Complex.exp (C.pairLogs z.1 z.2 q)=C.values z.1 z.2 q.2-C.values z.1 z.2 q.1 := by
    change Complex.exp (LP (f z) q + (Real.pi:ℂ)*Complex.I)=_
    rw [Complex.exp_add,hexpp _ (hmap hz) _ hq,Complex.exp_pi_mul_I]
    unfold epsGlobalPairDistance
    change (F.epsArcPath (a q.1) z.1 (cellTranslate k z.2 q.1) -
      F.epsArcPath (a q.2) z.1 (cellTranslate k z.2 q.2)) * (-1) = _
    rw [hpos z hz q.1,hpos z hz q.2]
    ring
  have hsheet (z : ℝ×(Fin n→ℝ)) (hz : z∈D) :
      ∀ q, Complex.exp (C.sheets z.1 z.2 q)=phiArg (C.x z.1) (C.values z.1 z.2) q :=
    sheetLogs_exp n _ _ _ _ (hp z hz) (hq z hz)
  have hsc (q : PhiIndex (Fin n) (StagePuncture E)) : ContinuousOn (fun z : ℝ×(Fin n→ℝ) => C.sheets z.1 z.2 q) D := by
    rcases q with ⟨i,j⟩ | ⟨i,j⟩
    · exact (hL i j).comp hfc.continuousOn hmap
    · by_cases hij : i<j
      · simpa [C,epsChart,MovingCell.sheets,sheetLogs,hij] using ((hLP (i,j) (by simp [orderedPairs,hij])).comp hfc.continuousOn hmap).add continuousOn_const
      · simpa [C,epsChart,MovingCell.sheets,sheetLogs,hij] using (continuousOn_const : ContinuousOn (fun _ : ℝ×(Fin n→ℝ) => (0:ℂ)) D)
  have hz : (tau,t)∈D := ⟨htau,ht⟩
  have hnt : ∀ᶠ s in 𝓝 tau, (s,t)∈D :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hD.mem_nhds hz)
  have hnu (i : Fin n) : ∀ᶠ u in 𝓝 (t i), (tau,Function.update t i u)∈D := by
    have hcont : Continuous (fun u : ℝ => (tau,Function.update t i u)) :=
      continuous_const.prodMk ((continuous_const : Continuous (fun _ : ℝ => t)).update i continuous_id)
    have H : (tau,Function.update t i (t i))=(tau,t) := by simp
    exact hcont.continuousAt.preimage_mem_nhds (by rw [H]; exact hD.mem_nhds hz)
  refine ⟨?_,?_,?_,fun j => hasDerivAt_const _ _,fun i => F.epsSlotPath_e _ _ _,
    fun i => F.epsSlotPath_u tau htau _ _,fun i => F.epsSlotTangent_e _ _ _,fun i => F.epsSlotVelocity_u _ _ _,
    ?_,?_,?_,?_⟩
  · exact F.xPoint_injective
  · intro i j e
    rcases lt_trichotomy i j with h|h|h
    · have H := Complex.exp_ne_zero (C.pairLogs tau t (i,j))
      rw [hq (tau,t) hz (i,j) (by simp [orderedPairs,h]),e,sub_self] at H
      exact (H rfl).elim
    · exact h
    · have H := Complex.exp_ne_zero (C.pairLogs tau t (j,i))
      rw [hq (tau,t) hz (j,i) (by simp [orderedPairs,h]),e,sub_self] at H
      exact (H rfl).elim
  · intro i j
    intro e
    have H := Complex.exp_ne_zero (C.logs tau t i j)
    rw [hp (tau,t) hz i j,e,sub_self] at H
    exact H rfl
  · intro q
    have hc : ContinuousAt (fun s : ℝ => (s,t)) tau := (continuous_id.prodMk continuous_const).continuousAt
    have hh := (hsc q).continuousAt (hD.mem_nhds hz)
    have H := ContinuousAt.comp (f:=fun s : ℝ => (s,t)) (x:=tau) hh hc
    exact H
  · intro q
    filter_upwards [hnt] with s hs
    exact hsheet (s,t) hs q
  · intro i q
    have hcont : Continuous (fun u : ℝ => (tau,Function.update t i u)) :=
      continuous_const.prodMk ((continuous_const : Continuous (fun _ : ℝ => t)).update i continuous_id)
    have H : (tau,Function.update t i (t i))=(tau,t) := by simp
    have ha := (hsc q).continuousAt (hD.mem_nhds hz)
    rw [← H] at ha
    have hc : ContinuousAt (fun u : ℝ => (tau,Function.update t i u)) (t i) := hcont.continuousAt
    have H2 := ContinuousAt.comp (f:=fun u : ℝ => (tau,Function.update t i u)) (x:=t i) ha hc
    exact H2
  · intro i q
    filter_upwards [hnu i] with u hu
    exact hsheet (tau,Function.update t i u) hu q

end EpsilonFamily
end
end AVCheck.ActualEpsilonMotion
