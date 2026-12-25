import AVCheck.ActualMovingChartBounds
import AVCheck.ActualCanonicalFlux
import AVCheck.ActualCanonicalExchangeInitial
import AVCheck.ActualMovingHorizontal

/-! Literal affine straight-star stages before and after the five-piece
adjacent exchange, with actual contour time and variable derivatives and
continuous transport of the input logarithm sheets. -/
namespace AVCheck.ActualStraightMotion
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology BigOperators
open AVCheck.ActualMovingContour AVCheck.ActualContourTransport AVCheck.ActualMovingCells
open AVCheck.ActualPeriodDilation AVCheck.ActualPeriodIndependence AVCheck.ActualPeriodBasis
open AVCheck.ActualHighExchangePath AVCheck.ActualCanonicalBase
open AVCheck.ActualMovingHorizontal AVCheck.ActualHorizontalTransport
open TypeAAV.ActualRadial AVCheck.ActualPeriods AVCheck.ActualTransportODE
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
variable {L n : ℕ}

def affineEnds (z w : Fin L → ℂ) (s : ℝ) (i : Fin L) : ℂ :=
  (1-(s:ℂ))*z i+(s:ℂ)*w i
def affineVel (z w : Fin L → ℂ) (i : Fin L) : ℂ := w i-z i
@[simp] theorem affineEnds_zero (z w : Fin L→ℂ) : affineEnds z w 0=z := by
  funext i; simp [affineEnds]
@[simp] theorem affineEnds_one (z w : Fin L→ℂ) : affineEnds z w 1=w := by
  funext i; simp [affineEnds]

theorem affineEnds_deriv (z w : Fin L→ℂ) (s : ℝ) (i : Fin L) :
    HasDerivAt (fun t => affineEnds z w t i) (affineVel z w i) s := by
  have h := (Complex.ofRealCLM.hasDerivAt (x:=s)).const_mul (w i-z i)
  have E : (fun t => affineEnds z w t i) = (fun t : ℝ => z i+(w i-z i)*(t:ℂ)) := by
    funext t; unfold affineEnds; ring
  rw [E]
  simpa [affineVel] using h.const_add (z i)

theorem affineEnds_continuous (z w : Fin L→ℂ) : Continuous (affineEnds z w) := by
  apply continuous_pi
  intro i
  unfold affineEnds
  fun_prop

structure StraightStage (L : ℕ) where
  start : Fin L→ℂ
  finish : Fin L→ℂ
  nonzero : ∀ s∈Icc (0:ℝ) 1, ∀ i, affineEnds start finish s i≠0
  separate : ∀ s∈Icc (0:ℝ) 1, ∀ i j, i≠j → ∀ u v : ℝ, 0<u → 0<v →
    (u:ℂ)*affineEnds start finish s i ≠ (v:ℂ)*affineEnds start finish s j

namespace StraightStage
def ends (S : StraightStage L) := affineEnds S.start S.finish
def velocities (S : StraightStage L) := affineVel S.start S.finish
def pos (S : StraightStage L) (s : ℝ) := puncturePoint (S.ends s)
def vel (S : StraightStage L) (_ : ℝ) := puncturePoint S.velocities

theorem pos_injective (S : StraightStage L) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    Function.Injective (S.pos s) := by
  intro i j
  refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
  · intro _; rfl
  · intro h; exact (S.nonzero s hs j h.symm).elim
  · intro h; exact (S.nonzero s hs i h).elim
  · intro h
    by_contra H
    have hij : i≠j := fun e=>H (congrArg Fin.succ e)
    exact S.separate s hs i j hij 1 1 (by norm_num) (by norm_num) (by simpa [pos,puncturePoint,ends] using h)

theorem pos_continuous (S : StraightStage L) : Continuous S.pos := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun i=>?_) i
  · exact continuous_const
  · exact (continuous_apply i).comp (affineEnds_continuous S.start S.finish)

theorem pos_derivative (S : StraightStage L) (s : ℝ) (i : Fin (L+1)) :
    HasDerivAt (fun t=>S.pos t i) (S.vel s i) s := by
  refine Fin.cases ?_ (fun i=>?_) i
  · exact hasDerivAt_const s (0:ℂ)
  · exact affineEnds_deriv S.start S.finish s i

def concrete (S : StraightStage L) : ConcreteRadialStage (L+1) where
  duration := 1
  duration_nonneg := zero_le_one
  position := S.pos
  velocity := S.vel
  position_continuous := S.pos_continuous.continuousOn
  velocity_continuous := continuousOn_const
  regular := fun _ h => S.pos_injective h
  differentiable := fun t _ i => S.pos_derivative t i

@[simp] theorem concrete_start (S : StraightStage L) :
    S.concrete.position 0=puncturePoint S.start := by simp [concrete,pos,ends]
@[simp] theorem concrete_finish (S : StraightStage L) :
    S.concrete.position S.concrete.duration=puncturePoint S.finish := by simp [concrete,pos,ends]

theorem points_distinct (S : StraightStage L) (b : Fin n→Fin L)
    {s : ℝ} (hs : s∈Icc (0:ℝ) 1) {t : Fin n→ℝ} (ht : t∈orderedRayChamber b) :
    Function.Injective (straightPoint (S.ends s) b t) := by
  intro i j h
  by_cases hbij : b i=b j
  · have H : t i=t j := by
      have H' : (t i:ℂ)=(t j:ℂ) := mul_right_cancel₀ (S.nonzero s hs (b j)) (by
        simpa [straightPoint,hbij] using h)
      exact_mod_cast H'
    rcases lt_trichotomy i j with e|e|e
    · exact (ne_of_lt (ht.2 i j ⟨hbij,e⟩) H).elim
    · exact e
    · exact (ne_of_lt (ht.2 j i ⟨hbij.symm,e⟩) H.symm).elim
  · exact (S.separate s hs (b i) (b j) hbij (t i) (t j) (ht.1 i).1 (ht.1 j).1 h).elim

theorem points_disjoint (S : StraightStage L) (b : Fin n→Fin L)
    {s : ℝ} (hs : s∈Icc (0:ℝ) 1) {t : Fin n→ℝ} (ht : t∈orderedRayChamber b)
    (i : Fin n) (j : Fin (L+1)) :
    straightPoint (S.ends s) b t i≠S.pos s j := by
  refine Fin.cases ?_ (fun j=>?_) j
  · exact mul_ne_zero (by exact_mod_cast (ht.1 i).1.ne') (S.nonzero s hs (b i))
  · by_cases h : b i=j
    · intro e
      have E : (t i:ℂ)=(1:ℂ) := mul_right_cancel₀ (S.nonzero s hs j) (by
        simpa [straightPoint,pos,puncturePoint,h] using e)
      exact (ht.1 i).2.ne (by exact_mod_cast E)
    · intro e
      apply S.separate s hs (b i) j h (t i) 1 (ht.1 i).1 (by norm_num)
      simpa [straightPoint,pos,puncturePoint] using e
end StraightStage

theorem affineEnds_ray_length (m a b s : ℝ) :
    (1-(s:ℂ))*ray m a + (s:ℂ)*ray m b=ray m (LoopParams.coord a b s) := by
  unfold ray LoopParams.coord; push_cast; ring
theorem affineEnds_ray_slope (m a d s : ℝ) :
    (1-(s:ℂ))*ray m d + (s:ℂ)*ray a d=ray (LoopParams.coord m a s) d := by
  unfold ray LoopParams.coord; push_cast; ring
theorem scalar_ray (u m r : ℝ) : (u:ℂ)*ray m r=ray m (r*u) := by
  unfold ray; push_cast; ring

def lengthMotion (m a b : Fin L→ℝ) (hm : Function.Injective m)
    (ha : ∀ i,0<a i) (hb : ∀ i,0<b i) : StraightStage L where
  start := fun i=>ray (m i) (a i)
  finish := fun i=>ray (m i) (b i)
  nonzero s hs i := by
    rw [affineEnds,affineEnds_ray_length]
    exact ray_nonzero (coord_pos (ha i) (hb i) hs)
  separate s hs i j hij u v hu hv := by
    simp only [affineEnds,affineEnds_ray_length]
    simp only [scalar_ray]
    exact distinct_ray_disjoint (hm.ne hij) (mul_pos (coord_pos (ha i) (hb i) hs) hu)

def slopeMotion (m a : Fin L→ℝ) (d : ℝ) (hm : StrictMono m) (ha : StrictMono a)
    (hd : 0<d) : StraightStage L where
  start := fun i=>ray (m i) d
  finish := fun i=>ray (a i) d
  nonzero s hs i := by rw [affineEnds,affineEnds_ray_slope]; exact ray_nonzero hd
  separate s hs i j hij u v hu hv := by
    simp only [affineEnds,affineEnds_ray_slope]
    simp only [scalar_ray]
    apply distinct_ray_disjoint _ (mul_pos hd hu)
    rcases lt_or_gt_of_ne hij with h|h
    · exact (coord_strict_order (hm h) (ha h) hs).ne
    · exact (coord_strict_order (hm h) (ha h) hs).ne'

def scalarMotion (S : StraightStage L) (r : ℂ) (hr : ∀ s∈Icc (0:ℝ) 1, 1-(s:ℂ)+(s:ℂ)*r≠0) :
    StraightStage L where
  start := S.start
  finish := fun i=>r*S.start i
  nonzero s hs i := by
    have E : affineEnds S.start (fun i=>r*S.start i) s i=(1-(s:ℂ)+(s:ℂ)*r)*S.start i := by
      unfold affineEnds; ring
    rw [E]
    exact mul_ne_zero (hr s hs) (by simpa using S.nonzero 0 (by norm_num) i)
  separate s hs i j hij u v hu hv := by
    intro e
    have E (i : Fin L) : affineEnds S.start (fun i=>r*S.start i) s i=(1-(s:ℂ)+(s:ℂ)*r)*S.start i := by
      unfold affineEnds; ring
    simp_rw [E] at e
    have e' : (u:ℂ)*S.start i=(v:ℂ)*S.start j :=
      mul_left_cancel₀ (hr s hs) (by linear_combination e)
    exact S.separate 0 (by norm_num) i j hij u v hu hv (by simpa using e')

theorem scalar_segment_nonzero (r : ℂ) (hr : 0<r.re) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    1-(s:ℂ)+(s:ℂ)*r≠0 := by
  intro h
  have H := congrArg Complex.re h
  simp at H
  nlinarith [coord_pos (show (0:ℝ)<1 by norm_num) hr hs,
    show LoopParams.coord 1 r.re s=1-s+s*r.re by unfold LoopParams.coord; ring]

/-- The full closed-time, open-space parameter domain is convex, so each
literal difference admits a globally continuous logarithm lift. -/
def straightDomain (b : Fin n→Fin L) : Set (ℝ×(Fin n→ℝ)) :=
  Icc (0:ℝ) 1 ×ˢ orderedRayChamber b

theorem straightDomain_convex (b : Fin n→Fin L) : Convex ℝ (straightDomain b) :=
  (convex_Icc _ _).prod (orderedRayChamber_convex b)

theorem orderedRayChamber_nonempty (b : Fin n→Fin L) : (orderedRayChamber b).Nonempty := by
  by_contra h
  have E : orderedRayChamber b=∅ := Set.not_nonempty_iff_eq_empty.mp h
  have H := orderedRayChamber_measure_pos b
  simp [E] at H

theorem continue_log_initial (b : Fin n→Fin L) (F : (ℝ×(Fin n→ℝ))→ℂ)
    (hF : ContinuousOn F (straightDomain b))
    (hne : ∀ z∈straightDomain b,F z≠0)
    (M : (Fin n→ℝ)→ℂ) (hM : ContinuousOn M (orderedRayChamber b))
    (hexp : ∀ t∈orderedRayChamber b,Complex.exp (M t)=F (0,t)) :
    ∃ A : (ℝ×(Fin n→ℝ))→ℂ, ContinuousOn A (straightDomain b) ∧
      (∀ z∈straightDomain b,Complex.exp (A z)=F z) ∧
      ∀ t∈orderedRayChamber b,A (0,t)=M t := by
  obtain ⟨t0,ht0⟩ := orderedRayChamber_nonempty b
  have hbase : ((0:ℝ),t0)∈straightDomain b := ⟨by norm_num,ht0⟩
  obtain ⟨A,hA,hAE,hA0⟩ := exists_log_lift_convex (straightDomain_convex b) F hF hne
    hbase (M t0) (hexp t0 ht0)
  refine ⟨A,hA,hAE,fun t ht=>?_⟩
  have hmap : MapsTo (fun t : Fin n→ℝ => ((0:ℝ),t)) (orderedRayChamber b) (straightDomain b) :=
    fun t ht=>⟨by norm_num,ht⟩
  have hc := hA.comp (continuous_const.prodMk continuous_id).continuousOn hmap
  have H := log_branch_difference_convex (orderedRayChamber_convex b) (fun t=>A (0,t)) M hc hM
    (fun t ht=>(hAE _ (hmap ht)).trans (hexp t ht).symm) ht ht0
  change A (0,t)-M t=A (0,t0)-M t0 at H
  rw [hA0,sub_self] at H
  exact sub_eq_zero.mp H

namespace StraightStage
variable (S : StraightStage L)
def punctureDistance (b : Fin n→Fin L) (z : ℝ×(Fin n→ℝ)) (i : Fin n) (j : Fin (L+1)) :=
  straightDiff (S.ends z.1) b z.2 i j
def pairDistance (b : Fin n→Fin L) (z : ℝ×(Fin n→ℝ)) (q : Fin n×Fin n) :=
  straightPairDiff (S.ends z.1) b z.2 q
theorem punctureDistance_cont (b : Fin n→Fin L) (i : Fin n) (j : Fin (L+1)) :
    Continuous (fun z=>S.punctureDistance b z i j) := by
  unfold punctureDistance straightDiff straightPoint
  have h : Continuous (fun z : ℝ×(Fin n→ℝ) => S.ends z.1 (b i)) := (continuous_apply (b i)).comp ((affineEnds_continuous S.start S.finish).comp continuous_fst)
  have hp : Continuous (fun z : ℝ×(Fin n→ℝ) => S.pos z.1 j) := (continuous_apply j).comp (S.pos_continuous.comp continuous_fst)
  exact ((Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_snd)).mul h).sub hp
theorem pairDistance_cont (b : Fin n→Fin L) (q : Fin n×Fin n) :
    Continuous (fun z=>S.pairDistance b z q) := by
  unfold pairDistance straightPairDiff straightPoint
  have h (i : Fin n) : Continuous (fun z : ℝ×(Fin n→ℝ) => (z.2 i:ℂ)*S.ends z.1 (b i)) :=
    (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_snd)).mul
      ((continuous_apply (b i)).comp ((affineEnds_continuous S.start S.finish).comp continuous_fst))
  exact (h q.2).sub (h q.1)

structure Sheets (b : Fin n→Fin L) where
  punct : (ℝ×(Fin n→ℝ))→Fin n→Fin (L+1)→ℂ
  pair : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ
  punct_cont : ∀ i j, ContinuousOn (fun z=>punct z i j) (straightDomain b)
  pair_cont : ∀ q∈orderedPairs n, ContinuousOn (fun z=>pair z q) (straightDomain b)
  punct_exp : ∀ z∈straightDomain b,∀ i j,Complex.exp (punct z i j)=S.punctureDistance b z i j
  pair_exp : ∀ z∈straightDomain b,∀ q∈orderedPairs n,Complex.exp (pair z q)=S.pairDistance b z q

/-- Continue every input sheet, with its exact prescribed phase on the
whole initial chamber, not just at one sample point. -/
theorem sheets_continue (b : Fin n→Fin L) (C : StraightBranchChart S.start b)
    (hC : ∀ i j,ContinuousOn (fun t=>C.logs t i j) (orderedRayChamber b))
    (hP : ∀ q∈orderedPairs n,ContinuousOn (fun t=>C.pairLogs t q) (orderedRayChamber b)) :
    ∃ A : S.Sheets b,
      (∀ t∈orderedRayChamber b,∀ i j,A.punct (0,t) i j=C.logs t i j) ∧
      (∀ t∈orderedRayChamber b,∀ q∈orderedPairs n,A.pair (0,t) q=C.pairLogs t q) := by
  classical
  have H (i : Fin n) (j : Fin (L+1)) :=
    continue_log_initial b (fun z=>S.punctureDistance b z i j) (S.punctureDistance_cont b i j).continuousOn
      (fun z hz=>sub_ne_zero.mpr (S.points_disjoint b hz.1 hz.2 i j)) (fun t=>C.logs t i j) (hC i j)
      (fun t ht=>by simpa [punctureDistance,ends] using C.puncture_log t ht i j)
  choose F hFc hFe hF0 using H
  have H' (q : Fin n×Fin n) (hq : q∈orderedPairs n) :=
    continue_log_initial b (fun z=>S.pairDistance b z q) (S.pairDistance_cont b q).continuousOn
      (fun z hz=>sub_ne_zero.mpr (S.points_distinct b hz.1 hz.2 |>.ne
        (ne_of_gt (Finset.mem_filter.mp hq).2))) (fun t=>C.pairLogs t q) (hP q hq)
      (fun t ht=>by simpa [pairDistance,ends] using C.pair_log t ht q (by simpa [innerPairs,orderedPairs] using hq))
  choose G hGc hGe hG0 using H'
  let A : S.Sheets b :=
    { punct := fun z i j=>F i j z
      pair := fun z q=>if hq:q∈orderedPairs n then G q hq z else 0
      punct_cont := hFc
      pair_cont := fun q hq=>by simpa [hq] using hGc q hq
      punct_exp := fun z hz i j=>hFe i j z hz
      pair_exp := fun z hz q hq=>by simpa [hq] using hGe q hq z hz }
  exact ⟨A,fun t ht i j=>hF0 i j t ht,fun t ht q hq=>by simpa [A,hq] using hG0 q hq t ht⟩

def sheetAt (b : Fin n→Fin L) (A : S.Sheets b) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    StraightBranchChart (S.ends s) b where
  logs t i j := A.punct (s,t) i j
  pairLogs t q := A.pair (s,t) q
  puncture_log t ht i j := A.punct_exp (s,t) ⟨hs,ht⟩ i j
  pair_log t ht q hq := A.pair_exp (s,t) ⟨hs,ht⟩ q (by simpa [orderedPairs,innerPairs] using hq)

theorem sheetAt_punct_cont (b : Fin n→Fin L) (A : S.Sheets b) (s : ℝ)
    (hs : s∈Icc (0:ℝ) 1) (i : Fin n) (j : Fin (L+1)) :
    ContinuousOn (fun t=>(S.sheetAt b A s hs).logs t i j) (orderedRayChamber b) :=
  (A.punct_cont i j).comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht=>⟨hs,ht⟩)
theorem sheetAt_pair_cont (b : Fin n→Fin L) (A : S.Sheets b) (s : ℝ)
    (hs : s∈Icc (0:ℝ) 1) (q : Fin n×Fin n) (hq : q∈orderedPairs n) :
    ContinuousOn (fun t=>(S.sheetAt b A s hs).pairLogs t q) (orderedRayChamber b) :=
  (A.pair_cont q hq).comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht=>⟨hs,ht⟩)

/-- Actual chart of the moving straight star, with no assumed
derivatives of the contour or logarithmic factors. -/
def movingCell (b : Fin n→Fin L) (A : S.Sheets b) : MovingCell n (Fin (L+1)) where
  x := S.pos
  xVel := S.vel
  y i s u := (u:ℂ)*S.ends s (b i)
  tan i s _ := S.ends s (b i)
  vel i _ u := (u:ℂ)*S.velocities (b i)
  mixed i _ _ := S.velocities (b i)
  logs s t := A.punct (s,t)
  pairLogs s t := A.pair (s,t)

theorem movingCell_regular (b : Fin n→Fin L) (A : S.Sheets b)
    {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) {t : Fin n→ℝ} (ht : t∈orderedRayChamber b) :
    (S.movingCell b A).Regular s t := by
  let C := S.movingCell b A
  let D := Ioo (0:ℝ) 1 ×ˢ orderedRayChamber b
  have hD : IsOpen D := isOpen_Ioo.prod (orderedRayChamber_open b)
  have hsub : D⊆straightDomain b := fun z hz=>⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hsheet (p : PhiIndex (Fin n) (Fin (L+1))) :
      ContinuousOn (fun z : ℝ×(Fin n→ℝ)=>C.sheets z.1 z.2 p) D := by
    rcases p with ⟨i,j⟩ | ⟨i,j⟩
    · exact (A.punct_cont i j).mono hsub
    · by_cases h:i<j
      · simpa [C,movingCell,MovingCell.sheets,sheetLogs,h] using (A.pair_cont (i,j) (by simp [orderedPairs,h])).mono hsub
      · simpa [C,movingCell,MovingCell.sheets,sheetLogs,h] using
          (continuousOn_const : ContinuousOn (fun _ : ℝ×(Fin n→ℝ)=>(0:ℂ)) D)
  have hE (z : ℝ×(Fin n→ℝ)) (hz : z∈D) :
      ∀ p,Complex.exp (C.sheets z.1 z.2 p)=phiArg (C.x z.1) (C.values z.1 z.2) p :=
    sheetLogs_exp n _ _ _ _ (fun i j=>A.punct_exp z (hsub hz) i j) (fun q hq=>A.pair_exp z (hsub hz) q hq)
  have hz : (s,t)∈D := ⟨hs,ht⟩
  have htmap : Continuous (fun u : ℝ=>(u,t)) := continuous_id.prodMk continuous_const
  have hnt : ∀ᶠ u in 𝓝 s,(u,t)∈D := htmap.continuousAt.preimage_mem_nhds (hD.mem_nhds hz)
  have humap (i : Fin n) : Continuous (fun u : ℝ=>(s,Function.update t i u)) :=
    continuous_const.prodMk ((continuous_const : Continuous (fun _ : ℝ=>t)).update i continuous_id)
  have hnu (i : Fin n) : ∀ᶠ u in 𝓝 (t i),(s,Function.update t i u)∈D := by
    have H : (s,Function.update t i (t i))=(s,t) := by simp
    exact (humap i).continuousAt.preimage_mem_nhds (by rw [H]; exact hD.mem_nhds hz)
  refine ⟨S.pos_injective (Ioo_subset_Icc_self hs),S.points_distinct b (Ioo_subset_Icc_self hs) ht,
    S.points_disjoint b (Ioo_subset_Icc_self hs) ht,S.pos_derivative s,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    exact (affineEnds_deriv S.start S.finish s (b i)).const_mul (t i:ℂ)
  · intro i
    simpa [C,movingCell] using (Complex.ofRealCLM.hasDerivAt (x:=t i)).mul_const (S.ends s (b i))
  · intro i; exact affineEnds_deriv S.start S.finish s (b i)
  · intro i
    simpa [C,movingCell] using (Complex.ofRealCLM.hasDerivAt (x:=t i)).mul_const (S.velocities (b i))
  · intro p
    exact (hsheet p).continuousAt (hD.mem_nhds hz) |>.comp (f:=fun u=>(u,t)) htmap.continuousAt
  · intro p
    filter_upwards [hnt] with u hu
    exact hE (u,t) hu p
  · intro i p
    have H : (s,Function.update t i (t i))=(s,t) := by simp
    have hc := (hsheet p).continuousAt (hD.mem_nhds hz)
    rw [←H] at hc
    exact hc.comp (f:=fun u=>(s,Function.update t i u)) (humap i).continuousAt
  · intro i p
    filter_upwards [hnu i] with u hu
    exact hE (s,Function.update t i u) hu p

open AVCheck.ActualMovingChartBounds

theorem movingCell_joint_continuous (b : Fin n→Fin L) (A : S.Sheets b) :
    JointChartContinuous (S.movingCell b A) (straightDomain b) := by
  let C := S.movingCell b A
  have he (i : Fin L) : Continuous (fun z : ℝ×(Fin n→ℝ)=>S.ends z.1 i) :=
    (continuous_apply i).comp ((affineEnds_continuous S.start S.finish).comp continuous_fst)
  have ht (i : Fin n) : Continuous (fun z : ℝ×(Fin n→ℝ)=>(z.2 i:ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_snd)
  refine ⟨?_,fun _=>continuousOn_const,?_,?_,?_,fun _=>continuousOn_const,?_⟩
  · intro j
    exact ((continuous_apply j).comp (S.pos_continuous.comp continuous_fst)).continuousOn
  · intro i; exact ((ht i).mul (he (b i))).continuousOn
  · intro i; exact ((ht i).mul continuous_const).continuousOn
  · intro i; exact (he (b i)).continuousOn
  · intro p
    rcases p with ⟨i,j⟩ | ⟨i,j⟩
    · exact A.punct_cont i j
    · by_cases h:i<j
      · simpa [C,movingCell,MovingCell.sheets,sheetLogs,h] using A.pair_cont (i,j) (by simp [orderedPairs,h])
      · simpa [C,movingCell,MovingCell.sheets,sheetLogs,h] using
          (continuousOn_const : ContinuousOn (fun _ : ℝ×(Fin n→ℝ)=>(0:ℂ)) (straightDomain b))

theorem movingCell_joint_disjoint (b : Fin n→Fin L) (A : S.Sheets b) :
    JointChartDisjoint (S.movingCell b A) (straightDomain b) :=
  ⟨fun _ hz=>S.points_disjoint b hz.1 hz.2,fun _ hz=>S.points_distinct b hz.1 hz.2⟩

/-- A single bound on positions, all velocities, and tangents on the
entire time interval and ordered real-coordinate chamber. -/
theorem movingCell_bounds (b : Fin n→Fin L) (A : S.Sheets b) :
    ∃ B V : ℝ, 1≤B ∧ 1≤V ∧
      ∀ s∈Icc (0:ℝ) 1,∀ t∈orderedRayChamber b,(S.movingCell b A).AtBounds B V s t := by
  obtain ⟨X,hX,hx⟩ := finite_compact_norm_bound (Icc (0:ℝ) 1) isCompact_Icc
    (fun i : Fin L=>fun s=>S.ends s i)
    (fun i=>((continuous_apply i).comp (affineEnds_continuous S.start S.finish)).continuousOn)
  obtain ⟨W,hW,hw⟩ := finite_compact_norm_bound (Icc (0:ℝ) 1) isCompact_Icc
    (fun i : Fin L=>fun _=>S.velocities i) (fun _=>continuousOn_const)
  refine ⟨2*X,X+W,by linarith,by linarith,fun s hs t ht=>?_⟩
  let C := S.movingCell b A
  have hyp (i : Fin n) : ‖C.values s t i‖≤X := by
    change ‖(t i:ℂ)*S.ends s (b i)‖≤X
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (ht.1 i).1]
    exact (mul_le_mul_of_nonneg_right (ht.1 i).2.le (norm_nonneg _)).trans (by simpa using hx (b i) s hs)
  have hxp (j : Fin (L+1)) : ‖C.x s j‖≤X := by
    refine Fin.cases ?_ (fun j=>?_) j
    · simpa [C,movingCell,pos,puncturePoint] using (show 0≤X by linarith)
    · exact hx j s hs
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p
    rcases p with ⟨i,j⟩ | ⟨q,hq⟩
    · exact (norm_sub_le _ _).trans (by linarith [hyp i,hxp j])
    · exact (norm_sub_le _ _).trans (by linarith [hyp q.1,hyp q.2])
  · intro j
    have H : ‖C.xVel s j‖≤W := by
      refine Fin.cases ?_ (fun j=>?_) j
      · simpa [C,movingCell,vel,puncturePoint] using (show 0≤W by linarith)
      · exact hw j s hs
    linarith
  · intro i
    have H : ‖C.vel i s (t i)‖≤W := by
      change ‖(t i:ℂ)*S.velocities (b i)‖≤W
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (ht.1 i).1]
      exact (mul_le_mul_of_nonneg_right (ht.1 i).2.le (norm_nonneg _)).trans (by simpa using hw (b i) s hs)
    linarith
  · intro i
    have H := hx (b i) s hs
    change ‖S.ends s (b i)‖≤X+W
    linarith
  · intro i
    have H := hw (b i) s hs
    change ‖S.velocities (b i)‖≤X+W
    linarith

theorem inverse_bounds :
    ∃ H : ℝ, 1≤H ∧ ∀ s∈Icc (0:ℝ) 1,∀ i j : Fin (L+1), i≠j →
      ‖(S.pos s i-S.pos s j)⁻¹‖≤H := by
  classical
  let K := {q : Fin (L+1)×Fin (L+1) // q.1≠q.2}
  let f : K→ℝ→ℂ := fun q s=>(S.pos s q.val.1-S.pos s q.val.2)⁻¹
  have hf : ∀ q,ContinuousOn (f q) (Icc (0:ℝ) 1) := by
    intro q
    apply (((continuous_apply q.val.1).comp S.pos_continuous).sub
      ((continuous_apply q.val.2).comp S.pos_continuous)).continuousOn.inv₀
    exact fun s hs=>sub_ne_zero.mpr (S.pos_injective hs |>.ne q.property)
  obtain ⟨H,hH,h⟩ := finite_compact_norm_bound (Icc (0:ℝ) 1) isCompact_Icc f hf
  exact ⟨H,hH,fun s hs i j hij=>h ⟨(i,j),hij⟩ s hs⟩


/-- Actual distance used by the moving-cell estimates. -/
def cellDistance (b : Fin n→Fin L) (s : ℝ) (t : Fin n→ℝ)
    (p : CellFactor (Fin (L+1)) n) : ℂ :=
  factorDistance (straightDiff (S.ends s) b t) (straightPairDiff (S.ends s) b t) p

theorem cellDistance_continuous (b : Fin n→Fin L) (s : ℝ) (p : CellFactor (Fin (L+1)) n) :
    Continuous (fun t=>S.cellDistance b s t p) := by
  rcases p with ⟨i,j⟩ | ⟨q,hq⟩
  · exact (S.punctureDistance_cont b i j).comp (continuous_const.prodMk continuous_id)
  · exact (S.pairDistance_cont b q).comp (continuous_const.prodMk continuous_id)

theorem cellDistance_ne_zero (b : Fin n→Fin L) {s : ℝ} (hs : s∈Icc (0:ℝ) 1)
    {t : Fin n→ℝ} (ht : t∈orderedRayChamber b) (p : CellFactor (Fin (L+1)) n) :
    S.cellDistance b s t p≠0 := by
  rcases p with ⟨i,j⟩ | ⟨q,hq⟩
  · exact sub_ne_zero.mpr (S.points_disjoint b hs ht i j)
  · exact sub_ne_zero.mpr (S.points_distinct b hs ht |>.ne (ne_of_gt (Finset.mem_filter.mp hq).2))

def fluxZero (b : Fin n→Fin L) (A : S.Sheets b) (c : ℝ)
    (l : Fin n→Fin (L+1)) (a : Fin n) (s : ℝ) (t : Fin n→ℝ) : ℂ := by
  classical
  exact if t∈orderedRayChamber b then (S.movingCell b A).sumFlux c l a s t else 0

theorem fluxZero_eq (b : Fin n→Fin L) (A : S.Sheets b) (c : ℝ)
    (l : Fin n→Fin (L+1)) (a : Fin n) (s : ℝ) (t : Fin n→ℝ) (ht : t∈orderedRayChamber b) :
    S.fluxZero b A c l a s t=(S.movingCell b A).sumFlux c l a s t := by simp [fluxZero,ht]

theorem fluxZero_collision (b : Fin n→Fin L) (A : S.Sheets b) (c : ℝ)
    (l : Fin n→Fin (L+1)) (a : Fin n) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (t : Fin n→ℝ)
    (p : CellFactor (Fin (L+1)) n) (hp : S.cellDistance b s t p=0) :
    S.fluxZero b A c l a s t=0 := by
  have H : t∉orderedRayChamber b := fun ht=>(S.cellDistance_ne_zero b hs ht p hp).elim
  simp [fluxZero,H]

theorem fluxZero_continuousAt_collision (b : Fin n→Fin L) (A : S.Sheets b) (c : ℝ) (hc : 2<c)
    (l : Fin n→Fin (L+1)) (a : Fin n) (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) (t : Fin n→ℝ)
    (p : CellFactor (Fin (L+1)) n) (hp : S.cellDistance b s t p=0) :
    ContinuousAt (S.fluxZero b A c l a s) t := by
  classical
  obtain ⟨B,V,hB,hV,hbd⟩ := S.movingCell_bounds b A
  let C := S.movingCell b A
  let M := (Fintype.card (Equiv.Perm (Fin n)):ℝ)*(cellKernelBound n (Fin (L+1)) c B*(2*V*V^(n-1)))
  have hKB : 0≤cellKernelBound n (Fin (L+1)) c B := by
    unfold cellKernelBound
    exact pow_nonneg (Real.rpow_nonneg (by linarith) _) _
  have hM : 0≤M := by dsimp [M]; positivity
  change Tendsto _ (𝓝 t) (𝓝 _)
  rw [S.fluxZero_collision b A c l a s (Ioo_subset_Icc_self hs) t p hp]
  have hdist : Tendsto (fun u=>S.cellDistance b s u p) (𝓝 t) (𝓝 0) := by
    rw [←hp]
    exact (S.cellDistance_continuous b s p).continuousAt
  apply squeeze_zero_norm (a:=fun u=>M*‖S.cellDistance b s u p‖)
  · intro u
    by_cases hu : u∈orderedRayChamber b
    · rw [S.fluxZero_eq b A c l a s u hu]
      have hr := S.movingCell_regular b A hs hu
      have hb := hbd s (Ioo_subset_Icc_self hs) u hu
      have hk (π : Equiv.Perm (Fin n)) : ‖C.kernel c (l∘π) s u‖ ≤
          cellKernelBound n (Fin (L+1)) c B * ‖S.cellDistance b s u p‖ := by
        have hh := C.kernel_div_factor_bound c B hc hB (l∘π) s u hr hb.dist p
        change ‖C.kernel c (l∘π) s u / S.cellDistance b s u p‖≤_ at hh
        rw [norm_div] at hh
        exact (div_le_iff₀ (norm_pos_iff.mpr (S.cellDistance_ne_zero b (Ioo_subset_Icc_self hs) hu p))).mp hh
      have hv (π : Equiv.Perm (Fin n)) :
          ‖C.vel a s (u a)-C.xVel s ((l∘π) a)‖≤2*V :=
        (norm_sub_le _ _).trans (by linarith [hb.vel a,hb.xVel ((l∘π) a)])
      have ht : ‖∏ j∈Finset.univ.erase a,C.tan j s (u j)‖≤V^(n-1) := by
        rw [norm_prod]
        calc
          _ ≤ ∏ j∈Finset.univ.erase a,V := Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun j _=>hb.tan j)
          _ = _ := by simp
      have HF (π : Equiv.Perm (Fin n)) : ‖C.flux c (l∘π) a s u‖≤
          (cellKernelBound n (Fin (L+1)) c B * (2*V*V^(n-1))) * ‖S.cellDistance b s u p‖ := by
        rw [MovingCell.flux,norm_mul,norm_mul]
        calc
          _ ≤ (cellKernelBound n (Fin (L+1)) c B * ‖S.cellDistance b s u p‖)*(2*V)*V^(n-1) :=
            mul_le_mul (mul_le_mul (hk π) (hv π) (norm_nonneg _) (by positivity)) ht (norm_nonneg _) (by positivity)
          _ = _ := by ring
      change ‖∑ π : Equiv.Perm (Fin n),C.flux c (l∘π) a s u‖≤_
      calc
        _ ≤ ∑ π : Equiv.Perm (Fin n),‖C.flux c (l∘π) a s u‖ := norm_sum_le _ _
        _ ≤ ∑ _π : Equiv.Perm (Fin n),(cellKernelBound n (Fin (L+1)) c B*(2*V*V^(n-1)))*‖S.cellDistance b s u p‖ :=
          Finset.sum_le_sum (fun π _=>HF π)
        _ = _ := by simp [M,nsmul_eq_mul,mul_assoc]
    · simp [fluxZero,hu,mul_nonneg hM (norm_nonneg _)]
  · simpa using (tendsto_const_nhds (x:=M)).mul hdist.norm

theorem fluxZero_continuousAt_interior (b : Fin n→Fin L) (A : S.Sheets b) (c : ℝ)
    (l : Fin n→Fin (L+1)) (a : Fin n) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (t : Fin n→ℝ)
    (ht : t∈orderedRayChamber b) :
    ContinuousAt (S.fluxZero b A c l a s) t := by
  have H := (jointChart_sumFlux_continuous (S.movingCell_joint_continuous b A)
    (S.movingCell_joint_disjoint b A) c l a).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun u hu=>show (s,u)∈straightDomain b from ⟨hs,hu⟩)
  have HH := H.continuousAt ((orderedRayChamber_open b).mem_nhds ht)
  apply HH.congr
  filter_upwards [(orderedRayChamber_open b).mem_nhds ht] with u hu
  exact (S.fluxZero_eq b A c l a s u hu).symm


open AVCheck.ActualCanonicalFlux
variable {k : ℕ}

theorem fluxZero_fiber (b : Fin (k+1)→Fin L) (A : S.Sheets b) (c : ℝ) (hc : 2<c)
    (l : Fin (k+1)→Fin (L+1)) (a : Fin (k+1)) (s : ℝ) (hs : s∈Ioo (0:ℝ) 1)
    (v : Fin k→ℝ)
    (hv : otherValid (rayOrder b) a (a.insertNth (α:=fun _=>ℝ) (0:ℝ) v)) :
    ContinuousOn (fun u=>S.fluxZero b A c l a s (a.insertNth (α:=fun _=>ℝ) u v))
      (Icc (lowerEndpoint (rayOrder b) a (a.insertNth (α:=fun _=>ℝ) (0:ℝ) v))
        (upperEndpoint (rayOrder b) a (a.insertNth (α:=fun _=>ℝ) (0:ℝ) v))) := by
  let t := a.insertNth (α:=fun _=>ℝ) (0:ℝ) v
  let lo := lowerEndpoint (rayOrder b) a t
  let hi := upperEndpoint (rayOrder b) a t
  have E (u : ℝ) : a.insertNth (α:=fun _=>ℝ) u v=Function.update t a u := by
    exact insertNth_update a u v
  change ContinuousOn (fun u=>S.fluxZero b A c l a s (a.insertNth (α:=fun _=>ℝ) u v)) (Icc lo hi)
  rw [show (fun u=>S.fluxZero b A c l a s (a.insertNth (α:=fun _=>ℝ) u v)) = (fun u=>S.fluxZero b A c l a s (Function.update t a u)) from funext (fun u=>congrArg (S.fluxZero b A c l a s) (E u))]
  obtain ⟨fl,hfl⟩ := lowerFace_zeroDistance (S.ends s) b a t
  obtain ⟨fh,hfh⟩ := upperFace_zeroDistance (S.ends s) b a t
  have hloc := (S.fluxZero_continuousAt_collision b A c hc l a s hs _ fl hfl).comp (updateLine_continuous t a).continuousAt
  have hhic := (S.fluxZero_continuousAt_collision b A c hc l a s hs _ fh hfh).comp (updateLine_continuous t a).continuousAt
  intro u hu
  change u∈Icc lo hi at hu
  by_cases e:u=lo
  · subst u; exact hloc.continuousWithinAt
  · by_cases e':u=hi
    · subst u; exact hhic.continuousWithinAt
    · have ht : Function.update t a u∈orderedRayChamber b :=
        (chamber_fiber_iff (rayOrder b) a t (rayOrder_irrefl b a) u).mpr
          ⟨hv,lt_of_le_of_ne hu.1 (Ne.symm e),lt_of_le_of_ne hu.2 e'⟩
      exact ((S.fluxZero_continuousAt_interior b A c l a s (Ioo_subset_Icc_self hs) _ ht).comp
        (updateLine_continuous t a).continuousAt).continuousWithinAt

theorem fluxZero_boundary (b : Fin (k+1)→Fin L) (A : S.Sheets b) (c : ℝ)
    (l : Fin (k+1)→Fin (L+1)) (a : Fin (k+1)) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    cellBoundaryContribution (rayOrder b) a (S.fluxZero b A c l a s)=0 := by
  classical
  unfold cellBoundaryContribution
  have H (v : Fin k→ℝ) :
      let t := a.insertNth (α:=fun _=>ℝ) (0:ℝ) v
      let lo := lowerEndpoint (rayOrder b) a t
      let hi := upperEndpoint (rayOrder b) a t
      S.fluxZero b A c l a s (a.insertNth (α:=fun _=>ℝ) lo v)=0 ∧
      S.fluxZero b A c l a s (a.insertNth (α:=fun _=>ℝ) hi v)=0 := by
    intro t lo hi
    obtain ⟨fl,hfl⟩ := lowerFace_zeroDistance (S.ends s) b a t
    obtain ⟨fh,hfh⟩ := upperFace_zeroDistance (S.ends s) b a t
    have E (u : ℝ) : a.insertNth (α:=fun _=>ℝ) u v=Function.update t a u :=
      insertNth_update a u v
    rw [E lo,E hi]
    exact ⟨S.fluxZero_collision b A c l a s hs _ fl hfl,S.fluxZero_collision b A c l a s hs _ fh hfh⟩
  have E : (fun v : Fin k→ℝ =>
    let t := a.insertNth (α:=fun _=>ℝ) (0:ℝ) v
    let lo := lowerEndpoint (rayOrder b) a t
    let hi := upperEndpoint (rayOrder b) a t
    if otherValid (rayOrder b) a t ∧ lo≤hi then
      S.fluxZero b A c l a s (a.insertNth (α:=fun _=>ℝ) hi v) -
      S.fluxZero b A c l a s (a.insertNth (α:=fun _=>ℝ) lo v) else 0) = fun _=>0 := by
    funext v
    dsimp
    rw [(H v).1,(H v).2,sub_self,ite_self]
  rw [E,integral_zero]


theorem spaceSlice_continuous (b : Fin n→Fin L) (F : (ℝ×(Fin n→ℝ))→ℂ)
    (hF : ContinuousOn F (straightDomain b)) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    ContinuousOn (fun t=>F (s,t)) (orderedRayChamber b) := by
  exact hF.comp' (continuous_const.prodMk continuous_id).continuousOn (fun t ht=>⟨hs,ht⟩)

theorem timeSlice_continuous (b : Fin n→Fin L) (F : (ℝ×(Fin n→ℝ))→ℂ)
    (hF : ContinuousOn F (straightDomain b)) (t : Fin n→ℝ) (ht : t∈orderedRayChamber b) :
    ContinuousOn (fun s=>F (s,t)) (Icc (0:ℝ) 1) := by
  exact hF.comp' (continuous_id.prodMk continuous_const).continuousOn (fun s hs=>⟨hs,ht⟩)

/-- The actual straight-star period derivative has no surviving boundary
term. This is the integrated real-c horizontal equation for every actual
row, on each genuine affine straight motion. -/
theorem sumPeriod_derivative (b : Fin (k+1)→Fin L) (A : S.Sheets b) (c : ℝ) (hc : 2<c)
    (l : Fin (k+1)→Fin (L+1)) (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun u=>∫ t in orderedRayChamber b,(S.movingCell b A).sumPulled c l u t ∂(cubeMeasure (k+1)))
      ((c:ℂ)*∑ i,∑ j∈Finset.univ.erase i,(S.vel s i/(S.pos s i-S.pos s j))*
        (∑ v, AVCheck.ActualHighCollision.occupancyPairMatrix i j l v *
          (∫ t in orderedRayChamber b,(S.movingCell b A).sumPulled c v s t ∂(cubeMeasure (k+1))))) s := by
  let C := S.movingCell b A
  have hJC : JointChartContinuous C (straightDomain b) := S.movingCell_joint_continuous b A
  have hJD : JointChartDisjoint C (straightDomain b) := S.movingCell_joint_disjoint b A
  obtain ⟨B,V,hB,hV,hbd⟩ := S.movingCell_bounds b A
  obtain ⟨H,hH,hinv⟩ := S.inverse_bounds
  obtain ⟨eps,heps,hball⟩ := Metric.isOpen_iff.mp isOpen_Ioo s hs
  have hreg (u : ℝ) (hu : u∈Metric.ball s eps) (t : Fin (k+1)→ℝ) (ht : t∈unitChamber (rayOrder b)) : C.Regular u t :=
    S.movingCell_regular b A (hball hu) ht
  have hFcont (u : ℝ) (hu : u∈Metric.ball s eps) (v : Fin (k+1)→Fin (L+1)) :
      ContinuousOn (C.sumPulled c v u) (orderedRayChamber b) :=
    by
      have Hc := jointChart_sumPulled_continuous (C:=C) (D:=straightDomain b) hJC hJD c v
      exact spaceSlice_continuous b (fun z=>C.sumPulled c v z.1 z.2) Hc u (Ioo_subset_Icc_self (hball hu))
  have hDcont (a : Fin (k+1)) : ContinuousOn (C.sumFluxD c l a s) (orderedRayChamber b) :=
    by
      have Hc := jointChart_sumFluxD_continuous (C:=C) (D:=straightDomain b) hJC hJD c l a
      exact spaceSlice_continuous b (fun z=>C.sumFluxD c l a z.1 z.2) Hc s (Ioo_subset_Icc_self hs)

  have hv0 : 0≤V := by linarith
  have hh0 : 0≤H := by linarith
  have hb' : ∀ u∈Metric.ball s eps,∀ t∈unitChamber (rayOrder b),C.AtBounds B V u t :=
    fun u hu t ht=>hbd u (Ioo_subset_Icc_self (hball hu)) t ht
  have hi' : ∀ u∈Metric.ball s eps,∀ i j : Fin (L+1),i≠j→‖(C.x u i-C.x u j)⁻¹‖≤H :=
    fun u hu i j hij=>hinv u (Ioo_subset_Icc_self (hball hu)) i j hij
  let P := fun a=>S.fluxZero b A c l a s
  have hp' : ∀ a t,t∈unitChamber (rayOrder b)→P a t=C.sumFlux c l a s t :=
    fun a t ht=>S.fluxZero_eq b A c l a s t ht
  have hc' := fun a v hv=>S.fluxZero_fiber b A c hc l a s hs v hv
  have HD := C.integratedCell_hasDerivAt (rayOrder b) (rayOrder_irrefl b)
    c B V H hc hB hv0 hh0 l s eps heps hreg hb' hi' hFcont hDcont P hp' hc'
  have hzero : ∑ a,cellBoundaryContribution (rayOrder b) a (P a)=0 :=
    Finset.sum_eq_zero (fun a _=>S.fluxZero_boundary b A c l a s (Ioo_subset_Icc_self hs))
  rw [hzero,add_zero] at HD
  exact HD


/-- Bounds at the closed-time endpoints use actual sheet exponentiation,
rather than extending the derivative hypothesis there. -/
theorem kernel_bound_closed (b : Fin n→Fin L) (A : S.Sheets b) (c B : ℝ) (hc : 2<c) (hB : 1≤B)
    (l : Fin n→Fin (L+1)) (s : ℝ) (hs : s∈Icc (0:ℝ) 1)
    (t : Fin n→ℝ) (ht : t∈orderedRayChamber b)
    (hb : ∀ p : CellFactor (Fin (L+1)) n, ‖S.cellDistance b s t p‖≤B) :
    ‖(S.movingCell b A).kernel c l s t‖≤cellKernelBound n (Fin (L+1)) c B := by
  let C := S.movingCell b A
  rw [MovingCell.kernel_eq_periodKernel,periodKernel_as_factor_exp_product]
  · rw [norm_prod]
    calc
      _ ≤ ∏ _p : CellFactor (Fin (L+1)) n,B^(2*c) := by
        apply Finset.prod_le_prod (fun _ _=>norm_nonneg _)
        intro p _
        have he : Complex.exp (factorDistance (C.logs s t) (C.pairLogs s t) p)=S.cellDistance b s t p := by
          rcases p with ⟨i,j⟩ | ⟨q,hq⟩
          · exact A.punct_exp (s,t) ⟨hs,ht⟩ i j
          · exact A.pair_exp (s,t) ⟨hs,ht⟩ q hq
        exact (branch_factor_bounds hc (factorExponent_gt_one l hc p)
          (factorExponent_le_double l c hc p) hB he (hb p)).1
      _ = _ := by simp [cellKernelBound]
  · exact fun i j=>A.punct_exp (s,t) ⟨hs,ht⟩ i j

theorem sumPulled_bound_closed (b : Fin n→Fin L) (A : S.Sheets b) (c B V : ℝ)
    (hc : 2<c) (hB : 1≤B) (hV : 0≤V)
    (l : Fin n→Fin (L+1)) (s : ℝ) (hs : s∈Icc (0:ℝ) 1)
    (t : Fin n→ℝ) (ht : t∈orderedRayChamber b) (hb : (S.movingCell b A).AtBounds B V s t) :
    ‖(S.movingCell b A).sumPulled c l s t‖≤
      (Fintype.card (Equiv.Perm (Fin n)):ℝ)*pulledBound n (Fin (L+1)) c B V := by
  let C := S.movingCell b A
  have hprod : ‖∏ i,C.tan i s (t i)‖≤V^n := by
    rw [norm_prod]
    calc
      _ ≤ ∏ _i : Fin n,V := Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun i _=>hb.tan i)
      _ = _ := by simp
  have hKB : 0≤cellKernelBound n (Fin (L+1)) c B := by
    unfold cellKernelBound
    exact pow_nonneg (Real.rpow_nonneg (by linarith) _) _
  have hP (l' : Fin n→Fin (L+1)) : ‖C.pulled c l' s t‖≤pulledBound n (Fin (L+1)) c B V := by
    rw [MovingCell.pulled,norm_mul]
    exact mul_le_mul (S.kernel_bound_closed b A c B hc hB l' s hs t ht hb.dist) hprod (norm_nonneg _) hKB
  change ‖∑ π : Equiv.Perm (Fin n),C.pulled c (l∘π) s t‖≤_
  calc
    _ ≤ ∑ π : Equiv.Perm (Fin n),‖C.pulled c (l∘π) s t‖ := norm_sum_le _ _
    _ ≤ ∑ _π : Equiv.Perm (Fin n),pulledBound n (Fin (L+1)) c B V := Finset.sum_le_sum (fun π _=>hP _)
    _ = _ := by simp [nsmul_eq_mul]

def sumPeriod (b : Fin n→Fin L) (A : S.Sheets b) (c : ℝ) (s : ℝ) (l : Fin n→Fin (L+1)) : ℂ :=
  ∫ t in orderedRayChamber b,(S.movingCell b A).sumPulled c l s t ∂(cubeMeasure n)

theorem sumPeriod_continuous (b : Fin n→Fin L) (A : S.Sheets b) (c : ℝ) (hc : 2<c) :
    ContinuousOn (S.sumPeriod b A c) (Icc (0:ℝ) 1) := by
  let C := S.movingCell b A
  have hJC : JointChartContinuous C (straightDomain b) := S.movingCell_joint_continuous b A
  have hJD : JointChartDisjoint C (straightDomain b) := S.movingCell_joint_disjoint b A
  let μ := (cubeMeasure n).restrict (orderedRayChamber b)
  haveI : IsFiniteMeasure (cubeMeasure n) := by unfold cubeMeasure; infer_instance
  haveI : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  obtain ⟨B,V,hB,hV,hbd⟩ := S.movingCell_bounds b A
  let M := (Fintype.card (Equiv.Perm (Fin n)):ℝ)*pulledBound n (Fin (L+1)) c B V
  apply continuousOn_pi.mpr
  intro l s hs
  let F := fun u t=>C.sumPulled c l u t
  change ContinuousWithinAt (fun u=>∫ t,F u t ∂μ) (Icc 0 1) s
  change Tendsto _ _ _
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>M)
  · filter_upwards [self_mem_nhdsWithin] with u hu
    have Hc := jointChart_sumPulled_continuous (C:=C) (D:=straightDomain b) hJC hJD c l
    have hFc : ContinuousOn (F u) (orderedRayChamber b) :=
      spaceSlice_continuous b (fun z=>C.sumPulled c l z.1 z.2) Hc u hu
    exact hFc.aestronglyMeasurable (orderedRayChamber_open b).measurableSet
  · filter_upwards [self_mem_nhdsWithin] with u hu
    filter_upwards [ae_restrict_mem (μ:=cubeMeasure n) (orderedRayChamber_open b).measurableSet] with t ht
    exact S.sumPulled_bound_closed b A c B V hc hB (by linarith) l u hu t ht (hbd u hu t ht)
  · exact integrable_const M
  · filter_upwards [ae_restrict_mem (μ:=cubeMeasure n) (orderedRayChamber_open b).measurableSet] with t ht
    have Hc := jointChart_sumPulled_continuous (C:=C) (D:=straightDomain b) hJC hJD c l
    have H : ContinuousOn (fun u=>F u t) (Icc (0:ℝ) 1) :=
      timeSlice_continuous b (fun z=>C.sumPulled c l z.1 z.2) Hc t ht
    exact H s hs

theorem sumPeriod_radial (b : Fin (k+1)→Fin L) (A : S.Sheets b) (c : ℝ) (hc : 2<c) :
    RadialPathSolution 1 S.pos S.vel AVCheck.ActualHighCollision.occupancyPairMatrix (c:ℂ)
      (S.sumPeriod b A c) :=
  ⟨S.sumPeriod_continuous b A c hc,fun s hs l=>S.sumPeriod_derivative b A c hc l s hs⟩

end StraightStage
end
end AVCheck.ActualStraightMotion
