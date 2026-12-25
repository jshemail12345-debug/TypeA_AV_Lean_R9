import AVCheck.ActualStraightMotion
import AVCheck.ActualHighIdentification

/-! Genuine row descent from tuple coordinates to occupation coordinates.
This applies to all the moving-cell sums, and need not assume the
occurrence-space version of their radial equation. -/
namespace AVCheck.ActualStraightOcc
noncomputable section
open Set
open scoped BigOperators
open AVCheck.ActualMovingHorizontal AVCheck.ActualHighCollision AVCheck.ActualHighIdentification
open AVCheck.ActualTopSymbol AVCheck.ActualSymmetricWeights AVCheck.ActualOccupancyCasimir
open AVCheck.ActualTransportODE
open TypeAAV.ActualRadial
set_option maxHeartbeats 300000
variable {n d : ℕ}

theorem sumPulled_comp_perm (C : MovingCell n (Fin d)) (c : ℝ)
    (l : Fin n→Fin d) (σ : Equiv.Perm (Fin n)) (s : ℝ) (t : Fin n→ℝ) :
    C.sumPulled c (l∘σ) s t=C.sumPulled c l s t := by
  unfold MovingCell.sumPulled
  let E : Equiv.Perm (Equiv.Perm (Fin n)) := {
    toFun π:=π.trans σ
    invFun π:=π.trans σ.symm
    left_inv π:=by ext i; simp
    right_inv π:=by ext i; simp }
  exact Equiv.sum_comp E (fun π=>C.pulled c (l∘π) s t)

theorem sumPulled_same_occ (C : MovingCell n (Fin d)) (c : ℝ)
    (l l' : Fin n→Fin d) (h : occurrence l=occurrence l') (s : ℝ) (t : Fin n→ℝ) :
    C.sumPulled c l s t=C.sumPulled c l' s t := by
  obtain ⟨π,hπ⟩ := (count_eq_iff_perm l' l).mp (congrArg Subtype.val h.symm)
  have he : l'=l ∘ π := funext fun i=>(hπ i).symm
  rw [he,sumPulled_comp_perm]

theorem tuplePair_occ (f : Occ d (n+1)→ℂ) (l : Fin (n+1)→Fin d) (i j : Fin d) :
    (∑ b,occupancyPairMatrix i j l b*f (occurrence b)) =
      ∑ b,occPairMatrix i j (occurrence l) b*f b := by
  rw [occupancyPairMatrix_action,occPairMatrix_apply]
  simp only [←occurrenceCount_eq_occurrences,occurrenceCount_eq_count,changedCoord_occurrence]
  unfold rootPairValue moveTerm
  change _ = (count l i:ℂ)*((count l j:ℂ)+1)*(_-_) + (count l j:ℂ)*((count l i:ℂ)+1)*(_-_)
  ring

theorem radialPathSolution_occ (T : ℝ) (x v : ℝ→Fin d→ℂ) (c : ℂ)
    (U : ℝ→(Fin (n+1)→Fin d)→ℂ)
    (hU : RadialPathSolution T x v occupancyPairMatrix c U)
    (hsym : ∀ t,∀ l l',occurrence l=occurrence l'→U t l=U t l') :
    RadialPathSolution T x v occPairMatrix c (fun t a=>U t (representative a)) := by
  constructor
  · apply continuousOn_pi.mpr
    intro a
    exact (continuous_apply (representative a)).comp_continuousOn hU.1
  · intro t ht a
    have H := hU.2 t ht (representative a)
    have he (l : Fin (n+1)→Fin d) : U t l=U t (representative (occurrence l)) :=
      hsym t l _ (by rw [representative_occurrence])
    have hpair (i j : Fin d) :
        (∑ l,occupancyPairMatrix i j (representative a) l*U t l) =
          ∑ b,occPairMatrix i j a b*U t (representative b) := by
      calc
        _ = ∑ l,occupancyPairMatrix i j (representative a) l*U t (representative (occurrence l)) := by
          exact Finset.sum_congr rfl (fun l _=>congrArg (_*·) (he l))
        _ = _ := by
          rw [tuplePair_occ (fun b=>U t (representative b)),representative_occurrence]
    simp_rw [hpair] at H
    exact H


open AVCheck.ActualStraightMotion AVCheck.ActualPeriodIndependence AVCheck.ActualPeriodDilation
open AVCheck.ActualPeriods AVCheck.ActualContourTransport
open scoped Topology
open MeasureTheory

/-- Scaling by a fixed normalization preserves the actual path equation. -/
theorem radialPathSolution_scale {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (T : ℝ) (x v : ℝ→I→ℂ) (Q : I→I→J→J→ℂ) (c a : ℂ)
    (U : ℝ→J→ℂ) (hU : RadialPathSolution T x v Q c U) :
    RadialPathSolution T x v Q c (fun t b=>a*U t b) := by
  constructor
  · apply continuousOn_pi.mpr
    intro b
    exact continuousOn_const.mul ((continuous_apply b).comp_continuousOn hU.1)
  · intro t ht b
    have H := (hU.2 t ht b).const_mul a
    convert H using 1
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro u hu
    ring

variable {L k : ℕ}

def normalizedOccPeriod (S : StraightStage L) (b : Fin (k+1)→Fin L)
    (A : S.Sheets b) (c : ℝ) (s : ℝ) (a : Occ (L+1) (k+1)) : ℂ :=
  ((k+1).factorial:ℂ)⁻¹ * S.sumPeriod b A c s (representative a)

theorem normalizedOccPeriod_radial (S : StraightStage L) (b : Fin (k+1)→Fin L)
    (A : S.Sheets b) (c : ℝ) (hc : 2<c) :
    RadialPathSolution 1 S.pos S.vel occPairMatrix (c:ℂ) (normalizedOccPeriod S b A c) := by
  have hsym (s : ℝ) (l l' : Fin (k+1)→Fin (L+1)) (h : occurrence l=occurrence l') :
      S.sumPeriod b A c s l=S.sumPeriod b A c s l' := by
    unfold StraightStage.sumPeriod
    exact integral_congr_ae (Filter.Eventually.of_forall (fun t=>sumPulled_same_occ _ c l l' h s t))
  exact radialPathSolution_scale 1 S.pos S.vel occPairMatrix (c:ℂ) _ _
    (radialPathSolution_occ 1 S.pos S.vel (c:ℂ) _ (S.sumPeriod_radial b A c hc) hsym)

/-- The normalization here is literally the canonical factorial-averaged
straight-ray integral with the continuously transported branch chart. -/
theorem normalizedOccPeriod_eq_straightIntegral (S : StraightStage L) (b : Fin (k+1)→Fin L)
    (A : S.Sheets b) (c : ℝ) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (a : Occ (L+1) (k+1)) :
    normalizedOccPeriod S b A c s a =
      straightIntegral c (S.ends s) b (representative a) (S.sheetAt b A s hs).logs
        (S.sheetAt b A s hs).pairLogs := by
  let C := S.movingCell b A
  let μ := (cubeMeasure (k+1)).restrict (orderedRayChamber b)
  let α : ℂ := ((k+1).factorial:ℂ)⁻¹
  let F := fun t=>C.sumPulled c (representative a) s t
  let G := straightIntegrand c (S.ends s) b (representative a) (S.sheetAt b A s hs).logs
      (S.sheetAt b A s hs).pairLogs
  have hE (t) : α*F t=G t := by
    change α*C.sumPulled c (representative a) s t=_
    unfold G straightIntegrand
    congr 1
    unfold MovingCell.sumPulled
    apply Finset.sum_congr rfl
    intro σ _
    rw [MovingCell.pulled,MovingCell.kernel_eq_periodKernel]
    rfl
  change α*(∫ t,F t ∂μ)=∫ t,G t ∂μ
  rw [←integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall hE)

end
end AVCheck.ActualStraightOcc
