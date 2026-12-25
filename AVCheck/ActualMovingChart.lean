import AVCheck.ActualMovingHorizontal
import AVCheck.ActualMovingCells

namespace AVCheck.ActualMovingChart
noncomputable section
open Set Filter Complex
open scoped Topology
open AVCheck.ActualMovingHorizontal AVCheck.ActualMovingCells AVCheck.ActualMovingContour
open AVCheck.ActualMovingCells.GrowthStage AVCheck.ActualMovingContour.ExchangeParams
open AVCheck.ActualMovingContour.ExchangeParams.GrowthStage
open AVCheck.ActualContourTransport TypeAAV.ActualRadial
set_option maxHeartbeats 2000000

variable {p : ExchangeParams} {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
variable (S : p.GrowthStage E)

def chart (a : Fin n→ArcLabel E) (k : cellOf S a)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ) :
    MovingCell n (StagePuncture E) where
  x tau q := S.movingPuncture q tau
  xVel tau q := S.movingPunctureVelocity q tau
  y i := S.movingPath (slotOf S a k i)
  tan i := S.movingTangent (slotOf S a k i)
  vel i := S.movingVelocity (slotOf S a k i)
  mixed i := S.movingMixed (slotOf S a k i)
  logs tau t := L (tau,cellTranslate k t)
  pairLogs tau t q := LP (tau,cellTranslate k t) q + (Real.pi:ℂ)*Complex.I

theorem chart_position (a : Fin n→ArcLabel E) (k : cellOf S a)
    (tau : ℝ) (t : Fin n→ℝ) (i : Fin n) (hi : t i∈Ioo (0:ℝ) 1) :
    movingArcPath S (a i) tau (cellTranslate k t i)=
      S.movingPath (slotOf S a k i) tau (t i) := by
  have H : cellTranslate k t i∈Icc ((k i).val:ℝ) ((k i).val+1:ℝ) := by
    rw [cellTranslate_apply]
    exact ⟨by linarith [hi.1],by linarith [hi.2]⟩
  rw [movingArcPath_on_closed_cell S _ (k i).isLt tau H,cellTranslate_apply,add_sub_cancel_right]
  rfl

theorem chart_timeDomain (a : Fin n→ArcLabel E) (k : cellOf S a)
    (hk : admissibleCell (arcOrder a) k) (tau : ℝ) (htau : tau∈Ioo (0:ℝ) 1)
    (t : Fin n→ℝ) (ht : t∈unitChamber (mixedCellOrder (slotOf S a k))) :
    (tau,cellTranslate k t)∈timeDomain S a :=
  ⟨⟨htau.1,htau.2.le⟩,(openCell_subset_boundaryDomain S a k hk ht).2⟩

theorem unitChamber_open_local (ord : Fin n→Fin n→Prop) :
    IsOpen (unitChamber ord) := by
  classical
  have E : unitChamber ord =
    (⋂ i : Fin n, (fun t : Fin n→ℝ => t i) ⁻¹' Ioo (0:ℝ) 1) ∩
    (⋂ i : Fin n, ⋂ j : Fin n, if ord i j then {t : Fin n→ℝ | t i<t j} else univ) := by
    ext t
    simp only [unitChamber,mem_setOf_eq,mem_inter_iff,mem_iInter,mem_preimage]
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨h,fun i j => by split <;> simp_all⟩
    · rintro ⟨h,h'⟩
      exact ⟨h,fun i j hij => by simpa [hij] using h' i j⟩
  rw [E]
  apply IsOpen.inter
  · exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
  · apply isOpen_iInter_of_finite; intro i
    apply isOpen_iInter_of_finite; intro j
    split
    · exact isOpen_lt (continuous_apply i) (continuous_apply j)
    · exact isOpen_univ

theorem chart_regular (a : Fin n→ArcLabel E) (k : cellOf S a)
    (hk : admissibleCell (arcOrder a) k)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
    (hL : ∀ i j, ContinuousOn (fun z => L z i j) (timeDomain S a))
    (hLP : ∀ q∈orderedPairs n, ContinuousOn (fun z => LP z q) (timeDomain S a))
    (hexp : ∀ z∈timeDomain S a, ∀ i j, Complex.exp (L z i j)=movingGlobalPunctureDistance S a z i j)
    (hexpp : ∀ z∈timeDomain S a, ∀ q∈orderedPairs n, Complex.exp (LP z q)=movingGlobalPairDistance S a z q)
    (tau : ℝ) (htau : tau∈Ioo (0:ℝ) 1) (t : Fin n→ℝ)
    (ht : t∈unitChamber (mixedCellOrder (slotOf S a k))) :
    (chart S a k L LP).Regular tau t := by
  classical
  let C := chart S a k L LP
  let D := Ioo (0:ℝ) 1 ×ˢ unitChamber (mixedCellOrder (slotOf S a k))
  let f : ℝ×(Fin n→ℝ) → ℝ×(Fin n→ℝ) := fun z => (z.1,cellTranslate k z.2)
  have hD : IsOpen D := isOpen_Ioo.prod (unitChamber_open_local _)
  have hmap : MapsTo f D (timeDomain S a) := fun z hz => chart_timeDomain S a k hk z.1 hz.1 z.2 hz.2
  have hfc : Continuous f := continuous_fst.prodMk ((cellTranslate_continuous k).comp continuous_snd)
  have hpos (z : ℝ×(Fin n→ℝ)) (hz : z∈D) (i : Fin n) :
      movingArcPath S (a i) z.1 (cellTranslate k z.2 i)=C.values z.1 z.2 i :=
    chart_position S a k z.1 z.2 i (hz.2.1 i)
  have hp (z : ℝ×(Fin n→ℝ)) (hz : z∈D) (i : Fin n) (j : StagePuncture E) :
      Complex.exp (C.logs z.1 z.2 i j)=C.values z.1 z.2 i-C.x z.1 j := by
    change Complex.exp (L (f z) i j)=_
    rw [hexp _ (hmap hz)]
    unfold movingGlobalPunctureDistance
    rw [hpos z hz i]
    rfl
  have hq (z : ℝ×(Fin n→ℝ)) (hz : z∈D) (q : Fin n×Fin n) (hq : q∈orderedPairs n) :
      Complex.exp (C.pairLogs z.1 z.2 q)=C.values z.1 z.2 q.2-C.values z.1 z.2 q.1 := by
    change Complex.exp (LP (f z) q + (Real.pi:ℂ)*Complex.I)=_
    rw [Complex.exp_add,hexpp _ (hmap hz) _ hq,Complex.exp_pi_mul_I]
    unfold movingGlobalPairDistance
    change (movingArcPath S (a q.1) z.1 (cellTranslate k z.2 q.1) -
      movingArcPath S (a q.2) z.1 (cellTranslate k z.2 q.2)) * (-1) = _
    rw [hpos z hz q.1,hpos z hz q.2]
    ring
  have hsheet (z : ℝ×(Fin n→ℝ)) (hz : z∈D) :
      ∀ q, Complex.exp (C.sheets z.1 z.2 q)=phiArg (C.x z.1) (C.values z.1 z.2) q :=
    sheetLogs_exp n _ _ _ _ (hp z hz) (hq z hz)
  have hsc (q : PhiIndex (Fin n) (StagePuncture E)) : ContinuousOn (fun z : ℝ×(Fin n→ℝ) => C.sheets z.1 z.2 q) D := by
    rcases q with ⟨i,j⟩ | ⟨i,j⟩
    · exact (hL i j).comp hfc.continuousOn hmap
    · by_cases hij : i<j
      · simpa [C,chart,MovingCell.sheets,sheetLogs,hij] using ((hLP (i,j) (by simp [orderedPairs,hij])).comp hfc.continuousOn hmap).add continuousOn_const
      · simpa [C,chart,MovingCell.sheets,sheetLogs,hij] using (continuousOn_const : ContinuousOn (fun _ : ℝ×(Fin n→ℝ) => (0:ℂ)) D)
  have hz : (tau,t)∈D := ⟨htau,ht⟩
  have hnt : ∀ᶠ s in 𝓝 tau, (s,t)∈D :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hD.mem_nhds hz)
  have hnu (i : Fin n) : ∀ᶠ u in 𝓝 (t i), (tau,Function.update t i u)∈D := by
    have hcont : Continuous (fun u : ℝ => (tau,Function.update t i u)) :=
      continuous_const.prodMk ((continuous_const : Continuous (fun _ : ℝ => t)).update i continuous_id)
    have H : (tau,Function.update t i (t i))=(tau,t) := by simp
    exact hcont.continuousAt.preimage_mem_nhds (by rw [H]; exact hD.mem_nhds hz)
  refine ⟨?_,?_,?_,fun j => S.movingPuncture_tau j tau,fun i => S.movingPath_tau _ _ _,
    fun i => S.movingPath_u _ _ _,fun i => S.movingMixed_tau _ _ _,fun i => S.movingMixed_u _ _ _,
    ?_,?_,?_,?_⟩
  · exact S.movingPuncture_injective ⟨htau.1.le,htau.2.le⟩ (Or.inr htau.1)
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

end
end AVCheck.ActualMovingChart
