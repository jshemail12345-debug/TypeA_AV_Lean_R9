import AVCheck.ActualStraightJoins

/-! Continue the exact coherent sheets of the straight star onto the
first moving growth piece: no resetting of a principal branch is allowed. -/
namespace AVCheck.ActualStraightPhase
noncomputable section
open Set Complex
open AVCheck.ActualStraightMotion AVCheck.ActualStraightJoins
open AVCheck.ActualMovingCells AVCheck.ActualMovingCells.GrowthStage
open AVCheck.ActualMovingContour AVCheck.ActualMovingContour.ExchangeParams AVCheck.ActualMovingContour.ExchangeParams.GrowthStage
open AVCheck.ActualContourTransport AVCheck.ActualCanonicalBase AVCheck.ActualPeriodIndependence
open AVCheck.ActualPeriodDilation AVCheck.ActualMovingHorizontal
set_option maxHeartbeats 500000
variable {n L : ℕ}

/-- Exact sheet continuation from an arbitrary time slice of a convex
moving-contour chamber. Agreement at the sample fixes the sheet on
the entire slice because the chamber itself is convex. -/
theorem continue_log_slice {T : Set ℝ} (hT : Convex ℝ T)
    {C : Set (Fin n→ℝ)} (hC : Convex ℝ C) (hCn : C.Nonempty)
    (s : ℝ) (hs : s∈T) (F : (ℝ×(Fin n→ℝ))→ℂ)
    (hF : ContinuousOn F (T×ˢ C)) (hne : ∀ z∈T×ˢ C,F z≠0)
    (M : (Fin n→ℝ)→ℂ) (hM : ContinuousOn M C)
    (hE : ∀ t∈C,Complex.exp (M t)=F (s,t)) :
    ∃ A : (ℝ×(Fin n→ℝ))→ℂ, ContinuousOn A (T×ˢ C) ∧
      (∀ z∈T×ˢ C,Complex.exp (A z)=F z) ∧ ∀ t∈C,A (s,t)=M t := by
  obtain ⟨u,hu⟩ := hCn
  obtain ⟨A,hA,hAE,hAu⟩ := exists_log_lift_convex (hT.prod hC) F hF hne
    (show (s,u)∈T×ˢ C from ⟨hs,hu⟩) (M u) (hE u hu)
  refine ⟨A,hA,hAE,fun t ht=>?_⟩
  have hmap : MapsTo (fun t : Fin n→ℝ=>(s,t)) C (T×ˢ C) := fun t ht=>⟨hs,ht⟩
  have hc := hA.comp' (continuous_const.prodMk continuous_id).continuousOn hmap
  have H := log_branch_difference_convex hC (fun t=>A (s,t)) M hc hM
    (fun t ht=>(hAE _ (hmap ht)).trans (hE t ht).symm) ht hu
  change A (s,t)-M t=A (s,u)-M u at H
  rw [hAu,sub_self] at H
  exact sub_eq_zero.mp H

/-- Any actual straight-start chamber is identified with the growth
chamber by the injective label map and the true number of pieces. -/
theorem onePiece_chamber {p : ExchangeParams} {E : Type*} [DecidableEq E]
    (S : p.GrowthStage E) (e : Fin L→ArcLabel E) (he : Function.Injective e)
    (hpiece : ∀ k,arcPieces S (e k)=1) (b : Fin n→Fin L) :
    globalChamber (fun i=>arcPieces S ((e∘b) i)) (arcOrder (e∘b))=orderedRayChamber b := by
  ext t
  change ((∀ i,t i∈Ioo (0:ℝ) (arcPieces S (e (b i)):ℝ)) ∧
    ∀ i j,i<j ∧ e (b i)=e (b j) → t i<t j) ↔
    ((∀ i,t i∈Ioo (0:ℝ) 1) ∧ ∀ i j,b i=b j ∧ i<j → t i<t j)
  simp only [hpiece,Nat.cast_one]
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨h,fun i j hij=>h' i j ⟨hij.2,congrArg e hij.1⟩⟩
  · rintro ⟨h,h'⟩
    exact ⟨h,fun i j hij=>h' i j ⟨he hij.2,hij.1⟩⟩

/-- The actual global growth sheet with prescribed starting branch,
with the exact πi pair orientation conversion. The only input is a
straight branch chart at the matching physical start configuration. -/
theorem grow_sheets_from_straight {p : ExchangeParams} {E : Type*} [DecidableEq E]
    (S : p.GrowthStage E) (e : Fin L→ArcLabel E) (he : Function.Injective e)
    (hpiece : ∀ k,arcPieces S (e k)=1)
    (f : Fin (L+1) ≃ StagePuncture E) (ends : Fin L→ℂ)
    (hp : ∀ j,S.puncture (f j)=puncturePoint ends j)
    (hy : ∀ k u,u∈Icc (0:ℝ) 1→arcPath S (e k) u=(u:ℂ)*ends k)
    (b : Fin n→Fin L) (C : StraightBranchChart ends b)
    (hC : ∀ i j,ContinuousOn (fun t=>C.logs t i j) (orderedRayChamber b))
    (hP : ∀ q∈orderedPairs n,ContinuousOn (fun t=>C.pairLogs t q) (orderedRayChamber b)) :
    ∃ A : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ,
    ∃ AP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ,
      (∀ i j,ContinuousOn (fun z=>A z i j) (timeDomain S (e∘b))) ∧
      (∀ q∈orderedPairs n,ContinuousOn (fun z=>AP z q) (timeDomain S (e∘b))) ∧
      (∀ z∈timeDomain S (e∘b),∀ i j,Complex.exp (A z i j)=movingGlobalPunctureDistance S (e∘b) z i j) ∧
      (∀ z∈timeDomain S (e∘b),∀ q∈orderedPairs n,Complex.exp (AP z q)=movingGlobalPairDistance S (e∘b) z q) ∧
      (∀ t∈orderedRayChamber b,∀ i j,A (S.τ,t) i (f j)=C.logs t i j) ∧
      (∀ t∈orderedRayChamber b,∀ q∈orderedPairs n,AP (S.τ,t) q+(Real.pi:ℂ)*Complex.I=C.pairLogs t q) := by
  classical
  let a := e∘b
  have hdom : timeDomain S a=Ioc (0:ℝ) 1 ×ˢ orderedRayChamber b := by
    unfold timeDomain a
    rw [onePiece_chamber S e he hpiece b]
  have hy' (k : Fin n) (t : Fin n→ℝ) (ht : t∈orderedRayChamber b) :
      movingArcPath S (a k) S.τ (t k)=straightPoint ends b t k := by
    rw [movingArcPath_stageAtTime S _ _ _ S.hτ]
    have E : stageAtTime S S.τ S.hτ=S := by cases S; rfl
    rw [E]
    exact hy (b k) (t k) (Ioo_subset_Icc_self (ht.1 k))
  have HX (i : Fin n) (j : StagePuncture E) :
      ∃ A : (ℝ×(Fin n→ℝ))→ℂ, ContinuousOn A (timeDomain S a) ∧
        (∀ z∈timeDomain S a,Complex.exp (A z)=movingGlobalPunctureDistance S a z i j) ∧
        ∀ t∈orderedRayChamber b,A (S.τ,t)=C.logs t i (f.symm j) := by
    have Hc : ContinuousOn (fun z=>movingGlobalPunctureDistance S a z i j) (timeDomain S a) :=
      (movingGlobalPath_continuousOn S a i).sub
        ((S.movingPuncture_continuous j).comp continuous_fst).continuousOn
    have hz (z) (hz : z∈timeDomain S a) := movingGlobalPuncture_nonzero S a hz i j
    rw [hdom] at Hc hz ⊢
    apply continue_log_slice (convex_Ioc _ _) (orderedRayChamber_convex b)
      (orderedRayChamber_nonempty b) S.τ S.hτ _ Hc hz _ (hC i (f.symm j))
    intro t ht
    rw [C.puncture_log t ht]
    unfold movingGlobalPunctureDistance
    rw [hy' i t ht,S.movingPuncture_at_stage]
    have H := hp (f.symm j)
    rw [f.apply_symm_apply] at H
    rw [H]
    rfl
  have HP (q : Fin n×Fin n) (hq : q∈orderedPairs n) :
      ∃ A : (ℝ×(Fin n→ℝ))→ℂ, ContinuousOn A (timeDomain S a) ∧
        (∀ z∈timeDomain S a,Complex.exp (A z)=movingGlobalPairDistance S a z q) ∧
        ∀ t∈orderedRayChamber b,A (S.τ,t)=C.pairLogs t q-(Real.pi:ℂ)*Complex.I := by
    have Hc : ContinuousOn (fun z=>movingGlobalPairDistance S a z q) (timeDomain S a) :=
      (movingGlobalPath_continuousOn S a q.1).sub (movingGlobalPath_continuousOn S a q.2)
    have hz (z) (hz : z∈timeDomain S a) :=
      movingGlobalPair_nonzero S a hz q (Finset.mem_filter.mp hq).2
    rw [hdom] at Hc hz ⊢
    apply continue_log_slice (convex_Ioc _ _) (orderedRayChamber_convex b)
      (orderedRayChamber_nonempty b) S.τ S.hτ _ Hc hz _ ((hP q hq).sub continuousOn_const)
    intro t ht
    rw [Complex.exp_sub,C.pair_log t ht q (by simpa [orderedPairs,innerPairs] using hq),Complex.exp_pi_mul_I]
    unfold movingGlobalPairDistance straightPairDiff
    rw [hy' q.1 t ht,hy' q.2 t ht]
    ring
  choose AX hAx hAe hAi using HX
  choose PX hPx hPe hPi using HP
  refine ⟨fun z i j=>AX i j z,fun z q=>if hq:q∈orderedPairs n then PX q hq z else 0,
    hAx,fun q hq=>?_,fun z hz i j=>hAe i j z hz,fun z hz q hq=>?_,fun t ht i j=>?_,fun t ht q hq=>?_⟩
  · simpa [hq] using hPx q hq
  · simpa [hq] using hPe q hq z hz
  · simpa using hAi i (f j) t ht
  · simp [hq,hPi q hq t ht]


open AVCheck.ActualPeriodBasis AVCheck.ActualPeriodBasisBridge AVCheck.ActualPeriods AVCheck.ActualHorizontalTransport
open scoped BigOperators

/-- Exact starting chart of a straight segment whose initial endpoints
are the canonical unit rays. The initial branch is the actual canonical
branch at every chamber point. -/
theorem sheets_from_canonical (S : StraightStage L) (a : Fin L→ℂ) (ha : ∀ i,‖a i‖=1)
    (hinj : Function.Injective a) (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (hstart : S.start=rayEndpoints a r) (b : Fin n→Fin L) :
    ∃ A : S.Sheets b,
      (∀ t∈orderedRayChamber b,∀ i j,A.punct (0,t) i j=(canonicalStraightChart a ha hinj b r hr).logs t i j) ∧
      (∀ t∈orderedRayChamber b,∀ q∈orderedPairs n,A.pair (0,t) q=(canonicalStraightChart a ha hinj b r hr).pairLogs t q) := by
  let C0 := canonicalStraightChart a ha hinj b r hr
  let C : StraightBranchChart S.start b :=
    { logs := C0.logs
      pairLogs := C0.pairLogs
      puncture_log := fun t ht i j=>by rw [hstart]; exact C0.puncture_log t ht i j
      pair_log := fun t ht q hq=>by rw [hstart]; exact C0.pair_log t ht q hq }
  have hC (i : Fin n) (j : Fin (L+1)) :
      ContinuousOn (fun t=>C.logs t i j) (orderedRayChamber b) :=
    (canonicalRaySheet a ha hinj b).variableContinuous r hr (Sum.inl (i,j))
  have hP (q : Fin n×Fin n) (hq : q∈orderedPairs n) :
      ContinuousOn (fun t=>C.pairLogs t q) (orderedRayChamber b) := by
    have hq' : q∈innerPairs n := hq
    simpa [C,C0,canonicalStraightChart,straightChartOfRaySheet,hq'] using
      (canonicalRaySheet a ha hinj b).variableContinuous r hr (Sum.inr (Sum.inl ⟨q,hq'⟩))
  exact S.sheets_continue b C hC hP

/-- A comparison of two coherent sheets over the same actual straight
chamber has a single total logarithmic shift, independent of chamber
coordinates and all rational row labels. -/
theorem straightChart_total_shift (ends : Fin L→ℂ) (b : Fin n→Fin L)
    (A B : StraightBranchChart ends b)
    (hA : ∀ i j,ContinuousOn (fun t=>A.logs t i j) (orderedRayChamber b))
    (hB : ∀ i j,ContinuousOn (fun t=>B.logs t i j) (orderedRayChamber b))
    (hAP : ∀ q∈innerPairs n,ContinuousOn (fun t=>A.pairLogs t q) (orderedRayChamber b))
    (hBP : ∀ q∈innerPairs n,ContinuousOn (fun t=>B.pairLogs t q) (orderedRayChamber b)) :
    ∃ shift : ℂ,∀ t∈orderedRayChamber b,
      periodLogSum (A.logs t) (innerPairs n) (A.pairLogs t) =
      periodLogSum (B.logs t) (innerPairs n) (B.pairLogs t)+shift := by
  obtain ⟨u,hu⟩ := orderedRayChamber_nonempty b
  let shift := periodLogSum (A.logs u) (innerPairs n) (A.pairLogs u)-
      periodLogSum (B.logs u) (innerPairs n) (B.pairLogs u)
  refine ⟨shift,fun t ht=>?_⟩
  have H (i : Fin n) (j : Fin (L+1)) :
      A.logs t i j-B.logs t i j=A.logs u i j-B.logs u i j :=
    log_branch_difference_convex (orderedRayChamber_convex b) _ _ (hA i j) (hB i j)
      (fun v hv=>(A.puncture_log v hv i j).trans (B.puncture_log v hv i j).symm) ht hu
  have HP (q) (hq : q∈innerPairs n) :
      A.pairLogs t q-B.pairLogs t q=A.pairLogs u q-B.pairLogs u q :=
    log_branch_difference_convex (orderedRayChamber_convex b) _ _ (hAP q hq) (hBP q hq)
      (fun v hv=>(A.pair_log v hv q hq).trans (B.pair_log v hv q hq).symm) ht hu
  have HE : periodLogSum (A.logs t) (innerPairs n) (A.pairLogs t)-
      periodLogSum (B.logs t) (innerPairs n) (B.pairLogs t) = shift := by
    have H1 : (∑ i,∑ j,A.logs t i j)-(∑ i,∑ j,B.logs t i j) =
        (∑ i,∑ j,A.logs u i j)-(∑ i,∑ j,B.logs u i j) := by
      simp only [←Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>H i j))
    have H2 : (∑ q∈innerPairs n,A.pairLogs t q)-(∑ q∈innerPairs n,B.pairLogs t q) =
        (∑ q∈innerPairs n,A.pairLogs u q)-(∑ q∈innerPairs n,B.pairLogs u q) := by
      simp only [←Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun q hq=>HP q hq)
    unfold shift periodLogSum
    linear_combination H1+2*H2
  linear_combination HE

end
end AVCheck.ActualStraightPhase
