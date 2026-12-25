import AVCheck.ActualStraightTransport
import AVCheck.ActualGrowthTransport

namespace AVCheck.ActualStraightTransport
noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology BigOperators
open AVCheck.ActualStraightMotion AVCheck.ActualStraightOcc AVCheck.ActualStraightPhase
open AVCheck.ActualStraightJoins AVCheck.ActualCanonicalBase AVCheck.ActualCanonicalEndpoint
open AVCheck.ActualPeriodBasis AVCheck.ActualPeriodBasisBridge AVCheck.ActualPeriodDilation
open AVCheck.ActualPeriodIndependence AVCheck.ActualCanonicalAnalytic AVCheck.ActualPeriods
open AVCheck.ActualHorizontalTransport AVCheck.ActualContourTransport AVCheck.ActualTransportODE
open AVCheck.ActualHighExchangePath AVCheck.ActualHighIdentification AVCheck.ActualSymmetricWeights
open AVCheck.ActualMovingHorizontal AVCheck.ActualMovingContour AVCheck.ActualMovingCells
open AVCheck.ActualPeriodContraction
set_option maxHeartbeats 120000
set_option maxRecDepth 10000
variable {L n k : ℕ}

/-- The four actual straight motions preceding the first low piece. -/
def prefixStraightStages (r : Fin L→ℝ) (hr : r∈positiveRadii L) (i j : Fin L)
    (hij : i<j) (hadj : ∀ k,¬(i<k ∧ k<j)) (eps : ℝ) (he : 0<eps)
    (hgap : eps<lowerGap L) (δ : ℝ) (hd : 0<δ) : List (StraightStage L) :=
  [canonicalAlign r hr i,canonicalShorten r hr i δ hd,
    canonicalSlopeMotion i j hij hadj eps he hgap δ hd,
    canonicalExtendOthers r hr i j hij hadj eps he hgap δ hd]

theorem prefixStraightStages_join (r : Fin L→ℝ) (hr : r∈positiveRadii L) (i j : Fin L)
    (hij : i<j) (hadj : ∀ k,¬(i<k ∧ k<j)) (eps : ℝ) (he : 0<eps)
    (hgap : eps<lowerGap L) (δ : ℝ) (hd : 0<δ) :
    EndsJoin (prefixStraightStages r hr i j hij hadj eps he hgap δ hd)
      (rayEndpoints baseDirection r) (fun k=>ray (nextSlope i j eps k) (nextLength r i j δ k)) := by
  simp only [prefixStraightStages,EndsJoin,canonicalAlign_start,canonicalShorten_start,true_and]
  exact ⟨rfl,rfl,rfl⟩

/-- The actual incoming canonical column transports through the entire
straight prefix, reaching a coherent branch on the precise shortened
low-piece starting star. The same branch works in tuple and occupancy
coordinates for every c in the right half-plane. -/
theorem actual_prefix_straight_transport (r : Fin L→ℝ) (hr : r∈positiveRadii L) (i j : Fin L)
    (hij : i<j) (hadj : ∀ k,¬(i<k ∧ k<j)) (eps : ℝ) (he : 0<eps)
    (hgap : eps<lowerGap L) (δ : ℝ) (hd : 0<δ) (b : Fin (k+1)→Fin L) :
    let ss:=prefixStraightStages r hr i j hij hadj eps he hgap δ hd
    ∃ D : CoherentChart (fun k=>ray (nextSlope i j eps k) (nextLength r i j δ k)) b,
      ∀ c∈rightHalfPlane,
        (complexStraightColumn D.toStraightBranchChart c =
          chainTransport (ss.map (fun S=>S.concrete.operator k)) c
            ((canonicalWeightedEndpoint baseDirection baseDirection_norm (baseDirection_injective L) b r hr).value c)) ∧
        (complexTupleRow D.toStraightBranchChart c =
          chainTransport (ss.map (fun S=>straightTupleStage S k)) c
            (complexTupleRow (canonicalStraightChart baseDirection baseDirection_norm
              (baseDirection_injective L) b r hr) c)) := by
  intro ss
  let C := canonicalCoherent baseDirection baseDirection_norm (baseDirection_injective L) b r hr
  obtain ⟨D,hD⟩ := straightChain_continue ss _ _
    (prefixStraightStages_join r hr i j hij hadj eps he hgap δ hd) b C
  refine ⟨D,fun c hc=>?_⟩
  have H := hD c hc
  have hC : complexStraightColumn C.toStraightBranchChart c =
      (canonicalWeightedEndpoint baseDirection baseDirection_norm (baseDirection_injective L) b r hr).value c :=
    canonical_complexStraightColumn_weighted baseDirection baseDirection_norm (baseDirection_injective L) b r hr c
  rw [hC] at H
  exact H

open AVCheck.ActualMovingCells.GrowthStage
open AVCheck.ActualMovingContour.ExchangeParams AVCheck.ActualMovingContour.ExchangeParams.GrowthStage
open AVCheck.ActualMovingGlobalODE AVCheck.ActualMovingEndpoint AVCheck.ActualMovingIntegrable
open AVCheck.ActualMovingChartBounds

theorem stageAtCurrent {p : ExchangeParams} {E : Type*} (S : p.GrowthStage E) :
    stageAtTime S S.τ S.hτ=S := by cases S; rfl

/-- On a true one-piece star, equality of the physical curves fixes their
literal tangents. This removes any tangent-matching assumption at the
straight/growth joint. -/
theorem onePiece_tangent_match {p : ExchangeParams} {E : Type*} [DecidableEq E]
    (S : p.GrowthStage E) (a : ArcLabel E) (w : ℂ)
    (hpiece : arcPieces S a=1)
    (hcurve : ∀ u∈Icc (0:ℝ) 1,arcPath S a u=(u:ℂ)*w)
    (u : ℝ) (hu : u∈Ioo (0:ℝ) 1) :
    arcTangent S a u=w := by
  have hzero : 0<arcPieces S a := by rw [hpiece]; decide
  have hU : u∈Ico (0:ℝ) 1 := ⟨hu.1.le,hu.2⟩
  have htan := arcTangent_on_cell S a hzero (u:=u) (by simpa using hU)
  -- At this point the global curve is its literal first slot chart.
  have HD := S.slotPath_hasDerivAt (slotAt S a 0) u
  have Hpath : (fun v=>S.slotPath (slotAt S a 0) v)=ᶠ[𝓝 u] arcPath S a := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    have hV : v∈Ico (0:ℝ) 1 := ⟨hv.1.le,hv.2⟩
    have hh := arcPath_on_cell S a hzero (u:=v) (by simpa using hV)
    simpa using hh.symm
  have Hcalc : HasDerivAt (arcPath S a) w u := by
    have H : HasDerivAt (fun v : ℝ=>(v:ℂ)*w) w u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x:=u)).mul_const w
    apply H.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    exact hcurve v (Ioo_subset_Icc_self hv)
  have heq := (HD.congr_of_eventuallyEq Hpath.symm).unique Hcalc
  simp only [Nat.cast_zero,sub_zero] at htan
  exact htan.trans heq


/-- On an actual unit-parameter chamber the cube restriction is exactly
the same measure as the Lebesgue chamber integral, with no missing
Jacobian or artificial normalization. -/
theorem chamber_cube_measure (b : Fin n→Fin L) :
    (cubeMeasure n).restrict (orderedRayChamber b) =
      (volume : Measure (Fin n→ℝ)).restrict (orderedRayChamber b) := by
  have H : cubeMeasure n = (volume : Measure (Fin n→ℝ)).restrict
      (Set.univ.pi (fun _ : Fin n=>Ioo (0:ℝ) 1)) := by
    rw [cubeMeasure,volume_pi,Measure.restrict_pi_pi]
  rw [H,Measure.restrict_restrict_of_subset]
  exact fun t ht i hi=>ht.1 i

/-- One-piece actual growth endpoint comparison, with exact tuple
normalization and pair orientation. The fixed-time chart is the
same literal physical star as the incoming coherent straight chart. -/
theorem onePiece_stageComplexRow_eq_tuple {p : ExchangeParams} {E : Type*}
    [Fintype E] [DecidableEq E] (S : p.GrowthStage E)
    (e : Fin (L+1) ≃ StagePuncture E) (a : Fin L→ArcLabel E)
    (ha : Function.Injective a) (hpiece : ∀ i,arcPieces S (a i)=1)
    (X : StraightStar L) (hp : ∀ j,S.puncture (e j)=puncturePoint X.ends j)
    (hy : ∀ i u,u∈Icc (0:ℝ) 1→arcPath S (a i) u=(u:ℂ)*X.ends i)
    (b : Fin (k+1)→Fin L) (C : CoherentChart X.ends b)
    (A : StageLogs E k) (AP : StagePairLogs k) (hs : JointStageSheets S (a∘b) A AP)
    (hL : ∀ t∈orderedRayChamber b,∀ i j,A (S.τ,t) i (e j)=C.logs t i j)
    (hP : ∀ t∈orderedRayChamber b,∀ q∈orderedPairs (k+1),
      AP (S.τ,t) q+(Real.pi:ℂ)*Complex.I=C.pairLogs t q)
    (c : ℂ) (hc : c∈rightHalfPlane) :
    stageComplexRow S e (a∘b) A AP S.τ S.hτ c=complexTupleRow C.toStraightBranchChart c := by
  let a' := a∘b
  let D := globalChamber (fun i=>arcPieces S (a' i)) (arcOrder a')
  have hD : D=orderedRayChamber b := onePiece_chamber S a ha hpiece b
  have hmap : MapsTo (fun t : Fin (k+1)→ℝ=>(S.τ,t)) D (timeDomain S a') :=
    fun t ht=>⟨S.hτ,ht⟩
  have hLC (i : Fin (k+1)) (j : StagePuncture E) :
      ContinuousOn (fun t=>A (S.τ,t) i j) D :=
    (hs.punctureCont i j).comp' (continuous_const.prodMk continuous_id).continuousOn hmap
  have hPC (q : Fin (k+1)×Fin (k+1)) (hq : q∈orderedPairs (k+1)) :
      ContinuousOn (fun t=>AP (S.τ,t) q) D :=
    (hs.pairCont q hq).comp' (continuous_const.prodMk continuous_id).continuousOn hmap
  have hLE (t) (ht : t∈D) (i : Fin (k+1)) (j : StagePuncture E) :
      Complex.exp (A (S.τ,t) i j)=globalPunctureDistance S a' t i j := by
    rw [hs.punctureExp _ (hmap ht)]
    unfold movingGlobalPunctureDistance globalPunctureDistance
    rw [movingArcPath_stageAtTime S _ _ _ S.hτ,stageAtCurrent,S.movingPuncture_at_stage]
  have hPE (t) (ht : t∈D) (q : Fin (k+1)×Fin (k+1)) (hq : q∈orderedPairs (k+1)) :
      Complex.exp (AP (S.τ,t) q)=globalPairDistance S a' t q := by
    rw [hs.pairExp _ (hmap ht) q hq]
    unfold movingGlobalPairDistance globalPairDistance
    simp only [movingArcPath_stageAtTime S _ _ _ S.hτ,stageAtCurrent]
    rfl
  have hK (t : Fin (k+1)→ℝ) (ht : t∈orderedRayChamber b) (l : Fin (k+1)→Fin (L+1)) (z : ℂ) :
      pairPhase (k+1) z * globalWeightedKernel S a' (e∘l) (orderedPairs (k+1))
        (fun t=>A (S.τ,t)) (fun t=>AP (S.τ,t)) z t =
      weightedExp (rationalPoleProduct l (straightDiff X.ends b t))
        (periodLogSum (C.logs t) (innerPairs (k+1)) (C.pairLogs t)) z * ∏ i,X.ends (b i) := by
    have hdist (i : Fin (k+1)) (j : Fin (L+1)) :
        globalPunctureDistance S a' t i (e j)=straightDiff X.ends b t i j := by
      unfold globalPunctureDistance straightDiff straightPoint a'
      simp only [Function.comp_apply]
      rw [hp,hy (b i) (t i) (Ioo_subset_Icc_self (ht.1 i))]
    have hTang (i : Fin (k+1)) : arcTangent S (a' i) (t i)=X.ends (b i) :=
      onePiece_tangent_match S _ _ (hpiece (b i)) (hy (b i)) _ (ht.1 i)
    have hden : rationalPoleProduct (e∘l) (globalPunctureDistance S a' t) =
        rationalPoleProduct l (straightDiff X.ends b t) := by
      unfold rationalPoleProduct
      apply Finset.prod_congr rfl
      intro i hi
      rw [Function.comp_apply,hdist]
    have hlogs : periodLogSum (C.logs t) (innerPairs (k+1)) (C.pairLogs t) =
        periodLogSum (A (S.τ,t)) (orderedPairs (k+1))
          (fun q=>AP (S.τ,t) q+(Real.pi:ℂ)*Complex.I) := by
      unfold periodLogSum
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        rw [←e.sum_comp (A (S.τ,t) i)]
        exact Finset.sum_congr rfl (fun j hj=>(hL t ht i j).symm)
      · congr 1
        exact Finset.sum_congr rfl (fun q hq=>(hP t ht q hq).symm)
    unfold globalWeightedKernel
    simp_rw [hTang]
    rw [hden,hlogs,periodLogSum_pair_shift]
    unfold weightedExp pairPhase
    rw [mul_add,Complex.exp_add]
    rw [show 2*z*((orderedPairs (k+1)).card:ℂ)*(Real.pi:ℂ)*Complex.I =
      z*(2*((orderedPairs (k+1)).card:ℂ)*((Real.pi:ℂ)*Complex.I)) by ring]
    ring
  funext l
  apply horizontal_transport_analytic_continuation
    ((analyticOnNhd_pi_iff.mp (stageComplexRow_analytic S e a' A AP hs S.τ S.hτ)) l)
    ((analyticOnNhd_pi_iff.mp (complexTupleRow_analytic X b C)) l) _ hc
  intro r hr
  unfold stageComplexRow
  rw [stageAtCurrent]
  rw [globalAveragedCellPeriod_eq_real_integral S a' (e∘l) (orderedPairs (k+1))
    (fun q hq=>(Finset.mem_filter.mp hq).2) _ _ hLC hPC hLE hPE r (by linarith)]
  change (((k+1).factorial:ℂ)*pairPhase (k+1) (r:ℂ)) *
      (∫ t in D,((k+1).factorial:ℂ)⁻¹*∑ π : Equiv.Perm (Fin (k+1)),
        globalWeightedKernel S a' ((e∘l)∘π) (orderedPairs (k+1)) (fun t=>A (S.τ,t))
          (fun t=>AP (S.τ,t)) (r:ℂ) t) = _
  rw [hD,mul_assoc]
  unfold complexTupleRow complexStraightRow
  congr 1
  rw [chamber_cube_measure b,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (orderedRayChamber_open b).measurableSet] with t ht
  unfold complexStraightIntegrand
  rw [mul_left_comm (pairPhase _ _) _,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  exact hK t ht (l∘π) (r:ℂ)


end
end AVCheck.ActualStraightTransport
