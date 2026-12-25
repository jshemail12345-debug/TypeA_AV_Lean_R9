import AVCheck.ActualExchangeAnalytic

namespace AVCheck.ActualCanonicalExchangeAssembly
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Complex
open scoped BigOperators Topology
open AVCheck.ActualExchangeAnalytic AVCheck.ActualExchangeChambers AVCheck.ActualExchangeLimit
open AVCheck.ActualCanonicalExchangeInitial AVCheck.ActualCanonicalEndpoint
open AVCheck.ActualHighIdentification AVCheck.ActualHighExchangePath
open AVCheck.ActualHorizontalTransport AVCheck.ActualTransportODE
open AVCheck.ActualSymmetricWeights AVCheck.Uniqueness

local instance (L n : ℕ) : DecidableEq (Composition L n) := Classical.decEq _

variable {L k : ℕ} {c0 : ℝ} (D : CanonicalExchangeInitial L k c0)

/-- The actual canonical target period at any complex parameter,
using the fixed initial radii selected at c0. This requires no
nonsingular determinant at other comparison parameters. -/
def canonicalTargetValue (pre post : List ℕ) (a d : ℕ)
    (hv : Valid (L+1) (k+1) (pair pre post a d))
    (b : ℕ) (β : Occ (L+2) (k+1)) (c : ℂ) : ℂ := by
  classical
  exact if hb : b<a+d+1 then
    (D.endpoint (targetComposition pre post a d hv ⟨b,hb⟩)).value c β else 0

theorem canonicalTargetValue_analytic (pre post : List ℕ) (a d : ℕ)
    (hv : Valid (L+1) (k+1) (pair pre post a d)) (b : ℕ)
    (β : Occ (L+2) (k+1)) :
    AnalyticOnNhd ℂ (canonicalTargetValue D pre post a d hv b β) rightHalfPlane := by
  classical
  by_cases hb : b<a+d+1
  · have H := weightedPeriodEndpoint_holomorphic (D.endpoint (targetComposition pre post a d hv ⟨b,hb⟩))
    have E : canonicalTargetValue D pre post a d hv b β =
        (fun z=>(D.endpoint (targetComposition pre post a d hv ⟨b,hb⟩)).value z β) := by
      funext z
      simp [canonicalTargetValue,hb]
    rw [E]
    exact (analyticOnNhd_pi_iff.mp H) β
  · have E : canonicalTargetValue D pre post a d hv b β=(fun _ : ℂ=> (0:ℂ)) := by
      funext z
      simp [canonicalTargetValue,hb]
    rw [E]
    exact fun _ _=>analyticAt_const

theorem canonicalTargetValue_basis (hc0 : 0<c0)
    (pre post : List ℕ) (a d : ℕ) (hv : Valid (L+1) (k+1) (pair pre post a d))
    (b : ℕ) (β : Occ (L+2) (k+1)) :
    canonicalTargetValue D pre post a d hv b β (c0:ℂ) =
      targetColumnValue (basisRows (D.basis hc0)) pre post a d hv β b := by
  classical
  by_cases hb : b<a+d+1
  · simp only [canonicalTargetValue,targetColumnValue,hb,dif_pos,basisRows_apply]
    exact congrFun (D.endpoint_basisUnit hc0 (targetComposition pre post a d hv ⟨b,hb⟩)) β
  · simp [canonicalTargetValue,targetColumnValue,hb]

/-- The actual finite endpoint sum agrees with the supported-space
adjacent linear map in the true canonical basis. -/
theorem canonicalTargetValue_column (hc0 : 0<c0) (M : Exchange (K:=ℂ))
    (pre post : List ℕ) (a d : ℕ) (hv : Valid (L+1) (k+1) (pair pre post a d))
    (β : Occ (L+2) (k+1)) :
    (∑ b∈Finset.range (a+d+1),M pre post (a+d) a b*
      canonicalTargetValue D pre post a d hv b β (c0:ℂ)) =
    (D.basis hc0 (actualAdjacentMap M (L+1) (k+1) pre.length
      (supportedUnit (⟨pair pre post a d,hv⟩ : Composition (L+1) (k+1))))).val β := by
  simp_rw [canonicalTargetValue_basis D hc0]
  rw [actualAdjacentMap_column M pre post a d hv]
  simp only [map_sum,map_smul,Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [←Fin.sum_univ_eq_sum_range (fun b : ℕ=>M pre post (a+d) a b*
    targetColumnValue (basisRows (D.basis hc0)) pre post a d hv β b) (a+d+1)]
  apply Finset.sum_congr rfl
  intro b hb
  rw [targetColumnValue_fin,basisRows_apply]
  rfl

/-- Geometry for one actual adjacent motion, with literal entire
phase exponents P. The real endpoint identity needs checking only
on valid compositions and real c>2, independently of the chosen
nonsingular parameter c0. The input transport here is the concrete
joined finite path with proved real stage ODEs. -/
structure CanonicalRealGenerator (P : PhaseExponentFamily) (i : ℕ) where
  stages : List (ConcreteRadialStage (L+2))
  permutation : Equiv.Perm (Fin (L+2))
  joins : PositionsJoin stages D.base (D.base ∘ permutation.symm)
  endpoint : Composition (L+1) (k+1)→ℂ→Occ (L+2) (k+1)→ℂ
  endpoint_analytic : ∀ a,AnalyticOnNhd ℂ (endpoint a) rightHalfPlane
  horizontal_real : ∀ a (r : ℝ),2<r →
    FollowsStages (r:ℂ) (stages.map (ConcreteRadialStage.operator k))
      ((D.endpoint a).value (r:ℂ)) (endpoint a (r:ℂ))
  exchange_real : ∀ pre post a d (hv : Valid (L+1) (k+1) (pair pre post a d)),
    pre.length=i → ∀ β (r : ℝ),2<r →
      endpoint ⟨pair pre post a d,hv⟩ (r:ℂ) (permOcc permutation β) =
        ∑ b∈Finset.range (a+d+1),
          exchangeFromPhases (phaseAt P (r:ℂ)) pre post (a+d) a b*
            canonicalTargetValue D pre post a d hv b β (r:ℂ)

/-- The endpoint equality at the prescribed positive coupling is
derived by analytic continuation of the actual large-real-c
calculation, followed by actual initial-period coordinate readout. -/
def CanonicalRealGenerator.toPiecewise {P : PhaseExponentFamily} {i : ℕ}
    (G : CanonicalRealGenerator D P i) (hi : i+1<L+1) (hc0 : 0<c0) :
    HighPiecewiseExchange (L+2) k (c0:ℂ) D.base (D.basis hc0)
      (actualAdjacentMap (exchangeFromPhases (phaseAt (validPhaseExponents (L+1) (k+1) P) (c0:ℂ)))
        (L+1) (k+1) i) where
  stages := G.stages
  permutation := G.permutation
  joins := G.joins
  initial y := (D.endpoint y).value
  endpoint := G.endpoint
  initial_analytic y := weightedPeriodEndpoint_holomorphic (D.endpoint y)
  endpoint_analytic := G.endpoint_analytic
  horizontal_real := G.horizontal_real
  initial_column y := D.endpoint_basisUnit hc0 y
  endpoint_column := by
    classical
    intro y β
    obtain ⟨pre,post,a,d,hpre,ha⟩ := valid_pair_decomposition y.val y.property i hi
    have hv : Valid (L+1) (k+1) (pair pre post a d) := ha ▸ y.property
    have Hy : y=(⟨pair pre post a d,hv⟩ : Composition (L+1) (k+1)) := Subtype.ext ha
    subst y
    let C := fun z=>G.endpoint ⟨pair pre post a d,hv⟩ z (permOcc G.permutation β)
    have hC : AnalyticOnNhd ℂ C rightHalfPlane :=
      (analyticOnNhd_pi_iff.mp (G.endpoint_analytic _)) _
    have H := endpoint_column_continue P pre post (a+d) a C
      (fun b=>canonicalTargetValue D pre post a d hv b β) hC
      (fun b=>canonicalTargetValue_analytic D pre post a d hv b β)
      (fun t ht=>G.exchange_real pre post a d hv hpre β t ht) (c0:ℂ)
      (by simpa [rightHalfPlane] using hc0)
    change C (c0:ℂ)=_
    rw [H]
    have HE (b : ℕ) : exchangeFromPhases (phaseAt (validPhaseExponents (L+1) (k+1) P) (c0:ℂ))
        pre post (a+d) a b = exchangeFromPhases (phaseAt P (c0:ℂ)) pre post (a+d) a b :=
      validExchangeAt_eq (L+1) (k+1) P (c0:ℂ) pre post (a+d) a b
        (by simpa [show a+d-a=d by omega] using hv)
    simp_rw [←HE]
    rw [canonicalTargetValue_column D hc0]
    rw [hpre]
    rfl

/-- Assemble the genuine high-period system from the completed
valid generator transports and phase comparisons. This is the
single remaining analytic interface to the already verified high
symbol recognition. -/
def canonicalHighPeriodSystem_from_real_generators
    (P : PhaseExponentFamily) (hc0 : 0<c0) (hnonint : ∀ z : ℤ,c0≠(z:ℝ))
    (hre : ∀ pre post h,2≤h → Valid (L+1) (k+1) (pair pre post h 0) → ∀ t : ℝ,2<t →
      phaseAt P (t:ℂ) pre post h 0 1 returnChamber =
      phaseAt P (t:ℂ) pre post h 0 1 outwardChamber *
        Complex.exp ((t:ℂ)*(2*Real.pi*Complex.I)))
    (G : ∀ i, i+1<L+1 → CanonicalRealGenerator D P i) :
    HighPeriodSystem (L+2) k (c0:ℂ) :=
  highPeriodSystem_from_piecewise_transports (L+2) k (c0:ℂ)
    (by simpa [rightHalfPlane] using hc0)
    D.base D.base_regular
    (exchangeFromPhases (phaseAt (validPhaseExponents (L+1) (k+1) P) (c0:ℂ)))
    (validExchangeAt_data (L+1) (k+1) P c0 hc0 hnonint hre)
    (actualAdjacentMap (exchangeFromPhases (phaseAt (validPhaseExponents (L+1) (k+1) P) (c0:ℂ))) (L+1) (k+1))
    (actualAdjacentMap_row _ (L+1) (k+1))
    (D.basis hc0) (fun i hi=>CanonicalRealGenerator.toPiecewise D (G i (by omega)) (by omega) hc0)

end
end AVCheck.ActualCanonicalExchangeAssembly
