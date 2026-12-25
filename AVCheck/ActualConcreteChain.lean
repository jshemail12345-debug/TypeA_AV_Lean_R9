import AVCheck.ActualCanonicalExchangeAssembly

namespace AVCheck.ActualConcreteChain
noncomputable section
open Set
open AVCheck.ActualHighExchangePath AVCheck.ActualTransportODE
open AVCheck.ActualHorizontalTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The actual Picard solution supplies a genuine follower of every
chronological product of continuous finite stage operators. -/
theorem followsStages_chainTransport (c : ℂ) (ss : List (TransportStage E)) (u : E) :
    FollowsStages c ss u (chainTransport ss c u) := by
  induction ss generalizing u with
  | nil => simp [FollowsStages,chainTransport]
  | cons s ss ih =>
    obtain ⟨M,hM⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=s.duration)).exists_bound_of_continuousOn
      s.continuous_operator.continuousOn
    let f := fun t=>transport s.operator c t u
    have hb : ∀ t∈Icc 0 s.duration, ‖s.operator t‖≤max M 0 :=
      fun t ht=>(hM t ht).trans (le_max_left _ _)
    refine ⟨f,transport_vector_continuousOn _ s.continuous_operator _ _
      (le_max_right _ _) hb c u,?_,?_,?_⟩
    · simp [f,transport_at_zero]
    · exact fun t ht=>transport_vector_hasDerivAt _ s.continuous_operator _ _
        (le_max_right _ _) hb c u t ht
    · exact ih (f s.duration)

theorem followsStages_iff_chainTransport (c : ℂ) (ss : List (TransportStage E)) (u v : E) :
    FollowsStages c ss u v ↔ v=chainTransport ss c u := by
  constructor
  · exact followsStages_eq_transport c ss u v
  · rintro rfl
    exact followsStages_chainTransport c ss u

theorem chainTransport_append (c : ℂ) (ss tt : List (TransportStage E)) :
    chainTransport (ss++tt) c = chainTransport tt c * chainTransport ss c := by
  induction ss with
  | nil => simp [chainTransport]
  | cons s ss ih => simp [chainTransport,ih,mul_assoc]

theorem followsStages_append (c : ℂ) (ss tt : List (TransportStage E)) (u v w : E)
    (hs : FollowsStages c ss u v) (ht : FollowsStages c tt v w) :
    FollowsStages c (ss++tt) u w := by
  rw [followsStages_iff_chainTransport] at hs ht ⊢
  rw [ht,hs,chainTransport_append]
  rfl

theorem positionsJoin_append {n : ℕ} (ss tt : List (ConcreteRadialStage n))
    (x y z : Fin n→ℂ) (hs : PositionsJoin ss x y) (ht : PositionsJoin tt y z) :
    PositionsJoin (ss++tt) x z := by
  induction ss generalizing x with
  | nil =>
    change x=y at hs
    subst x
    exact ht
  | cons s ss ih =>
    exact ⟨hs.1,ih _ hs.2⟩

theorem positionsJoin_singleton {n : ℕ} (s : ConcreteRadialStage n) :
    PositionsJoin [s] (s.position 0) (s.position s.duration) := ⟨rfl,rfl⟩

end
end AVCheck.ActualConcreteChain

namespace AVCheck.ActualConcreteChain
noncomputable section
open Set
open scoped BigOperators
open AVCheck.ActualExchangeAnalytic AVCheck.ActualExchangeChambers
open AVCheck.ActualCanonicalExchangeAssembly AVCheck.ActualCanonicalExchangeInitial
open AVCheck.ActualHighIdentification AVCheck.ActualHighExchangePath
open AVCheck.ActualHorizontalTransport AVCheck.ActualSymmetricWeights AVCheck.Uniqueness
local instance (L n : ℕ) : DecidableEq (Composition L n) := Classical.decEq _

/-- Only the phase record for the generator determined by the prefix
length can affect its literal finite exchange column. -/
theorem exchangeFromPhases_merge (P : ℕ→PhaseExponentFamily) (i : ℕ)
    (pre post : List ℕ) (hpre : pre.length=i) (h a b : ℕ) (c : ℂ) :
    exchangeFromPhases (phaseAt (mergeGeneratorExponents P) c) pre post h a b =
      exchangeFromPhases (phaseAt (P i) c) pre post h a b := by
  unfold exchangeFromPhases
  split
  · rfl
  · unfold phaseAt
    rw [mergeGeneratorExponents_at P i pre post hpre]

variable {L k : ℕ} {c0 : ℝ} (D : CanonicalExchangeInitial L k c0)

def CanonicalRealGenerator.merge (P : ℕ→PhaseExponentFamily) (i : ℕ)
    (G : CanonicalRealGenerator D (P i) i) :
    CanonicalRealGenerator D (mergeGeneratorExponents P) i where
  stages := G.stages
  permutation := G.permutation
  joins := G.joins
  endpoint := G.endpoint
  endpoint_analytic := G.endpoint_analytic
  horizontal_real := G.horizontal_real
  exchange_real := by
    intro pre post a d hv hi β r hr
    simp_rw [exchangeFromPhases_merge P i pre post hi]
    exact G.exchange_real pre post a d hv hi β r hr

/-- Independently constructed literal motions may choose independent
geometric logarithm exponents. Assemble them by the actual generator
index rather than requiring a common arbitrary choice in advance. -/
def canonicalHighPeriodSystem_from_local_generators
    (P : ℕ→PhaseExponentFamily) (hc0 : 0<c0) (hnonint : ∀ z : ℤ,c0≠(z:ℝ))
    (hre : ∀ i, i+1<L+1 → ∀ pre post h,pre.length=i → 2≤h →
      Valid (L+1) (k+1) (pair pre post h 0) → ∀ t : ℝ,2<t →
      phaseAt (P i) (t:ℂ) pre post h 0 1 returnChamber =
      phaseAt (P i) (t:ℂ) pre post h 0 1 outwardChamber *
        Complex.exp ((t:ℂ)*(2*Real.pi*Complex.I)))
    (G : ∀ i, i+1<L+1 → CanonicalRealGenerator D (P i) i) :
    HighPeriodSystem (L+2) k (c0:ℂ) := by
  apply canonicalHighPeriodSystem_from_real_generators D (mergeGeneratorExponents P) hc0 hnonint
  · intro pre post h hh hv t ht
    have hi : pre.length+1<L+1 := by
      have H := hv.1
      simp [pair] at H
      omega
    unfold phaseAt
    rw [mergeGeneratorExponents_at P pre.length pre post rfl]
    exact hre pre.length hi pre post h rfl hh hv t ht
  · exact fun i hi=>CanonicalRealGenerator.merge D P i (G i hi)

end
end AVCheck.ActualConcreteChain
