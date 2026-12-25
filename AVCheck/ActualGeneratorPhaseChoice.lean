import AVCheck.ActualConcreteChain

namespace AVCheck.ActualGeneratorPhaseChoice
noncomputable section
open Set Complex
open scoped BigOperators
open AVCheck.ActualCanonicalExchangeAssembly AVCheck.ActualCanonicalExchangeInitial
open AVCheck.ActualExchangeAnalytic AVCheck.ActualExchangeChambers
open AVCheck.ActualHighIdentification AVCheck.ActualHighExchangePath
open AVCheck.ActualHorizontalTransport AVCheck.ActualTransportODE
open AVCheck.ActualSymmetricWeights AVCheck.Uniqueness AVCheck.ActualConcreteChain
local instance (L n : ℕ) : DecidableEq (Composition L n) := Classical.decEq _

variable {L k : ℕ} {c0 : ℝ} (D : CanonicalExchangeInitial L k c0)

/-- Geometry, genuine periods and horizontal transport for a generator
are independent of how its finitely many source columns are indexed. -/
structure CanonicalGeneratorGeometry (i : ℕ) where
  stages : List (ConcreteRadialStage (L+2))
  permutation : Equiv.Perm (Fin (L+2))
  joins : PositionsJoin stages D.base (D.base ∘ permutation.symm)
  endpoint : Composition (L+1) (k+1)→ℂ→Occ (L+2) (k+1)→ℂ
  endpoint_analytic : ∀ a,AnalyticOnNhd ℂ (endpoint a) rightHalfPlane
  horizontal_real : ∀ a (r : ℝ),2<r →
    FollowsStages (r:ℂ) (stages.map (ConcreteRadialStage.operator k))
      ((D.endpoint a).value (r:ℂ)) (endpoint a (r:ℂ))

/-- All surviving cells in one fixed source column admit a single
geometric exponent family, the same for every row and every c.
In the special winding column the same sheets must supply the
return/outward relation, not an independent choice of exponents. -/
def ColumnPhaseData {i : ℕ} (G : CanonicalGeneratorGeometry D i)
    (pre post : List ℕ) (a d : ℕ) (hv : Valid (L+1) (k+1) (pair pre post a d)) :=
  ∃ P : PhaseExponentFamily,
    (∀ β (r : ℝ),2<r →
      G.endpoint ⟨pair pre post a d,hv⟩ (r:ℂ) (permOcc G.permutation β) =
        ∑ b∈Finset.range (a+d+1),
          exchangeFromPhases (phaseAt P (r:ℂ)) pre post (a+d) a b*
            canonicalTargetValue D pre post a d hv b β (r:ℂ)) ∧
    (d=0 → 2≤a → ∀ t : ℝ,2<t →
      phaseAt P (t:ℂ) pre post a 0 1 returnChamber =
      phaseAt P (t:ℂ) pre post a 0 1 outwardChamber *
        Complex.exp ((t:ℂ)*(2*Real.pi*Complex.I)))

variable {D} {i : ℕ} (G : CanonicalGeneratorGeometry D i)
variable (H : ∀ pre post a d (hv : Valid (L+1) (k+1) (pair pre post a d)),
    pre.length=i → ColumnPhaseData D G pre post a d hv)

def columnPhaseChoice : PhaseExponentFamily := by
  classical
  exact fun pre post a d j ch =>
    if hv : Valid (L+1) (k+1) (pair pre post a d) then
      if hi : pre.length=i then (H pre post a d hv hi).choose pre post a d j ch
      else 0
    else 0

theorem columnPhaseChoice_at (pre post : List ℕ) (a d j : ℕ)
    (hv : Valid (L+1) (k+1) (pair pre post a d)) (hi : pre.length=i) :
    columnPhaseChoice G H pre post a d j=
      (H pre post a d hv hi).choose pre post a d j := by
  funext ch
  simp [columnPhaseChoice,hv,hi]

theorem exchangeFromPhases_local_congr (P Q : PhaseExponentFamily)
    (pre post : List ℕ) (a d b : ℕ) (r : ℂ)
    (H : ∀ j,P pre post a d j=Q pre post a d j) :
    exchangeFromPhases (phaseAt P r) pre post (a+d) a b =
      exchangeFromPhases (phaseAt Q r) pre post (a+d) a b := by
  unfold exchangeFromPhases
  rw [show a+d-a=d by omega]
  split
  · rfl
  · unfold phaseAt
    rw [H]

theorem columnPhaseChoice_exchange (pre post : List ℕ) (a d b : ℕ) (r : ℂ)
    (hv : Valid (L+1) (k+1) (pair pre post a d)) (hi : pre.length=i) :
    exchangeFromPhases (phaseAt (columnPhaseChoice G H) r) pre post (a+d) a b =
      exchangeFromPhases (phaseAt (H pre post a d hv hi).choose r) pre post (a+d) a b :=
  exchangeFromPhases_local_congr _ _ pre post a d b r
    (fun j=>columnPhaseChoice_at G H pre post a d j hv hi)

def CanonicalGeneratorGeometry.realGenerator :
    CanonicalRealGenerator D (columnPhaseChoice G H) i where
  stages := G.stages
  permutation := G.permutation
  joins := G.joins
  endpoint := G.endpoint
  endpoint_analytic := G.endpoint_analytic
  horizontal_real := G.horizontal_real
  exchange_real := by
    intro pre post a d hv hi β r hr
    simp_rw [columnPhaseChoice_exchange G H pre post a d _ (r:ℂ) hv hi]
    exact (H pre post a d hv hi).choose_spec.1 β r hr

theorem columnPhaseChoice_winding (pre post : List ℕ) (a : ℕ)
    (hv : Valid (L+1) (k+1) (pair pre post a 0)) (hi : pre.length=i) (ha : 2≤a)
    (t : ℝ) (ht : 2<t) :
    phaseAt (columnPhaseChoice G H) (t:ℂ) pre post a 0 1 returnChamber =
    phaseAt (columnPhaseChoice G H) (t:ℂ) pre post a 0 1 outwardChamber *
      Complex.exp ((t:ℂ)*(2*Real.pi*Complex.I)) := by
  unfold phaseAt
  rw [columnPhaseChoice_at G H pre post a 0 1 hv hi]
  exact (H pre post a 0 hv hi).choose_spec.2 rfl ha t ht

/-- Choose phase data independently for the actual generators and
columns. Only the valid path geometry and actual cell comparisons
are required to obtain the high period system. -/
def canonicalHighPeriodSystem_from_column_data
    (hc0 : 0<c0) (hnonint : ∀ z : ℤ,c0≠(z:ℝ))
    (G : ∀ i, i+1<L+1 → CanonicalGeneratorGeometry D i)
    (H : ∀ i (hi : i+1<L+1) pre post a d
      (hv : Valid (L+1) (k+1) (pair pre post a d)),pre.length=i →
      ColumnPhaseData D (G i hi) pre post a d hv) :
    HighPeriodSystem (L+2) k (c0:ℂ) := by
  classical
  let P : ℕ→PhaseExponentFamily := fun i=> if hi : i+1<L+1
    then columnPhaseChoice (G i hi) (H i hi) else fun _ _ _ _ _ _=>0
  apply canonicalHighPeriodSystem_from_local_generators D P hc0 hnonint
  · intro i hi pre post a hp ha hv t ht
    simp only [P,hi,dif_pos]
    exact columnPhaseChoice_winding (G i hi) (H i hi) pre post a hv hp ha t ht
  · intro i hi
    simp only [P,hi,dif_pos]
    exact CanonicalGeneratorGeometry.realGenerator (G i hi) (H i hi)

end
end AVCheck.ActualGeneratorPhaseChoice
