import AVCheck.Symbols
import AVCheck.Small
import AVCheck.Radial
import AVCheck.High
import AVCheck.Geometry
import AVCheck.Uniqueness
import AVCheck.CommonLocus
import AVCheck.Jordan
import AVCheck.Levels

open scoped BigOperators
namespace AVCheck.Certificate
open AVCheck.Symbols AVCheck.CommonLocus AVCheck.Levels

section Nonadmissible

variable {K ι M U : Type*} [Field K] [AddCommGroup M] [Module K M]
variable [Fintype U] [DecidableEq U] {p : ℕ}

/-- Set-theoretic vanishing of the ideal in the actual polynomial ring. -/
def zeroLocus (I : Ideal (MvPolynomial ι K)) : Set (ι→K) :=
  {x | ∀ f∈I,MvPolynomial.eval x f=0}

/-- Horizontal seeds are the two families from the explicit
maximal-ideal classification. The high family may be empty. -/
def seedZero (π : M →ₗ[K] MvPolynomial ι K) (seeds : Set M) : Set (ι→K) :=
  {x | ∀ v∈seeds,MvPolynomial.eval x (π v)=0}

theorem seedZero_union (π : M →ₗ[K] MvPolynomial ι K) (S T : Set M) :
    seedZero π (S ∪ T)=seedZero π S ∩ seedZero π T := by
  ext x
  constructor
  · intro h
    exact ⟨fun v hv=>h v (Or.inl hv),fun v hv=>h v (Or.inr hv)⟩
  · rintro ⟨h₁,h₂⟩ v (hv|hv)
    · exact h₁ v hv
    · exact h₂ v hv

theorem projected_zeroLocus (action : ℕ → ι → M →ₗ[K] M)
    (π : M →ₗ[K] MvPolynomial ι K) (seeds : Set M)
    (hfirst : ∀ i v, π (action 0 i v) = MvPolynomial.X i * π v)
    (hlower : ∀ j i v, π (action (j+1) i v)=0) :
    zeroLocus (projectedIdeal action π seeds hfirst) = seedZero π seeds := by
  ext x
  exact projected_zero_iff_seeds action π seeds hfirst hlower x

/-- An auditable form of the non-admissible main theorem.
The first equality is *derived* from the current rules and the actual
polynomial ideal. The rank/primary-partition step is *derived* for
every primary Jordan partition in CommonLocus. The remaining
correspondences (symbol tests and geometric interpretation) are
separate explicit proof obligations. In R1 their finite algebraic
subarguments are proved in Small, High, Geometry, and Uniqueness;
not all VOA, contour, tensor, and Zariski identifications are
formalized. This is not an unconditional claim about actual VOAs. -/
theorem nonAdmissible_conditional_main
    (action : ℕ → ι → M →ₗ[K] M)
    (π : M →ₗ[K] MvPolynomial ι K) (S T : Set M)
    (hfirst : ∀ i v, π (action 0 i v) = MvPolynomial.X i * π v)
    (hlower : ∀ j i v, π (action (j+1) i v)=0)
    (data : (ι→K) → PrimaryData U p)
    (m r q : ℕ) (hq : 0<q)
    (total : ∀ x, (∑ u,((data x).rows u).sum)=m*p+r)
    (decompClosure : Set (ι→K))
    (smallRead : ∀ x,x∈seedZero π S ↔ SmallCondition (data x) m q)
    (highRead : ∀ x,x∈seedZero π T ↔ HighCondition (data x) r q)
    (closureRead : ∀ x,x∈decompClosure ↔ ClosureConditions (data x) m r q) :
    zeroLocus (projectedIdeal action π (S∪T) hfirst) = decompClosure := by
  rw [projected_zeroLocus action π _ hfirst hlower,seedZero_union]
  exact common_zero_locus_transport data m r q hq total _ _ _
    smallRead highRead closureRead

/-- The same certificate on the entire polynomial coordinate space,
with its varying primary spectrum for each matrix. -/
theorem nonAdmissible_variable_spectrum
    (action : ℕ → ι → M →ₗ[K] M)
    (π : M →ₗ[K] MvPolynomial ι K) (S T : Set M)
    (hfirst : ∀ i v, π (action 0 i v) = MvPolynomial.X i * π v)
    (hlower : ∀ j i v, π (action (j+1) i v)=0)
    (V : (ι→K)→Type*) [∀ x,Fintype (V x)] [∀ x,DecidableEq (V x)]
    (data : ∀ x, PrimaryData (V x) p)
    (m r q : ℕ) (hq : 0<q)
    (total : ∀ x, (∑ u,((data x).rows u).sum)=m*p+r)
    (decompClosure : Set (ι→K))
    (smallRead : ∀ x,x∈seedZero π S ↔ SmallCondition (data x) m q)
    (highRead : ∀ x,x∈seedZero π T ↔ HighCondition (data x) r q)
    (closureRead : ∀ x,x∈decompClosure ↔ ClosureConditions (data x) m r q) :
    zeroLocus (projectedIdeal action π (S∪T) hfirst) = decompClosure := by
  rw [projected_zeroLocus action π _ hfirst hlower,seedZero_union]
  exact common_zero_locus_variable_spectrum V data m r q hq total _ _ _
    smallRead highRead closureRead

end Nonadmissible

section AllLevels
variable {X : Type*}

/-- Known-level inputs are stated at the actual complex shifted
level z=k+n. This structure identifies the geometric targets (not
their construction); the new branch remains a separate proof input
which can be discharged using the nonadmissible certificate above. -/
structure KnownLevels (n : ℕ) (AV : ℂ→Set X)
    (whole nilpotent : Set X) (admissibleOrbit : ℕ→Set X) : Prop where
  generic : ∀ z, ¬NonnegativeRationalShift z → AV z=whole
  critical : AV 0=nilpotent
  numeratorOne : ∀ z q,NormalizedShift z 1 q→AV z=whole
  admissible : ∀ z p q,n≤p→NormalizedShift z p q→AV z=admissibleOrbit q

def branchPrediction {n : ℕ} {z : ℂ}
    (whole nilpotent : Set X) (admissibleOrbit : ℕ→Set X)
    (decompositionClass : ℕ→ℕ→Set X) : Branch n z → Set X
  | .generic _ => whole
  | .critical _ => nilpotent
  | .numeratorOne _ _ => whole
  | .admissible _ q _ _ => admissibleOrbit q
  | .nonAdmissible p q _ _ _ => decompositionClass p q

/-- The five branches exhaust every complex level, not merely the
rational or noncritical levels. This last assembly remains explicitly
conditional on the established known source theorems and the new
nonadmissible proof. -/
theorem all_levels_conditional_assembly (n : ℕ) (AV : ℂ→Set X)
    (whole nilpotent : Set X) (admissibleOrbit : ℕ→Set X)
    (decompositionClass : ℕ→ℕ→Set X)
    (known : KnownLevels n AV whole nilpotent admissibleOrbit)
    (nonadmissible : ∀ z p q, 2≤p→p<n→NormalizedShift z p q→
      AV z=decompositionClass p q) (z : ℂ) :
    AV z=branchPrediction whole nilpotent admissibleOrbit decompositionClass
      (branchOf n z) := by
  generalize branchOf n z = b
  cases b with
  | generic h => exact known.generic z h
  | critical h => change AV z=nilpotent; rw [h]; exact known.critical
  | numeratorOne q H => exact known.numeratorOne z q H
  | admissible p q hp H => exact known.admissible z p q hp H
  | nonAdmissible p q hp hpn H => exact nonadmissible z p q hp hpn H

end AllLevels
end AVCheck.Certificate
