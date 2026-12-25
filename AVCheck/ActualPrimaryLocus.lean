import AVCheck.ActualJordanRank
import AVCheck.CommonLocus
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace AVCheck.ActualPrimaryLocus
open scoped BigOperators
open AVCheck.ActualJordanRank AVCheck.CommonLocus AVCheck.Geometry

variable {U : Type*} [Fintype U] [DecidableEq U] {p : ℕ}
variable (J : PrimaryData U p)
variable (V : U → Type*) [∀ u,AddCommGroup (V u)] [∀ u,Module ℂ (V u)]
variable (N : ∀ u,Module.End ℂ (V u))

/-- The standard Jordan form identification for each actual primary
nilpotent. Its underlying equivalence identifies every Jordan-chain
basis, not just an unverified numerical rank equality. -/
structure JordanIdentifications where
  basis : ∀ u, (Index (J.rows u).get → ℂ) ≃ₗ[ℂ] V u
  matrix_eq : ∀ u,N u=(basis u).conjRingEquiv (blockJordan (J.rows u).get).mulVecLin

theorem rank_actual_primary (B : JordanIdentifications J V N) (u : U) (e : ℕ) :
    Module.finrank ℂ (LinearMap.range ((N u)^e)) = rankAt (J.rows u) e :=
  rankAt_actual (J.rows u) (N u) (B.basis u) (B.matrix_eq u) e

/-- The finite-dimensional zero-rank criterion for the actual image. -/
theorem range_finrank_zero_iff {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (A : Module.End ℂ W) :
    Module.finrank ℂ (LinearMap.range A)=0 ↔ A=0 := by
  constructor
  · intro h
    ext x
    have E := ((finrank_zero_iff_forall_zero).mp h)
      (⟨A x,⟨x,rfl⟩⟩ : LinearMap.range A)
    exact congrArg Subtype.val E
  · rintro rfl
    simp

theorem actual_power_zero_iff [∀ u,FiniteDimensional ℂ (V u)]
    (B : JordanIdentifications J V N) (u : U) (e : ℕ) :
    (N u)^e=0 ↔ rankAt (J.rows u) e=0 := by
  rw [←rank_actual_primary J V N B]
  exact (range_finrank_zero_iff _).symm

/-- Directly state the paper's small-symbol rank condition using the
actual generalized-eigenspace nilpotents. -/
def ActualSmall (m q : ℕ) : Prop :=
  (∑ u,J.a u)=m ∧ ∀ u,Module.finrank ℂ (LinearMap.range ((N u)^(q*J.a u)))≤J.d u

def ActualHigh (r q : ℕ) : Prop :=
  r≤1 ∨ ∃ b, J.d b=r ∧ (N b)^(q*(J.a b+1))=0

theorem actual_small_iff (B : JordanIdentifications J V N) (m q : ℕ) :
    ActualSmall J V N m q ↔ SmallCondition J m q := by
  unfold ActualSmall SmallCondition
  simp only [rank_actual_primary J V N B]

theorem actual_high_iff [∀ u,FiniteDimensional ℂ (V u)]
    (B : JordanIdentifications J V N) (r q : ℕ) :
    ActualHigh J V N r q ↔ HighCondition J r q := by
  unfold ActualHigh HighCondition
  simp only [actual_power_zero_iff J V N B]

/-- The actual rank and nilpotent-power tests of the two symbol
families are equivalent to the primary partition criterion for the
class closure, once the ordinary Jordan basis is supplied. -/
theorem actual_conditions_iff [∀ u,FiniteDimensional ℂ (V u)]
    (B : JordanIdentifications J V N) (m r q : ℕ)
    (hq : 0<q) (ht : (∑ u,(J.rows u).sum)=m*p+r) :
    (ActualSmall J V N m q ∧ ActualHigh J V N r q) ↔ ClosureConditions J m r q := by
  rw [actual_small_iff J V N B,actual_high_iff J V N B]
  exact common_zero_conditions_iff J m r q hq ht

end AVCheck.ActualPrimaryLocus
