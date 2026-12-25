import AVCheck.Certificate
import AVCheck.ActualAlternantCovariant
import AVCheck.ActualDegeneration
import AVCheck.ActualPrimaryLocus
import AVCheck.ActualSmallRank
import AVCheck.ActualPeriods
import AVCheck.ActualRadial
import AVCheck.ActualSymmetric

namespace AVCheck.CertificateR2
open scoped BigOperators
open AVCheck.Certificate AVCheck.CommonLocus AVCheck.ActualPrimaryLocus

/-- The variable-spectrum main certificate now accepts the actual
nilpotent linear maps of the generalized eigenspaces, rather than
their precomputed numerical rank identities. The identification
with Jordan bases is the standard Jordan normal form input. The
small/high symbol equivalences with these actual tests and geometric
class closure still have precisely stated proof obligations. -/
theorem nonAdmissible_actual_primary
    {ι M : Type*} [AddCommGroup M] [Module ℂ M] {p : ℕ}
    (action : ℕ → ι → M →ₗ[ℂ] M)
    (π : M →ₗ[ℂ] MvPolynomial ι ℂ) (S T : Set M)
    (hfirst : ∀ i v, π (action 0 i v) = MvPolynomial.X i * π v)
    (hlower : ∀ j i v, π (action (j+1) i v)=0)
    (U : (ι→ℂ)→Type*) [∀ x,Fintype (U x)] [∀ x,DecidableEq (U x)]
    (data : ∀ x,PrimaryData (U x) p)
    (V : ∀ x,U x→Type*) [∀ x u,AddCommGroup (V x u)] [∀ x u,Module ℂ (V x u)]
    [∀ x u,FiniteDimensional ℂ (V x u)]
    (N : ∀ x u,Module.End ℂ (V x u))
    (B : ∀ x,JordanIdentifications (data x) (V x) (N x))
    (m r q : ℕ) (hq : 0<q)
    (total : ∀ x,(∑ u,((data x).rows u).sum)=m*p+r)
    (decompClosure : Set (ι→ℂ))
    (smallRead : ∀ x,x∈seedZero π S ↔ ActualSmall (data x) (V x) (N x) m q)
    (highRead : ∀ x,x∈seedZero π T ↔ ActualHigh (data x) (V x) (N x) r q)
    (closureRead : ∀ x,x∈decompClosure ↔ ClosureConditions (data x) m r q) :
    zeroLocus (AVCheck.Symbols.projectedIdeal action π (S∪T) hfirst)=decompClosure := by
  apply nonAdmissible_variable_spectrum action π S T hfirst hlower U data m r q hq total decompClosure _ _ closureRead
  · intro x
    exact (smallRead x).trans (actual_small_iff (data x) (V x) (N x) (B x) m q)
  · intro x
    exact (highRead x).trans (actual_high_iff (data x) (V x) (N x) (B x) r q)

end AVCheck.CertificateR2
