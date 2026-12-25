import AVCheck.ActualHighPrimary
import AVCheck.ActualDegeneration

/-! Actual matrix zero-locus assembly. The closedness direction no
longer assumes that closure membership is equivalent to partition
bounds; it uses the literal matrix-coordinate polynomial closure. -/

namespace AVCheck.ActualMatrixCertificate
open scoped BigOperators
open AVCheck.Certificate AVCheck.Symbols AVCheck.CommonLocus
open AVCheck.ActualPrimaryLocus AVCheck.ActualDegeneration

variable {D M : Type*} [Fintype D] [DecidableEq D]
variable [AddCommGroup M] [Module ℂ M]

def matPoint (A : Matrix D D ℂ) : D × D → ℂ := fun ij => A ij.1 ij.2

theorem matrixEval_eq (A : Matrix D D ℂ) (f : MvPolynomial (D×D) ℂ) :
    matrixEval A f = MvPolynomial.eval (matPoint A) f := rfl

def matrixSeedZero (π : M →ₗ[ℂ] MvPolynomial (D×D) ℂ) (S : Set M) :
    Set (Matrix D D ℂ) := {A | matPoint A ∈ seedZero π S}

def matrixIdealZero (I : Ideal (MvPolynomial (D×D) ℂ)) :
    Set (Matrix D D ℂ) := {A | matPoint A ∈ zeroLocus I}

theorem matrixSeedZero_union (π : M →ₗ[ℂ] MvPolynomial (D×D) ℂ) (S T : Set M) :
    matrixSeedZero π (S∪T)=matrixSeedZero π S∩matrixSeedZero π T := by
  unfold matrixSeedZero
  rw [seedZero_union]
  rfl

theorem matrixProjectedIdeal_zero (action : ℕ → (D×D) → M →ₗ[ℂ] M)
    (π : M →ₗ[ℂ] MvPolynomial (D×D) ℂ) (S : Set M)
    (hfirst : ∀ i v, π (action 0 i v) = MvPolynomial.X i * π v)
    (hlower : ∀ j i v, π (action (j+1) i v)=0) :
    matrixIdealZero (projectedIdeal action π S hfirst) = matrixSeedZero π S := by
  unfold matrixIdealZero matrixSeedZero
  rw [projected_zeroLocus action π S hfirst hlower]

/-- The actual matrix-coordinate symbol zero locus is Zariski closed,
in the precise vanishing-ideal closure used by the degeneration proof. -/
theorem closure_subset_matrixSeedZero
    (π : M →ₗ[ℂ] MvPolynomial (D×D) ℂ) (S : Set M)
    (C : Set (Matrix D D ℂ)) (hc : C ⊆ matrixSeedZero π S) :
    polynomialClosure C ⊆ matrixSeedZero π S := by
  intro A hA
  change ∀ v∈S, MvPolynomial.eval (matPoint A) (π v)=0
  intro v hv
  rw [← matrixEval_eq]
  exact hA (π v) (fun B hB => (hc hB) v hv)

def traceZeroMatrices : Set (Matrix D D ℂ) := {A | Matrix.trace A = 0}

noncomputable def tracePolynomial : MvPolynomial (D×D) ℂ :=
  ∑ i, MvPolynomial.X (i,i)

theorem tracePolynomial_eval (A : Matrix D D ℂ) :
    matrixEval A (tracePolynomial (D:=D)) = Matrix.trace A := by
  rw [matrixEval_eq]
  simp [tracePolynomial,Matrix.trace,matPoint]

theorem closure_traceZero (C : Set (Matrix D D ℂ))
    (hc : C ⊆ traceZeroMatrices) : polynomialClosure C ⊆ traceZeroMatrices := by
  intro A hA
  change Matrix.trace A=0
  rw [←tracePolynomial_eval]
  exact hA _ (fun B hB => by rw [tracePolynomial_eval]; exact hc hB)

/-- For the common-locus theorem, only the one-way degeneration
of matrices satisfying the primary conditions is needed. The
reverse inclusion follows from the literal polynomial closedness
of the seed locus and checking the separated class. The high symbol
test is used only in the small symbol zero locus, as in the paper. -/
theorem matrix_nonadmissible_common_locus
    {p : ℕ} (action : ℕ → (D×D) → M →ₗ[ℂ] M)
    (π : M →ₗ[ℂ] MvPolynomial (D×D) ℂ) (S T : Set M)
    (hfirst : ∀ i v, π (action 0 i v) = MvPolynomial.X i * π v)
    (hlower : ∀ j i v, π (action (j+1) i v)=0)
    (U : Matrix D D ℂ→Type*) [∀ A,Fintype (U A)] [∀ A,DecidableEq (U A)]
    (data : ∀ A,PrimaryData (U A) p)
    (V : ∀ A,U A→Type*) [∀ A u,AddCommGroup (V A u)] [∀ A u,Module ℂ (V A u)]
    [∀ A u,FiniteDimensional ℂ (V A u)]
    (N : ∀ A u,Module.End ℂ (V A u))
    (BJ : ∀ A,JordanIdentifications (data A) (V A) (N A))
    (m r q : ℕ) (hq : 0<q)
    (total : ∀ A,(∑ u,((data A).rows u).sum)=m*p+r)
    (C : Set (Matrix D D ℂ))
    (smallRead : ∀ A,A∈matrixSeedZero π S ↔ ActualSmall (data A) (V A) (N A) m q)
    (highRead : ∀ A,ActualSmall (data A) (V A) (N A) m q →
      (A∈matrixSeedZero π T ↔ ActualHigh (data A) (V A) (N A) r q))
    (classTraceZero : C ⊆ traceZeroMatrices)
    (classCheck : ∀ A∈C, ClosureConditions (data A) m r q)
    (degenerate : ∀ A,A∈traceZeroMatrices→ClosureConditions (data A) m r q → A∈polynomialClosure C) :
    matrixIdealZero (projectedIdeal action π (S∪T) hfirst)∩traceZeroMatrices=polynomialClosure C := by
  rw [matrixProjectedIdeal_zero action π _ hfirst hlower]
  apply Set.Subset.antisymm
  · rw [matrixSeedZero_union]
    rintro A ⟨⟨hs,ht⟩,htrace⟩
    have hsmall := (smallRead A).mp hs
    have hhigh := (highRead A hsmall).mp ht
    exact degenerate A htrace ((actual_conditions_iff (data A) (V A) (N A)
      (BJ A) m r q hq (total A)).mp ⟨hsmall,hhigh⟩)
  · intro A hA
    refine ⟨closure_subset_matrixSeedZero π (S∪T) C ?_ hA,closure_traceZero C classTraceZero hA⟩
    rw [matrixSeedZero_union]
    intro B hB
    obtain ⟨hs,hh⟩ := (actual_conditions_iff (data B) (V B) (N B)
      (BJ B) m r q hq (total B)).mpr (classCheck B hB)
    exact ⟨(smallRead B).mpr hs,(highRead B hs).mpr hh⟩

end AVCheck.ActualMatrixCertificate
