import AVCheck.Symbols
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable

/-!
# Regular diagonal restriction of polynomial covariants (Section 2)

Rather than assume the Zariski density of the regular semisimple locus,
we construct an explicit nonzero multivariate polynomial whose nonzero
locus consists of matrices conjugate to distinct-entry diagonals.

The polynomial used here is the determinant of the characteristic
polynomial derivative evaluated at the universal matrix. It is sufficient
for density: the derivative acts by its scalar evaluation on each
eigenvector, and a repeated characteristic root would force its
determinant to vanish. No analytic or algebraic geometry oracle is
required for the polynomial vanishing argument.
-/

open scoped BigOperators
open Matrix Polynomial
namespace AVCheck.ActualRestriction
set_option linter.unusedSectionVars false
noncomputable section

section PolynomialDensity
variable {K ι : Type*} [Field K] [Infinite K]

/-- Principal opens given by a nonzero polynomial are polynomially dense,
    proved by multiplying the test polynomial by the defining polynomial. -/
theorem polynomial_zero_of_principal_open (p D : MvPolynomial ι K)
    (hD : D ≠ 0)
    (h : ∀ x : ι → K, MvPolynomial.eval x D ≠ 0 →
      MvPolynomial.eval x p = 0) : p = 0 := by
  have hprod : p * D = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul, map_zero]
    by_cases hx : MvPolynomial.eval x D = 0
    · simp [hx]
    · simp [h x hx]
  exact (mul_eq_zero.mp hprod).resolve_right hD

end PolynomialDensity

section MatrixCriterion
variable {K : Type*} [Field K] (n : ℕ)

def matrixCoords (A : Matrix (Fin n) (Fin n) K) : Fin n × Fin n → K :=
  fun ij => A ij.1 ij.2

def coordsMatrix (x : Fin n × Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => x (i,j)

theorem coordsMatrix_matrixCoords (A : Matrix (Fin n) (Fin n) K) :
    coordsMatrix n (matrixCoords n A) = A := rfl

theorem matrixCoords_coordsMatrix (x : Fin n × Fin n → K) :
    matrixCoords n (coordsMatrix n x) = x := by
  funext ij
  rcases ij with ⟨i,j⟩
  rfl

/-- A polynomial regularity test on the actual matrix-coordinate ring. -/
def regularPolynomial : MvPolynomial (Fin n × Fin n) K :=
  let X := Matrix.mvPolynomialX (Fin n) (Fin n) K
  (Polynomial.aeval X X.charpoly.derivative).det

theorem eval_regularPolynomial (A : Matrix (Fin n) (Fin n) K) :
    MvPolynomial.eval (matrixCoords n A) (regularPolynomial (K:=K) n) =
      (Polynomial.aeval A A.charpoly.derivative).det := by
  let φ : MvPolynomial (Fin n × Fin n) K →+* K := MvPolynomial.eval (matrixCoords n A)
  let X := Matrix.mvPolynomialX (Fin n) (Fin n) K
  change φ (Polynomial.aeval X X.charpoly.derivative).det = _
  have hcompat :
      (algebraMap K (Matrix (Fin n) (Fin n) K)).comp φ =
        φ.mapMatrix.comp (algebraMap (MvPolynomial (Fin n × Fin n) K)
          (Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) K))) := by
    apply RingHom.ext
    intro p
    ext i j
    simp only [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    by_cases hij : i = j <;> simp [Matrix.algebraMap_matrix_apply, hij]
  have hX : φ.mapMatrix X = A := Matrix.mvPolynomialX_mapMatrix_eval A
  rw [RingHom.map_det, Polynomial.map_aeval_eq_aeval_map hcompat, hX,
    ← Polynomial.derivative_map, ← Matrix.charpoly_map]
  rw [show X.map φ = A from hX]

/-- Characteristic polynomial evaluated at a scalar as the determinant
    of the scalar shift, with the literal sign tI-A. -/
theorem eval_charpoly_eq_shift_det (A : Matrix (Fin n) (Fin n) K) (t : K) :
    A.charpoly.eval t = (t • (1 : Matrix (Fin n) (Fin n) K) - A).det := by
  rw [Matrix.charpoly, Matrix.eval_det, Matrix.matPolyEquiv_charmatrix,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [Matrix.scalar, Matrix.diagonal, Matrix.one_apply, hij]

/-- Every root of the actual matrix characteristic polynomial has a
    nonzero eigenvector. -/
theorem eigenvector_of_charpoly_root (A : Matrix (Fin n) (Fin n) K) (t : K)
    (ht : A.charpoly.eval t = 0) :
    ∃ v : Fin n → K, Module.End.HasEigenvector (Matrix.toLinAlgEquiv' A) t v := by
  let B := t • (1 : Matrix (Fin n) (Fin n) K) - A
  have hdet : B.det = 0 := (eval_charpoly_eq_shift_det n A t).symm.trans ht
  have hker : LinearMap.ker (Matrix.toLin' B) ≠ ⊥ := ne_of_gt <|
    LinearMap.bot_lt_ker_of_det_eq_zero (by simpa only [LinearMap.det_toLin'] using hdet)
  obtain ⟨v, hv₀, hv⟩ := (Submodule.ne_bot_iff _).mp hker
  rw [LinearMap.mem_ker] at hv₀
  have heq : (Matrix.toLinAlgEquiv' A) v = t • v := by
    change (Matrix.toLin' A) v = t • v
    have h : t • v - (Matrix.toLin' A) v = 0 := by
      simpa [B, map_sub, map_smul, Matrix.toLin'_one] using hv₀
    exact (sub_eq_zero.mp h).symm
  exact ⟨v, (Module.End.mem_eigenspace_iff.mpr heq), hv⟩

/-- If the derivative matrix is nonsingular, the characteristic polynomial
    is separable. If it were not, a root of the gcd would be an eigenvalue
    annihilated by the derivative; its nonzero eigenvector contradicts
    nonsingularity. -/
theorem separable_charpoly_of_regular [IsAlgClosed K]
    (A : Matrix (Fin n) (Fin n) K)
    (hdet : (Polynomial.aeval A A.charpoly.derivative).det ≠ 0) :
    A.charpoly.Separable := by
  classical
  by_contra hs
  let p := A.charpoly
  let g := gcd p p.derivative
  have hgn : g.degree ≠ 0 := by
    rw [Polynomial.Separable, ← gcd_isUnit_iff, Polynomial.isUnit_iff_degree_eq_zero] at hs
    exact hs
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root g hgn
  have h₁ : p.eval μ = 0 :=
    Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (gcd_dvd_left p p.derivative) hμ
  have h₂ : p.derivative.eval μ = 0 :=
    Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (gcd_dvd_right p p.derivative) hμ
  obtain ⟨v, hv⟩ := eigenvector_of_charpoly_root n A μ h₁
  let B : Matrix (Fin n) (Fin n) K := Polynomial.aeval A p.derivative
  have hB : B *ᵥ v = 0 := by
    change (Matrix.toLinAlgEquiv' B) v = 0
    rw [show B = Polynomial.aeval A p.derivative from rfl,
      ← Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) K ≃ₐ[K]
        Module.End K (Fin n → K)) A p.derivative,
      Module.End.aeval_apply_of_hasEigenvector hv, h₂, zero_smul]
  have hInv := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hdet)
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) K => M *ᵥ v) hInv
  change (B⁻¹ * B) *ᵥ v = 1 *ᵥ v at h
  rw [← Matrix.mulVec_mulVec, hB, Matrix.mulVec_zero, Matrix.one_mulVec] at h
  exact hv.2 h.symm

/-- Polynomial evaluation on a literal diagonal is entrywise evaluation. -/
theorem aeval_diagonal_eq (p : K[X]) (d : Fin n → K) :
    Polynomial.aeval (Matrix.diagonal d) p =
       Matrix.diagonal (fun i => p.eval (d i)) := by
  change Polynomial.aeval ((Matrix.diagonalAlgHom (R:=K) (n:=Fin n)) d) p = _
  rw [Polynomial.aeval_algHom_apply]
  change Matrix.diagonal (Polynomial.aeval d p) = _
  have h : Polynomial.aeval d p = fun i => p.eval (d i) := by
    funext i
    exact Polynomial.aeval_fn_apply p d i
  rw [h]

theorem regular_diag [CharZero K] (d : Fin n → K) (hd : Function.Injective d) :
    (Polynomial.aeval (Matrix.diagonal d)
      (Matrix.diagonal d).charpoly.derivative).det ≠ 0 := by
  have hp : (Matrix.diagonal d).charpoly =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (d i)) := by
    rw [Matrix.charpoly_of_upperTriangular (Matrix.diagonal d) (Matrix.blockTriangular_diagonal d)]
    simp
  have hs : (Matrix.diagonal d).charpoly.Separable := by
    rw [hp]
    exact Polynomial.separable_prod_X_sub_C_iff.mpr hd
  rw [aeval_diagonal_eq n, Matrix.det_diagonal]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  apply hs.eval₂_derivative_ne_zero (RingHom.id K)
  change ((Matrix.diagonal d).charpoly.eval (d i)) = 0
  rw [hp]
  change (Polynomial.evalRingHom (d i)) (∏ j : Fin n, (Polynomial.X - Polynomial.C (d j))) = 0
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp

/-- The explicit regularity-test polynomial is nonzero, witnessed by the
    diagonal with entries 0,1,...,n-1. -/
theorem regularPolynomial_ne_zero [CharZero K] : regularPolynomial (K:=K) n ≠ 0 := by
  let d : Fin n → K := fun i => (i.val : K)
  have hd : Function.Injective d := fun i j h => Fin.ext (Nat.cast_injective h)
  intro he
  have H := eval_regularPolynomial n (Matrix.diagonal d)
  rw [he, map_zero] at H
  exact regular_diag n d hd H.symm

/-- A regular matrix has an eigenbasis indexed by Fin n with distinct
    eigenvalues. This constructs the conjugating matrix and its genuine
    inverse from that basis; the result is an actual matrix equality. -/
theorem diagonalize_regular [IsAlgClosed K] (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) K)
    (hdet : (Polynomial.aeval A A.charpoly.derivative).det ≠ 0) :
    ∃ (d : Fin n → K) (g gi : Matrix (Fin n) (Fin n) K),
      Function.Injective d ∧ g * gi = 1 ∧ gi * g = 1 ∧ A = g * Matrix.diagonal d * gi := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let p := A.charpoly
  have hsep : p.Separable := separable_charpoly_of_regular n A hdet
  have hsplit : p.Splits (algebraMap K K) := IsAlgClosed.splits p
  have hcard : Fintype.card (p.rootSet K) = n := by
    rw [Polynomial.card_rootSet_eq_natDegree hsep hsplit]
    exact (Matrix.charpoly_natDegree_eq_dim A).trans (Fintype.card_fin n)
  let e : Fin n ≃ p.rootSet K := Fintype.equivOfCardEq (by simpa using hcard.symm)
  let d : Fin n → K := fun i => (e i : K)
  have hd : Function.Injective d := Subtype.coe_injective.comp e.injective
  have hroot : ∀ i, p.eval (d i) = 0 := by
    intro i
    exact Polynomial.aeval_eq_zero_of_mem_rootSet (e i).2
  let f : Module.End K (Fin n → K) := Matrix.toLinAlgEquiv' A
  have hev : ∀ i : Fin n, ∃ v, f.HasEigenvector (d i) v := by
    intro i
    exact eigenvector_of_charpoly_root n A (d i) (hroot i)
  choose v hv using hev
  have hli : LinearIndependent K v := f.eigenvectors_linearIndependent' d hd v hv
  let b : Basis (Fin n) K (Fin n → K) := basisOfLinearIndependentOfCardEqFinrank hli (by
    rw [Module.finrank_fintype_fun_eq_card])
  have hb : ∀ i, b i = v i := fun i => congrFun
    (coe_basisOfLinearIndependentOfCardEqFinrank hli (by rw [Module.finrank_fintype_fun_eq_card])) i
  have hdiag : LinearMap.toMatrix b b f = Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply, hb j, (hv j).apply_eq_smul, ← hb j, map_smul,
      Basis.repr_self]
    by_cases hij : i = j
    · subst i; simp
    · simp [Matrix.diagonal_apply, hij, Ne.symm hij]
  let b0 := Pi.basisFun K (Fin n)
  let g := b0.toMatrix b
  let gi := b.toMatrix b0
  refine ⟨d, g, gi, hd, Basis.toMatrix_mul_toMatrix_flip _ _,
    Basis.toMatrix_mul_toMatrix_flip _ _, ?_⟩
  have hconj := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b0 b b0 b f
  change g * LinearMap.toMatrix b b f * gi = LinearMap.toMatrix b0 b0 f at hconj
  rw [hdiag] at hconj
  have hA : LinearMap.toMatrix b0 b0 f = A := by
    change LinearMap.toMatrix (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n))
      (Matrix.toLin' A) = A
    rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
  rw [hA] at hconj
  exact hconj.symm

end MatrixCriterion

section Restriction
variable {K U : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [AddCommGroup U] [Module K U] (n : ℕ)

/-- The polynomial covariant attached to the actual matrix coordinate
    symbols, evaluated on a matrix rather than an abstract carrier. -/
def evalSymbolMatrix (π : U →ₗ[K] MvPolynomial (Fin n × Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) : U →ₗ[K] K :=
  AVCheck.Symbols.symbolEval π (matrixCoords n A)

theorem evalSymbolMatrix_apply (π : U →ₗ[K] MvPolynomial (Fin n × Fin n) K)
    (A : Matrix (Fin n) (Fin n) K) (u : U) :
    evalSymbolMatrix n π A u = MvPolynomial.eval (matrixCoords n A) (π u) :=
  AVCheck.Symbols.symbolEval_apply π (matrixCoords n A) u

/-- Injectivity of restriction to the regular diagonal for
    conjugation-equivariant polynomial covariants. The only
    representation-theoretic input is the concrete equivariance
    equation for invertible matrix pairs. Regular semisimple density
    is eliminated as an independent premise. -/
theorem regular_diagonal_restriction_injective (hn : 0 < n)
    (π₁ π₂ : U →ₗ[K] MvPolynomial (Fin n × Fin n) K)
    (ρ : Matrix (Fin n) (Fin n) K → (U →ₗ[K] K) →ₗ[K] (U →ₗ[K] K))
    (heq₁ : ∀ g gi A : Matrix (Fin n) (Fin n) K, g * gi = 1 → gi * g = 1 →
      evalSymbolMatrix n π₁ (g * A * gi) = ρ g (evalSymbolMatrix n π₁ A))
    (heq₂ : ∀ g gi A : Matrix (Fin n) (Fin n) K, g * gi = 1 → gi * g = 1 →
      evalSymbolMatrix n π₂ (g * A * gi) = ρ g (evalSymbolMatrix n π₂ A))
    (hdiag : ∀ d : Fin n → K, Function.Injective d →
      evalSymbolMatrix n π₁ (Matrix.diagonal d) = evalSymbolMatrix n π₂ (Matrix.diagonal d)) :
    π₁ = π₂ := by
  apply LinearMap.ext
  intro u
  apply sub_eq_zero.mp
  apply polynomial_zero_of_principal_open _ (regularPolynomial n) (regularPolynomial_ne_zero n)
  intro x hx
  let A := coordsMatrix n x
  have hcoords : matrixCoords n A = x := matrixCoords_coordsMatrix n x
  have hdet : (Polynomial.aeval A A.charpoly.derivative).det ≠ 0 := by
    have H := eval_regularPolynomial n A
    rw [hcoords] at H
    exact H ▸ hx
  obtain ⟨d, g, gi, hd, hg, hgi, hA⟩ := diagonalize_regular n hn A hdet
  have H : evalSymbolMatrix n π₁ A = evalSymbolMatrix n π₂ A := by
    rw [hA, heq₁ g gi _ hg hgi, heq₂ g gi _ hg hgi, hdiag d hd]
  have Heval := congrArg (fun F : U →ₗ[K] K => F u) H
  change evalSymbolMatrix n π₁ A u = evalSymbolMatrix n π₂ A u at Heval
  rw [evalSymbolMatrix_apply, evalSymbolMatrix_apply, hcoords] at Heval
  rw [map_sub, Heval, sub_self]

/-- In particular a nonzero symbol covariant has nonzero restriction to
    some regular diagonal, not merely to the entire diagonal. -/
theorem exists_nonzero_regular_diagonal (hn : 0 < n)
    (π : U →ₗ[K] MvPolynomial (Fin n × Fin n) K) (hπ : π ≠ 0)
    (ρ : Matrix (Fin n) (Fin n) K → (U →ₗ[K] K) →ₗ[K] (U →ₗ[K] K))
    (heq : ∀ g gi A : Matrix (Fin n) (Fin n) K, g * gi = 1 → gi * g = 1 →
      evalSymbolMatrix n π (g * A * gi) = ρ g (evalSymbolMatrix n π A)) :
    ∃ d : Fin n → K, Function.Injective d ∧ evalSymbolMatrix n π (Matrix.diagonal d) ≠ 0 := by
  classical
  by_contra h
  push_neg at h
  apply hπ
  apply regular_diagonal_restriction_injective n hn π 0 ρ heq
  · intro g gi A hg hgi
    simp [evalSymbolMatrix, AVCheck.Symbols.symbolEval]
  · intro d hd
    simpa [evalSymbolMatrix, AVCheck.Symbols.symbolEval] using h d hd

end Restriction

end
end AVCheck.ActualRestriction
