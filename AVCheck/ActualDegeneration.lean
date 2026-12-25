import AVCheck.Geometry
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Actual matrix-polynomial degeneration

The coalescence step in the manuscript is implemented using literal
companion matrix entries. A matrix family over K[t] gives an actual
polynomial curve; evaluation in every matrix coordinate preserves
vanishing of any multivariable polynomial. Vanishing along an infinite
set of parameter values therefore gives membership at the limiting
parameter in the polynomial (Zariski) closure.

The separated Jordan decomposition may be supplied by the standard
CRT/basis identification, not by assuming the desired closure inclusion.
-/

open scoped BigOperators
open Polynomial

namespace AVCheck.ActualDegeneration

/-- Companion matrix in the ascending monomial basis 1,T,...,T^(n-1).
For a monic polynomial of degree n this is the usual cyclic matrix,
with ones on the lower shift and coefficients in the last column. -/
noncomputable def companion {R : Type*} [CommRing R] (n : Nat)
    (P : Polynomial R) : Matrix (Fin n) (Fin n) R :=
  fun i j => if j.val+1=n then -P.coeff i.val
    else if i.val=j.val+1 then 1 else 0

theorem companion_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (n : Nat) (P : Polynomial R) :
    (companion n P).map φ = companion n (P.map φ) := by
  ext i j
  by_cases hj : j.val+1=n
  · simp [companion, hj, Polynomial.coeff_map]
  · by_cases hi : i.val=j.val+1 <;> simp [companion,hj,hi]

/-- The polynomial collision from Geometry now specializes an actual
matrix, and not just its characteristic-polynomial expression. -/
theorem companion_collision {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (u : S) (factors : List (R×Nat))
    (h : ∀ x∈factors, φ x.1=u) :
    (companion ((factors.map Prod.snd).sum) (Geometry.varyingPolynomial factors)).map φ =
      companion ((factors.map Prod.snd).sum)
        ((Polynomial.X-Polynomial.C u)^((factors.map Prod.snd).sum)) := by
  rw [companion_map, Geometry.varyingPolynomial_specialized φ u factors h]

/-- Specialization of a literal matrix over the one-variable polynomial ring. -/
noncomputable def familyAt {K ι : Type*} [CommRing K]
    (A : Matrix ι ι (Polynomial K)) (s : K) : Matrix ι ι K :=
  fun i j => (A i j).eval s

theorem familyAt_map {K ι : Type*} [CommRing K]
    (A : Matrix ι ι (Polynomial K)) (s : K) :
    familyAt A s=A.map (Polynomial.evalRingHom s) := rfl

noncomputable def companionFamily {K : Type*} [CommRing K]
    (factors : List (Polynomial K×Nat)) :
    Matrix (Fin ((factors.map Prod.snd).sum)) (Fin ((factors.map Prod.snd).sum))
      (Polynomial K) :=
  companion _ (Geometry.varyingPolynomial factors)

theorem companionFamily_coalesced {K : Type*} [CommRing K]
    (factors : List (Polynomial K×Nat)) (s u : K)
    (h : ∀ x∈factors, x.1.eval s=u) :
    familyAt (companionFamily factors) s =
      companion ((factors.map Prod.snd).sum)
        ((Polynomial.X-Polynomial.C u)^((factors.map Prod.snd).sum)) := by
  rw [familyAt_map]
  exact companion_collision (Polynomial.evalRingHom s) u factors h

/-- All matrix polynomials are evaluated at the actual matrix entries. -/
noncomputable def matrixEval {K ι : Type*} [CommRing K]
    (A : Matrix ι ι K) (p : MvPolynomial (ι×ι) K) : K :=
  MvPolynomial.eval₂ (RingHom.id K) (fun ij => A ij.1 ij.2) p

/-- The pullback of a matrix polynomial along a polynomial curve. -/
noncomputable def curvePullback {K ι : Type*} [CommRing K]
    (A : Matrix ι ι (Polynomial K)) (p : MvPolynomial (ι×ι) K) : Polynomial K :=
  MvPolynomial.eval₂ Polynomial.C (fun ij => A ij.1 ij.2) p

theorem matrixEval_familyAt {K ι : Type*} [CommRing K]
    (A : Matrix ι ι (Polynomial K)) (p : MvPolynomial (ι×ι) K) (s : K) :
    matrixEval (familyAt A s) p=(curvePullback A p).eval s := by
  have he := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom s)
    Polynomial.C (fun (ij : ι×ι) => A ij.1 ij.2) p
  have hcomp : (Polynomial.evalRingHom s).comp (Polynomial.C : K →+* Polynomial K) =
      RingHom.id K := by
    ext x
    simp
  rw [hcomp] at he
  exact he.symm

/-- Vanishing-ideal definition of Zariski closure inside the matrix affine
space. It uses every commutative multivariable polynomial in the entries. -/
def polynomialClosure {K ι : Type*} [CommRing K] (S : Set (Matrix ι ι K)) :
    Set (Matrix ι ι K) :=
  {B | ∀ p : MvPolynomial (ι×ι) K,
    (∀ A∈S, matrixEval A p=0) → matrixEval B p=0}

theorem subset_polynomialClosure {K ι : Type*} [CommRing K] (S : Set (Matrix ι ι K)) :
    S⊆polynomialClosure S := by
  intro B hB p hp
  exact hp B hB

/-- A polynomial curve over a field which belongs to S at infinitely many
parameters specializes into the Zariski closure of S at every parameter. -/
theorem polynomialCurve_specializes_into_closure
    {K ι : Type*} [Field K] (S : Set (Matrix ι ι K))
    (A : Matrix ι ι (Polynomial K)) (good : Set K) (hinf : good.Infinite)
    (hg : ∀ s∈good, familyAt A s∈S) (s₀ : K) :
    familyAt A s₀∈polynomialClosure S := by
  intro p hp
  have hroot : Set.Infinite {s : K | (curvePullback A p).IsRoot s} := by
    apply hinf.mono
    intro s hs
    change (curvePullback A p).eval s=0
    rw [←matrixEval_familyAt]
    exact hp _ (hg s hs)
  have he := Polynomial.eq_zero_of_infinite_isRoot (curvePullback A p) hroot
  rw [matrixEval_familyAt,he,Polynomial.eval_zero]

/- The exceptional set for pairwise distinct eigenvalues is finite. -/
section Separation

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- Each factor is the difference of two affine-linear eigenvalue paths. -/
noncomputable def separationPolynomial (u c : ι→K) : Polynomial K :=
  ∏ ij ∈ Finset.univ.filter (fun ij : ι×ι => ij.1≠ij.2),
    (Polynomial.C (u ij.1-u ij.2)+Polynomial.X*Polynomial.C (c ij.1-c ij.2))

theorem separationPolynomial_ne_zero (u c : ι→K) (hc : Function.Injective c) :
    separationPolynomial u c≠0 := by
  classical
  unfold separationPolynomial
  apply Finset.prod_ne_zero_iff.mpr
  intro ij h
  have hne : ij.1≠ij.2 := (Finset.mem_filter.mp h).2
  have hn : c ij.1-c ij.2≠0 := sub_ne_zero.mpr (fun hh => hne (hc hh))
  intro hz
  have he := congrArg (fun P : Polynomial K => P.coeff 1) hz
  simp [Polynomial.coeff_X_mul] at he
  exact hn he

theorem separation_nonroot_injective (u c : ι→K) (s : K)
    (h : (separationPolynomial u c).eval s≠0) :
    Function.Injective (fun i => u i+s*c i) := by
  classical
  intro i j he
  by_contra hne
  have hm : (i,j)∈Finset.univ.filter (fun ij : ι×ι => ij.1≠ij.2) := by simp [hne]
  have hf : (Polynomial.C (u i-u j)+Polynomial.X*Polynomial.C (c i-c j)).eval s=0 := by
    calc
      _ = (u i+s*c i)-(u j+s*c j) := by simp; ring
      _ = 0 := sub_eq_zero.mpr he
  apply h
  unfold separationPolynomial
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero hm hf

theorem generic_separated_parameters_infinite [Infinite K] (u c : ι→K)
    (hc : Function.Injective c) :
    Set.Infinite {s : K | Function.Injective (fun i => u i+s*c i)} := by
  classical
  have hfin := Polynomial.finite_setOf_isRoot (separationPolynomial_ne_zero u c hc)
  have hinf := hfin.infinite_compl
  apply hinf.mono
  intro s hs
  exact separation_nonroot_injective u c s hs

end Separation

/-! Trace correction is itself polynomial, since the dimension is a
fixed nonzero scalar. The limiting trace-zero matrix is unchanged. -/
section TraceCorrection
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

noncomputable def traceCorrect (A : Matrix ι ι K) : Matrix ι ι K :=
  A-(Matrix.trace A/(Fintype.card ι : K)) • (1 : Matrix ι ι K)

noncomputable def traceCorrectCurve (A : Matrix ι ι (Polynomial K)) :
    Matrix ι ι (Polynomial K) :=
  A-(Polynomial.C ((Fintype.card ι : K)⁻¹)*Matrix.trace A) •
    (1 : Matrix ι ι (Polynomial K))

theorem traceCorrect_is_traceZero [CharZero K] [Nonempty ι] (A : Matrix ι ι K) :
    Matrix.trace (traceCorrect A)=0 := by
  have h : (Fintype.card ι : K)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [traceCorrect, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    div_mul_cancel₀ _ h, sub_self]

omit [DecidableEq ι] in
theorem trace_eval_curve (A : Matrix ι ι (Polynomial K)) (s : K) :
    (Matrix.trace A).eval s=Matrix.trace (familyAt A s) := by
  simp [Matrix.trace, Matrix.diag, familyAt, Polynomial.eval_finset_sum]

theorem traceCorrectCurve_at (A : Matrix ι ι (Polynomial K)) (s : K) :
    familyAt (traceCorrectCurve A) s=traceCorrect (familyAt A s) := by
  ext i j
  by_cases hij : i=j
  · subst j
    simp [familyAt, traceCorrectCurve,traceCorrect, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, div_eq_mul_inv, mul_comm, trace_eval_curve]
  · simp [familyAt, traceCorrectCurve,traceCorrect, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul,hij]

theorem traceCorrect_eq_of_traceZero (A : Matrix ι ι K)
    (ht : Matrix.trace A=0) : traceCorrect A=A := by
  simp [traceCorrect,ht]

/-- Applying the polynomial-closure theorem to the trace-corrected curve
gives the exact degeneration in the trace-zero affine space. The hypothesis
hg is the separated-family membership (e.g. supplied by Jordan CRT). -/
theorem traceCorrected_degeneration
    (S : Set (Matrix ι ι K)) (A : Matrix ι ι (Polynomial K))
    (good : Set K) (hi : good.Infinite)
    (hg : ∀ s∈good, traceCorrect (familyAt A s)∈S)
    (s₀ : K) (ht : Matrix.trace (familyAt A s₀)=0) :
    familyAt A s₀∈polynomialClosure S := by
  have hh : ∀ s∈good, familyAt (traceCorrectCurve A) s∈S := by
    intro s hs
    rw [traceCorrectCurve_at]
    exact hg s hs
  have h := polynomialCurve_specializes_into_closure S
    (traceCorrectCurve A) good hi hh s₀
  rw [traceCorrectCurve_at,traceCorrect_eq_of_traceZero _ ht] at h
  exact h

end TraceCorrection

/- The limiting companion matrix of (T-u)^n is similar to the
single Jordan block. We prove this with the actual invertible
change-of-basis matrix between monomial and shifted monomial bases. -/
section JordanBlock
variable {K : Type*} [Field K]

noncomputable def lowerShift (n : Nat) : Matrix (Fin n) (Fin n) K :=
  fun i j => if i.val=j.val+1 then 1 else 0

noncomputable def lastCoefficientColumn (n : Nat) (P : Polynomial K) :
    Matrix (Fin n) (Fin n) K :=
  fun i j => if j.val+1=n then P.coeff i.val else 0

theorem companion_eq_shift_sub (n : Nat) (P : Polynomial K) :
    companion n P=lowerShift (K:=K) n-lastCoefficientColumn n P := by
  ext i j
  by_cases hj : j.val+1=n
  · have hn : i.val≠j.val+1 := by omega
    have hn' : i.val≠n := by omega
    simp [companion, lowerShift, lastCoefficientColumn, hj, hn, hn']
  · simp [companion, lowerShift, lastCoefficientColumn, hj]

theorem lowerShift_mul_apply (n : Nat) (B : Matrix (Fin n) (Fin n) K)
    (i j : Fin n) :
    (lowerShift (K:=K) n*B) i j =
      if h : 0 < i.val then B ⟨i.val-1, by omega⟩ j else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : 0 < i.val
  · rw [dif_pos hi]
    let k : Fin n := ⟨i.val-1,by omega⟩
    have hk : i.val=k.val+1 := by dsimp [k]; omega
    rw [Finset.sum_eq_single k]
    · change (if i.val=k.val+1 then (1 : K) else 0)*B k j=B k j
      rw [if_pos hk,one_mul]
    · intro b hb hne
      have hn : i.val≠b.val+1 := by
        intro h
        apply hne
        apply Fin.ext
        dsimp [k]
        omega
      simp [lowerShift,hn]
    · simp
  · rw [dif_neg hi]
    apply Finset.sum_eq_zero
    intro b hb
    have hn : i.val≠b.val+1 := by omega
    simp [lowerShift,hn]

theorem mul_lowerShift_apply (n : Nat) (B : Matrix (Fin n) (Fin n) K)
    (i j : Fin n) :
    (B*lowerShift (K:=K) n) i j =
      if h : j.val+1 < n then B i ⟨j.val+1,h⟩ else 0 := by
  rw [Matrix.mul_apply]
  by_cases hj : j.val+1<n
  · rw [dif_pos hj]
    let k : Fin n := ⟨j.val+1,hj⟩
    rw [Finset.sum_eq_single k]
    · simp [lowerShift,k]
    · intro b hb hne
      have hn : b.val≠j.val+1 := by
        intro h
        apply hne
        exact Fin.ext h
      simp [lowerShift,hn]
    · simp
  · rw [dif_neg hj]
    apply Finset.sum_eq_zero
    intro b hb
    have hn : b.val≠j.val+1 := by omega
    simp [lowerShift,hn]

theorem lastCoefficient_mul_apply (n : Nat) (P : Polynomial K)
    (B : Matrix (Fin (n+1)) (Fin (n+1)) K) (i j : Fin (n+1)) :
    (lastCoefficientColumn (n+1) P*B) i j =
      P.coeff i.val * B (Fin.last n) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)]
  · simp [lastCoefficientColumn]
  · intro b hb hne
    have hn : b.val+1≠n+1 := by
      intro h
      apply hne
      apply Fin.ext
      simp
      omega
    have hn' : b.val≠n := by omega
    simp [lastCoefficientColumn,hn,hn']
  · simp

noncomputable def shiftedPower (u : K) (j : Nat) : Polynomial K :=
  (Polynomial.X-Polynomial.C u)^j

theorem shiftedPower_monic (u : K) (j : Nat) : (shiftedPower u j).Monic :=
  (Polynomial.monic_X_sub_C u).pow j

theorem shiftedPower_natDegree (u : K) (j : Nat) :
    (shiftedPower u j).natDegree=j := by
  simp [shiftedPower]

theorem shiftedPower_coeff_diag (u : K) (j : Nat) :
    (shiftedPower u j).coeff j=1 := by
  simpa only [shiftedPower_natDegree] using (shiftedPower_monic u j).coeff_natDegree

theorem shiftedPower_coeff_above (u : K) (i j : Nat) (h : j < i) :
    (shiftedPower u j).coeff i=0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  rw [shiftedPower_natDegree]
  exact h

noncomputable def shiftedBasis (n : Nat) (u : K) : Matrix (Fin n) (Fin n) K :=
  fun i j => (shiftedPower u j.val).coeff i.val

noncomputable def jordanBlock (n : Nat) (u : K) : Matrix (Fin n) (Fin n) K :=
  u • (1 : Matrix (Fin n) (Fin n) K)+lowerShift (K:=K) n

theorem shiftedBasis_det (n : Nat) (u : K) : (shiftedBasis n u).det=1 := by
  have ht : (shiftedBasis n u).BlockTriangular id := by
    intro i j h
    exact shiftedPower_coeff_above u i.val j.val h
  rw [Matrix.det_of_upperTriangular ht]
  simp [shiftedBasis,shiftedPower_coeff_diag]

theorem shiftedBasis_isUnit (n : Nat) (u : K) : IsUnit (shiftedBasis n u) := by
  rw [Matrix.isUnit_iff_isUnit_det,shiftedBasis_det]
  exact isUnit_one

theorem shiftedBasis_last (n : Nat) (u : K) (j : Fin (n+1)) :
    shiftedBasis (n+1) u (Fin.last n) j = if j.val=n then 1 else 0 := by
  by_cases hj : j.val=n
  · simp [shiftedBasis,hj,shiftedPower_coeff_diag]
  · have hlt : j.val<n := by omega
    simp only [shiftedBasis,Fin.val_last,if_neg hj]
    exact shiftedPower_coeff_above u n j.val hlt

theorem lowerShift_mul_shiftedBasis (n : Nat) (u : K) (i j : Fin n) :
    (lowerShift (K:=K) n*shiftedBasis n u) i j =
      (Polynomial.X*shiftedPower u j.val).coeff i.val := by
  rw [lowerShift_mul_apply]
  by_cases hi : 0 < i.val
  · rw [dif_pos hi]
    calc
      _ = (Polynomial.X*shiftedPower u j.val).coeff (i.val-1+1) :=
        (Polynomial.coeff_X_mul (shiftedPower u j.val) (i.val-1)).symm
      _ = _ := by congr 1; omega
  · rw [dif_neg hi]
    have h0 : i.val=0 := by omega
    rw [h0, Polynomial.coeff_X_mul_zero]

theorem shiftedPower_X_mul (u : K) (j : Nat) :
    Polynomial.X*shiftedPower u j =
      Polynomial.C u*shiftedPower u j+shiftedPower u (j+1) := by
  unfold shiftedPower
  rw [pow_succ]
  ring

/-- The actual companion of the pure power is connected to the standard
Jordan block by the explicitly invertible shifted monomial matrix. -/
theorem companion_purePower_intertwines (n : Nat) (u : K) :
    companion (n+1) (shiftedPower u (n+1))*shiftedBasis (n+1) u =
      shiftedBasis (n+1) u*jordanBlock (n+1) u := by
  rw [companion_eq_shift_sub, sub_mul, jordanBlock, mul_add, Matrix.mul_smul, Matrix.mul_one]
  ext i j
  rw [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    lowerShift_mul_shiftedBasis,lastCoefficient_mul_apply, shiftedBasis_last,
    mul_lowerShift_apply]
  simp only [smul_eq_mul, shiftedBasis]
  have he := congrArg (fun P : Polynomial K => P.coeff i.val) (shiftedPower_X_mul u j.val)
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul] at he
  rw [he]
  by_cases hj : j.val=n
  · have hn : ¬j.val+1<n+1 := by omega
    simp [hj,hn]
  · have hn : j.val+1<n+1 := by omega
    simp [hj,hn]

theorem companion_purePower_similar_to_jordan (n : Nat) (u : K) :
    ∃ B : Matrix (Fin (n+1)) (Fin (n+1)) K, IsUnit B ∧
      companion (n+1) ((Polynomial.X-Polynomial.C u)^(n+1))*B =
        B*jordanBlock (n+1) u :=
  ⟨shiftedBasis (n+1) u, shiftedBasis_isUnit (n+1) u,
    companion_purePower_intertwines n u⟩

end JordanBlock

/-! Independent row-block families specialize simultaneously. -/
section Rows
variable {K ι : Type*} [Field K] [DecidableEq ι]

theorem familyAt_blockDiagonal (m : ι→Nat)
    (A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (Polynomial K)) (s : K) :
    familyAt (Matrix.blockDiagonal' A) s =
      Matrix.blockDiagonal' (fun i => familyAt (A i) s) := by
  ext i j
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  by_cases hij : i=j
  · subst j
    simp [familyAt, Matrix.blockDiagonal'_apply_eq]
  · simp [familyAt, Matrix.blockDiagonal'_apply_ne _ _ _ hij]

def rowSize (factors : ι→List (Polynomial K×Nat)) (i : ι) : Nat :=
  ((factors i).map Prod.snd).sum

noncomputable def rowFamily (factors : ι→List (Polynomial K×Nat)) :
    Matrix (Σ i, Fin (rowSize factors i)) (Σ i, Fin (rowSize factors i)) (Polynomial K) :=
  Matrix.blockDiagonal' (fun i => companionFamily (factors i))

theorem rowFamily_coalesced (factors : ι→List (Polynomial K×Nat)) (s : K)
    (u : ι→K) (h : ∀ i, ∀ x ∈ factors i, x.1.eval s = u i) :
    familyAt (rowFamily factors) s =
      Matrix.blockDiagonal' (fun i =>
        companion (rowSize factors i) ((Polynomial.X-Polynomial.C (u i))^(rowSize factors i))) := by
  rw [rowFamily, familyAt_blockDiagonal]
  have he : (fun i => familyAt (companionFamily (factors i)) s) = (fun i =>
        companion (rowSize factors i) ((Polynomial.X-Polynomial.C (u i))^(rowSize factors i))) := by
    funext i
    exact companionFamily_coalesced (factors i) s (u i) (h i)
  rw [he]

/-- Actual simultaneous companion degeneration in matrix affine space,
with polynomial trace correction where necessary. The input hg is
membership of the separated row-block family, not a closure assertion. -/
theorem rowFamily_coalesced_into_closure [Fintype ι]
    (factors : ι→List (Polynomial K×Nat)) (u : ι→K) (s₀ : K)
    (h : ∀ i, ∀ x ∈ factors i, x.1.eval s₀=u i)
    (S : Set (Matrix (Σ i, Fin (rowSize factors i)) (Σ i, Fin (rowSize factors i)) K))
    (good : Set K) (hi : good.Infinite)
    (hg : ∀ s∈good, traceCorrect (familyAt (rowFamily factors) s)∈S)
    (ht : Matrix.trace (familyAt (rowFamily factors) s₀)=0) :
    Matrix.blockDiagonal' (fun i =>
      companion (rowSize factors i) ((Polynomial.X-Polynomial.C (u i))^(rowSize factors i))) ∈
      polynomialClosure S := by
  rw [←rowFamily_coalesced factors s₀ u h]
  exact traceCorrected_degeneration S (rowFamily factors) good hi hg s₀ ht

end Rows

/-! A direct Chinese-remainder basis for separated eigenvalues.

For P=∏_i (T-u_i)^m_i let Q_i be the product with the i-th factor
omitted. The polynomials Q_i(T-u_i)^j for j<m_i have degree below
deg P. Pairwise coprimeness proves their independence by reducing the
sum modulo one factor at a time. This implements the exact CRT step
needed for the split Jordan type without taking a quotient module API.
-/
section SeparatedFactors
set_option linter.unusedSectionVars false
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

noncomputable def rootFactor (u : ι→K) (m : ι→Nat) (i : ι) : Polynomial K :=
  shiftedPower (u i) (m i)

noncomputable def factorProduct (u : ι→K) (m : ι→Nat) : Polynomial K :=
  ∏ i, rootFactor u m i

noncomputable def factorComplement (u : ι→K) (m : ι→Nat) (i : ι) : Polynomial K :=
  ∏ k ∈ Finset.univ.erase i, rootFactor u m k

theorem rootFactor_monic (u : ι→K) (m : ι→Nat) (i : ι) :
    (rootFactor u m i).Monic := shiftedPower_monic _ _

theorem rootFactor_natDegree (u : ι→K) (m : ι→Nat) (i : ι) :
    (rootFactor u m i).natDegree=m i := shiftedPower_natDegree _ _

theorem factorProduct_monic (u : ι→K) (m : ι→Nat) :
    (factorProduct u m).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun i _ => rootFactor_monic u m i)

theorem factorProduct_natDegree (u : ι→K) (m : ι→Nat) :
    (factorProduct u m).natDegree=∑ i,m i := by
  unfold factorProduct
  rw [Polynomial.natDegree_prod _ _ (fun i _ => (rootFactor_monic u m i).ne_zero)]
  simp [rootFactor_natDegree]

theorem factorComplement_monic (u : ι→K) (m : ι→Nat) (i : ι) :
    (factorComplement u m i).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun i _ => rootFactor_monic u m i)

theorem factorComplement_mul_factor (u : ι→K) (m : ι→Nat) (i : ι) :
    factorComplement u m i*rootFactor u m i=factorProduct u m :=
  Finset.prod_erase_mul _ _ (Finset.mem_univ i)

theorem factorComplement_degree_add (u : ι→K) (m : ι→Nat) (i : ι) :
    (factorComplement u m i).natDegree+m i=∑ k,m k := by
  have he := congrArg Polynomial.natDegree (factorComplement_mul_factor u m i)
  rwa [(factorComplement_monic u m i).natDegree_mul (rootFactor_monic u m i),
    rootFactor_natDegree, factorProduct_natDegree] at he

theorem rootFactor_coprime_complement (u : ι→K) (m : ι→Nat)
    (hu : Function.Injective u) (i : ι) :
    IsCoprime (rootFactor u m i) (factorComplement u m i) := by
  unfold factorComplement
  apply IsCoprime.prod_right
  intro j hj
  have hne : j≠i := (Finset.mem_erase.mp hj).1
  have h : u i-u j≠0 := sub_ne_zero.mpr (fun he => hne (hu he).symm)
  have H := Polynomial.isCoprime_X_sub_C_of_isUnit_sub h.isUnit
  exact H.pow

theorem rootFactor_dvd_other_complement (u : ι→K) (m : ι→Nat)
    {i j : ι} (h : i≠j) :
    rootFactor u m i∣factorComplement u m j := by
  unfold factorComplement
  exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)

noncomputable def factorBasisPolynomial (u : ι→K) (m : ι→Nat)
    (x : Σ i, Fin (m i)) : Polynomial K :=
  factorComplement u m x.1 * shiftedPower (u x.1) x.2.val

theorem factorBasisPolynomial_monic (u : ι→K) (m : ι→Nat)
    (x : Σ i, Fin (m i)) :
    (factorBasisPolynomial u m x).Monic :=
  (factorComplement_monic u m x.1).mul (shiftedPower_monic _ _)

theorem factorBasisPolynomial_natDegree (u : ι→K) (m : ι→Nat)
    (x : Σ i, Fin (m i)) :
    (factorBasisPolynomial u m x).natDegree =
      (factorComplement u m x.1).natDegree+x.2.val := by
  rw [factorBasisPolynomial, (factorComplement_monic u m x.1).natDegree_mul
    (shiftedPower_monic _ _),shiftedPower_natDegree]

theorem factorBasisPolynomial_degree_lt (u : ι→K) (m : ι→Nat)
    (x : Σ i, Fin (m i)) :
    (factorBasisPolynomial u m x).natDegree<∑ i,m i := by
  rw [factorBasisPolynomial_natDegree]
  have he := factorComplement_degree_add u m x.1
  have h := x.2.isLt
  omega

noncomputable def blockCombination (u : ι→K) (m : ι→Nat)
    (c : (Σ i, Fin (m i))→K) (i : ι) : Polynomial K :=
  ∑ a : Fin (m i), Polynomial.C (c ⟨i,a⟩)*shiftedPower (u i) a.val

theorem blockCombination_high_coeff (u : ι→K) (m : ι→Nat)
    (c : (Σ i,Fin (m i))→K) (i : ι) (k : Nat) (hk : m i≤k) :
    (blockCombination u m c i).coeff k=0 := by
  rw [blockCombination, Polynomial.finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro a ha
  have h : a.val<k := lt_of_lt_of_le a.isLt hk
  rw [Polynomial.coeff_C_mul, shiftedPower_coeff_above _ _ _ h, mul_zero]

theorem blockCombination_eq_zero_of_factor_dvd (u : ι→K) (m : ι→Nat)
    (c : (Σ i,Fin (m i))→K) (i : ι)
    (hd : rootFactor u m i∣blockCombination u m c i) :
    blockCombination u m c i=0 := by
  by_contra hz
  have hlt : (blockCombination u m c i).natDegree<m i := by
    by_contra h
    have h' : m i≤(blockCombination u m c i).natDegree := le_of_not_gt h
    have hc := blockCombination_high_coeff u m c i _ h'
    rw [Polynomial.coeff_natDegree] at hc
    exact (Polynomial.leadingCoeff_ne_zero.mpr hz) hc
  have hnd := (rootFactor_monic u m i).not_dvd_of_natDegree_lt hz
  rw [rootFactor_natDegree] at hnd
  exact hnd hlt hd

theorem blockCombination_zero_coefficients (u : ι→K) (m : ι→Nat)
    (c : (Σ i,Fin (m i))→K) (i : ι) (h : blockCombination u m c i=0) :
    ∀ a : Fin (m i), c ⟨i,a⟩=0 := by
  have hv : (shiftedBasis (m i) (u i)).mulVec (fun a => c ⟨i,a⟩)=0 := by
    funext k
    have he := congrArg (fun P : Polynomial K => P.coeff k.val) h
    simp only [blockCombination,Polynomial.finset_sum_coeff,Polynomial.coeff_C_mul,
      Polynomial.coeff_zero] at he
    simpa only [Matrix.mulVec,dotProduct,shiftedBasis,mul_comm,Pi.zero_apply] using he
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr (shiftedBasis_isUnit (m i) (u i))
  have H := hinj (hv.trans (Matrix.mulVec_zero _).symm)
  intro a
  exact congrFun H a

/-- Concrete CRT independence of the factor-complement shifted basis. -/
theorem separated_factorBasis_independent (u : ι→K) (m : ι→Nat)
    (hu : Function.Injective u) (c : (Σ i,Fin (m i))→K)
    (hs : ∑ x : (Σ i, Fin (m i)),
      Polynomial.C (c x)*factorBasisPolynomial u m x=0) :
    c=0 := by
  have hs' : ∑ i,factorComplement u m i*blockCombination u m c i=0 := by
    rw [Fintype.sum_sigma] at hs
    have hrew : (∑ i, ∑ a : Fin (m i),
        Polynomial.C (c ⟨i,a⟩)*factorBasisPolynomial u m ⟨i,a⟩) =
          ∑ i, factorComplement u m i*blockCombination u m c i := by
      apply Finset.sum_congr rfl
      intro i _
      unfold blockCombination
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp [factorBasisPolynomial]
      ring
    rwa [hrew] at hs
  have hdiv (i : ι) : rootFactor u m i∣
      factorComplement u m i*blockCombination u m c i := by
    have hsum : rootFactor u m i∣
        ∑ j ∈ Finset.univ.erase i, factorComplement u m j*blockCombination u m c j := by
      apply Finset.dvd_sum
      intro j hj
      have hne : i≠j := ((Finset.mem_erase.mp hj).1).symm
      exact dvd_mul_of_dvd_left (rootFactor_dvd_other_complement u m hne) _
    have he := Finset.sum_erase_add Finset.univ
      (fun j => factorComplement u m j*blockCombination u m c j) (Finset.mem_univ i)
    rw [hs'] at he
    have he' : factorComplement u m i*blockCombination u m c i = -(
        ∑ j ∈ Finset.univ.erase i, factorComplement u m j*blockCombination u m c j) :=
      eq_neg_of_add_eq_zero_right he
    rw [he']
    exact (dvd_neg.mpr hsum)
  have hz (i : ι) : blockCombination u m c i=0 :=
    blockCombination_eq_zero_of_factor_dvd u m c i
      ((rootFactor_coprime_complement u m hu i).dvd_of_dvd_mul_left (hdiv i))
  funext x
  exact blockCombination_zero_coefficients u m c x.1 (hz x.1) x.2

end SeparatedFactors

/- The preceding coprime basis is now transported to actual finite
matrices with a cardinality equivalence; no abstract Jordan theorem
is assumed in this step. -/
section SeparatedSimilarity
set_option linter.unusedSectionVars false
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

noncomputable def factorIndexEquiv (m : ι→Nat) :
    (Σ i, Fin (m i)) ≃ Fin (∑ i,m i) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])

theorem factorIndex_card {m : ι→Nat} {N : Nat}
    (e : (Σ i,Fin (m i))≃Fin N) : N=∑ i,m i := by
  simpa [Fintype.card_sigma] using (Fintype.card_congr e).symm

noncomputable def polynomialCoefficientMatrix (N : Nat)
    (f : Fin N→Polynomial K) : Matrix (Fin N) (Fin N) K :=
  fun i j => (f j).coeff i.val

noncomputable def separatedBasis (u : ι→K) (m : ι→Nat) {N : Nat}
    (e : (Σ i,Fin (m i))≃Fin N) : Matrix (Fin N) (Fin N) K :=
  polynomialCoefficientMatrix N (fun j => factorBasisPolynomial u m (e.symm j))

theorem separatedBasis_apply_e (u : ι→K) (m : ι→Nat) {N : Nat}
    (e : (Σ i,Fin (m i))≃Fin N) (i : Fin N) (x : Σ i,Fin (m i)) :
    separatedBasis u m e i (e x)=(factorBasisPolynomial u m x).coeff i.val := by
  simp [separatedBasis,polynomialCoefficientMatrix]

theorem separatedBasis_kernel_zero (u : ι→K) (m : ι→Nat) {N : Nat}
    (e : (Σ i,Fin (m i))≃Fin N) (hu : Function.Injective u) (v : Fin N→K)
    (hv : (separatedBasis u m e).mulVec v=0) : v=0 := by
  have hpoly : ∑ x : (Σ i, Fin (m i)),
      Polynomial.C (v (e x))*factorBasisPolynomial u m x=0 := by
    ext k
    simp only [Polynomial.finset_sum_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_zero]
    by_cases hk : k<N
    · have he := congrFun hv ⟨k,hk⟩
      simp only [Matrix.mulVec,dotProduct,separatedBasis,polynomialCoefficientMatrix,
        Pi.zero_apply] at he
      have he' := (e.sum_comp (fun j => (factorBasisPolynomial u m (e.symm j)).coeff k * v j)).trans he
      simp only [Equiv.symm_apply_apply] at he'
      simpa only [mul_comm] using he'
    · apply Finset.sum_eq_zero
      intro x hx
      have hdeg := factorBasisPolynomial_degree_lt u m x
      have hlt : (factorBasisPolynomial u m x).natDegree<k := by
        rw [←factorIndex_card e] at hdeg
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt,mul_zero]
  have h := separated_factorBasis_independent u m hu (fun x => v (e x)) hpoly
  funext j
  simpa using congrFun h (e.symm j)

theorem separatedBasis_isUnit (u : ι→K) (m : ι→Nat) {N : Nat}
    (e : (Σ i,Fin (m i))≃Fin N) (hu : Function.Injective u) :
    IsUnit (separatedBasis u m e) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w h
  have H : (separatedBasis u m e).mulVec (v-w)=0 := by
    rw [Matrix.mulVec_sub,h,sub_self]
  exact sub_eq_zero.mp (separatedBasis_kernel_zero u m e hu _ H)

theorem companion_coeffMatrix_apply (n : Nat) (P : Polynomial K)
    (f : Fin (n+1)→Polynomial K) (i j : Fin (n+1)) :
    (companion (n+1) P*polynomialCoefficientMatrix (n+1) f) i j =
      (Polynomial.X*f j).coeff i.val - P.coeff i.val*(f j).coeff n := by
  rw [companion_eq_shift_sub,sub_mul,Matrix.sub_apply,lowerShift_mul_apply,
    lastCoefficient_mul_apply]
  simp only [polynomialCoefficientMatrix,Fin.val_last]
  congr 1
  by_cases hi : 0 < i.val
  · rw [dif_pos hi]
    calc
      _ = (Polynomial.X*f j).coeff (i.val-1+1) := (Polynomial.coeff_X_mul _ _).symm
      _ = _ := by congr 1; omega
  · rw [dif_neg hi]
    have h : i.val=0 := by omega
    rw [h, Polynomial.coeff_X_mul_zero]

theorem factorBasis_polynomial_X_mul (u : ι→K) (m : ι→Nat) (x : Σ i,Fin (m i)) :
    Polynomial.X*factorBasisPolynomial u m x =
      Polynomial.C (u x.1)*factorBasisPolynomial u m x+
        factorComplement u m x.1*shiftedPower (u x.1) (x.2.val+1) := by
  calc
    _ = factorComplement u m x.1*(Polynomial.X*shiftedPower (u x.1) x.2.val) := by
      unfold factorBasisPolynomial
      ring
    _ = _ := by rw [shiftedPower_X_mul]; unfold factorBasisPolynomial; ring

theorem factorBasis_final_shift (u : ι→K) (m : ι→Nat)
    (x : Σ i,Fin (m i)) (h : x.2.val+1=m x.1) :
    factorComplement u m x.1*shiftedPower (u x.1) (x.2.val+1) = factorProduct u m := by
  rw [h]
  exact factorComplement_mul_factor u m x.1

theorem factorBasis_top_coeff (u : ι→K) (m : ι→Nat) (n : Nat)
    (e : (Σ i,Fin (m i))≃Fin (n+1)) (x : Σ i,Fin (m i)) :
    (factorBasisPolynomial u m x).coeff n =
      if x.2.val+1=m x.1 then 1 else 0 := by
  have hsum := factorComplement_degree_add u m x.1
  rw [←factorIndex_card e] at hsum
  have hdeg := factorBasisPolynomial_natDegree u m x
  by_cases h : x.2.val+1=m x.1
  · rw [if_pos h]
    have hd : (factorBasisPolynomial u m x).natDegree=n := by omega
    rw [←hd]
    exact (factorBasisPolynomial_monic u m x).coeff_natDegree
  · rw [if_neg h]
    have hh := x.2.isLt
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

noncomputable def separatedJordan (u : ι→K) (m : ι→Nat) {N : Nat}
    (e : (Σ i,Fin (m i))≃Fin N) : Matrix (Fin N) (Fin N) K :=
  Matrix.reindex e e (Matrix.blockDiagonal' (fun i => jordanBlock (m i) (u i)))

theorem separatedJordan_same_block
    (u : ι→K) (m : ι→Nat) {N : Nat} (e : (Σ i,Fin (m i))≃Fin N)
    (i : ι) (a b : Fin (m i)) :
    separatedJordan u m e (e ⟨i,a⟩) (e ⟨i,b⟩)=jordanBlock (m i) (u i) a b := by
  simp [separatedJordan,Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.blockDiagonal'_apply_eq]

theorem separatedJordan_other_block
    (u : ι→K) (m : ι→Nat) {N : Nat} (e : (Σ i,Fin (m i))≃Fin N)
    {i j : ι} (a : Fin (m i)) (b : Fin (m j)) (h : i≠j) :
    separatedJordan u m e (e ⟨i,a⟩) (e ⟨j,b⟩)=0 := by
  simp [separatedJordan,Matrix.reindex_apply,Matrix.submatrix_apply,
    Matrix.blockDiagonal'_apply_ne _ _ _ h]

theorem jordanBlock_apply (n : Nat) (u : K) (i j : Fin n) :
    jordanBlock n u i j = (if i=j then u else 0)+(if i.val=j.val+1 then 1 else 0) := by
  by_cases hij : i=j <;> simp [jordanBlock,lowerShift,Matrix.one_apply,hij,smul_eq_mul]

theorem sum_jordanBlock_column (n : Nat) (u : K) (f : Fin n→K) (j : Fin n) :
    ∑ a,f a * jordanBlock n u a j =
      u*f j + (if h : j.val+1 < n then f ⟨j.val+1,h⟩ else 0) := by
  simp_rw [jordanBlock_apply,mul_add,Finset.sum_add_distrib]
  have hd : ∑ a : Fin n, f a*(if a=j then u else 0) = u*f j := by
    rw [Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro a ha hne
      simp [hne]
    · simp
  rw [hd]
  congr 1
  by_cases hj : j.val+1<n
  · rw [dif_pos hj]
    let k : Fin n := ⟨j.val+1,hj⟩
    rw [Finset.sum_eq_single k]
    · simp [k]
    · intro a ha hne
      have hn : a.val≠j.val+1 := fun h => hne (Fin.ext h)
      simp [hn]
    · simp
  · rw [dif_neg hj]
    apply Finset.sum_eq_zero
    intro a ha
    have hh : a.val≠j.val+1 := by omega
    simp [hh]

theorem mul_separatedJordan_column (u : ι→K) (m : ι→Nat) {N : Nat}
    (e : (Σ i,Fin (m i))≃Fin N) (B : Matrix (Fin N) (Fin N) K) (i : Fin N)
    (x : Σ i,Fin (m i)) :
    (B*separatedJordan u m e) i (e x) =
      u x.1*B i (e x) + (if h : x.2.val+1<m x.1
        then B i (e ⟨x.1,⟨x.2.val+1,h⟩⟩) else 0) := by
  rw [Matrix.mul_apply]
  rw [←e.sum_comp (fun j => B i j * separatedJordan u m e j (e x)), Fintype.sum_sigma]
  rw [Finset.sum_eq_single x.1]
  · rcases x with ⟨i', a⟩
    simp only [separatedJordan_same_block]
    exact sum_jordanBlock_column (m i') (u i') (fun b => B i (e ⟨i',b⟩)) a
  · intro j hj hne
    apply Finset.sum_eq_zero
    intro b hb
    simp [separatedJordan_other_block u m e b x.2 hne]
  · simp

/-- CRT yields similarity of the companion of the full split product
to the direct sum of the precise Jordan blocks, with no source hypothesis. -/
theorem separated_companion_intertwines (u : ι→K) (m : ι→Nat) (n : Nat)
    (e : (Σ i,Fin (m i))≃Fin (n+1)) :
    companion (n+1) (factorProduct u m)*separatedBasis u m e =
      separatedBasis u m e*separatedJordan u m e := by
  ext i j
  obtain ⟨x,rfl⟩ := e.surjective j
  change (companion (n+1) (factorProduct u m)*
      polynomialCoefficientMatrix (n+1) (fun j => factorBasisPolynomial u m (e.symm j))) i (e x) =
    (separatedBasis u m e*separatedJordan u m e) i (e x)
  rw [companion_coeffMatrix_apply,Equiv.symm_apply_apply,
    mul_separatedJordan_column, separatedBasis_apply_e]
  have he := congrArg (fun P : Polynomial K => P.coeff i.val)
    (factorBasis_polynomial_X_mul u m x)
  simp only [Polynomial.coeff_add,Polynomial.coeff_C_mul] at he
  rw [he,factorBasis_top_coeff u m n e]
  by_cases h : x.2.val+1=m x.1
  · have h' : ¬x.2.val+1<m x.1 := by omega
    rw [if_pos h,dif_neg h',factorBasis_final_shift u m x h]
    ring
  · have hh := x.2.isLt
    have h' : x.2.val+1<m x.1 := by omega
    rw [if_neg h,dif_pos h', separatedBasis_apply_e]
    simp [factorBasisPolynomial]

theorem separated_companion_similar_to_jordan (u : ι→K) (m : ι→Nat) (n : Nat)
    (e : (Σ i,Fin (m i))≃Fin (n+1)) (hu : Function.Injective u) :
    ∃ B : Matrix (Fin (n+1)) (Fin (n+1)) K, IsUnit B ∧
      companion (n+1) (factorProduct u m)*B=B*separatedJordan u m e :=
  ⟨separatedBasis u m e, separatedBasis_isUnit u m e hu,
    separated_companion_intertwines u m n e⟩

end SeparatedSimilarity

/-! Combine the actual separated companion theorem with a simultaneous
generic row-block curve. Every eigenvalue label follows one affine path,
and a row contains the specified multiplicity of each label. -/
section IndexedCurve
variable {K ρ ι : Type*} [Field K] [Fintype ρ] [Fintype ι]
    [DecidableEq ρ] [DecidableEq ι]
set_option linter.unusedSectionVars false

def rowTotal (m : ρ→ι→Nat) (r : ρ) : Nat := ∑ i,m r i

noncomputable def eigenPath (u c : ι→K) (i : ι) : Polynomial K :=
  Polynomial.C (u i)+Polynomial.X*Polynomial.C (c i)

noncomputable def rowPolynomial (u c : ι→K) (m : ρ→ι→Nat) (r : ρ) :
    Polynomial (Polynomial K) :=
  ∏ i, (Polynomial.X-Polynomial.C (eigenPath u c i))^(m r i)

theorem rowPolynomial_specialized (u c : ι→K) (m : ρ→ι→Nat)
    (r : ρ) (s : K) :
    (rowPolynomial u c m r).map (Polynomial.evalRingHom s) =
      factorProduct (fun i => u i+s*c i) (m r) := by
  unfold rowPolynomial factorProduct
  rw [Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro i hi
  simp [rootFactor,shiftedPower,eigenPath]
  rw [mul_comm (Polynomial.C (c i)) (Polynomial.C s)]

noncomputable def indexedRowCurve (u c : ι→K) (m : ρ→ι→Nat) :
    Matrix (Σ r,Fin (rowTotal m r)) (Σ r,Fin (rowTotal m r)) (Polynomial K) :=
  Matrix.blockDiagonal' (fun r => companion (rowTotal m r) (rowPolynomial u c m r))

noncomputable def indexedJordan (t : ι→K) (m : ρ→ι→Nat) :
    Matrix (Σ r,Fin (rowTotal m r)) (Σ r,Fin (rowTotal m r)) K :=
  Matrix.blockDiagonal' (fun r => separatedJordan t (m r) (factorIndexEquiv (m r)))

noncomputable def indexedBasis (t : ι→K) (m : ρ→ι→Nat) :
    Matrix (Σ r,Fin (rowTotal m r)) (Σ r,Fin (rowTotal m r)) K :=
  Matrix.blockDiagonal' (fun r => separatedBasis t (m r) (factorIndexEquiv (m r)))

theorem indexedRowCurve_at (u c : ι→K) (m : ρ→ι→Nat) (s : K) :
    familyAt (indexedRowCurve u c m) s =
      Matrix.blockDiagonal' (fun r =>
        companion (rowTotal m r) (factorProduct (fun i => u i+s*c i) (m r))) := by
  rw [indexedRowCurve,familyAt_blockDiagonal]
  have H : (fun r => familyAt (companion (rowTotal m r) (rowPolynomial u c m r)) s)=
      (fun r => companion (rowTotal m r) (factorProduct (fun i => u i+s*c i) (m r))) := by
    funext r
    rw [familyAt_map,companion_map,rowPolynomial_specialized]
  rw [H]

theorem indexedBasis_isUnit (t : ι→K) (m : ρ→ι→Nat) (ht : Function.Injective t) :
    IsUnit (indexedBasis t m) := by
  classical
  have H (r : ρ) := separatedBasis_isUnit t (m r) (factorIndexEquiv (m r)) ht
  choose U hU using H
  let V : ∀ r, (Matrix (Fin (rowTotal m r)) (Fin (rowTotal m r)) K)ˣ := U
  have hV (r : ρ) : (↑(V r) : Matrix (Fin (rowTotal m r)) (Fin (rowTotal m r)) K)=
      separatedBasis t (m r) (factorIndexEquiv (m r)) := hU r
  let W : (∀ r, Matrix (Fin (rowTotal m r)) (Fin (rowTotal m r)) K)ˣ :=
    ⟨fun r => ↑(V r), fun r => ↑((V r)⁻¹), by
      funext r
      exact (V r).val_inv, by
      funext r
      exact (V r).inv_val⟩
  have hW : IsUnit (fun r => separatedBasis t (m r) (factorIndexEquiv (m r))) :=
    ⟨W,funext hV⟩
  exact hW.map (Matrix.blockDiagonal'RingHom (fun r => Fin (rowTotal m r)) K)

theorem separated_companion_intertwines_allSizes (t : ι→K) (l : ι→Nat) (N : Nat)
    (e : (Σ i,Fin (l i))≃Fin N) :
    companion N (factorProduct t l)*separatedBasis t l e =
      separatedBasis t l e*separatedJordan t l e := by
  cases N with
  | zero => exact Subsingleton.elim _ _
  | succ n => exact separated_companion_intertwines t l n e

theorem indexedCurve_intertwines (u c : ι→K) (m : ρ→ι→Nat) (s : K) :
    familyAt (indexedRowCurve u c m) s * indexedBasis (fun i => u i+s*c i) m =
      indexedBasis (fun i => u i+s*c i) m * indexedJordan (fun i => u i+s*c i) m := by
  rw [indexedRowCurve_at,indexedBasis,indexedJordan,←Matrix.blockDiagonal'_mul,
    ←Matrix.blockDiagonal'_mul]
  apply congrArg Matrix.blockDiagonal'
  funext r
  exact separated_companion_intertwines_allSizes _ _ _ _

theorem indexedCurve_separated_similarity (u c : ι→K) (m : ρ→ι→Nat) (s : K)
    (h : Function.Injective (fun i => u i+s*c i)) :
    ∃ B : Matrix (Σ r,Fin (rowTotal m r)) (Σ r,Fin (rowTotal m r)) K, IsUnit B ∧
      familyAt (indexedRowCurve u c m) s*B=B*indexedJordan (fun i => u i+s*c i) m :=
  ⟨indexedBasis (fun i => u i+s*c i) m, indexedBasis_isUnit _ _ h,
    indexedCurve_intertwines _ _ _ _⟩

theorem factorProduct_coalesced (t : ι→K) (l : ι→Nat) (v : K)
    (h : ∀ i, 0<l i → t i=v) :
    factorProduct t l=(Polynomial.X-Polynomial.C v)^(∑ i,l i) := by
  unfold factorProduct
  rw [←Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases hl : l i=0
  · simp [rootFactor,shiftedPower,hl]
  · have hh : 0<l i := by omega
    simp [rootFactor,shiftedPower,h i hh]

theorem indexedCurve_zero_coalesced (u c : ι→K) (m : ρ→ι→Nat) (v : ρ→K)
    (h : ∀ r i, 0<m r i → u i=v r) :
    familyAt (indexedRowCurve u c m) 0 =
      Matrix.blockDiagonal' (fun r =>
        companion (rowTotal m r) ((Polynomial.X-Polynomial.C (v r))^(rowTotal m r))) := by
  rw [indexedRowCurve_at]
  apply congrArg Matrix.blockDiagonal'
  funext r
  simp only [zero_mul,add_zero]
  rw [factorProduct_coalesced u (m r) (v r) (h r)]
  rfl

/-- Matrices with the actual separated Jordan types specified by the row
multiplicities, with unrestricted distinct eigenvalues. -/
def indexedSeparatedClass (m : ρ→ι→Nat) :
    Set (Matrix (Σ r, Fin (rowTotal m r)) (Σ r, Fin (rowTotal m r)) K) :=
  {A | ∃ t : ι→K, Function.Injective t ∧
    ∃ B : Matrix (Σ r,Fin (rowTotal m r)) (Σ r,Fin (rowTotal m r)) K, IsUnit B ∧
      A*B=B*indexedJordan t m}

/-- The uncorrected generic curve belongs to the separated decomposition
class by the actual CRT similarity above, and its coalesced companion
blocks lie in the polynomial closure, with no geometric source premise
for that specialization. -/
theorem indexedCurve_coalescence_closure [Infinite K]
    (u c : ι→K) (m : ρ→ι→Nat) (v : ρ→K)
    (hc : Function.Injective c) (h : ∀ r i, 0<m r i→u i=v r) :
    Matrix.blockDiagonal' (fun r =>
        companion (rowTotal m r) ((Polynomial.X-Polynomial.C (v r))^(rowTotal m r))) ∈
      polynomialClosure (indexedSeparatedClass m) := by
  rw [←indexedCurve_zero_coalesced u c m v h]
  apply polynomialCurve_specializes_into_closure (indexedSeparatedClass m)
    (indexedRowCurve u c m) {s : K | Function.Injective (fun i => u i+s*c i)}
    (generic_separated_parameters_infinite u c hc)
  intro s hs
  exact ⟨_,hs,indexedCurve_separated_similarity u c m s hs⟩

theorem jordanBlock_shift (n : Nat) (u z : K) :
    jordanBlock n u-z • (1 : Matrix (Fin n) (Fin n) K)=jordanBlock n (u-z) := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [jordanBlock,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  · simp [jordanBlock,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,h]

theorem separatedJordan_shift (t : ι→K) (m : ι→Nat) {N : Nat}
    (e : (Σ i,Fin (m i))≃Fin N) (z : K) :
    separatedJordan t m e-z • (1 : Matrix (Fin N) (Fin N) K)=
      separatedJordan (fun i => t i-z) m e := by
  ext a b
  obtain ⟨⟨i,x⟩,rfl⟩ := e.surjective a
  obtain ⟨⟨j,y⟩,rfl⟩ := e.surjective b
  by_cases hh : i=j
  · subst j
    rw [Matrix.sub_apply,Matrix.smul_apply,separatedJordan_same_block,
      separatedJordan_same_block,←jordanBlock_shift]
    have H : (1 : Matrix (Fin N) (Fin N) K) (e ⟨i,x⟩) (e ⟨i,y⟩)=
        (1 : Matrix (Fin (m i)) (Fin (m i)) K) x y := by
      by_cases h : x=y
      · subst y
        simp
      · have he : e ⟨i,x⟩≠e ⟨i,y⟩ := by
          intro h'
          have hh := e.injective h'
          cases hh
          exact h rfl
        simp [Matrix.one_apply,h,he]
    rw [H]
    rfl
  · have he : e ⟨i,x⟩≠e ⟨j,y⟩ := by
      intro h'
      exact hh (congrArg Sigma.fst (e.injective h'))
    simp [Matrix.sub_apply, Matrix.smul_apply,Matrix.one_apply,he,
      separatedJordan_other_block _ _ e _ _ hh]

theorem indexedJordan_shift (t : ι→K) (m : ρ→ι→Nat) (z : K) :
    indexedJordan t m-z • (1 : Matrix (Σ r,Fin (rowTotal m r)) (Σ r,Fin (rowTotal m r)) K) =
      indexedJordan (fun i => t i-z) m := by
  unfold indexedJordan
  have H : z • (1 : Matrix (Σ r,Fin (rowTotal m r)) (Σ r,Fin (rowTotal m r)) K) =
      Matrix.blockDiagonal' (fun r => z • (1 : Matrix (Fin (rowTotal m r)) (Fin (rowTotal m r)) K)) := by
    change z • (1 : Matrix (Σ r,Fin (rowTotal m r)) (Σ r,Fin (rowTotal m r)) K) =
      Matrix.blockDiagonal' (z • (1 : ∀ r, Matrix (Fin (rowTotal m r)) (Fin (rowTotal m r)) K))
    rw [Matrix.blockDiagonal'_smul,Matrix.blockDiagonal'_one]
  rw [H,←Matrix.blockDiagonal'_sub]
  apply congrArg Matrix.blockDiagonal'
  funext r
  exact separatedJordan_shift t (m r) (factorIndexEquiv (m r)) z

theorem trace_eq_of_intertwines {τ : Type*} [Fintype τ] [DecidableEq τ]
    (A J B : Matrix τ τ K) (hB : IsUnit B) (h : A*B=B*J) :
    Matrix.trace A=Matrix.trace J := by
  obtain ⟨U,rfl⟩ := hB
  have H := congrArg (fun X : Matrix τ τ K => X*(↑(U⁻¹) : Matrix τ τ K)) h
  have H' : A=(↑U : Matrix τ τ K)*J*(↑(U⁻¹) : Matrix τ τ K) := by
    change A*(↑U : Matrix τ τ K)*(↑(U⁻¹) : Matrix τ τ K)=
      (↑U : Matrix τ τ K)*J*(↑(U⁻¹) : Matrix τ τ K) at H
    have he : (↑U : Matrix τ τ K)*(↑(U⁻¹) : Matrix τ τ K)=1 := U.val_inv
    rw [mul_assoc A, he, mul_one] at H
    exact H
  rw [H',Matrix.trace_units_conj]

theorem traceCorrect_intertwines {τ : Type*} [Fintype τ] [DecidableEq τ]
    (A J B : Matrix τ τ K) (hB : IsUnit B) (h : A*B=B*J) :
    traceCorrect A*B=B*traceCorrect J := by
  rw [traceCorrect,traceCorrect,trace_eq_of_intertwines A J B hB h,
    sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,h]

def indexedTraceZeroSeparatedClass (m : ρ→ι→Nat) :
    Set (Matrix (Σ r,Fin (rowTotal m r)) (Σ r,Fin (rowTotal m r)) K) :=
  {A | Matrix.trace A=0 ∧ A∈indexedSeparatedClass m}

theorem indexedCurve_traceCorrected_member [CharZero K]
    (u c : ι→K) (m : ρ→ι→Nat) [Nonempty (Σ r,Fin (rowTotal m r))] (s : K)
    (h : Function.Injective (fun i => u i+s*c i)) :
    traceCorrect (familyAt (indexedRowCurve u c m) s)∈indexedTraceZeroSeparatedClass m := by
  obtain ⟨B,hB,hAB⟩ := indexedCurve_separated_similarity u c m s h
  let t : ι→K := fun i => u i+s*c i
  let z : K := Matrix.trace (indexedJordan t m)/(Fintype.card (Σ r,Fin (rowTotal m r)) : K)
  have he : traceCorrect (indexedJordan t m) = indexedJordan (fun i => t i-z) m :=
    indexedJordan_shift t m z
  refine ⟨traceCorrect_is_traceZero _, ?_⟩
  have hshift : Function.Injective (fun i => t i-z) := by
    intro i j hij
    apply h
    change t i=t j
    exact sub_left_inj.mp hij
  refine ⟨_,hshift,B,hB,?_⟩
  have hh := traceCorrect_intertwines _ _ _ hB hAB
  rw [he] at hh
  exact hh

/-- The actual trace-corrected row family belongs to the trace-zero
separated decomposition class at generic parameters. Its coalesced
limit is in the closure, provided the limiting trace is zero. -/
theorem indexedCurve_traceZero_coalescence_closure [Infinite K] [CharZero K]
    (u c : ι→K) (m : ρ→ι→Nat) [Nonempty (Σ r,Fin (rowTotal m r))] (v : ρ→K)
    (hc : Function.Injective c) (h : ∀ r i, 0<m r i→u i=v r)
    (ht : Matrix.trace (familyAt (indexedRowCurve u c m) 0)=0) :
    Matrix.blockDiagonal' (fun r =>
        companion (rowTotal m r) ((Polynomial.X-Polynomial.C (v r))^(rowTotal m r))) ∈
      polynomialClosure (indexedTraceZeroSeparatedClass m) := by
  rw [←indexedCurve_zero_coalesced u c m v h]
  apply traceCorrected_degeneration (indexedTraceZeroSeparatedClass m)
    (indexedRowCurve u c m) {s : K | Function.Injective (fun i => u i+s*c i)}
    (generic_separated_parameters_infinite u c hc)
  · intro s hs
    exact indexedCurve_traceCorrected_member u c m s hs
  · exact ht

end IndexedCurve

end AVCheck.ActualDegeneration
