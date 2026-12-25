import AVCheck.ActualBlockNormalization
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! The actual finite generalized-binomial polynomials used in the
small-block normalization satisfy the off-diagonal Dunkl equation.
The degree-q coefficient is handled over the multivariate polynomial
ring, with an auxiliary one-variable polynomial for the truncation. -/

namespace AVCheck.ActualBlockDunkl
set_option linter.unusedSectionVars false
open Finset
open scoped BigOperators
open AVCheck.ActualBlockNormalization AVCheck.ActualSymmetric AVCheck.High
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {p : ℕ}

abbrev Poly (p : ℕ) (K : Type*) [CommSemiring K] := MvPolynomial (Fin p) K

def binomFactorPoly (c : K) (j : Fin p) (k : ℕ) : Poly p K :=
  MvPolynomial.C (binomialH c k) * MvPolynomial.X j ^ k

def truncPoly (q : ℕ) (c : K) (j : Fin p) : Polynomial (Poly p K) :=
  ∑ k : Fin (q+1), Polynomial.C (binomFactorPoly c j k.val) * Polynomial.X ^ k.val

theorem truncPoly_coeff (q : ℕ) (c : K) (j : Fin p) (k : ℕ) (hk : k ≤ q) :
    (truncPoly q c j).coeff k = binomFactorPoly c j k := by
  classical
  let a : Fin (q+1) := ⟨k, Nat.lt_succ_of_le hk⟩
  simp only [truncPoly, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [sum_eq_single a]
  · simp [a]
  · intro b hb hba
    have hne : k ≠ b.val := fun h => hba (Fin.ext h.symm)
    simp [hne]
  · simp

def blockCoeff (q : ℕ) (b : Fin p → K) : Poly p K :=
  ∑ a ∈ blockIndices p q, ∏ j, binomFactorPoly (b j) j (a j).val

def lower (b : Fin p → K) (j : Fin p) : Fin p → K :=
  fun i => if i=j then b i-1 else b i

def Pexp (c : K) (i : Fin p) : Fin p → K :=
  fun j => if j=i then c-1 else c

theorem blockCoeff_trunc (q : ℕ) (b : Fin p → K) :
    (∏ i, truncPoly q (b i) i).coeff q = blockCoeff q b := by
  classical
  unfold truncPoly
  rw [Fintype.prod_sum, Polynomial.finset_sum_coeff]
  unfold blockCoeff blockIndices
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum,
    Polynomial.coeff_C_mul_X_pow]
  split_ifs with hh hh2 hh2
  · rfl
  · omega
  · omega
  · rfl

theorem blockPolynomial_trunc (q : ℕ) (c : K) (i : Fin p) :
    blockPolynomial q c i = (∏ j, truncPoly q (Pexp c i j) j).coeff q := by
  rw [blockCoeff_trunc]
  rfl

theorem binomialH_adjacent_derivative (c : K) (k : ℕ) :
    ((k:K)+1) * binomialH c (k+1) = -c * binomialH (c-1) k := by
  unfold binomialH
  rw [binomEval_succ, pow_succ]
  have hk : ((k : K)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp
  linear_combination -(-1:K)^k * (((k:K)+1)) * binomEval_shift c k

theorem pderiv_binomFactor_same (c : K) (j : Fin p) (k : ℕ) :
    MvPolynomial.pderiv j (binomFactorPoly c j (k+1)) =
       MvPolynomial.C (-c) * binomFactorPoly (c-1) j k := by
  rw [binomFactorPoly, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_X_self, mul_one]
  have hcast : ((k+1 : ℕ) : Poly p K) = MvPolynomial.C ((k:K)+1) := by
    push_cast
    simp
  rw [hcast, ← mul_assoc, ← map_mul, binomFactorPoly, ← mul_assoc, ← map_mul,
    mul_comm (binomialH c (k+1)), binomialH_adjacent_derivative]
  rfl

theorem pderiv_binomFactor_zero (c : K) (j : Fin p) :
    MvPolynomial.pderiv j (binomFactorPoly c j 0) = 0 := by
  simp [binomFactorPoly, MvPolynomial.pderiv_C]

theorem pderiv_binomFactor_ne (c : K) (i j : Fin p) (h : i ≠ j) (k : ℕ) :
    MvPolynomial.pderiv j (binomFactorPoly c i k) = 0 := by
  simp [binomFactorPoly, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow, h]

theorem pderiv_trunc_ne (q : ℕ) (c : K) (i j : Fin p) (h : i ≠ j)
    (k : ℕ) (hk : k ≤ q) :
    MvPolynomial.pderiv j ((truncPoly q c i).coeff k) = 0 := by
  rw [truncPoly_coeff _ _ _ _ hk, pderiv_binomFactor_ne _ _ _ h]

def derivTrunc (q : ℕ) (c : K) (j : Fin p) : Polynomial (Poly p K) :=
  Polynomial.C (MvPolynomial.C (-c)) * (Polynomial.X * truncPoly q (c-1) j)

theorem pderiv_trunc_same (q : ℕ) (c : K) (j : Fin p) (k : ℕ) (hk : k ≤ q) :
    MvPolynomial.pderiv j ((truncPoly q c j).coeff k) =
      (derivTrunc q c j).coeff k := by
  rw [truncPoly_coeff _ _ _ _ hk, derivTrunc, Polynomial.coeff_C_mul]
  cases k with
  | zero =>
    rw [pderiv_binomFactor_zero, Polynomial.coeff_X_mul_zero, mul_zero]
  | succ k =>
    rw [pderiv_binomFactor_same, Polynomial.coeff_X_mul, truncPoly_coeff _ _ _ _ (by omega)]

theorem pderiv_coeff_prod_away (q : ℕ) (b : Fin p → K) (j : Fin p)
    (s : Finset (Fin p)) (hj : j ∉ s) (k : ℕ) (hk : k ≤ q) :
    MvPolynomial.pderiv j ((∏ i ∈ s, truncPoly q (b i) i).coeff k) = 0 := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [prod_empty, Polynomial.coeff_one]
    split_ifs <;> simp [MvPolynomial.pderiv_one]
  | insert i s hi ih =>
    have hij : i ≠ j := fun h => hj (h ▸ Finset.mem_insert_self i s)
    have hjs : j ∉ s := fun h => hj (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hi, Polynomial.coeff_mul, map_sum]
    apply sum_eq_zero
    intro a ha
    have hs := Finset.mem_antidiagonal.mp ha
    rw [MvPolynomial.pderiv_mul, pderiv_trunc_ne _ _ _ _ hij _ (by omega),
      ih hjs _ (by omega), zero_mul, mul_zero, add_zero]

/-- The coefficient derivative of the actual truncated product lowers
    exactly the exponent of the differentiated factor and introduces
    the factor -b_j z. -/
theorem pderiv_block_trunc (q : ℕ) (b : Fin p → K) (j : Fin p)
    (k : ℕ) (hk : k ≤ q) :
    MvPolynomial.pderiv j ((∏ i, truncPoly q (b i) i).coeff k) =
      (Polynomial.C (MvPolynomial.C (-b j)) *
        (Polynomial.X * ∏ i, truncPoly q (lower b j i) i)).coeff k := by
  classical
  rw [← mul_prod_erase univ (fun i => truncPoly q (b i) i) (mem_univ j),
    ← mul_prod_erase univ (fun i => truncPoly q (lower b j i) i) (mem_univ j)]
  have he : (∏ i ∈ univ.erase j, truncPoly q (lower b j i) i) =
      ∏ i ∈ univ.erase j, truncPoly q (b i) i := by
    apply prod_congr rfl
    intro i hi
    simp [lower, Finset.ne_of_mem_erase hi]
  rw [he]
  simp only [lower, if_true]
  rw [← mul_assoc, ← mul_assoc]
  change MvPolynomial.pderiv j ((truncPoly q (b j) j *
      ∏ i ∈ univ.erase j, truncPoly q (b i) i).coeff k) =
    ((Polynomial.C (MvPolynomial.C (-b j)) * Polynomial.X * truncPoly q (b j-1) j) *
      ∏ i ∈ univ.erase j, truncPoly q (b i) i).coeff k
  rw [mul_assoc (Polynomial.C (MvPolynomial.C (-b j))) Polynomial.X]
  change _ = (derivTrunc q (b j) j * ∏ i ∈ univ.erase j, truncPoly q (b i) i).coeff k
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul, map_sum]
  apply sum_congr rfl
  intro a ha
  have hs := mem_antidiagonal.mp ha
  rw [MvPolynomial.pderiv_mul, pderiv_trunc_same _ _ _ _ (by omega),
    pderiv_coeff_prod_away _ _ _ _ (by simp) _ (by omega), mul_zero, add_zero]

/-- Pascal identity at the actual polynomial monomial level. -/
theorem binomFactor_pascal (c : K) (j : Fin p) (k : ℕ) :
    binomFactorPoly c j (k+1) =
      binomFactorPoly (c-1) j (k+1) -
        MvPolynomial.X j * binomFactorPoly (c-1) j k := by
  have hb : binomialH c (k+1) =
        binomialH (c-1) (k+1) - binomialH (c-1) k := by
    unfold binomialH
    rw [binomEval_pascal, pow_succ]
    ring
  simp only [binomFactorPoly, hb, map_sub, sub_mul, pow_succ]
  ring

theorem truncPoly_reciprocal_coeff (q : ℕ) (c : K) (j : Fin p)
    (k : ℕ) (hk : k ≤ q) :
    ((1-Polynomial.C (MvPolynomial.X j : Poly p K)*Polynomial.X) *
      truncPoly q (c-1) j).coeff k = (truncPoly q c j).coeff k := by
  cases k with
  | zero =>
    simp only [Polynomial.mul_coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero, sub_zero, one_mul]
    rw [truncPoly_coeff _ _ _ _ (Nat.zero_le _), truncPoly_coeff _ _ _ _ (Nat.zero_le _)]
    simp [binomFactorPoly, binomialH, binomEval_zero]
  | succ k =>
    rw [sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul, truncPoly_coeff _ _ _ _ hk,
      truncPoly_coeff _ _ _ _ (by omega), truncPoly_coeff _ _ _ _ hk]
    exact (binomFactor_pascal c j k).symm

/-- Equality through the truncation degree is preserved by multiplying
    by any other truncated factors. -/
theorem polyCoeff_mul_congr_left {q : ℕ} {f g : Polynomial (Poly p K)}
    (h : ∀ k ≤ q, f.coeff k = g.coeff k) (t : Polynomial (Poly p K))
    (k : ℕ) (hk : k ≤ q) : (f*t).coeff k = (g*t).coeff k := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  apply sum_congr rfl
  intro a ha
  have hs := mem_antidiagonal.mp ha
  rw [h _ (by omega)]

theorem lower_trunc_reciprocal (q : ℕ) (b : Fin p → K) (j : Fin p)
    (k : ℕ) (hk : k ≤ q) :
    ((1-Polynomial.C (MvPolynomial.X j : Poly p K)*Polynomial.X) *
      ∏ i, truncPoly q (lower b j i) i).coeff k =
      (∏ i, truncPoly q (b i) i).coeff k := by
  classical
  rw [← mul_prod_erase univ (fun i => truncPoly q (lower b j i) i) (mem_univ j),
    ← mul_prod_erase univ (fun i => truncPoly q (b i) i) (mem_univ j)]
  have he : (∏ i ∈ univ.erase j, truncPoly q (lower b j i) i) =
      ∏ i ∈ univ.erase j, truncPoly q (b i) i := by
    apply prod_congr rfl
    intro i hi
    simp [lower, Finset.ne_of_mem_erase hi]
  rw [he]
  simp only [lower, if_true]
  rw [← mul_assoc]
  exact polyCoeff_mul_congr_left (fun k hk => truncPoly_reciprocal_coeff q (b j) j k hk) _ _ hk

theorem lower_Pexp_comm (c : K) (i j : Fin p) (hij : i ≠ j) :
    lower (Pexp c i) j = lower (Pexp c j) i := by
  funext a
  by_cases hai : a=i
  · subst a
    simp [lower, Pexp, hij]
  · by_cases haj : a=j
    · subst a
      simp [lower, Pexp, hai]
    · simp [lower, Pexp, hai, haj]

/-- The actual difference of the two degree-q singular block
    polynomials, derived from lowering either of the two reciprocal
    factors in their finite coefficient model. -/
theorem blockPolynomial_difference (q : ℕ) (c : K) (i j : Fin p) (hij : i ≠ j) :
    blockPolynomial q c i - blockPolynomial q c j =
      (MvPolynomial.X i - MvPolynomial.X j) *
        (Polynomial.X * ∏ a, truncPoly q (lower (Pexp c i) j a) a).coeff q := by
  rw [blockPolynomial_trunc, blockPolynomial_trunc]
  let L := ∏ a, truncPoly q (lower (Pexp c i) j a) a
  have hi := lower_trunc_reciprocal q (Pexp c i) j q le_rfl
  have hj := lower_trunc_reciprocal q (Pexp c j) i q le_rfl
  rw [← lower_Pexp_comm c i j hij] at hj
  change ((1-Polynomial.C (MvPolynomial.X j : Poly p K)*Polynomial.X) * L).coeff q = _ at hi
  change ((1-Polynomial.C (MvPolynomial.X i : Poly p K)*Polynomial.X) * L).coeff q = _ at hj
  rw [← hi, ← hj]
  change _ = (MvPolynomial.X i - MvPolynomial.X j) * (Polynomial.X * L).coeff q
  simp only [sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul]
  ring

/-- The exact off-diagonal Dunkl differential identity on the genuine
    blockPolynomial (not an abstract derivative readout). -/
theorem blockPolynomial_dunkl_offdiag (q : ℕ) (c : K) (i j : Fin p) (hij : i ≠ j) :
    (MvPolynomial.X j - MvPolynomial.X i) * MvPolynomial.pderiv j (blockPolynomial q c i) =
      MvPolynomial.C c * (blockPolynomial q c i - blockPolynomial q c j) := by
  rw [blockPolynomial_difference q c i j hij, blockPolynomial_trunc,
    pderiv_block_trunc q (Pexp c i) j q le_rfl, Polynomial.coeff_C_mul]
  rw [Pexp, if_neg (Ne.symm hij)]
  rw [map_neg]
  ring

/-- Changing the finite truncation cutoff does not change coefficients
    up through the smaller cutoff, even after taking products. -/
theorem coeff_prod_trunc_same (q r : ℕ) (b : Fin p → K) (s : Finset (Fin p))
    (k : ℕ) (hkq : k ≤ q) (hkr : k ≤ r) :
    (∏ i ∈ s, truncPoly q (b i) i).coeff k =
      (∏ i ∈ s, truncPoly r (b i) i).coeff k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, Polynomial.coeff_mul, Polynomial.coeff_mul]
    apply sum_congr rfl
    intro a ha
    have hs := mem_antidiagonal.mp ha
    rw [truncPoly_coeff _ _ _ _ (by omega), truncPoly_coeff _ _ _ _ (by omega),
      ih _ (by omega) (by omega)]

theorem coeff_all_trunc_eq (q : ℕ) (b : Fin p → K) (k : ℕ) (hk : k ≤ q) :
    (∏ i, truncPoly q (b i) i).coeff k = blockCoeff k b := by
  rw [coeff_prod_trunc_same q k b univ k hk le_rfl, blockCoeff_trunc]

/-- Weighted lowering of one generalized binomial monomial. -/
theorem binomFactor_weighted_lower (c : K) (j : Fin p) (k : ℕ) :
    MvPolynomial.C c * binomFactorPoly (c-1) j k =
      MvPolynomial.C (c-(k:K)) * binomFactorPoly c j k := by
  unfold binomFactorPoly
  rw [← mul_assoc, ← map_mul, binomialH_shift, map_mul, mul_assoc]

theorem term_weighted_lower {q : ℕ} (b : Fin p → K)
    (a : Fin p → Fin (q+1)) (j : Fin p) :
    MvPolynomial.C (b j) * (∏ i, binomFactorPoly (lower b j i) i (a i).val) =
      MvPolynomial.C (b j-(a j).val) * ∏ i, binomFactorPoly (b i) i (a i).val := by
  classical
  rw [← mul_prod_erase univ (fun i => binomFactorPoly (lower b j i) i (a i).val) (mem_univ j),
    ← mul_prod_erase univ (fun i => binomFactorPoly (b i) i (a i).val) (mem_univ j)]
  have h : (∏ i ∈ univ.erase j, binomFactorPoly (lower b j i) i (a i).val) =
      ∏ i ∈ univ.erase j, binomFactorPoly (b i) i (a i).val := by
    apply prod_congr rfl
    intro i hi
    simp [lower, Finset.ne_of_mem_erase hi]
  rw [h]
  simp only [lower, if_true]
  rw [← mul_assoc, binomFactor_weighted_lower, mul_assoc]

/-- The weighted total of lowering each exponent depends only on
    the total exponent and the actual homogeneous coefficient degree. -/
theorem sum_lower_blockCoeff (q : ℕ) (b : Fin p → K) :
    (∑ j, MvPolynomial.C (b j) * blockCoeff q (lower b j)) =
      MvPolynomial.C ((∑ j, b j) - (q:K)) * blockCoeff q b := by
  simp only [blockCoeff, mul_sum, term_weighted_lower, sum_comm (s:=univ)]
  apply sum_congr rfl
  intro a ha
  rw [← sum_mul, ← map_sum, sum_sub_distrib]
  have hsum : (∑ i : Fin p, ((a i).val:K)) = q := by
    exact_mod_cast (mem_blockIndices a).mp ha
  rw [hsum]

/-- Exact sum of coordinate derivatives for a positive-degree
    block coefficient, prior to imposing the Cherednik level. -/
theorem sum_pderiv_blockCoeff_succ (q : ℕ) (b : Fin p → K) :
    (∑ j, MvPolynomial.pderiv j (blockCoeff (q+1) b)) =
      - (MvPolynomial.C ((∑ j, b j) - (q:K)) * blockCoeff q b) := by
  have h : ∀ j, MvPolynomial.pderiv j (blockCoeff (q+1) b) =
      -(MvPolynomial.C (b j) * blockCoeff q (lower b j)) := by
    intro j
    rw [← blockCoeff_trunc (q+1), pderiv_block_trunc _ _ _ _ le_rfl,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      coeff_all_trunc_eq _ _ _ (by omega), map_neg, neg_mul]
  simp_rw [h, sum_neg_distrib, sum_lower_blockCoeff]

theorem sum_Pexp (c : K) (i : Fin p) :
    (∑ j, Pexp c i j) = (p:K)*c - 1 := by
  have h : ∀ j, Pexp c i j = c - (if j=i then 1 else 0) := by
    intro j
    by_cases hj : j=i <;> simp [Pexp, hj]
  simp_rw [h, sum_sub_distrib]
  simp [sum_const, nsmul_eq_mul]

/-- At pc=q the actual normalized block polynomial is killed by the
    sum of all partial derivatives (centered variables). -/
theorem sum_pderiv_blockPolynomial_zero {q : ℕ} (c : K) (i : Fin p)
    (hpq : (p:K)*c=(q:K)) :
    (∑ j, MvPolynomial.pderiv j (blockPolynomial q c i)) = 0 := by
  cases q with
  | zero =>
    rw [blockPolynomial_trunc]
    apply sum_eq_zero
    intro j hj
    rw [pderiv_block_trunc _ _ _ _ le_rfl, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul_zero, mul_zero]
  | succ q =>
    change (∑ j, MvPolynomial.pderiv j (blockCoeff (q+1) (Pexp c i))) = 0
    rw [sum_pderiv_blockCoeff_succ, sum_Pexp, hpq]
    push_cast
    have H : ((q:K)+1-1-(q:K)) = 0 := by ring
    rw [H, map_zero, zero_mul, neg_zero]

/-- The sum of formal partial derivatives of one coordinate variable
    is exactly one, via the literal Kronecker-delta derivative. -/
theorem total_pderiv_X (a : Fin p) :
    (∑ j : Fin p, MvPolynomial.pderiv j (MvPolynomial.X a : Poly p K)) = 1 := by
  rw [sum_eq_single a]
  · exact MvPolynomial.pderiv_X_self _
  · intro j hj hne
    exact MvPolynomial.pderiv_X_of_ne (Ne.symm hne)
  · simp

theorem total_pderiv_mul_X (P : Poly p K) (a : Fin p) :
    (∑ j, MvPolynomial.pderiv j (P * MvPolynomial.X a)) =
      (∑ j, MvPolynomial.pderiv j P) * MvPolynomial.X a + P := by
  simp only [MvPolynomial.pderiv_mul, sum_add_distrib, ← sum_mul, ← mul_sum,
    total_pderiv_X, mul_one]

/-- Evaluate along the actual simultaneous-translation affine line,
    retaining the translation parameter as a polynomial variable. -/
def translationHom (x : Fin p → K) : Poly p K →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C (fun j => Polynomial.C (x j) + Polynomial.X)

theorem translationHom_X (x : Fin p → K) (j : Fin p) :
    translationHom x (MvPolynomial.X j) = Polynomial.C (x j) + Polynomial.X :=
  MvPolynomial.eval₂Hom_X' _ _ _

/-- Chain rule for the simultaneous coordinate-translation line. -/
theorem derivative_translationHom (x : Fin p → K) (P : Poly p K) :
    Polynomial.derivative (translationHom x P) =
      translationHom x (∑ j, MvPolynomial.pderiv j P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp [translationHom, MvPolynomial.pderiv_C]
  | add P Q hP hQ =>
    simp only [map_add, sum_add_distrib, hP, hQ]
  | mul_X P a hP =>
    rw [total_pderiv_mul_X, map_mul, Polynomial.derivative_mul, hP, map_add, map_mul,
      translationHom_X, Polynomial.derivative_add, Polynomial.derivative_C,
      Polynomial.derivative_X, zero_add, mul_one]

theorem eval_translationHom (x : Fin p → K) (P : Poly p K) (t : K) :
    (translationHom x P).eval t = MvPolynomial.eval (fun j => x j + t) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [translationHom]
  | add P Q hP hQ => simp only [map_add, Polynomial.eval_add, hP, hQ]
  | mul_X P a hP =>
    rw [map_mul, Polynomial.eval_mul, hP, translationHom_X,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      map_mul, MvPolynomial.eval_X]

/-- A polynomial killed by the sum of partial derivatives is invariant
    along every actual simultaneous-translation line, since the
    one-variable derivative vanishes in characteristic zero. -/
theorem simultaneous_translation_of_sum_pderiv (P : Poly p K)
    (hp : (∑ j, MvPolynomial.pderiv j P) = 0)
    (x : Fin p → K) (t : K) :
    MvPolynomial.eval (fun j => x j+t) P = MvPolynomial.eval x P := by
  have hD : Polynomial.derivative (translationHom x P) = 0 := by
    rw [derivative_translationHom, hp, map_zero]
  have hC := Polynomial.eq_C_of_derivative_eq_zero hD
  have hEq : (translationHom x P).eval t = (translationHom x P).eval 0 := by
    rw [hC, Polynomial.eval_C, Polynomial.eval_C]
  rw [eval_translationHom, eval_translationHom] at hEq
  simpa using hEq

/-- The actual normalized block generator is translation invariant at
    pc=q, not merely a formal solution to the off-diagonal equation. -/
theorem blockPolynomial_translation {q : ℕ} (c : K) (i : Fin p)
    (hpq : (p:K)*c=(q:K)) (x : Fin p → K) (t : K) :
    MvPolynomial.eval (fun j => x j+t) (blockPolynomial q c i) =
      MvPolynomial.eval x (blockPolynomial q c i) :=
  simultaneous_translation_of_sum_pderiv _ (sum_pderiv_blockPolynomial_zero c i hpq) x t

theorem Pcoeff_translation {q : ℕ} (c : K) (i : Fin p)
    (hpq : (p:K)*c=(q:K)) (x : Fin p → K) (t : K) :
    Pcoeff q c (fun j => x j+t) i = Pcoeff q c x i := by
  rw [← eval_blockPolynomial, ← eval_blockPolynomial]
  exact blockPolynomial_translation c i hpq x t

end
end AVCheck.ActualBlockDunkl
