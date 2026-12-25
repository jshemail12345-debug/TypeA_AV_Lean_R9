import AVCheck.ActualSymmetric
import Mathlib.Analysis.Complex.Polynomial.Basic
import AVCheck.Symbols

/-! Exact finite coefficient formulas for the centered small-block
Cherednik generators.  The actual polynomial is obtained by taking
the degree-q part of the product of generalized binomial series. -/

namespace AVCheck.ActualBlockNormalization

open scoped BigOperators
open Finset AVCheck.High AVCheck.ActualSymmetric
variable {K : Type*} [Field K] [CharZero K]

theorem binomEval_shift (c : K) (k : ℕ) :
    c * binomEval (c-1) k = (c-(k:K)) * binomEval c k := by
  induction k with
  | zero => simp [binomEval_zero]
  | succ k ih =>
    rw [binomEval_succ, binomEval_succ]
    push_cast
    have h : ((k : K)+1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
    field_simp
    linear_combination (c-1-(k:K)) * ih

theorem binomialH_shift (c : K) (k : ℕ) :
    c * binomialH (c-1) k = (c-(k:K)) * binomialH c k := by
  unfold binomialH
  linear_combination (-1:K)^k * binomEval_shift c k

theorem binomEval_ne_zero_of_noninteger (c : K) (k : ℕ)
    (h : ∀ j : ℕ, j < k → c ≠ (j:K)) : binomEval c k ≠ 0 := by
  unfold binomEval
  apply mul_ne_zero
  · exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  · exact Finset.prod_ne_zero_iff.mpr (fun j hj => sub_ne_zero.mpr (h j (mem_range.mp hj)))

/-- Multi-indices of exact degree q in the p block variables. -/
def blockIndices (p q : ℕ) : Finset (Fin p → Fin (q+1)) :=
  univ.filter (fun a => ∑ i, (a i).val = q)

@[simp] theorem mem_blockIndices {p q : ℕ} (a : Fin p → Fin (q+1)) :
    a ∈ blockIndices p q ↔ ∑ i, (a i).val = q := by
  simp [blockIndices]

def factor (c : K) (x : K) (k : ℕ) : K := binomialH c k * x^k

/-- Coefficient of the product (1-zx_j)^c. -/
def Hcoeff {p : ℕ} (q : ℕ) (c : K) (x : Fin p → K) : K :=
  ∑ a ∈ blockIndices p q, ∏ j, factor c (x j) (a j).val

/-- The same coefficient with the exponent at i reduced by one,
as in H(z)/(1-zx_i). -/
def Pcoeff {p : ℕ} (q : ℕ) (c : K) (x : Fin p → K) (i : Fin p) : K :=
  ∑ a ∈ blockIndices p q, ∏ j, factor (if j=i then c-1 else c) (x j) (a j).val

theorem factor_shift (c x : K) (k : ℕ) :
    c * factor (c-1) x k = (c-(k:K)) * factor c x k := by
  unfold factor
  linear_combination x^k * binomialH_shift c k

theorem term_shift {p q : ℕ} (c : K) (x : Fin p → K)
    (a : Fin p → Fin (q+1)) (i : Fin p) :
    c * (∏ j, factor (if j=i then c-1 else c) (x j) (a j).val) =
      (c-(a i).val) * ∏ j, factor c (x j) (a j).val := by
  classical
  rw [← Finset.mul_prod_erase univ (fun j => factor (if j=i then c-1 else c) (x j) (a j).val) (mem_univ i),
      ← Finset.mul_prod_erase univ (fun j => factor c (x j) (a j).val) (mem_univ i)]
  simp only [if_true]
  have he : (∏ j ∈ univ.erase i, factor (if j=i then c-1 else c) (x j) (a j).val) =
      ∏ j ∈ univ.erase i, factor c (x j) (a j).val := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [if_neg (Finset.ne_of_mem_erase hj)]
  rw [he, ← mul_assoc, factor_shift, mul_assoc]

theorem Pcoeff_weighted {p : ℕ} (q : ℕ) (c : K) (x : Fin p → K) (i : Fin p) :
    c * Pcoeff q c x i =
      ∑ a ∈ blockIndices p q, (c-(a i).val) * ∏ j, factor c (x j) (a j).val := by
  simp only [Pcoeff, Finset.mul_sum, term_shift]

/-- Exact relation sum_i P_i=0 at pc=q, without a relation premise. -/
theorem sum_Pcoeff_zero {p q : ℕ} (c : K) (x : Fin p → K)
    (hc : c ≠ 0) (hpq : (p:K)*c=(q:K)) :
    ∑ i, Pcoeff q c x i = 0 := by
  apply (mul_eq_zero.mp ?_).resolve_left hc
  rw [Finset.mul_sum]
  simp only [Pcoeff_weighted]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a ha
  rw [← Finset.sum_mul, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum : (∑ i : Fin p, ((a i).val : K)) = q := by
    exact_mod_cast (mem_blockIndices a).mp ha
  rw [hpq, hsum, sub_self, zero_mul]

/-- A literal polynomial model of every block generator in p variables. -/
noncomputable def blockPolynomial {p : ℕ} (q : ℕ) (c : K) (i : Fin p) :
    MvPolynomial (Fin p) K :=
  ∑ a ∈ blockIndices p q, ∏ j,
    MvPolynomial.C (binomialH (if j=i then c-1 else c) (a j).val) *
       MvPolynomial.X j ^ (a j).val

theorem eval_blockPolynomial {p : ℕ} (q : ℕ) (c : K) (x : Fin p → K) (i : Fin p) :
    MvPolynomial.eval x (blockPolynomial q c i) = Pcoeff q c x i := by
  simp [blockPolynomial, Pcoeff, factor, map_sum, map_prod]

theorem sum_blockPolynomial_zero {p q : ℕ} (c : ℂ)
    (hc : c ≠ 0) (hpq : (p:ℂ)*c=(q:ℂ)) :
    ∑ i : Fin p, blockPolynomial q c i = 0 := by
  apply MvPolynomial.funext
  intro x
  simp [map_sum, eval_blockPolynomial, sum_Pcoeff_zero c x hc hpq]


section PolynomialCoefficient
open Polynomial

/-- The finite truncation of (1-zx)^c through degree q. -/
noncomputable def truncatedFactor (q : ℕ) (c x : K) : K[X] :=
  ∑ k : Fin (q+1), C (factor c x k.val) * X^k.val

theorem coeff_truncatedProduct {p : ℕ} (q : ℕ) (c x : Fin p → K) :
    (∏ i, truncatedFactor q (c i) (x i)).coeff q =
      ∑ a ∈ blockIndices p q, ∏ j, factor (c j) (x j) (a j).val := by
  classical
  unfold truncatedFactor
  rw [Fintype.prod_sum]
  rw [Polynomial.finset_sum_coeff]
  unfold blockIndices
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.prod_mul_distrib, ← map_prod]
  rw [Finset.prod_pow_eq_pow_sum]
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hh hh2 hh2
  · rfl
  · omega
  · omega
  · rfl

theorem Pcoeff_truncated {p : ℕ} (q : ℕ) (c : K) (x : Fin p → K) (i : Fin p) :
    Pcoeff q c x i =
      (∏ j, truncatedFactor q (if j=i then c-1 else c) (x j)).coeff q := by
  rw [coeff_truncatedProduct]
  rfl

theorem Hcoeff_truncated {p : ℕ} (q : ℕ) (c : K) (x : Fin p → K) :
    Hcoeff q c x = (∏ j, truncatedFactor q c (x j)).coeff q := by
  rw [coeff_truncatedProduct]
  rfl

end PolynomialCoefficient

section Reciprocal
open Polynomial

theorem truncatedFactor_coeff (q : ℕ) (c x : K) (n : ℕ) (hn : n ≤ q) :
    (truncatedFactor q c x).coeff n = factor c x n := by
  classical
  let j : Fin (q+1) := ⟨n, Nat.lt_succ_of_le hn⟩
  simp only [truncatedFactor, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp [j]
  · intro b hb hbj
    have hne : n ≠ b.val := by
      intro he
      apply hbj
      apply Fin.ext
      exact he.symm
    simp [hne]
  · simp

theorem truncatedFactor_coeff_zero (q : ℕ) (c x : K) :
    (truncatedFactor q c x).coeff 0 = 1 := by
  rw [truncatedFactor_coeff _ _ _ _ (Nat.zero_le _)]
  simp [factor, binomialH, binomEval_zero]

theorem factor_pascal (c x : K) (n : ℕ) :
    factor c x (n+1) =
      factor (c-1) x (n+1) - x*factor (c-1) x n := by
  simp only [factor, binomialH, binomEval_pascal c n, pow_succ]
  ring

theorem truncate_reciprocal_coeff (q : ℕ) (c x : K) (n : ℕ) (hn : n ≤ q) :
    ((1-C x*X) * truncatedFactor q (c-1) x).coeff n =
      (truncatedFactor q c x).coeff n := by
  cases n with
  | zero =>
    simp [Polynomial.mul_coeff_zero, truncatedFactor_coeff_zero]
  | succ n =>
    rw [sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
    rw [truncatedFactor_coeff _ _ _ _ hn, truncatedFactor_coeff _ _ _ _ (by omega),
        truncatedFactor_coeff _ _ _ _ hn]
    exact (factor_pascal c x n).symm

theorem coeff_mul_congr_left {q : ℕ} {f g : K[X]}
    (h : ∀ n ≤ q, f.coeff n = g.coeff n) (t : K[X]) (n : ℕ) (hn : n ≤ q) :
    (f*t).coeff n = (g*t).coeff n := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro z hz
  have he : z.1+z.2=n := Finset.mem_antidiagonal.mp hz
  rw [h z.1 (by omega)]

/-- The product with one exponent lowered is exactly the reciprocal
series through every degree we use, not an unrelated coefficient model. -/
theorem product_reciprocal_coeff {p : ℕ} (q : ℕ) (c : K)
    (x : Fin p → K) (i : Fin p) (n : ℕ) (hn : n ≤ q) :
    ((1-C (x i)*X) * ∏ j, truncatedFactor q (if j=i then c-1 else c) (x j)).coeff n =
      (∏ j, truncatedFactor q c (x j)).coeff n := by
  classical
  rw [← Finset.mul_prod_erase univ (fun j => truncatedFactor q (if j=i then c-1 else c) (x j)) (mem_univ i),
      ← Finset.mul_prod_erase univ (fun j => truncatedFactor q c (x j)) (mem_univ i)]
  simp only [if_true]
  have he : (∏ j ∈ univ.erase i, truncatedFactor q (if j=i then c-1 else c) (x j)) =
      ∏ j ∈ univ.erase i, truncatedFactor q c (x j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [if_neg (Finset.ne_of_mem_erase hj)]
  rw [he, ← mul_assoc]
  exact coeff_mul_congr_left (fun k hk => truncate_reciprocal_coeff q c (x i) k hk) _ _ hn

theorem product_reciprocal_Horner {p : ℕ} (q : ℕ) (c : K) (x : Fin p → K)
    (i : Fin p) (n : ℕ) (hn : n ≤ q) :
    (∏ j, truncatedFactor q (if j=i then c-1 else c) (x j)).coeff n =
      B (fun k => (∏ j, truncatedFactor q c (x j)).coeff k) (x i) n := by
  induction n with
  | zero =>
    rw [B_zero]
    simp [Polynomial.coeff_zero_prod, truncatedFactor_coeff_zero]
  | succ n ih =>
    have h := product_reciprocal_coeff q c x i (n+1) hn
    rw [sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul] at h
    rw [B_succ]
    rw [ih (by omega)] at h
    simp only [smul_eq_mul, mul_one]
    linear_combination h

theorem Pcoeff_Horner {p : ℕ} (q : ℕ) (c : K) (x : Fin p → K) (i : Fin p) :
    Pcoeff q c x i = B (fun k => (∏ j, truncatedFactor q c (x j)).coeff k) (x i) q := by
  rw [Pcoeff_truncated, product_reciprocal_Horner _ _ _ _ _ le_rfl]

theorem factor_zero_x (c : K) (q : ℕ) :
    factor c 0 q = if q=0 then 1 else 0 := by
  cases q with
  | zero => simp [factor, binomialH, binomEval_zero]
  | succ q => simp [factor]

theorem truncatedFactor_zero_x (q : ℕ) (c : K) : truncatedFactor q c 0 = 1 := by
  unfold truncatedFactor
  simp only [factor_zero_x]
  rw [Finset.sum_eq_single (0 : Fin (q+1))]
  · simp
  · intro b hb h
    have hb0 : b.val ≠ 0 := fun hb0 => h (Fin.ext hb0)
    simp [hb0]
  · simp

/-- The specified probe really has the single falling-factorial value
in the paper, with all other block variables zero. -/
theorem Pcoeff_unit_probe {p : ℕ} (q : ℕ) (c : K) (i : Fin p) :
    Pcoeff q c (fun j => if j=i then 1 else 0) i =
      (-1:K)^q * binomEval (c-1) q := by
  classical
  rw [Pcoeff_truncated, ← Finset.mul_prod_erase univ
    (fun j => truncatedFactor q (if j=i then c-1 else c) (if j=i then 1 else 0)) (mem_univ i)]
  simp only [if_true]
  have h : (∏ j ∈ univ.erase i, truncatedFactor q (if j=i then c-1 else c)
      (if j=i then 1 else 0)) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    simp [if_neg (Finset.ne_of_mem_erase hj), truncatedFactor_zero_x]
  rw [h, mul_one, truncatedFactor_coeff _ _ _ _ le_rfl]
  simp [factor, binomialH]

theorem blockPolynomial_ne_zero {p : ℕ} (q : ℕ) (c : K) (i : Fin p)
    (hc : ∀ j : ℕ, j < q → c-1 ≠ (j:K)) :
    blockPolynomial q c i ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval (fun j => if j=i then 1 else 0)) h
  rw [eval_blockPolynomial, map_zero, Pcoeff_unit_probe] at he
  exact (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (binomEval_ne_zero_of_noninteger _ _ hc)) he

end Reciprocal

section Truncation
open Polynomial

theorem coeff_prod_congr_le {ι : Type*} [DecidableEq ι] (S : Finset ι)
    {f g : ι → K[X]} {q : ℕ} (h : ∀ i ∈ S, ∀ n ≤ q, (f i).coeff n=(g i).coeff n) :
    ∀ n ≤ q, (∏ i ∈ S, f i).coeff n = (∏ i ∈ S, g i).coeff n := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    intro n hn
    simp only [Finset.prod_insert ha]
    calc
      _ = (g a * ∏ i ∈ S, f i).coeff n :=
        coeff_mul_congr_left (h a (mem_insert_self _ _)) _ n hn
      _ = (g a * ∏ i ∈ S, g i).coeff n := by
        rw [mul_comm (g a), mul_comm (g a)]
        exact coeff_mul_congr_left (ih (fun i hi => h i (mem_insert_of_mem hi))) _ n hn

theorem truncatedProduct_coeff_le {p : ℕ} (q n : ℕ) (hn : n ≤ q) (a x : Fin p → K) :
    (∏ i, truncatedFactor q (a i) (x i)).coeff n =
      (∏ i, truncatedFactor n (a i) (x i)).coeff n := by
  apply coeff_prod_congr_le univ _ n le_rfl
  intro i hi k hk
  rw [truncatedFactor_coeff _ _ _ _ (le_trans hk hn), truncatedFactor_coeff _ _ _ _ hk]

/-- Cut a polynomial to its coefficients in degrees at most q. -/
noncomputable def cut (q : ℕ) (F : K[X]) : K[X] :=
  ∑ i : Fin (q+1), C (F.coeff i.val) * X^i.val

theorem cut_coeff (q : ℕ) (F : K[X]) (n : ℕ) :
    (cut q F).coeff n = if n ≤ q then F.coeff n else 0 := by
  classical
  simp only [cut, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
  split_ifs with hn
  · let i : Fin (q+1) := ⟨n,Nat.lt_succ_of_le hn⟩
    rw [Finset.sum_eq_single i]
    · simp [i]
    · intro b hb h
      have hn : n ≠ b.val := fun he => h (Fin.ext he.symm)
      simp [hn]
    · simp
  · apply Finset.sum_eq_zero
    intro i hi
    have hne : n ≠ i.val := by omega
    simp [hne]

noncomputable def Hcut {p : ℕ} (q : ℕ) (c : K) (x : Fin p → K) : K[X] :=
  cut q (∏ j, truncatedFactor q c (x j))

noncomputable def Pcut {p : ℕ} (q : ℕ) (c : K) (x : Fin p → K) (i : Fin p) : K[X] :=
  cut q (∏ j, truncatedFactor q (if j=i then c-1 else c) (x j))

theorem Hcut_coeff_le {p : ℕ} (q n : ℕ) (hn : n ≤ q) (c : K) (x : Fin p → K) :
    (Hcut q c x).coeff n = Hcoeff n c x := by
  rw [Hcut, cut_coeff, if_pos hn, truncatedProduct_coeff_le q n hn, Hcoeff_truncated]

theorem Pcut_coeff_le {p : ℕ} (q n : ℕ) (hn : n ≤ q) (c : K) (x : Fin p → K) (i : Fin p) :
    (Pcut q c x i).coeff n = Pcoeff n c x i := by
  rw [Pcut, cut_coeff, if_pos hn, truncatedProduct_coeff_le q n hn, Pcoeff_truncated]

theorem Hcut_coeff_gt {p : ℕ} (q n : ℕ) (hn : q < n) (c : K) (x : Fin p → K) :
    (Hcut q c x).coeff n = 0 := by
  simp [Hcut, cut_coeff, not_le.mpr hn]

theorem Pcut_coeff_gt {p : ℕ} (q n : ℕ) (hn : q < n) (c : K) (x : Fin p → K) (i : Fin p) :
    (Pcut q c x i).coeff n = 0 := by
  simp [Pcut, cut_coeff, not_le.mpr hn]

theorem Hcut_coeff_zero {p : ℕ} (q : ℕ) (c : K) (x : Fin p → K) :
    (Hcut q c x).coeff 0=1 := by
  simp [Hcut,cut_coeff,Polynomial.coeff_zero_prod,truncatedFactor_coeff_zero]

theorem Hcut_ne_zero {p : ℕ} (q : ℕ) (c : K) (x : Fin p → K) :
    Hcut q c x ≠ 0 := by
  intro he
  have h := Hcut_coeff_zero q c x
  simp [he] at h

/-- At a common zero of the small block generators, each reciprocal
truncation is an exact polynomial quotient, not just an equality mod z^(q+1). -/
theorem Pcut_exact_division {p : ℕ} (q : ℕ) (c : K) (x : Fin p → K)
    (i : Fin p) (hz : Pcoeff q c x i=0) :
    (1-C (x i)*X) * Pcut q c x i = Hcut q c x := by
  classical
  ext n
  cases n with
  | zero =>
    simp [Hcut,Pcut,cut_coeff,Polynomial.mul_coeff_zero,Polynomial.coeff_zero_prod,truncatedFactor_coeff_zero]
  | succ n =>
    rw [sub_mul,one_mul,Polynomial.coeff_sub,mul_assoc,Polynomial.coeff_C_mul,Polynomial.coeff_X_mul]
    by_cases hn : n+1 ≤ q
    · have h := product_reciprocal_coeff q c x i (n+1) hn
      rw [sub_mul,one_mul,Polynomial.coeff_sub,mul_assoc,Polynomial.coeff_C_mul,Polynomial.coeff_X_mul] at h
      simp only [Pcut,Hcut,cut_coeff,if_pos hn, if_pos (show n≤q by omega)]
      exact h
    · rw [Pcut_coeff_gt q (n+1) (by omega), Hcut_coeff_gt q (n+1) (by omega)]
      by_cases he : n=q
      · subst n
        rw [Pcut_coeff_le q q le_rfl, hz]
        ring
      · rw [Pcut_coeff_gt q n (by omega)]
        ring

theorem sum_Pcoeff_weighted {p n : ℕ} (c : K) (x : Fin p → K) :
    c * (∑ i, Pcoeff n c x i) = ((p:K)*c-(n:K))*Hcoeff n c x := by
  rw [Finset.mul_sum]
  simp only [Pcoeff_weighted]
  rw [Finset.sum_comm, Hcoeff, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.sum_mul, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum : (∑ i : Fin p, ((a i).val : K)) = n := by
    exact_mod_cast (mem_blockIndices a).mp ha
  rw [hsum]

/-- The exact Euler coefficient identity in the paper, as a polynomial
identity after truncation. -/
theorem Euler_Hcut {p : ℕ} (q : ℕ) (c : K) (x : Fin p → K) :
    X * (Hcut q c x).derivative =
      C ((p:K)*c)*Hcut q c x-C c*(∑ i, Pcut q c x i) := by
  ext n
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.finset_sum_coeff]
  have hder : (X * (Hcut q c x).derivative).coeff n =
      (n:K)*(Hcut q c x).coeff n := by
    cases n with
    | zero => simp
    | succ n => rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; push_cast; ring
  rw [hder]
  by_cases hn : n≤q
  · rw [Hcut_coeff_le q n hn, Finset.sum_congr rfl (fun i hi => Pcut_coeff_le q n hn c x i)]
    have h := sum_Pcoeff_weighted (n:=n) c x
    linear_combination h
  · rw [Hcut_coeff_gt q n (by omega), Finset.sum_eq_zero (fun i hi => Pcut_coeff_gt q n (by omega) c x i)]
    ring

theorem Hcut_derivative_identity {p : ℕ} (q : ℕ) (c : K) (x : Fin p → K)
    (hz : ∀ i, Pcoeff q c x i=0) :
    (Hcut q c x).derivative = - C c * ∑ i, C (x i) * Pcut q c x i := by
  apply mul_left_cancel₀ (show (X : K[X]) ≠ 0 from X_ne_zero)
  rw [Euler_Hcut]
  calc
    _ = C c * (∑ i : Fin p, (Hcut q c x-Pcut q c x i)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, map_mul]
      rw [← Polynomial.C_eq_natCast]
      ring
    _ = _ := by
      have h : ∀ i : Fin p, Hcut q c x-Pcut q c x i =
          -(C (x i)*X*Pcut q c x i) := by
        intro i
        rw [← Pcut_exact_division q c x i (hz i)]
        ring
      simp_rw [h]
      rw [Finset.sum_neg_distrib, mul_neg, ← neg_mul]
      have he : (∑ i : Fin p, C (x i)*X*Pcut q c x i) =
          X * ∑ i, C (x i)*Pcut q c x i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      rw [he]
      ring

end Truncation

section Radical
open Polynomial
variable [DecidableEq K]

theorem linearFactor_ne_zero (u : K) : (1-C u*X : K[X]) ≠ 0 := by
  intro h
  have he := congrArg (fun p : K[X] => p.coeff 0) h
  simp at he

theorem linearFactor_eq_root (u : K) (hu : u ≠ 0) :
    (1-C u*X : K[X]) = -C u * (X-C u⁻¹) := by
  have h : C u * C u⁻¹ = (1:K[X]) := by
    rw [← map_mul, mul_inv_cancel₀ hu, map_one]
  linear_combination -h

theorem linearFactor_multiplicity_le (a u : K) :
    (1-C u*X : K[X]).rootMultiplicity a ≤ 1 := by
  by_cases har : (1-C u*X : K[X]).IsRoot a
  · have hu : u ≠ 0 := by
      intro h
      simp [Polynomial.IsRoot,h] at har
    have hval : a = u⁻¹ := by
      have h : 1-u*a=0 := by simpa [Polynomial.IsRoot] using har
      have h2 : (u*a)*u⁻¹=u⁻¹ := by linear_combination -u⁻¹*h
      rw [mul_comm u a,mul_assoc,mul_inv_cancel₀ hu,mul_one] at h2
      exact h2
    rw [hval,linearFactor_eq_root u hu]
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (neg_ne_zero.mpr (Polynomial.C_ne_zero.mpr hu)) (X_sub_C_ne_zero _))]
    rw [← map_neg, Polynomial.rootMultiplicity_C, Polynomial.rootMultiplicity_X_sub_C_self]
  · rw [Polynomial.rootMultiplicity_eq_zero har]
    omega

/-- At a nonzero coordinate value u the order of the zero of H at 1/u
equals c times its multiplicity in the block. This is an algebraic
logarithmic-derivative computation, with no appeal to the desired
radical statement. -/
theorem root_order_eq_frequency {p : ℕ} (q : ℕ) (c : K) (x : Fin p → K)
    (hz : ∀ i, Pcoeff q c x i=0) (i0 : Fin p) (hu : x i0 ≠ 0) :
    ((Hcut q c x).rootMultiplicity (x i0)⁻¹ : K) =
      c * ((univ.filter (fun i : Fin p => x i=x i0)).card : K) := by
  classical
  let H := Hcut q c x
  let P := Pcut q c x
  let u := x i0
  let a := u⁻¹
  let A : K[X] := X-C a
  let l := H.rootMultiplicity a
  have hH : H ≠ 0 := Hcut_ne_zero q c x
  have hdiv (i : Fin p) : (1-C (x i)*X)*P i = H := Pcut_exact_division q c x i (hz i)
  have hroot : H.IsRoot a := by
    rw [← hdiv i0, Polynomial.IsRoot, eval_mul]
    have hEval : (1-C (x i0)*X : K[X]).eval a=0 := by
      simp [a,u, mul_inv_cancel₀ hu]
    rw [hEval,zero_mul]
  have hl : 0<l := (Polynomial.rootMultiplicity_pos hH).2 hroot
  let k := l-1
  have hlk : l=k+1 := by omega
  obtain ⟨G,hG,hGndvd⟩ := H.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hH a
  have hGeval : G.eval a ≠ 0 := by
    intro he
    apply hGndvd
    exact Polynomial.dvd_iff_isRoot.2 he
  have hHfactor : H=A^(k+1)*G := by
    change H=(X-C a)^(k+1)*G
    rw [← hlk]
    exact hG
  have hPnz (i : Fin p) : P i ≠ 0 := by
    intro he
    apply hH
    rw [← hdiv i, he, mul_zero]
  have hPm (i : Fin p) : k ≤ (P i).rootMultiplicity a := by
    have h := Polynomial.rootMultiplicity_mul (show (1-C (x i)*X)*P i ≠ 0 by rw [hdiv]; exact hH) (x:=a)
    rw [hdiv] at h
    have hb := linearFactor_multiplicity_le a (x i)
    change l = _ at h
    omega
  have hdvd (i : Fin p) : A^k ∣ P i :=
    (Polynomial.le_rootMultiplicity_iff (hPnz i)).mp (hPm i)
  choose Q hQ using hdvd
  have hQeq (i : Fin p) : (1-C (x i)*X)*Q i=A*G := by
    apply mul_left_cancel₀ (pow_ne_zero k (X_sub_C_ne_zero a))
    calc
      A^k*((1-C (x i)*X)*Q i) = (1-C (x i)*X)*P i := by
        rw [hQ i]; ring
      _ = H := hdiv i
      _ = A^k*(A*G) := by rw [hHfactor, pow_succ,mul_assoc]
  have hterm (i : Fin p) : x i*(Q i).eval a = if x i=u then -G.eval a else 0 := by
    by_cases he : x i=u
    · rw [if_pos he]
      have hlinear : (1-C (x i)*X : K[X]) = -C (x i)*A := by
        rw [he, linearFactor_eq_root u hu]
      have h := hQeq i
      rw [hlinear] at h
      have h2 : -C (x i)*Q i=G := by
        apply mul_left_cancel₀ (X_sub_C_ne_zero a)
        linear_combination h
      have h3 := congrArg (fun p : K[X] => p.eval a) h2
      simp only [eval_mul,eval_neg,eval_C] at h3
      linear_combination -h3
    · rw [if_neg he]
      have h := congrArg (fun p : K[X] => p.eval a) (hQeq i)
      simp only [A,eval_mul,eval_sub,eval_one,eval_C,eval_X,sub_self,zero_mul] at h
      have hnz : 1-x i*a ≠ 0 := by
        intro hh
        apply he
        have h1 : x i*a*u=u := by linear_combination -u*hh
        have hu' : u ≠ 0 := hu
        simpa only [a, mul_assoc, inv_mul_cancel₀ hu',mul_one] using h1
      rw [(mul_eq_zero.mp h).resolve_left hnz,mul_zero]
  have hd : H.derivative = A^k*(C ((k+1:ℕ):K)*G+A*G.derivative) := by
    conv_lhs => rw [hHfactor]
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow]
    have hAd : A.derivative=1 := by simp [A]
    rw [hAd, mul_one, Nat.add_sub_cancel]
    rw [pow_succ]
    simp only [nsmul_eq_mul, Polynomial.C_eq_natCast]
    ring
  have hder : H.derivative = -C c*∑ i, C (x i)*P i := Hcut_derivative_identity q c x hz
  rw [hd] at hder
  have hsum : (∑ i : Fin p, C (x i)*P i) = A^k*∑ i, C (x i)*Q i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hQ i]
    ring
  rw [hsum, ← mul_assoc, mul_comm (-C c), mul_assoc] at hder
  have hcancel := mul_left_cancel₀ (pow_ne_zero k (X_sub_C_ne_zero a)) hder
  have hEval := congrArg (fun p : K[X] => p.eval a) hcancel
  simp only [eval_add,eval_mul,eval_C,eval_neg,Polynomial.eval_finset_sum,
    A,eval_sub,eval_X,sub_self,zero_mul,add_zero] at hEval
  simp_rw [hterm] at hEval
  rw [← Finset.sum_filter] at hEval
  simp only [Finset.sum_const,nsmul_eq_mul] at hEval
  have hfin : ((k+1:ℕ):K)*G.eval a = (c * ((univ.filter (fun i : Fin p => x i=u)).card : K))*G.eval a := by
    linear_combination hEval
  have hc := mul_right_cancel₀ hGeval hfin
  change (l:K)=_
  rw [hlk, hc]

end Radical

section BlockRadical
variable [DecidableEq K]

theorem all_equal_of_Pcoeff_zero {p q : ℕ} (hp : 0<p) (hpq : Nat.Coprime p q)
    (c : K) (hc : (p:K)*c=(q:K)) (x : Fin p → K)
    (hz : ∀ i, Pcoeff q c x i=0) :
    ∀ i j, x i=x j := by
  classical
  by_cases h : ∃ i, x i ≠ 0
  · obtain ⟨i0,hi0⟩ := h
    let S := univ.filter (fun i : Fin p => x i=x i0)
    let l := (Hcut q c x).rootMultiplicity (x i0)⁻¹
    have he : (l:K)=c*(S.card:K) := root_order_eq_frequency q c x hz i0 hi0
    have hm : (p:K)*(l:K)=(q:K)*(S.card:K) := by
      rw [he, ← mul_assoc, hc]
    have hm' : p*l=q*S.card := by exact_mod_cast hm
    have hdvd : p ∣ q*S.card := ⟨l,hm'.symm⟩
    have hdvd' : p ∣ S.card := hpq.dvd_of_dvd_mul_left hdvd
    have hSpos : 0<S.card := Finset.card_pos.mpr ⟨i0,by simp [S]⟩
    have hSle : S.card ≤ p := by
      simpa using Finset.card_le_univ S
    have hSeq : S.card = p := le_antisymm hSle (Nat.le_of_dvd hSpos hdvd')
    have hSuniv : S=univ := (Finset.card_eq_iff_eq_univ S).mp (by simpa using hSeq)
    have hx (i : Fin p) : x i=x i0 := by
      have hi : i ∈ S := hSuniv ▸ mem_univ i
      simpa [S] using hi
    intro i j
    exact (hx i).trans (hx j).symm
  · push_neg at h
    intro i j
    rw [h i,h j]

theorem Pcoeff_constant {p : ℕ} (q : ℕ) (c u : K) (i : Fin p) :
    Pcoeff q c (fun _ => u) i =
      (truncatedFactor q (c-1) u * (truncatedFactor q c u)^(p-1)).coeff q := by
  classical
  rw [Pcoeff_truncated, ← Finset.mul_prod_erase univ
    (fun j => truncatedFactor q (if j=i then c-1 else c) u) (mem_univ i)]
  simp only [if_true]
  have he : (∏ j ∈ univ.erase i, truncatedFactor q (if j=i then c-1 else c) u) =
      ∏ _j ∈ (univ : Finset (Fin p)).erase i, truncatedFactor q c u := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [if_neg (Finset.ne_of_mem_erase hj)]
  rw [he, Finset.prod_const, Finset.card_erase_of_mem (mem_univ i)]
  simp

theorem Pcoeff_zero_of_all_equal {p q : ℕ} (hp : 0<p) (c : K)
    (hc0 : c ≠ 0) (hc : (p:K)*c=(q:K)) (x : Fin p → K)
    (hx : ∀ i j, x i=x j) :
    ∀ i, Pcoeff q c x i=0 := by
  let i0 : Fin p := ⟨0,hp⟩
  have he : x=(fun _ => x i0) := funext (fun i => hx i i0)
  rw [he]
  intro i
  have h := sum_Pcoeff_zero (q:=q) c (fun _ : Fin p => x i0) hc0 hc
  simp_rw [Pcoeff_constant] at h ⊢
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul] at h
  have hpK : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  exact (mul_eq_zero.mp h).resolve_left hpK

/-- Set-theoretic radical test for the actual block polynomials:
the common zeros are exactly the diagonal, by direct coefficient
algebra and the coprime root-multiplicity argument. -/
theorem blockPolynomial_zero_iff {p q : ℕ} (hp : 0<p) (hpq : Nat.Coprime p q)
    (c : K) (hc0 : c ≠ 0) (hc : (p:K)*c=(q:K)) (x : Fin p → K) :
    (∀ i, MvPolynomial.eval x (blockPolynomial q c i)=0) ↔
      ∀ i j, x i=x j := by
  simp_rw [eval_blockPolynomial]
  exact ⟨all_equal_of_Pcoeff_zero hp hpq c hc x, Pcoeff_zero_of_all_equal hp c hc0 hc x⟩

end BlockRadical

section NormalizedParameter
variable [DecidableEq K]

theorem normalized_parameter_relations (p q : ℕ) (hp : 0<p) (hq : 0<q) :
    ((q:K)/(p:K)) ≠ 0 ∧ (p:K)*((q:K)/(p:K))=(q:K) := by
  have hpK : (p:K)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  have hqK : (q:K)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  exact ⟨div_ne_zero hqK hpK,by field_simp⟩

theorem normalized_parameter_not_nat (p q : ℕ) (hp : 2≤p) (hq : 0<q)
    (hcop : Nat.Coprime p q) (j : ℕ) :
    (q:K)/(p:K)-1 ≠ (j:K) := by
  intro he
  have hpK : (p:K)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have h' : (q:K)=(p:K)*((j:K)+1) := by
    field_simp at he
    linear_combination he
  have hNat : q=p*(j+1) := by exact_mod_cast h'
  have hdvd : p ∣ q := ⟨j+1,hNat⟩
  have hp1 : p ∣ 1 := by
    have := Nat.dvd_gcd (dvd_refl p) hdvd
    rwa [hcop.gcd_eq_one] at this
  have := Nat.le_of_dvd (by decide : 0<1) hp1
  omega

/-- No hidden noninteger or parameter relation premise for the
actual normalized rational parameter of the manuscript. -/
theorem normalized_blockPolynomial_ne_zero {p q : ℕ} (hp : 2≤p) (hq : 0<q)
    (hcop : Nat.Coprime p q) (i : Fin p) :
    blockPolynomial q ((q:K)/(p:K)) i≠0 := by
  apply blockPolynomial_ne_zero
  intro j hj
  exact normalized_parameter_not_nat p q hp hq hcop j

theorem normalized_blockPolynomial_zero_iff {p q : ℕ} (hp : 0<p) (hq : 0<q)
    (hcop : Nat.Coprime p q) (x : Fin p → K) :
    (∀ i, MvPolynomial.eval x (blockPolynomial q ((q:K)/(p:K)) i)=0) ↔ ∀ i j,x i=x j := by
  obtain ⟨hnz,he⟩ := normalized_parameter_relations (K:=K) p q hp hq
  exact blockPolynomial_zero_iff hp hcop _ hnz he x

end NormalizedParameter
end AVCheck.ActualBlockNormalization
