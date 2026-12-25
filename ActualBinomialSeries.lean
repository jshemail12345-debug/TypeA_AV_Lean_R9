import AVCheck.ActualBlockDunkl
import AVCheck.ActualHighPrimary
import Mathlib.RingTheory.PowerSeries.Binomial

/-! Genuine generalized-binomial power-series identities in an
arbitrary commutative complex algebra, including the quotients by
tensor-vector annihilators used in the small-symbol argument. -/

namespace AVCheck.ActualBinomialSeries
open scoped BigOperators
open AVCheck.High AVCheck.ActualSymmetric AVCheck.ActualBlockDunkl
open AVCheck.ActualHighPrimary
open Polynomial

theorem descPochhammer_smeval_prod (c : ℂ) (k : ℕ) :
    (descPochhammer ℤ k).smeval c = ∏ j ∈ Finset.range k, (c-(j:ℂ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ]
    congr 1
    rw [Polynomial.smeval_sub,Polynomial.smeval_X,← Polynomial.C_eq_natCast,Polynomial.smeval_C]
    simp only [npow_zero,pow_one,zsmul_one,Int.cast_natCast]

theorem choose_eq_binomEval (c : ℂ) (k : ℕ) : Ring.choose c k=binomEval c k := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose c k
  rw [descPochhammer_smeval_prod,nsmul_eq_mul] at h
  rw [binomEval,h,← mul_assoc,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)),one_mul]

section Series

variable {R : Type*} [CommRing R] [Algebra ℂ R]

noncomputable def genSeries (c : ℂ) (x : R) : PowerSeries R :=
  PowerSeries.rescale (-x) (PowerSeries.binomialSeries R c)

theorem genSeries_coeff (c : ℂ) (x : R) (k : ℕ) :
    PowerSeries.coeff R k (genSeries c x) =
      algebraMap ℂ R (binomialH c k) * x^k := by
  rw [genSeries,PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff,
      choose_eq_binomEval, binomialH, map_mul, map_pow,map_neg,map_one]
  rw [Algebra.smul_def,mul_one,neg_pow]
  ring

theorem genSeries_const (c : ℂ) (x : R) :
    PowerSeries.constantCoeff R (genSeries c x)=1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,genSeries_coeff]
  simp [binomialH,binomEval_zero]

theorem genSeries_add (a b : ℂ) (x : R) :
    genSeries (a+b) x = genSeries a x*genSeries b x := by
  rw [genSeries,PowerSeries.binomialSeries_add,map_mul]
  rfl

theorem genSeries_nat (n : ℕ) (x : R) :
    genSeries (n:ℂ) x=(1-PowerSeries.C R x*PowerSeries.X)^n := by
  have h : PowerSeries.binomialSeries R (n:ℂ)=(1+PowerSeries.X)^n := by
    ext k
    rw [← PowerSeries.binomialSeries_nat]
    simp only [PowerSeries.binomialSeries_coeff, Ring.choose_natCast]
    simp [Algebra.smul_def]
  rw [genSeries,h,map_pow,map_add,map_one,PowerSeries.rescale_X,map_neg,neg_mul,sub_eq_add_neg]

theorem genSeries_nsmul (p : ℕ) (c : ℂ) (x : R) :
    genSeries ((p:ℂ)*c) x = genSeries c x ^ p := by
  induction p with
  | zero => simpa using genSeries_nat (R:=R) 0 x
  | succ p ih =>
    rw [Nat.cast_succ,add_mul,one_mul,genSeries_add,ih,pow_succ]

noncomputable def genProduct {ι : Type*} [Fintype ι] (c : ℂ) (x : ι→R) :
    PowerSeries R := ∏ i,genSeries c (x i)

noncomputable def ordinaryProduct {ι : Type*} [Fintype ι] (x : ι→R) :
    PowerSeries R := ∏ i, (1-PowerSeries.C R (x i)*PowerSeries.X)

theorem genProduct_const {ι : Type*} [Fintype ι] (c : ℂ) (x : ι→R) :
    PowerSeries.constantCoeff R (genProduct c x)=1 := by
  simp [genProduct,genSeries_const,map_prod]

theorem genProduct_power_relation {ι : Type*} [Fintype ι]
    (p q : ℕ) (c : ℂ) (hc : (p:ℂ)*c=(q:ℂ)) (x : ι→R) :
    genProduct c x ^ p = ordinaryProduct x ^ q := by
  rw [genProduct,ordinaryProduct,← Finset.prod_pow,← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← genSeries_nsmul,hc,genSeries_nat]

/-- The determinant specialization on an annihilator quotient
determines the whole normalized fractional-power series, even if
the quotient has nilpotent elements. -/
theorem genProduct_specialize {ι : Type*} [Fintype ι]
    (p q : ℕ) (hp : 0<p) (c : ℂ) (hc : (p:ℂ)*c=(q:ℂ))
    (x : ι→R) (u : R)
    (hdet : ordinaryProduct x=(1-PowerSeries.C R u*PowerSeries.X)^p) :
    genProduct c x=(1-PowerSeries.C R u*PowerSeries.X)^q := by
  apply normalized_formal_root_unique_alg (K:=ℂ) _ _ p hp
  · exact genProduct_const c x
  · simp
  · rw [genProduct_power_relation p q c hc,hdet,← pow_mul,← pow_mul,Nat.mul_comm]

end Series

section ActualCoefficients
variable {p : ℕ}
open AVCheck.ActualBlockNormalization

noncomputable def exponentProduct (b : Fin p→ℂ) :
    PowerSeries (Poly p ℂ) := ∏ i, genSeries (b i) (MvPolynomial.X i)

theorem exponentProduct_coeff_aux (b : Fin p→ℂ) (q : ℕ) (s : Finset (Fin p)) :
    ∀ n≤q,
      PowerSeries.coeff (Poly p ℂ) n (∏ i ∈ s,genSeries (b i) (MvPolynomial.X i)) =
        (∏ i ∈ s,truncPoly q (b i) i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n hn; simp [PowerSeries.coeff_one,Polynomial.coeff_one]
  | @insert i s hi ih =>
    intro n hn
    rw [Finset.prod_insert hi,Finset.prod_insert hi,PowerSeries.coeff_mul,Polynomial.coeff_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have he := Finset.mem_antidiagonal.mp hk
    rw [ih k.2 (by omega),genSeries_coeff,truncPoly_coeff _ _ _ _ (by omega)]
    rfl

theorem exponentProduct_coeff (b : Fin p→ℂ) (q : ℕ) :
    PowerSeries.coeff (Poly p ℂ) q (exponentProduct b)=blockCoeff q b := by
  rw [exponentProduct,exponentProduct_coeff_aux b q Finset.univ q le_rfl,blockCoeff_trunc]

theorem blockPolynomial_series_coeff (q : ℕ) (c : ℂ) (i : Fin p) :
    blockPolynomial q c i = PowerSeries.coeff (Poly p ℂ) q (exponentProduct (Pexp c i)) := by
  rw [exponentProduct_coeff]
  rfl

variable {R : Type*} [CommRing R] [Algebra ℂ R]

theorem genSeries_map (f : Poly p ℂ →ₐ[ℂ] R) (c : ℂ) (x : Poly p ℂ) :
    PowerSeries.map (f : Poly p ℂ →+* R) (genSeries c x)=genSeries c (f x) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map,genSeries_coeff,genSeries_coeff,map_mul,map_pow]
  change f (algebraMap ℂ (Poly p ℂ) (binomialH c n))*f x ^ n=_
  rw [AlgHom.commutes]

theorem exponentProduct_map (f : Poly p ℂ →ₐ[ℂ] R) (b : Fin p→ℂ) :
    PowerSeries.map (f : Poly p ℂ →+* R) (exponentProduct b) =
      ∏ i, genSeries (b i) (f (MvPolynomial.X i)) := by
  rw [exponentProduct,map_prod]
  apply Finset.prod_congr rfl
  intro i hi
  exact genSeries_map f _ _

theorem blockPolynomial_map_coeff (f : Poly p ℂ →ₐ[ℂ] R) (q : ℕ) (c : ℂ) (i : Fin p) :
    f (blockPolynomial q c i) =
      PowerSeries.coeff R q (∏ j, genSeries (Pexp c i j) (f (MvPolynomial.X j))) := by
  rw [blockPolynomial_series_coeff]
  change f.toRingHom (PowerSeries.coeff (Poly p ℂ) q (exponentProduct (Pexp c i)))=_
  rw [← PowerSeries.coeff_map]
  change PowerSeries.coeff R q (PowerSeries.map (f : Poly p ℂ →+* R) (exponentProduct (Pexp c i)))=_
  rw [exponentProduct_map]

/-- Literal reciprocal identity with one exponent lowered. -/
theorem loweredProduct_mul_linear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂ) (x : ι→R) (i : ι) :
    (1-PowerSeries.C R (x i)*PowerSeries.X) *
      (∏ j,genSeries (if j=i then c-1 else c) (x j)) = genProduct c x := by
  rw [genProduct,← Finset.mul_prod_erase Finset.univ (fun j=>genSeries (if j=i then c-1 else c) (x j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j=>genSeries c (x j)) (Finset.mem_univ i)]
  simp only [if_true]
  have h : (∏ j ∈ Finset.univ.erase i,genSeries (if j=i then c-1 else c) (x j)) =
      ∏ j ∈ Finset.univ.erase i,genSeries c (x j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [if_neg (Finset.ne_of_mem_erase hj)]
  rw [h,← mul_assoc, ← pow_one (1-PowerSeries.C R (x i)*PowerSeries.X), ← genSeries_nat 1]
  rw [← genSeries_add]
  congr 2
  norm_num

theorem blockGenerator_succ (q : ℕ) (H : ℕ → R) (x : R) :
    AVCheck.Small.blockGenerator (q+1) H x = x*AVCheck.Small.blockGenerator q H x+H (q+1) := by
  unfold AVCheck.Small.blockGenerator
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => x^j*H (q+1-j)),
      Fin.sum_univ_eq_sum_range (fun j : ℕ => x^j*H (q-j)),
      Finset.sum_range_succ' (fun j => x^j*H (q+1-j)),Finset.mul_sum]
  simp only [pow_zero,one_mul,Nat.sub_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [pow_succ']
  ring_nf
  congr 2
  omega

/-- The coefficient of the literal reciprocal product is the
Horner expression B_q in the ring. -/
theorem loweredProduct_coeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂ) (x : ι→R) (i : ι) (q : ℕ) :
    PowerSeries.coeff R q (∏ j,genSeries (if j=i then c-1 else c) (x j)) =
      AVCheck.Small.blockGenerator q (fun j => PowerSeries.coeff R j (genProduct c x)) (x i) := by
  let H := fun j => PowerSeries.coeff R j (genProduct c x)
  have he : ∀ j, PowerSeries.coeff R j (∏ k,genSeries (if k=i then c-1 else c) (x k)) =
      AVCheck.Small.blockGenerator j H (x i) := by
    intro j
    induction j with
    | zero =>
      simp only [AVCheck.Small.blockGenerator,Fin.sum_univ_one,Fin.val_zero,pow_zero,one_mul,Nat.sub_zero]
      have h := congrArg (PowerSeries.coeff R 0) (loweredProduct_mul_linear c x i)
      simp [H,PowerSeries.coeff_mul,PowerSeries.coeff_C,PowerSeries.coeff_X] at h ⊢
      exact h
    | succ j ih =>
      have h := congrArg (PowerSeries.coeff R (j+1)) (loweredProduct_mul_linear c x i)
      rw [sub_mul,one_mul,map_sub,mul_assoc,PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul,
        ih] at h
      rw [blockGenerator_succ]
      change _ = x i * AVCheck.Small.blockGenerator j H (x i) + H (j+1)
      linear_combination h
  exact he q

end ActualCoefficients

section NormalizedBlock
open AVCheck.ActualBlockNormalization
variable {R : Type*} [CommRing R] [Algebra ℂ R] {p : ℕ}

theorem ordinaryPower_coeff (q : ℕ) (u : R) (j : ℕ) :
    PowerSeries.coeff R j ((1-PowerSeries.C R u*PowerSeries.X)^q) =
      (-u)^j*(Nat.choose q j : R) := by
  rw [← genSeries_nat,genSeries_coeff,binomialH,← choose_eq_binomEval,Ring.choose_natCast,
    map_mul,map_pow,map_neg,map_one,map_natCast,neg_pow]
  ring

/-- If the ordinary determinant polynomial has the correct line
specialization in any scalar algebra, then the actual small-block
polynomial specializes to the q-th power, with the fractional series
normalization derived exactly (including nilpotent quotient rings). -/
theorem blockPolynomial_map_normalized (f : Poly p ℂ →ₐ[ℂ] R)
    (q : ℕ) (hp : 0<p) (c : ℂ) (hc : (p:ℂ)*c=(q:ℂ)) (u : R)
    (hdet : ordinaryProduct (fun i=>f (MvPolynomial.X i))=
      (1-PowerSeries.C R u*PowerSeries.X)^p) (i : Fin p) :
    f (blockPolynomial q c i)=(f (MvPolynomial.X i)-u)^q := by
  rw [blockPolynomial_map_coeff]
  change PowerSeries.coeff R q
    (∏ j, genSeries (if j=i then c-1 else c) (f (MvPolynomial.X j)))=_
  rw [loweredProduct_coeff]
  apply AVCheck.Small.blockGenerator_normalized
  intro j hj
  rw [genProduct_specialize p q hp c hc _ u hdet,ordinaryPower_coeff]

end NormalizedBlock
end AVCheck.ActualBinomialSeries
