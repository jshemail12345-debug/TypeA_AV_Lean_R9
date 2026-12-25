import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Module.Pi
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! Kernel-checked algebraic core of §4, Morris evaluation and the
    symmetric-power detector. The analytic Morris integral, period
    uniqueness, and radial ODE propagation are separate source inputs. -/

namespace AVCheck.High

open scoped BigOperators
open Finset

/-- The finite normalized Morris product. -/
def rising (a : ℚ) (D : ℕ) : ℚ :=
  ∏ t ∈ Finset.range D, (a + (t : ℚ))

theorem rising_eq_zero_iff (a : ℚ) (D : ℕ) :
    rising a D = 0 ↔ ∃ t : ℕ, t < D ∧ a + (t : ℚ) = 0 := by
  simp [rising, Finset.prod_eq_zero_iff]

theorem rising_pos (a : ℚ) (D : ℕ) (ha : 0 < a) :
    0 < rising a D := by
  unfold rising
  apply Finset.prod_pos
  intro t ht
  positivity

/-- Coprimality and the upper bound on the positive shifted eigenvalue
    imply that a Morris numerator factor has a zero exactly on a multiple
    of p. This uses the actual rising product. -/
theorem morris_factor_zero_iff (p q M k : ℕ)
    (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hk : 0 < k) (hmax : k ≤ M*p) :
    rising ((k : ℚ) * (q : ℚ) / (p : ℚ) - (M*q : ℕ)) (M*q) = 0 ↔
    p ∣ k := by
  rw [rising_eq_zero_iff]
  constructor
  · rintro ⟨t, ht, he⟩
    have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    have heQ : (k : ℚ) * (q : ℚ) =
        ((M*q : ℕ) - (t : ℚ)) * (p : ℚ) := by
      apply (div_eq_iff hpQ).mp
      linarith
    have hsub : t ≤ M*q := Nat.le_of_lt ht
    have heQ' : ((k*q : ℕ) : ℚ) = (((M*q-t)*p : ℕ) : ℚ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hsub]
      exact heQ
    have heN : k*q = (M*q-t)*p := by exact_mod_cast heQ' 
    have hd : p ∣ k*q := ⟨M*q-t, by simpa [Nat.mul_comm] using heN⟩
    exact hc.dvd_of_dvd_mul_right hd
  · rintro ⟨a, ha⟩
    have haPos : 0 < a := by
      apply Nat.pos_of_ne_zero
      intro e
      simp [e] at ha
      omega
    have hle : a ≤ M := by
      have h : p*a ≤ p*M := by simpa [ha, Nat.mul_comm] using hmax
      exact Nat.le_of_mul_le_mul_left h hp
    have haq : 0 < a*q := Nat.mul_pos haPos hq
    have hleq : a*q ≤ M*q := Nat.mul_le_mul_right q hle
    refine ⟨M*q-a*q, by omega, ?_⟩
    rw [Nat.cast_sub hleq, ha, Nat.cast_mul, Nat.cast_mul]
    have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp
    ring

/-- The actual interval length in §4. The forbidden residues are exactly
    0 and r,...,p-1. -/
theorem interval_multiple_iff (p r ell : ℕ)
    (hp : 0 < p) (hr : 0 < r) (hrp : r < p) :
    (∃ j : ℕ, j < p-r+1 ∧ p ∣ ell+j) ↔ ell % p = 0 ∨ r ≤ ell % p := by
  have hd : ell % p < p := Nat.mod_lt _ hp
  constructor
  · rintro ⟨j,hj,hdiv⟩
    have hjp : j < p := by omega
    have heq : (ell+j)%p = (ell%p+j)%p := by
      rw [Nat.add_mod ell j p, Nat.mod_eq_of_lt hjp]
    have hs : p ∣ ell%p+j :=
      Nat.dvd_of_mod_eq_zero (heq ▸ Nat.mod_eq_zero_of_dvd hdiv)
    obtain ⟨a,ha⟩ := hs
    by_cases ha0 : a=0
    · left
      simp [ha0] at ha
      omega
    by_cases ha1 : a=1
    · right
      simp [ha1] at ha
      omega
    have h2 : p*2 ≤ p*a := Nat.mul_le_mul_left p (by omega)
    omega
  · rintro (h0 | h1)
    · exact ⟨0, by omega, by simpa using Nat.dvd_of_mod_eq_zero h0⟩
    · let j := p - ell%p
      have hj : j < p-r+1 := by dsimp [j]; omega
      have hjp : j < p := by dsimp [j]; omega
      have hs : p ∣ ell%p+j := ⟨1, by dsimp [j]; omega⟩
      refine ⟨j,hj,Nat.dvd_of_mod_eq_zero ?_⟩
      rw [Nat.add_mod ell j p, Nat.mod_eq_of_lt hjp]
      exact Nat.mod_eq_zero_of_dvd hs

/-- Formula on the right side of Proposition 4.2. -/
def phiProduct (p q M s ell : ℕ) : ℚ :=
  (-1 : ℚ)^(s*(M*q)) *
    ∏ j ∈ Finset.range s,
    rising (((ell+j : ℕ) : ℚ)*(q : ℚ)/(p : ℚ) - (M*q : ℕ)) (M*q) /
      rising (1 + (j : ℚ)*(q : ℚ)/(p : ℚ)) (M*q)

theorem phiProduct_ne_zero_iff (p q m r ell : ℕ)
    (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hr : 0 < r) (hrp : r < p)
    (hell : 0 < ell) (hellmax : ell ≤ m*p+r) :
    phiProduct p q (m+1) (p-r+1) ell ≠ 0 ↔
      1 ≤ ell % p ∧ ell % p ≤ r-1 := by
  have hd (j : ℕ) :
      rising (1 + (j : ℚ)*(q : ℚ)/(p : ℚ)) ((m+1)*q) ≠ 0 :=
      (rising_pos _ _ (by
        have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
        have hqQ : (0 : ℚ) < q := by exact_mod_cast hq
        exact add_pos_of_pos_of_nonneg zero_lt_one
          (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hqQ.le) hpQ.le))).ne'
  have hjmax (j : ℕ) (hj : j ∈ Finset.range (p-r+1)) :
      ell+j ≤ (m+1)*p := by
    rw [Nat.succ_mul]
    have hj' := Finset.mem_range.mp hj
    omega
  have hfactor (j : ℕ) (hj : j ∈ Finset.range (p-r+1)) :
      (rising (((ell+j : ℕ) : ℚ)*(q : ℚ)/(p : ℚ) - ((m+1)*q : ℕ)) ((m+1)*q) /
        rising (1 + (j : ℚ)*(q : ℚ)/(p : ℚ)) ((m+1)*q)) ≠ 0 ↔
      ¬ p ∣ ell+j := by
    rw [div_ne_zero_iff, and_iff_left (hd j), ne_eq,
      morris_factor_zero_iff p q (m+1) (ell+j) hp hq hc (by omega) (hjmax j hj)]
  unfold phiProduct
  rw [mul_ne_zero_iff, and_iff_right (pow_ne_zero _ (by norm_num : (-1 : ℚ) ≠ 0)),
    Finset.prod_ne_zero_iff]
  constructor
  · intro h
    have H : ¬ ∃ j : ℕ, j < p-r+1 ∧ p ∣ ell+j := by
      rintro ⟨j,hj,hdiv⟩
      exact (hfactor j (Finset.mem_range.mpr hj)).mp
        (h j (Finset.mem_range.mpr hj)) hdiv
    rw [interval_multiple_iff p r ell hp hr hrp] at H
    omega
  · intro h j hj
    apply (hfactor j hj).mpr
    intro hdiv
    have H := (interval_multiple_iff p r ell hp hr hrp).mp
      ⟨j,Finset.mem_range.mp hj,hdiv⟩
    omega

/-! Polynomial interpolation step in the Morris evaluation. This is
    over any characteristic-zero field because the moment functional is
    not assumed rational-valued. -/

def multiIndices (s D : ℕ) : Finset (Fin s → Fin (s*D+1)) :=
  Finset.univ.filter fun a => (∑ i, (a i).val) = s*D

@[simp] theorem mem_multiIndices {s D : ℕ} (a : Fin s → Fin (s*D+1)) :
    a ∈ multiIndices s D ↔ (∑ i, (a i).val) = s*D := by
  simp [multiIndices]

section Interpolation
open Polynomial
variable {K : Type*} [Field K] [CharZero K]

/-- The generalized binomial polynomial, not a numerical sample. -/
noncomputable def binomPoly (K : Type*) [Field K] (i : ℕ) : Polynomial K :=
  C ((i.factorial : K)⁻¹) * ∏ t ∈ Finset.range i, (X - C (t : K))

def binomEval (A : K) (i : ℕ) : K :=
  (i.factorial : K)⁻¹ * ∏ t ∈ Finset.range i, (A - (t : K))

theorem binomPoly_eval (A : K) (i : ℕ) :
    (binomPoly K i).eval A = binomEval A i := by
  simp [binomPoly, binomEval, Polynomial.eval_prod]

/-- The finite homogeneous, total-degree-zero part of the Laurent
    functional. The sign (-1)^{sD} is the product of the signs in the
    binomial expansion of (1-z_a)^A. -/
noncomputable def psiPoly (s D : ℕ) (mom : (Fin s → Fin (s*D+1)) → K) : Polynomial K :=
   C ((-1 : K)^(s*D)) *
      ∑ a ∈ multiIndices s D, C (mom a) * ∏ t : Fin s, binomPoly K (a t).val

theorem psiPoly_eval (s D : ℕ) (mom : (Fin s → Fin (s*D+1)) → K) (A : K) :
    (psiPoly s D mom).eval A =
    (-1 : K)^(s*D) *
      ∑ a ∈ multiIndices s D, mom a * ∏ t : Fin s, binomEval A (a t).val := by
  simp [psiPoly, Polynomial.eval_finset_sum, Polynomial.eval_prod, binomPoly_eval]

def risingF (a : K) (D : ℕ) : K :=
  ∏ t ∈ Finset.range D, (a + (t : K))

/-- The normalized Gamma-ratio product after cancellation of integer
    shifts in the Morris integral. -/
noncomputable def morrisPoly (s D : ℕ) (c : K) : Polynomial K :=
  C ((-1 : K)^(s*D)) * ∏ j ∈ Finset.range s,
    (∏ t ∈ Finset.range D, (X + C (1-(D:K)+(j:K)*c+t))) *
      C ((risingF (1+(j:K)*c) D)⁻¹)

theorem morrisPoly_eval (s D : ℕ) (c A : K) :
    (morrisPoly s D c).eval A =
      (-1 : K)^(s*D) * ∏ j ∈ Finset.range s,
        risingF (1+A-(D:K)+(j:K)*c) D / risingF (1+(j:K)*c) D := by
  simp only [morrisPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_add, Polynomial.eval_X, risingF, div_eq_mul_inv]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  congr 1
  apply Finset.prod_congr rfl
  intro t ht
  ring

/-- The only analytic input here is the circular Morris formula on the
    nonnegative integer powers a=A-D, b=D. Its normalized value is
    recorded as the finite moment identity below, for all A ≥ D.
    Equality of polynomial functions for arbitrary A follows inside Lean
    from infinitely many distinct natural points. -/
theorem psi_morris_polynomial
    (s D : ℕ) (c : K) (mom : (Fin s → Fin (s*D+1)) → K)
    (hMorris : ∀ A : ℕ, D ≤ A →
      (psiPoly s D mom).eval (A : K) =
      (-1 : K)^(s*D) * ∏ j ∈ Finset.range s,
        risingF (1+(A:K)-(D:K)+(j:K)*c) D / risingF (1+(j:K)*c) D) :
    psiPoly s D mom = morrisPoly s D c := by
  apply Polynomial.eq_of_infinite_eval_eq
  let f : ℕ → K := fun a => (D+a : ℕ)
  have hf : Function.Injective f := by
    intro a b e
    dsimp [f] at e
    exact Nat.add_left_cancel (by exact_mod_cast e)
  apply (Set.infinite_range_of_injective hf).mono
  rintro _ ⟨a,rfl⟩
  change (psiPoly s D mom).eval ((D+a:ℕ):K) =
      (morrisPoly s D c).eval ((D+a:ℕ):K)
  rw [morrisPoly_eval]
  exact hMorris (D+a) (by omega)

/-- In the two-eigenvalue calculation substitute A=ℓc-1, exactly as
    in the paper. No nonintegral branch on the circle is assumed. -/
theorem psi_morris_two_eigenvalues
    (s D ell : ℕ) (c : K) (mom : (Fin s → Fin (s*D+1)) → K)
    (hMorris : ∀ A : ℕ, D ≤ A →
      (psiPoly s D mom).eval (A : K) =
      (-1 : K)^(s*D) * ∏ j ∈ Finset.range s,
        risingF (1+(A:K)-(D:K)+(j:K)*c) D / risingF (1+(j:K)*c) D) :
    (psiPoly s D mom).eval ((ell:K)*c-1) =
      (-1 : K)^(s*D) * ∏ j ∈ Finset.range s,
        risingF (((ell:K)+(j:K))*c-(D:K)) D / risingF (1+(j:K)*c) D := by
  rw [psi_morris_polynomial s D c mom hMorris, morrisPoly_eval]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  congr 2
  ring

theorem risingF_rat_cast (a : ℚ) (D : ℕ) :
    risingF (a : K) D = (rising a D : K) := by
  simp [risingF, rising, Rat.cast_prod]

theorem phiProduct_rat_cast (p q M s ell : ℕ) :
    (phiProduct p q M s ell : K) =
      (-1 : K)^(s*(M*q)) * ∏ j ∈ Finset.range s,
        risingF (((ell+j:ℕ):K)*(q:K)/(p:K)-(M*q:ℕ)) (M*q) /
          risingF (1+(j:K)*(q:K)/(p:K)) (M*q) := by
  simp [phiProduct, Rat.cast_prod, risingF, rising, Rat.cast_mul, Rat.cast_div]

/-- The exact nonvanishing statement for a characteristic-zero moment
    functional, obtained from the normalized Morris formula at integer A
    and the elementary rational coprimality calculation. -/
theorem psi_two_eigenvalues_ne_zero_iff
    (p q m r ell : ℕ)
    (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hr : 0 < r) (hrp : r < p)
    (hell : 0 < ell) (hellmax : ell ≤ m*p+r)
    (mom : (Fin (p-r+1) → Fin ((p-r+1)*((m+1)*q)+1)) → K)
    (hMorris : ∀ A : ℕ, (m+1)*q ≤ A →
      (psiPoly (p-r+1) ((m+1)*q) mom).eval (A : K) =
      (-1 : K)^((p-r+1)*((m+1)*q)) * ∏ j ∈ Finset.range (p-r+1),
        risingF (1+(A:K)-((m+1)*q:ℕ)+(j:K)*(q:K)/(p:K)) ((m+1)*q) /
          risingF (1+(j:K)*(q:K)/(p:K)) ((m+1)*q)) :
    (psiPoly (p-r+1) ((m+1)*q) mom).eval ((ell:K)*((q:K)/(p:K))-1) ≠ 0 ↔
      1 ≤ ell % p ∧ ell % p ≤ r-1 := by
  have hMorris' : ∀ A : ℕ, (m+1)*q ≤ A →
      (psiPoly (p-r+1) ((m+1)*q) mom).eval (A : K) =
      (-1 : K)^((p-r+1)*((m+1)*q)) * ∏ j ∈ Finset.range (p-r+1),
        risingF (1+(A:K)-((m+1)*q:ℕ)+(j:K)*((q:K)/(p:K))) ((m+1)*q) /
          risingF (1+(j:K)*((q:K)/(p:K))) ((m+1)*q) := by
    intro A hA
    simpa only [mul_div_assoc] using hMorris A hA
  rw [psi_morris_two_eigenvalues _ _ ell _ mom hMorris']
  have he := phiProduct_rat_cast (K:=K) p q (m+1) (p-r+1) ell
  simp only [Nat.cast_add, mul_div_assoc] at he
  rw [← he, ne_eq, Rat.cast_eq_zero, ← ne_eq]
  exact phiProduct_ne_zero_iff p q m r ell hp hq hc hr hrp hell hellmax

end Interpolation

/-! Polynomial zero transport replaces the analytic ODE uniqueness
    step in §4.5. Along an affine collision path the cleared denominator
    is a polynomial Q with Q(0)≠0. -/

section Transport
open Polynomial
variable {K : Type*} [Field K] [CharZero K]

theorem coeff_mul_zero_of_coeffs_zero (f g : Polynomial K) (n : ℕ)
    (h : ∀ k ≤ n, g.coeff k = 0) : (f*g).coeff n = 0 := by
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have e := Finset.mem_antidiagonal.mp hx
  rw [h _ (by omega), mul_zero]

theorem coeff_mul_derivative_at (Q g : Polynomial K) (n : ℕ)
    (h : ∀ k ≤ n, g.coeff k = 0) :
    (Q*g.derivative).coeff n =
      Q.coeff 0 * (g.coeff (n+1) * ((n:K)+1)) := by
  rw [Polynomial.coeff_mul,
    Finset.sum_eq_single (0,n)]
  · rw [Polynomial.coeff_derivative]
  · intro x hx hne
    have e := Finset.mem_antidiagonal.mp hx
    have hx1 : x.1 ≠ 0 := by
      intro hz
      apply hne
      exact Prod.ext hz (by omega)
    rw [Polynomial.coeff_derivative, h _ (by omega), zero_mul, mul_zero]
  · intro hn
    exact False.elim (hn (Finset.mem_antidiagonal.mpr (by omega)))

/-- If the polynomial restriction of the radial system to a collision
    path is Q g'=A g, and the path starts at a distinct configuration,
    vanishing at the start implies vanishing through the collision.
    This proves the required ODE uniqueness algebraically, for any
    polynomial coefficient matrix. -/
theorem polynomial_zero_transport {I : Type*} [Fintype I]
    (Q : Polynomial K) (A : I → I → Polynomial K) (g : I → Polynomial K)
    (hQ : Q.coeff 0 ≠ 0)
    (hODE : ∀ i, Q*(g i).derivative = ∑ j, A i j*g j)
    (h0 : ∀ i, (g i).coeff 0 = 0) :
    ∀ i, g i = 0 := by
  have hz : ∀ n i, (g i).coeff n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i
      cases n with
      | zero => exact h0 i
      | succ n =>
        have hprev (j : I) (k : ℕ) (hk : k ≤ n) : (g j).coeff k = 0 :=
          ih k (by omega) j
        have hcoef := congrArg (fun f : Polynomial K => f.coeff n) (hODE i)
        change (Q*(g i).derivative).coeff n = (∑ j, A i j*g j).coeff n at hcoef
        rw [coeff_mul_derivative_at Q (g i) n (hprev i), Polynomial.finset_sum_coeff] at hcoef
        have hzR : (∑ j : I, (A i j * g j).coeff n) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          exact coeff_mul_zero_of_coeffs_zero (A i j) (g j) n (hprev j)
        rw [hzR] at hcoef
        have hm : ((n:K)+1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hcoef).resolve_left hQ)).resolve_right hm
  intro i
  apply Polynomial.ext
  intro n
  simpa using hz n i

/-- Actual affine collision path t↦u+(v−u)t and the product of all
    distinct-group denominators used to clear the radial system. -/
noncomputable def affinePath (u v : K) : Polynomial K :=
  C u + C (v-u)*X

noncomputable def collisionDenominator {J : Type*} [Fintype J] [DecidableEq J]
    (u v : J → K) : Polynomial K :=
  ∏ e ∈ (Finset.univ : Finset (J×J)).filter (fun e => e.1 ≠ e.2),
    (affinePath (u e.1) (v e.1) - affinePath (u e.2) (v e.2))

/-- The initial coefficient of the cleared radial denominator is
    nonzero at every distinct eigenvalue configuration. -/
theorem collisionDenominator_nonzero {J : Type*} [Fintype J] [DecidableEq J]
    (u v : J → K) (hu : Function.Injective u) :
    (collisionDenominator u v).coeff 0 ≠ 0 := by
  have h : (collisionDenominator u v).eval 0 ≠ 0 := by
    rw [collisionDenominator, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro e he
    have hne := (Finset.mem_filter.mp he).2
    simp [affinePath, sub_ne_zero, hu.ne hne]
  simpa only [Polynomial.coeff_zero_eq_eval_zero] using h

/-- Once the grouped radial equations are obtained and cleared along
    the affine collision path, it follows in Lean that zero propagates
    even to the endpoint with coinciding eigenvalues. -/
theorem collision_zero_transport {I J : Type*} [Fintype I]
    [Fintype J] [DecidableEq J]
    (u v : J → K) (hu : Function.Injective u)
    (A : I → I → Polynomial K) (g : I → Polynomial K)
    (hODE : ∀ i, collisionDenominator u v*(g i).derivative = ∑ j, A i j*g j)
    (h0 : ∀ i, (g i).eval 0 = 0) :
    ∀ i, (g i).eval 1 = 0 := by
  have hg := polynomial_zero_transport (collisionDenominator u v) A g
    (collisionDenominator_nonzero u v hu) hODE (by simpa only [Polynomial.coeff_zero_eq_eval_zero] using h0)
  intro i
  simp [hg i]

end Transport

/-- Arithmetic residual concentration, the first implication in the
    high-symbol vanishing criterion. Once zero transport has supplied
    the two-eigenvalue zero for each eigenvalue, no splitting of the
    residual multiplicity is possible. -/
theorem residual_concentrated {I : Type*} [Fintype I]
    (p q m r : ℕ) (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hr : 0 < r) (hrp : r < p) (a d : I → ℕ)
    (ha : ∑ i, a i = m) (hd : ∑ i, d i = r)
    (hsize : ∀ i, 0 < p*a i+d i)
    (hcollision : ∀ i, phiProduct p q (m+1) (p-r+1) (p*a i+d i) = 0) :
    ∃ b, d b = r ∧ ∀ i ≠ b, d i = 0 := by
  classical
  have hal (i : I) : a i ≤ m := by
    rw [← ha]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)
  have hdl (i : I) : d i ≤ r := by
    rw [← hd]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)
  have hres (i : I) : (p*a i+d i)%p = d i := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_right p (a i)),
      zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (lt_of_le_of_lt (hdl i) hrp)]
  have hmax (i : I) : p*a i+d i ≤ m*p+r := by
    have hi := Nat.mul_le_mul_left p (hal i)
    rw [Nat.mul_comm p m] at hi
    have hj := hdl i
    omega
  have hwhole (i : I) (hi : 0 < d i) : d i = r := by
    by_contra hn
    have hlt : d i < r := lt_of_le_of_ne (hdl i) hn
    have e := (phiProduct_ne_zero_iff p q m r (p*a i+d i)
      hp hq hc hr hrp (hsize i) (hmax i)).mpr (by rw [hres]; omega)
    exact e (hcollision i)
  have hex : ∃ b : I, 0 < d b := by
    by_contra h
    have hz : ∀ i, d i = 0 := fun i =>
      Nat.eq_zero_of_not_pos (fun hi => h ⟨i,hi⟩)
    simp [hz] at hd
    omega
  obtain ⟨b,hb⟩ := hex
  have hbr := hwhole b hb
  refine ⟨b,hbr,?_⟩
  intro j hj
  have he := Finset.sum_erase_add (s:=Finset.univ) d (Finset.mem_univ b)
  rw [hd,hbr] at he
  have hle := Finset.single_le_sum (fun k _ => Nat.zero_le (d k))
    (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩)
  omega

/-! Finite characteristic root factor and B_D recurrence. -/

section Algebra
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Horner coefficient of H(z)/(1-zX), with scalar coefficients H. -/
def B (H : ℕ → K) (X : A) : ℕ → A
  | 0 => H 0 • 1
  | n+1 => X * B H X n + H (n+1) • 1

@[simp] theorem B_zero (H : ℕ → K) (X : A) : B H X 0 = H 0 • 1 := rfl
@[simp] theorem B_succ (H : ℕ → K) (X : A) (n : ℕ) :
    B H X (n+1) = X * B H X n + H (n+1) • 1 := rfl

theorem B_eq_sum (H : ℕ → K) (X : A) (n : ℕ) :
    B H X n = ∑ i ∈ Finset.range (n+1), H i • X^(n-i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [B_succ, ih, Finset.mul_sum,
      Finset.sum_range_succ (fun i => H i • X^(n+1-i)) (n+1),
      Nat.sub_self, pow_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [mul_smul_comm, show n+1-i = (n-i)+1 by omega, pow_succ']

/-- Actual recurrence for B_{D+j}, once H has no positive coefficients
    above D. No assumption that B_D vanishes. -/
theorem B_recurrence (H : ℕ → K) (X : A) (D j : ℕ)
    (hH : ∀ k > D, H k = 0) :
    B H X (D+j) = X^j * B H X D := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, B_succ, hH _ (by omega), zero_smul, add_zero, ih,
      pow_succ', mul_assoc]

/-- Recursive coefficients of the scalar polynomial ∏_{u∈roots}(1-u z). -/
def rootCoeff : List K → ℕ → K
  | [], n => if n = 0 then 1 else 0
  | u :: us, 0 => rootCoeff us 0
  | u :: us, n+1 => rootCoeff us (n+1) - u * rootCoeff us n

theorem rootCoeff_support (roots : List K) (n : ℕ) (hn : roots.length < n) :
    rootCoeff roots n = 0 := by
  induction roots generalizing n with
  | nil => simp [rootCoeff, show n ≠ 0 by simpa using (Nat.ne_of_gt hn)]
  | cons u us ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      simp only [List.length_cons] at hn
      rw [rootCoeff, ih _ (by omega), ih _ (by omega)]
      ring

/-- The finite scalar coefficient model agrees with the actual product
    of polynomial factors (1-u z). -/
noncomputable def rootPolynomial (roots : List K) : Polynomial K :=
  (roots.map (fun u => 1 - Polynomial.C u * Polynomial.X)).prod

theorem rootCoeff_eq_coeff (roots : List K) (n : ℕ) :
    rootCoeff roots n = (rootPolynomial roots).coeff n := by
  induction roots generalizing n with
  | nil =>
    simp [rootCoeff, rootPolynomial, Polynomial.coeff_one]
  | cons u us ih =>
    have hp : rootPolynomial (u::us) =
        (1-Polynomial.C u*Polynomial.X)*rootPolynomial us := rfl
    cases n with
    | zero =>
      rw [rootCoeff, ih, hp, sub_mul, one_mul,
        Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul_zero, mul_zero, sub_zero]
    | succ n =>
      rw [rootCoeff, ih, ih, hp, sub_mul, one_mul,
        Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul]

theorem B_rootCoeff_nil (X : A) (n : ℕ) :
    B (rootCoeff ([] : List K)) X n = X^n := by
  induction n with
  | zero => simp [rootCoeff]
  | succ n ih => rw [B_succ, ih]; simp [rootCoeff, pow_succ']

theorem B_rootCoeff_cons (X : A) (u : K) (us : List K) (n : ℕ) :
    B (rootCoeff (u::us)) X (n+1) =
      B (rootCoeff us) X (n+1) - u • B (rootCoeff us) X n := by
  induction n with
  | zero =>
    simp only [B_succ, B_zero, rootCoeff, sub_smul, mul_smul]
    abel
  | succ n ih =>
    rw [B_succ, ih, B_succ (rootCoeff us) X (n+1),
      B_succ (rootCoeff us) X n, rootCoeff, mul_sub, mul_smul_comm, smul_add,
      sub_smul, mul_smul]
    abel

/-- Reversed characteristic-root identity. The right side is an actual
    product of linear factors evaluated in A, with central scalar roots. -/
theorem B_rootCoeff_factor (X : A) (roots : List K) :
    B (rootCoeff roots) X roots.length =
      (roots.map (fun u => X - u • (1 : A))).prod := by
  induction roots with
  | nil => simp [rootCoeff]
  | cons u us ih =>
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    rw [B_rootCoeff_cons, B_recurrence (rootCoeff us) X us.length 1
      (fun k hk => rootCoeff_support us k hk), ih, pow_one, sub_mul,
      smul_mul_assoc, one_mul]

theorem B_rootCoeff_general (X : A) (roots : List K) (D : ℕ)
    (hD : roots.length ≤ D) :
    B (rootCoeff roots) X D =
      X^(D-roots.length) * (roots.map (fun u => X - u • (1 : A))).prod := by
  have he : D = roots.length + (D-roots.length) := by omega
  conv_lhs => rw [he]
  rw [B_recurrence _ _ _ _ (fun k hk => rootCoeff_support roots k hk),
    B_rootCoeff_factor]

theorem B_commute (H : ℕ → K) (X : A) (n : ℕ) :
    Commute X (B H X n) := by
  have hs (a : K) : Commute X (a • (1 : A)) := by
    change X * (a • 1) = (a • 1) * X
    rw [mul_smul_comm, mul_one, smul_mul_assoc, one_mul]
  induction n with
  | zero => exact hs _
  | succ n ih => exact ((Commute.refl X).mul_right ih).add_right (hs _)

/-- A nonzero scalar plus a nilpotent element is invertible in the
    actual block endomorphism algebra. -/
theorem nilpotent_add_scalar_unit (N : A) (a : K)
    (hN : IsNilpotent N) (ha : a ≠ 0) :
    IsUnit (N+a•(1:A)) := by
  have hU : IsUnit (a•(1:A)) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (isUnit_iff_ne_zero.mpr ha).map (algebraMap K A)
  exact hN.isUnit_add_right_of_commute hU (by
    change N*(a•1) = (a•1)*N
    rw [mul_smul_comm, mul_one, smul_mul_assoc, one_mul])

/-- All nonzero-root factors are units on a nilpotent zero-eigenvalue
    block. -/
theorem nilpotent_factor_product_isUnit (N : A) (hN : IsNilpotent N)
    (roots : List K) (hne : ∀ u ∈ roots, u ≠ 0) :
    IsUnit (roots.map (fun u => N-u•(1:A))).prod := by
  induction roots with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons, List.prod_cons]
    apply IsUnit.mul
    · have hu := hne u (List.mem_cons_self)
      simpa [neg_smul, sub_eq_add_neg] using
        nilpotent_add_scalar_unit N (-u) hN (neg_ne_zero.mpr hu)
    · exact ih (fun v hv => hne v (List.mem_cons_of_mem _ hv))

/-- The zero-eigenvalue generalized eigenspace condition in §4.5:
    B_D(N)=0 iff N^(D−L)=0 when H has nonzero roots only. -/
theorem B_nilpotent_block_zero_iff
    (N : A) (hN : IsNilpotent N) (roots : List K)
    (hne : ∀ u ∈ roots, u ≠ 0) (D : ℕ) (hD : roots.length ≤ D) :
    B (rootCoeff roots) N D = 0 ↔ N^(D-roots.length) = 0 := by
  rw [B_rootCoeff_general N roots D hD,
    (nilpotent_factor_product_isUnit N hN roots hne).mul_left_eq_zero]

/-- If the root list contains the q*a_u copies of u consecutively,
    and the corresponding nilpotent power (T-uI)^(q*a_u) is zero, the
    whole reversed-factor product and B_D vanish on that block. -/
theorem B_root_power_block_zero (T : A) (u : K)
    (pre post : List K) (e D : ℕ)
    (hD : (pre ++ List.replicate e u ++ post).length ≤ D)
    (hkill : (T-u•(1:A))^e = 0) :
    B (rootCoeff (pre ++ List.replicate e u ++ post)) T D = 0 := by
  rw [B_rootCoeff_general T _ D hD]
  simp [List.map_append, List.prod_append, List.prod_replicate, hkill]

/-- Recover the exponent q(a_b+1) after translating the entire
    residual eigenvalue b to zero, i.e. L=q(m−a_b), D=q(m+1). -/
theorem residual_block_exponent
    (N : A) (hN : IsNilpotent N) (roots : List K)
    (hne : ∀ u ∈ roots, u ≠ 0) (q m a : ℕ) (ha : a ≤ m)
    (hL : roots.length = q*(m-a)) :
    B (rootCoeff roots) N ((m+1)*q) = 0 ↔ N^(q*(a+1)) = 0 := by
  have hD : roots.length ≤ (m+1)*q := by
    rw [hL, Nat.mul_comm q (m-a)]
    exact Nat.mul_le_mul_right q (by omega)
  rw [B_nilpotent_block_zero_iff N hN roots hne _ hD, hL]
  have he : (m+1)*q - q*(m-a) = q*(a+1) := by
    rw [Nat.mul_comm (m+1) q, ← Nat.mul_sub_left_distrib]
    congr 1
    omega
  rw [he]

end Algebra
/-! Pure-vector tensor-coordinate detection of B_D in the high symbol. -/

def constantIndex (s D : ℕ) (hs : 0 < s) :
    Fin s → Fin (s*D+1) := fun _ => ⟨D, by
      have h := Nat.mul_le_mul_right D (show 1 ≤ s by omega)
      simp only [one_mul] at h
      omega⟩

@[simp] theorem constantIndex_val (s D : ℕ) (hs : 0 < s) (i : Fin s) :
    (constantIndex s D hs i).val = D := rfl

theorem constantIndex_mem (s D : ℕ) (hs : 0 < s) :
    constantIndex s D hs ∈ multiIndices s D := by
  simp [mem_multiIndices, Finset.sum_const, nsmul_eq_mul]

/-- If a tuple of total degree sD is not the constant tuple D, one
    coordinate must be strictly larger than D. -/
theorem multiIndices_exists_gt {s D : ℕ} (hs : 0 < s)
    (a : Fin s → Fin (s*D+1)) (ha : a ∈ multiIndices s D)
    (hne : a ≠ constantIndex s D hs) :
    ∃ i : Fin s, D < (a i).val := by
  classical
  by_contra h
  have hle (i : Fin s) : (a i).val ≤ D :=
    Nat.le_of_not_gt (fun hi => h ⟨i,hi⟩)
  have hex : ∃ i : Fin s, (a i).val < D := by
    by_contra hx
    apply hne
    funext i
    apply Fin.ext
    have hge : D ≤ (a i).val := Nat.le_of_not_gt (fun hi => hx ⟨i,hi⟩)
    exact le_antisymm (hle i) hge
  obtain ⟨i,hi⟩ := hex
  have hlt : (∑ i : Fin s, (a i).val) < (∑ _i : Fin s, D) :=
    Finset.sum_lt_sum (fun i _ => hle i) ⟨i,Finset.mem_univ _,hi⟩
  rw [mem_multiIndices] at ha
  rw [ha] at hlt
  simpa [Finset.sum_const, nsmul_eq_mul] using hlt

theorem multiIndices_exists_ge {s D : ℕ} (hs : 0 < s)
    (a : Fin s → Fin (s*D+1)) (ha : a ∈ multiIndices s D) :
    ∃ i : Fin s, D ≤ (a i).val := by
  by_cases h : a = constantIndex s D hs
  · exact ⟨⟨0,hs⟩, by simp [h]⟩
  · obtain ⟨i,hi⟩ := multiIndices_exists_gt hs a ha h
    exact ⟨i,hi.le⟩

section Detection
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A nonzero endomorphism A whose image is invariant under T and killed
    by a power of T has a nonzero image vector in ker T. -/
theorem nilpotent_image_top (T U : Module.End K V) (hcomm : Commute T U)
    (n : ℕ) (hkill : T^n * U = 0) (hnz : U ≠ 0) :
    ∃ v, U v ≠ 0 ∧ T (U v) = 0 := by
  classical
  induction n with
  | zero => simp at hkill; exact False.elim (hnz hkill)
  | succ n ih =>
    by_cases hprev : T^n*U = 0
    · exact ih hprev
    have hex : ∃ v, (T^n*U) v ≠ 0 := by
      by_contra h
      apply hprev
      apply LinearMap.ext
      intro v
      by_contra hv
      exact h ⟨v,hv⟩
    obtain ⟨v,hv⟩ := hex
    have he : U ((T^n) v) = (T^n*U) v :=
      congrArg (fun f : Module.End K V => f v) (hcomm.pow_left n).eq.symm
    refine ⟨(T^n) v, by rw [he]; exact hv, ?_⟩
    rw [he]
    have h : T*(T^n*U) = 0 := by rw [← mul_assoc, ← pow_succ', hkill]
    exact congrArg (fun f : Module.End K V => f v) h

end Detection

section Coordinates
variable {K : Type*} [Field K]

/-- Coefficient of the actual tensor basis in the image of the pure tensor
    v^{⊗s} under the finite endomorphism sum in (high-G-matrix). A symmetric
    tensor map that vanishes must have all these coordinates zero. -/
def symbolCoordinate {n s D : ℕ} (B : ℕ → Module.End K (Fin n → K))
    (mom : (Fin s → Fin (s*D+1)) → K) (v : Fin n → K) (coords : Fin s → Fin n) : K :=
  ∑ a ∈ multiIndices s D, mom a * ∏ i : Fin s, B (a i).val v (coords i)

theorem symbolCoordinate_vanish_iff {n s D : ℕ} (hs : 0 < s)
    (T : Module.End K (Fin n → K))
    (B : ℕ → Module.End K (Fin n → K))
    (mom : (Fin s → Fin (s*D+1)) → K)
    (hrec : ∀ j, B (D+j) = T^j*B D)
    (hcomm : Commute T (B D))
    (hkill : ∃ j, T^j*B D = 0)
    (hnorm : mom (constantIndex s D hs) = 1) :
    (∀ v coords, symbolCoordinate B mom v coords = 0) ↔ B D = 0 := by
  classical
  constructor
  · intro hall
    by_contra hnz
    obtain ⟨j,hj⟩ := hkill
    obtain ⟨v,hv,hTv⟩ := nilpotent_image_top T (B D) hcomm j hj hnz
    have hx : ∃ i : Fin n, (B D v) i ≠ 0 := by
      by_contra h
      apply hv
      funext i
      by_contra hi
      exact h ⟨i,hi⟩
    obtain ⟨k,hk⟩ := hx
    have hzero (i : ℕ) (hi : D < i) : B i v = 0 := by
      have he : i = D+(i-D) := by omega
      rw [he, hrec, Module.End.mul_apply]
      apply Module.End.pow_map_zero_of_le (k:=1) (by omega)
      simpa using hTv
    have HH := hall v (fun _ => k)
    unfold symbolCoordinate at HH
    rw [Finset.sum_eq_single (constantIndex s D hs)] at HH
    · simp only [hnorm, one_mul, constantIndex_val, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin] at HH
      exact (pow_ne_zero _ hk) HH
    · intro a ha hne
      obtain ⟨i,hi⟩ := multiIndices_exists_gt hs a ha hne
      rw [Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [hzero _ hi]; rfl : B (a i).val v k = 0), mul_zero]
    · intro hn
      exact (hn (constantIndex_mem s D hs)).elim
  · intro hBD v coords
    unfold symbolCoordinate
    apply Finset.sum_eq_zero
    intro a ha
    obtain ⟨i,hi⟩ := multiIndices_exists_ge hs a ha
    have hz : B (a i).val = 0 := by
      have he : (a i).val = D+((a i).val-D) := by omega
      rw [he,hrec,hBD,mul_zero]
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [hz]; rfl : B (a i).val v (coords i) = 0), mul_zero]

/-- Specialization to the actual finite reciprocal-polynomial
    coefficients of the manuscript. -/
theorem characteristic_symbol_vanish_iff {n s D : ℕ} (hs : 0 < s)
    (T : Module.End K (Fin n → K))
    (roots : List K) (hD : roots.length ≤ D)
    (mom : (Fin s → Fin (s*D+1)) → K)
    (hkill : ∃ j, T^j*B (rootCoeff roots) T D = 0)
    (hnorm : mom (constantIndex s D hs) = 1) :
    (∀ v coords, symbolCoordinate (B (rootCoeff roots) T) mom v coords = 0) ↔
      T^(D-roots.length) * (roots.map (fun u => T-u•(1 : Module.End K (Fin n → K)))).prod = 0 := by
  rw [symbolCoordinate_vanish_iff hs T _ mom
      (fun j => B_recurrence (rootCoeff roots) T D j
        (fun k hk => rootCoeff_support roots k (by omega)))
      (B_commute _ _ _) hkill hnorm, B_rootCoeff_general T roots D hD]

end Coordinates
end AVCheck.High
