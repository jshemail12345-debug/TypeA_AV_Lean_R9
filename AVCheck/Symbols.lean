import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basis
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Section 2: the symbol ideal and radial equations

The affine maximal-ideal generation theorem, PBW/current generation, and AJM
nonvanishing are external literature inputs. The algebraic steps below start
from their concrete output, namely the negative-current generators and the
two C₂ symbol projection rules. No assertion about an associated variety
or about the result of the radial calculation is taken as a premise.
-/

open scoped BigOperators
open Finset

namespace AVCheck.Symbols

set_option linter.unusedSectionVars false

section C2

variable {K ι M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- Mode index zero denotes the (-1)-current; index j+1 denotes the
    (-j-2)-current. A word acts by left composition. -/
def applyWord (action : ℕ → ι → M →ₗ[K] M) :
    List (ℕ × ι) → M → M
  | [], v => v
  | a :: w, v => action a.1 a.2 (applyWord action w v)

def wordSet (action : ℕ → ι → M →ₗ[K] M) (U : Set M) : Set M :=
  {v | ∃ (w : List (ℕ × ι)) (u : M), u ∈ U ∧ applyWord action w u = v}

def negativeGenerated (action : ℕ → ι → M →ₗ[K] M) (U : Set M) :
    Submodule K M :=
  Submodule.span K (wordSet action U)

theorem seed_mem_negativeGenerated (action : ℕ → ι → M →ₗ[K] M)
    (U : Set M) {u : M} (hu : u ∈ U) :
    u ∈ negativeGenerated action U := by
  apply Submodule.subset_span
  exact ⟨[], u, hu, rfl⟩

theorem current_stable_negativeGenerated (action : ℕ → ι → M →ₗ[K] M)
    (U : Set M) (j : ℕ) (i : ι) {v : M}
    (hv : v ∈ negativeGenerated action U) :
    action j i v ∈ negativeGenerated action U := by
  unfold negativeGenerated at hv ⊢
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w, u₀, hu₀, rfl⟩ := hu
    apply Submodule.subset_span
    exact ⟨(j,i) :: w, u₀, hu₀, rfl⟩
  | zero => simp
  | add u v hu hv ihu ihv => simpa only [map_add] using Submodule.add_mem _ ihu ihv
  | smul a u hu ihu => simpa only [map_smul] using Submodule.smul_mem _ a ihu

variable (action : ℕ → ι → M →ₗ[K] M)
variable (π : M →ₗ[K] MvPolynomial ι K)
variable (U : Set M)

/- The only projection facts required from the concrete affine VOA:
    the (-1)-mode becomes multiplication by a linear coordinate, and
    all more negative modes map to zero. -/
variable (hfirst : ∀ i v, π (action 0 i v) = MvPolynomial.X i * π v)
variable (hlower : ∀ j i v, π (action (j + 1) i v) = 0)

include hfirst hlower in
theorem word_symbol_mem_span (w : List (ℕ × ι)) {v : M} (hv : v ∈ U) :
    π (applyWord action w v) ∈ Ideal.span (π '' U) := by
  induction w with
  | nil => exact Ideal.subset_span ⟨v, hv, rfl⟩
  | cons a w ih =>
    rcases a with ⟨j, i⟩
    cases j with
    | zero =>
      rw [applyWord, hfirst]
      exact Ideal.mul_mem_left _ _ ih
    | succ j =>
      rw [applyWord, hlower]
      exact Ideal.zero_mem _

include hfirst hlower in
theorem negativeGenerated_symbol_mem_span (v : M)
    (hv : v ∈ negativeGenerated action U) :
    π v ∈ Ideal.span (π '' U) := by
  unfold negativeGenerated at hv
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w, u₀, hu₀, rfl⟩ := hu
    exact word_symbol_mem_span action π U hfirst hlower w hu₀
  | zero => simp
  | add u v hu hv ihu ihv => simpa only [map_add] using Ideal.add_mem _ ihu ihv
  | smul a u hu ihu =>
    rw [map_smul, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ ihu

/- Multiplication of a projected generated state by an arbitrary
    polynomial is realized by another generated state. In particular,
    stability of the projected image under all polynomial multipliers
    is a theorem, not an additional axiom. -/
include hfirst in
theorem polynomial_mul_lift (p : MvPolynomial ι K) (v : M)
    (hv : v ∈ negativeGenerated action U) :
    ∃ v' ∈ negativeGenerated action U, π v' = p * π v := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a • v, Submodule.smul_mem _ _ hv, ?_⟩
    simp [Algebra.smul_def]
  | add a b ha hb =>
    obtain ⟨va, hva, ea⟩ := ha
    obtain ⟨vb, hvb, eb⟩ := hb
    exact ⟨va + vb, Submodule.add_mem _ hva hvb, by simp [ea, eb, add_mul]⟩
  | mul_X p i hp =>
    obtain ⟨vp, hvp, ep⟩ := hp
    refine ⟨action 0 i vp, current_stable_negativeGenerated action U 0 i hvp, ?_⟩
    rw [hfirst, ep]
    ring

/- Realize the projected image as an ideal of the actual polynomial
    algebra, using the preceding lifting statement. -/
include hfirst in
def projectedIdeal : Ideal (MvPolynomial ι K) where
  carrier := {p | ∃ v ∈ negativeGenerated action U, π v = p}
  zero_mem' := ⟨0, Submodule.zero_mem _, map_zero _⟩
  add_mem' := by
    rintro a b ⟨u, hu, eu⟩ ⟨v, hv, ev⟩
    exact ⟨u + v, Submodule.add_mem _ hu hv, by simp [eu, ev]⟩
  smul_mem' := by
    intro p a ha
    obtain ⟨v, hv, ev⟩ := ha
    obtain ⟨v', hv', ev'⟩ := polynomial_mul_lift action π U hfirst p v hv
    exact ⟨v', hv', by simpa [ev] using ev'⟩

theorem mem_projectedIdeal (p : MvPolynomial ι K) :
    p ∈ projectedIdeal action π U hfirst ↔
      ∃ v ∈ negativeGenerated action U, π v = p := Iff.rfl

/- Proposition 2.2 at the level of the concrete polynomial algebra:
    the projected generated subspace equals the ideal generated by the
    projected horizontal seed states. -/
include hfirst hlower in
theorem projectedIdeal_eq_span :
    projectedIdeal action π U hfirst = Ideal.span (π '' U) := by
  apply le_antisymm
  · intro p hp
    obtain ⟨v, hv, rfl⟩ := (mem_projectedIdeal action π U hfirst p).mp hp
    exact negativeGenerated_symbol_mem_span action π U hfirst hlower v hv
  · apply Ideal.span_le.mpr
    rintro p ⟨u, hu, rfl⟩
    exact ⟨u, seed_mem_negativeGenerated action U hu, rfl⟩

/- Evaluation vanishes on all of the projected VOA ideal exactly when
    it vanishes on the horizontal seed symbols. This is the reduced
    set-theoretic zero locus assertion; no radicality is needed. -/
include hfirst hlower in
theorem projected_zero_iff_seeds (x : ι → K) :
    (∀ p ∈ projectedIdeal action π U hfirst, MvPolynomial.eval x p = 0) ↔
    (∀ u ∈ U, MvPolynomial.eval x (π u) = 0) := by
  rw [projectedIdeal_eq_span action π U hfirst hlower]
  constructor
  · intro H u hu
    exact H _ (Ideal.subset_span ⟨u, hu, rfl⟩)
  · intro H p hp
    have hle : Ideal.span (π '' U) ≤ RingHom.ker (MvPolynomial.eval x) := by
      apply Ideal.span_le.mpr
      rintro p ⟨u, hu, rfl⟩
      exact H u hu
    exact hle hp

end C2

section Covariant

variable {K ι U V J : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- A stable kernel of a nonzero intertwiner out of an irreducible
    horizontal module is zero. Irreducibility is stated for the
    specified operators (the horizontal Lie algebra), not for plain
    K-vector spaces. -/
theorem injective_of_irreducible_intertwiner (A : J → U →ₗ[K] U)
    (B : J → V →ₗ[K] V) (π : U →ₗ[K] V)
    (hirr : ∀ W : Submodule K U, (∀ j u, u ∈ W → A j u ∈ W) →
      W = ⊥ ∨ W = ⊤)
    (hinter : ∀ j u, π (A j u) = B j (π u))
    (hnz : ∃ u, π u ≠ 0) : Function.Injective π := by
  have H := hirr (LinearMap.ker π) (by
    intro j u hu
    rw [LinearMap.mem_ker] at hu ⊢
    rw [hinter, hu, map_zero])
  apply LinearMap.ker_eq_bot.mp
  rcases H with h | h
  · exact h
  · obtain ⟨u, hu⟩ := hnz
    have hm : u ∈ LinearMap.ker π := by rw [h]; exact Submodule.mem_top
    exact False.elim (hu (LinearMap.mem_ker.mp hm))

/-- The symbol covariant pairs with the seed module by evaluation of
    its actual multivariate polynomial symbol, as in (2.5). -/
def symbolEval (π : U →ₗ[K] MvPolynomial ι K) (x : ι → K) : U →ₗ[K] K :=
  (MvPolynomial.aeval x).toLinearMap.comp π

theorem symbolEval_apply (π : U →ₗ[K] MvPolynomial ι K) (x : ι → K) (u : U) :
    symbolEval π x u = MvPolynomial.eval x (π u) := by
  change MvPolynomial.aeval x (π u) = _
  rfl

theorem symbolEval_nonzero [Infinite K] (π : U →ₗ[K] MvPolynomial ι K)
    (hnz : ∃ u, π u ≠ 0) :
    ∃ x, symbolEval π x ≠ 0 := by
  obtain ⟨u, hu⟩ := hnz
  by_contra h
  push_neg at h
  apply hu
  apply MvPolynomial.funext
  intro x
  have H := LinearMap.congr_fun (h x) u
  rw [symbolEval_apply] at H
  simpa only [LinearMap.zero_apply, map_zero] using H

end Covariant

section MatrixCentering

variable {K I : Type*} [Field K] [CharZero K] [Fintype I] [DecidableEq I]

/-- The literal trace-zero projection used to extend equivariant
    polynomial maps from sl_n to gl_n. -/
def centerMatrix (X : Matrix I I K) : Matrix I I K :=
  X - (((Fintype.card I : K)⁻¹ * Matrix.trace X) • (1 : Matrix I I K))

theorem trace_centerMatrix [Nonempty I] (X : Matrix I I K) :
    Matrix.trace (centerMatrix X) = 0 := by
  have hn : (Fintype.card I : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold centerMatrix
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  field_simp

theorem centerMatrix_of_traceless (X : Matrix I I K)
    (h : Matrix.trace X = 0) : centerMatrix X = X := by
  simp [centerMatrix, h]

theorem centerMatrix_scalar_translation [Nonempty I] (X : Matrix I I K) (t : K) :
    centerMatrix (X + t • (1 : Matrix I I K)) = centerMatrix X := by
  have hn : (Fintype.card I : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold centerMatrix
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  have hcoeff : (Fintype.card I : K)⁻¹ * (Matrix.trace X + t * (Fintype.card I : K)) =
      (Fintype.card I : K)⁻¹ * Matrix.trace X + t := by
    field_simp
  rw [hcoeff, add_smul]
  abel

theorem centerMatrix_conj (X g ginv : Matrix I I K)
    (hleft : ginv * g = 1) (hright : g * ginv = 1) :
    centerMatrix (g * X * ginv) = g * centerMatrix X * ginv := by
  have ht : Matrix.trace (g * X * ginv) = Matrix.trace X := by
    rw [Matrix.trace_mul_comm (g * X) ginv, ← Matrix.mul_assoc, hleft, one_mul]
  unfold centerMatrix
  rw [ht, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, hright]

/-- Matrix-unit commutator at the regular diagonal; the sign determines
    the sign in the radial mixed Hessian equation. -/
theorem matrixUnit_diagonal_bracket (x : I → K) (i j : I) :
    Matrix.stdBasisMatrix i j (1 : K) * Matrix.diagonal x -
      Matrix.diagonal x * Matrix.stdBasisMatrix i j (1 : K) =
      (x j - x i) • Matrix.stdBasisMatrix i j (1 : K) := by
  ext a b
  rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply]
  by_cases ha : a = i
  · by_cases hb : b = j
    · subst a; subst b; simp [Matrix.stdBasisMatrix]
    · simp [Matrix.stdBasisMatrix, ha, hb, Ne.symm hb]
  · simp [Matrix.stdBasisMatrix, ha, Ne.symm ha]

end MatrixCentering

section Radial

variable {K E I : Type*} [Field K] [CharZero K]
  [AddCommGroup E] [Module K E] [Fintype I] [DecidableEq I]

/-- The contribution of the ordered pair (i,j); the diagonal contribution
    is zero because inverse zero is zero. -/
def flux (x : I → K) (t : I → I → E) (i j : I) : E :=
  (x i - x j)⁻¹ • t i j

def rowSum (B : I → I → E) (i : I) : E := ∑ j, B i j

def tracePair (h : I → K) (B : I → I → E) : E :=
  ∑ i, h i • rowSum B i

def halfPair (h : I → K) (B : I → I → E) : E :=
  (2 : K)⁻¹ • ∑ i, ∑ j, (h i - h j) • B i j

theorem flux_antisymm (x : I → K) (t : I → I → E)
    (ht : ∀ i j, t i j = t j i) :
    ∀ i j, flux x t j i = -flux x t i j := by
  intro i j
  unfold flux
  rw [show x j - x i = -(x i - x j) by ring, inv_neg, neg_smul, ht j i]

theorem total_antisymm_zero {K : Type*} [Field K] [CharZero K] [Module K E]
    (B : I → I → E)
    (hB : ∀ i j, B j i = -B i j) :
    ∑ i, rowSum B i = 0 := by
  let S : E := ∑ i, ∑ j, B i j
  have hS : S = -S := by
    change (∑ i, ∑ j, B i j) = -(∑ i, ∑ j, B i j)
    calc
      (∑ i, ∑ j, B i j) = ∑ i, ∑ j, B j i := Finset.sum_comm
      _ = ∑ i, ∑ j, - B i j := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact hB i j
      _ = _ := by simp only [Finset.sum_neg_distrib]
  have ht : (2 : K) • S = 0 := by
    rw [two_smul]
    nth_rw 1 [hS]
    exact neg_add_cancel S
  exact (smul_eq_zero.mp ht).resolve_left (by norm_num)

/-- Convert the unordered-pair contraction of the manuscript into a
    row contraction, using the antisymmetric ordered-pair matrix. -/
theorem halfPair_eq_tracePair (h : I → K) (B : I → I → E)
    (hB : ∀ i j, B j i = -B i j) :
    halfPair h B = tracePair h B := by
  have hs : (∑ i, ∑ j, h j • B i j) = -(∑ i, ∑ j, h i • B i j) := by
    calc
      (∑ i, ∑ j, h j • B i j) = ∑ i, ∑ j, h i • B j i := Finset.sum_comm
      _ = ∑ i, ∑ j, h i • (-B i j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hB i j]
      _ = _ := by simp only [smul_neg, Finset.sum_neg_distrib]
  unfold halfPair tracePair rowSum
  simp only [sub_smul, Finset.sum_sub_distrib, smul_sum]
  rw [hs, sub_neg_eq_add, ← two_smul K, smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : K) ≠ 0), one_smul]

/-- Recover coordinatewise equality from all traceless contractions and
    the zero-total constraint. Test vectors e_i-e_j supply equality
    of the coordinates; the zero total then forces every one to vanish. -/
theorem recover_traceless [Nonempty I] (g : I → E)
    (hzero : ∑ i, g i = 0)
    (htrace : ∀ h : I → K, (∑ i, h i) = 0 → (∑ i, h i • g i) = 0) :
    ∀ i, g i = 0 := by
  classical
  have heq : ∀ i j, g i = g j := by
    intro i j
    let h : I → K := fun a => (if a = i then 1 else 0) - (if a = j then 1 else 0)
    have hz : ∑ a, h a = 0 := by simp [h, Finset.sum_sub_distrib]
    have H := htrace h hz
    simp only [h, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul] at H
    simpa only [Finset.sum_ite_eq', mem_univ, if_true, sub_eq_zero] using H
  intro i
  have H : (Fintype.card I : K) • g i = 0 := by
    calc
      (Fintype.card I : K) • g i = ∑ _j : I, g i := by simp [Nat.cast_smul_eq_nsmul]
      _ = ∑ j, g j := by apply Finset.sum_congr rfl; intro j _; exact heq i j
      _ = 0 := hzero
  exact (smul_eq_zero.mp H).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- The actual finite summation in the proof of the mixed Hessian identity,
    once the mixed Hessian expression is known. Here d denotes the
    coordinate derivatives and B_ij=(x_i-x_j)d²F(E_ij,E_ji). -/
theorem mixed_row_sum (d : I → E) (x : I → K) (t B : I → I → E)
    (hd : ∑ i, d i = 0)
    (hB : ∀ i j, B i j = d i - d j - flux x t i j)
    (i : I) :
    rowSum B i = (Fintype.card I : K) • d i - rowSum (flux x t) i := by
  unfold rowSum
  simp only [hB, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hd,
    sub_zero, Nat.cast_smul_eq_nsmul]

/-- Differentiate infinitesimal equivariance in the opposite-root
    direction. The two actual readouts of that identity, before
    eliminating the off-diagonal first derivative, are hypotheses.
    This verifies the mixed Hessian formula and its sign. -/
theorem mixed_hessian_from_differentiated_equivariance
    (δ : K) (hδ : δ ≠ 0) (A B : E →ₗ[K] E)
    (f dᵢ dⱼ e H : E)
    (hfirst : δ • e = B f)
    (hderiv : (-δ) • H + (dᵢ - dⱼ) = A e) :
    δ • H = dᵢ - dⱼ - δ⁻¹ • A (B f) := by
  have he : e = δ⁻¹ • B f := by
    rw [← hfirst, smul_smul, inv_mul_cancel₀ hδ, one_smul]
  rw [he, map_smul, neg_smul] at hderiv
  rw [← hderiv]
  abel

/-- Derive the radial equations from the positive-mode equation and the
    differentiated equivariance (mixed Hessian) identity, with only their
    concrete scalar and Hessian readouts as hypotheses. -/
theorem radial_from_hessian [Nonempty I] (k : K) (d : I → E)
    (x : I → K) (t B : I → I → E)
    (ht : ∀ i j, t i j = t j i)
    (hd : ∑ i, d i = 0)
    (hB : ∀ i j, B i j = d i - d j - flux x t i j)
    (hcurrent : ∀ h : I → K, (∑ i, h i) = 0 →
      k • (∑ i, h i • d i) + halfPair h B = 0)
    (hk : k + (Fintype.card I : K) ≠ 0) :
    ∀ i, d i = (k + (Fintype.card I : K))⁻¹ • rowSum (flux x t) i := by
  have hanti : ∀ i j, B j i = -B i j := by
    intro i j
    rw [hB j i, hB i j, flux_antisymm x t ht i j]
    abel
  let g : I → E := fun i => (k + (Fintype.card I : K)) • d i - rowSum (flux x t) i
  have hg : ∑ i, g i = 0 := by
    simp only [g, Finset.sum_sub_distrib, ← smul_sum, hd, smul_zero,
      total_antisymm_zero (K := K) (flux x t) (flux_antisymm x t ht), sub_zero]
  have htrace : ∀ h : I → K, (∑ i, h i) = 0 → (∑ i, h i • g i) = 0 := by
    intro h hh
    have H := hcurrent h hh
    rw [halfPair_eq_tracePair h B hanti] at H
    unfold tracePair at H
    simp only [mixed_row_sum d x t B hd hB] at H
    change (∑ i, h i • ((k + (Fintype.card I : K)) • d i - rowSum (flux x t) i)) = 0
    calc
      _ = (∑ i, h i • (k • d i)) +
            (∑ i, h i • ((Fintype.card I : K) • d i - rowSum (flux x t) i)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [add_smul, add_sub_assoc, smul_add]
      _ = k • (∑ i, h i • d i) +
            (∑ i, h i • ((Fintype.card I : K) • d i - rowSum (flux x t) i)) := by
        congr 1
        rw [smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        exact smul_comm (h i) k (d i)
      _ = 0 := H
  have H := recover_traceless g hg htrace
  intro i
  have he : (k + (Fintype.card I : K)) • d i = rowSum (flux x t) i :=
    sub_eq_zero.mp (H i)
  calc
    d i = (k + (Fintype.card I : K))⁻¹ • ((k + (Fintype.card I : K)) • d i) := by
      rw [smul_smul, inv_mul_cancel₀ hk, one_smul]
    _ = _ := by rw [he]

/-- The double commutator agrees in its two possible orders on zero
    weight, exactly when the Cartan commutator kills the vector. -/
theorem zero_weight_commutator_symm (A B : E →ₗ[K] E) (v : E)
    (h : A (B v) - B (A v) = 0) :
    A (B v) = B (A v) := sub_eq_zero.mp h

/-- The symmetric opposite-root operator, extended by zero on the diagonal. -/
def rootPair (rho : I → I → E →ₗ[K] E) (f : E) (i j : I) : E :=
  if i = j then 0 else rho i j (rho j i f)

/-- Kernel-checked radial equation directly from the first and second
   differential readouts of infinitesimal equivariance and the
   current annihilation equation. -/
theorem radial_from_differentiated [Nonempty I] (k : K)
    (x : I → K) (d : I → E) (rho : I → I → E →ₗ[K] E)
    (f : E) (offDiagDeriv H : I → I → E)
    (hx : Function.Injective x)
    (hcartan : ∀ i j, i ≠ j →
      rho i j (rho j i f) - rho j i (rho i j f) = 0)
    (hd : ∑ i, d i = 0)
    (hfirst : ∀ i j, i ≠ j →
      (x i - x j) • offDiagDeriv j i = rho j i f)
    (hderiv : ∀ i j, i ≠ j →
      (-(x i - x j)) • H i j + (d i - d j) = rho i j (offDiagDeriv j i))
    (hcurrent : ∀ h : I → K, (∑ i, h i) = 0 →
      k • (∑ i, h i • d i) +
        halfPair h (fun i j => (x i - x j) • H i j) = 0)
    (hk : k + (Fintype.card I : K) ≠ 0) :
    ∀ i, d i = (k + (Fintype.card I : K))⁻¹ •
      rowSum (flux x (rootPair rho f)) i := by
  apply radial_from_hessian k d x _ _ _ hd _ hcurrent hk
  · intro i j
    by_cases hij : i = j
    · subst j; rfl
    · unfold rootPair
      simp only [if_neg hij, if_neg (Ne.symm hij)]
      exact sub_eq_zero.mp (hcartan i j hij)
  · intro i j
    by_cases hij : i = j
    · subst j
      simp [flux, rootPair]
    · rw [flux, rootPair, if_neg hij]
      exact mixed_hessian_from_differentiated_equivariance _ (sub_ne_zero.mpr (hx.ne hij))
        (rho i j) (rho j i) f (d i) (d j) (offDiagDeriv j i) (H i j)
        (hfirst i j hij) (hderiv i j hij)

/-- The explicit Euler identity associated with the radial system.
    The diagonal entries of t are set to zero, as in the extension of
    the manuscript's off-diagonal Tij to ordered pairs. -/
theorem radial_euler (x : I → K) (d : I → E) (t : I → I → E) (c : K)
    (hx : Function.Injective x) (ht : ∀ i j, t i j = t j i)
    (hdiag : ∀ i, t i i = 0)
    (hrad : ∀ i, d i = c • rowSum (flux x t) i) :
    (∑ i, x i • d i) = (c / 2) • ∑ i, ∑ j, t i j := by
  classical
  have hpair : ∀ i j, (x i - x j) • flux x t i j = t i j := by
    intro i j
    by_cases hij : i = j
    · subst j
      simp [flux, hdiag]
    · unfold flux
      rw [smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr (fun e => hij (hx e))), one_smul]
  calc
    (∑ i, x i • d i) = c • tracePair x (flux x t) := by
      unfold tracePair
      rw [smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hrad i]
      exact smul_comm (x i) c (rowSum (flux x t) i)
    _ = c • halfPair x (flux x t) := by
      rw [halfPair_eq_tracePair x (flux x t) (flux_antisymm x t ht)]
    _ = _ := by simp [halfPair, hpair, smul_smul, div_eq_mul_inv]

theorem homogeneous_degree_from_casimir (x : I → K) (d : I → E)
    (t : I → I → E) (c C deg : K) (v : E)
    (hv : v ≠ 0)
    (hx : Function.Injective x) (ht : ∀ i j, t i j = t j i)
    (hdiag : ∀ i, t i i = 0)
    (hrad : ∀ i, d i = c • rowSum (flux x t) i)
    (hcas : (∑ i, ∑ j, t i j) = C • v)
    (hhom : (∑ i, x i • d i) = deg • v) :
    deg = c / 2 * C := by
  have H := radial_euler x d t c hx ht hdiag hrad
  rw [hcas, hhom, smul_smul] at H
  have Hz : (deg - c / 2 * C) • v = 0 := by rw [sub_smul, H, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp Hz).resolve_right hv)

end Radial

section Casimir

/-- Computation for a weight supported on two distinct coordinates,
    with the trace-form normalization. -/
theorem casimir_two_endpoint {I : Type*} [Fintype I] [DecidableEq I]
    (a b : I) (hab : a ≠ b) (rho : I → ℚ) (s : ℚ) :
    let wt := fun i : I => s * ((if i = a then 1 else 0) - (if i = b then 1 else 0))
    (∑ i, wt i * (wt i + 2 * rho i)) = 2 * s * (s + rho a - rho b) := by
  classical
  dsimp only
  have he : ∀ i : I,
      s * ((if i = a then 1 else 0) - (if i = b then 1 else 0)) *
      (s * ((if i = a then 1 else 0) - (if i = b then 1 else 0)) + 2 * rho i) =
      (if i = a then s * (s + 2 * rho a) else 0) +
      (if i = b then (-s) * ((-s) + 2 * rho b) else 0) := by
    intro i
    by_cases ha : i = a
    · subst i
      simp [hab]
    · by_cases hb : i = b
      · subst i
        simp [ha]
      · simp [ha, hb]
  simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, if_true]
  ring

def rhoCoord (n : ℕ) (i : Fin n) : ℚ := ((n : ℚ) - 1) / 2 - i.val

theorem casimir_s_theta (n : ℕ) (s : ℚ) :
    let a : Fin (n + 2) := ⟨0, by omega⟩
    let b : Fin (n + 2) := ⟨n + 1, by omega⟩
    let wt := fun i : Fin (n + 2) =>
      s * ((if i = a then 1 else 0) - (if i = b then 1 else 0))
    (∑ i, wt i * (wt i + 2 * rhoCoord (n + 2) i)) =
      2 * s * ((n + 2 : ℕ) + s - 1) := by
  dsimp only
  rw [casimir_two_endpoint _ _ (by intro h; have := congrArg Fin.val h; simp at this)]
  unfold rhoCoord
  simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one]
  ring

/-- For n=mp+r and s=p-r+1, the Casimir degree is the second-row
    Jin generator degree; the circular functional in Section 4 uses
    per-variable degree D=(m+1)q and total degree sD. -/
theorem symmetric_generator_degree (n m p r q : ℕ) (hn : n = m * p + r)
    (hr : r < p) :
    (q : ℚ) / p * (p - r + 1 : ℕ) * ((n : ℚ) + (p - r + 1 : ℕ) - 1)
      = ((m + 1) * (p - r + 1) * q : ℕ) := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hn]
  push_cast [Nat.cast_sub (Nat.le_of_lt hr)]
  field_simp
  ring

end Casimir

end AVCheck.Symbols
