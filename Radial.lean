import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace TypeAAV.Radial

/-!
Section 4: the algebraic part of the circular kernel construction.
The analytic passage from a multivalued integral to differential
equations is kept separate from the rational-function identities.
-/

section Occupancy

variable {ι K : Type*} [DecidableEq ι] [Field K]

abbrev Counts (ι : Type*) := ι → ℕ

/-- Moving one unit of occupation from coordinate i to coordinate j.
When the source count is zero the operator coefficient is zero. -/
def transfer (α : Counts ι) (i j : ι) : Counts ι :=
  fun k => if k = i then α k - 1 else if k = j then α k + 1 else α k

@[simp] theorem transfer_source (α : Counts ι) (i j : ι) :
    transfer α i j i = α i - 1 := by simp [transfer]

theorem transfer_target (α : Counts ι) {i j : ι} (h : i ≠ j) :
    transfer α i j j = α j + 1 := by simp [transfer, Ne.symm h]

theorem transfer_return (α : Counts ι) {i j : ι} (h : i ≠ j)
    (hp : 0 < α i) : transfer (transfer α i j) j i = α := by
  funext k
  by_cases hk : k = i
  · subst k
    simp [transfer, h, Nat.sub_add_cancel (Nat.succ_le_iff.mpr hp)]
  · by_cases hk' : k = j
    · subst k
      simp [transfer, Ne.symm h]
    · simp [transfer, hk, hk']

/-- Exact row-action on dual coefficient functions of u_i ∂/∂u_j.
No assumption about a truncation boundary is needed, since the
coefficient is zero when the source count is zero. -/
def rootAction (i j : ι) (v : Counts ι → K) : Counts ι → K :=
  fun α => (α j : K) * v (transfer α j i)

def diagonal (f v : Counts ι → K) : Counts ι → K :=
  fun α => f α * v α

def bracket (A B : (Counts ι → K) → (Counts ι → K))
    (v : Counts ι → K) : Counts ι → K :=
  fun α => A (B v) α - B (A v) α

/-- Formula (4.2), read on actual monomial row operators and on every
probe. This is an operator identity, not just a formula defining T_ij. -/
theorem occupancy_double_commutator (i j : ι) (h : i ≠ j)
    (f v : Counts ι → K) (α : Counts ι) :
    bracket (rootAction i j) (bracket (rootAction j i) (diagonal f)) v α =
      ((α i : K) * ((α j : K) + 1) * (f α - f (transfer α i j)) +
        (α j : K) * ((α i : K) + 1) * (f α - f (transfer α j i))) * v α := by
  simp only [bracket, rootAction, diagonal]
  rw [transfer_target α (Ne.symm h), transfer_target α h]
  push_cast
  by_cases hi : 0 < α i
  · rw [transfer_return α h hi]
    by_cases hj : 0 < α j
    · rw [transfer_return α (Ne.symm h) hj]
      ring
    · have hj' : α j = 0 := Nat.eq_zero_of_not_pos hj
      simp [hj']
      ring
  · have hi' : α i = 0 := Nat.eq_zero_of_not_pos hi
    by_cases hj : 0 < α j
    · rw [transfer_return α (Ne.symm h) hj]
      simp [hi']
      ring
    · have hj' : α j = 0 := Nat.eq_zero_of_not_pos hj
      simp [hi', hj']

end Occupancy

section Parameters

/-- The numerical relation between the paper's degree and parameters.
n=mp+r, s=p-r+1, c=q/p, D=(m+1)q. -/
theorem integral_degree_identity {m p r n q s : ℕ} (hp : p ≠ 0)
    (hr : r ≤ p) (hn : n = m*p+r) (hs : s = p-r+1) :
    ((m+1 : ℕ) : ℚ) * q = ((q : ℚ) / p) * ((n : ℚ) + s - 1) := by
  rw [hn, hs]
  push_cast [Nat.cast_sub hr]
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  field_simp <;> ring

/-- Pascal subtraction in the zero-weight dimension of the top
summand, after applying the usual stars-and-bars count. -/
theorem top_zero_weight_dimension (n s : ℕ) (hn : 1 ≤ n) (hs : 1 ≤ s) :
    (n+s-1).choose s - (n+s-2).choose (s-1) = (n+s-2).choose s := by
  have h1 : n+s-2+1 = n+s-1 := by omega
  have h2 : s-1+1 = s := by omega
  have hp := Nat.choose_succ_succ' (n+s-2) (s-1)
  rw [h1,h2] at hp
  omega

end Parameters

section Kernel

variable {K : Type*} [Field K]

/-- Rational ordinary KZ kernel factor P_a(i). -/
def P (x y : K) : K := (y - x)⁻¹

/-- Pairwise partial fractions for the one-variable part of the
logarithmic derivative computation. -/
theorem single_partial_fraction (x i j : K) (hij : i ≠ j)
    (hi : x ≠ i) (hj : x ≠ j) :
    P i x * P j x = (P i x - P j x) / (i - j) := by
  have hi' : x-i ≠ 0 := sub_ne_zero.mpr hi
  have hj' : x-j ≠ 0 := sub_ne_zero.mpr hj
  have hij' : i-j ≠ 0 := sub_ne_zero.mpr hij
  simp only [P]
  field_simp <;> ring

/-- Clearing just P-products separately is much cheaper than expanding
all six denominators at once. -/
private theorem pair_fraction_core (a b c d t e : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (ht : t ≠ 0) (he : e ≠ 0) (hbt : b = a+t) (hdt : d=c+t)
    (hce : c=a-e) :
    (a⁻¹*d⁻¹-c⁻¹*b⁻¹)/e =
      (a⁻¹*d⁻¹+c⁻¹*b⁻¹-a⁻¹*c⁻¹-b⁻¹*d⁻¹)/t := by
  let Q := a*b*c*d
  have hQ : Q ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd
  have hAD : (a⁻¹*d⁻¹)*Q = b*c := by
    dsimp [Q]
    field_simp [ha, hd] <;> ring
  have hCB : (c⁻¹*b⁻¹)*Q = a*d := by
    dsimp [Q]
    field_simp [hc, hb] <;> ring
  have hAC : (a⁻¹*c⁻¹)*Q = b*d := by
    dsimp [Q]
    field_simp [ha, hc] <;> ring
  have hBD : (b⁻¹*d⁻¹)*Q = a*c := by
    dsimp [Q]
    field_simp [hb, hd] <;> ring
  apply mul_right_cancel₀ hQ
  rw [div_mul_eq_mul_div₀, div_mul_eq_mul_div₀]
  simp only [sub_mul, add_mul, hAD, hCB, hAC, hBD]
  field_simp [he, ht]
  rw [hbt, hdt, hce]
  ring

/-- The exact two-variable relation in the paragraph below eq:exact.
This checks the sign, orientation, and four terms on the right. -/
theorem pair_partial_fraction (xi xj ya yb : K) (hij : xi ≠ xj)
    (hab : ya ≠ yb) (hai : ya ≠ xi) (haj : ya ≠ xj)
    (hbi : yb ≠ xi) (hbj : yb ≠ xj) :
    (P xi ya * P xj yb - P xi yb * P xj ya) / (ya-yb) =
      (P xi ya * P xj yb + P xi yb * P xj ya -
        P xi ya * P xi yb - P xj ya * P xj yb) / (xi-xj) := by
  change ((ya-xi)⁻¹*(yb-xj)⁻¹-(yb-xi)⁻¹*(ya-xj)⁻¹)/(ya-yb) =
    ((ya-xi)⁻¹*(yb-xj)⁻¹+(yb-xi)⁻¹*(ya-xj)⁻¹-(ya-xi)⁻¹*(yb-xi)⁻¹-(ya-xj)⁻¹*(yb-xj)⁻¹)/(xi-xj)
  exact pair_fraction_core _ _ _ _ _ _
    (sub_ne_zero.mpr hai) (sub_ne_zero.mpr haj) (sub_ne_zero.mpr hbi)
    (sub_ne_zero.mpr hbj) (sub_ne_zero.mpr hij) (sub_ne_zero.mpr hab)
    (by ring) (by ring) (by ring)

/-- The numerical cancellation of the exponent 2c and averaging 1/2. -/
theorem pair_average_factor {c : ℚ} {a b : ℕ} :
    2*c * ((a : ℚ)*b / 2) = c * (a : ℚ)*b := by ring

/-- After cancellation of the derivatives of K itself, the single
variable logarithmic derivative splits into one term per j≠i. The
label count terms here are actual finite sums, including zero counts. -/
theorem single_log_derivative_split {A I : Type*} [Fintype A] [Fintype I]
    [DecidableEq I] (label : A → I) (Pval : A → I → K) (i : I) :
    (∑ a, (-Pval a i + if label a = i then ∑ j, Pval a j else 0)) =
      ∑ j ∈ Finset.univ.erase i,
        ∑ a, ((if label a = i then Pval a j else 0) -
              (if label a = j then Pval a i else 0)) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : label a = i
  · rw [if_pos h]
    have hsum := Finset.sum_erase_add (s := Finset.univ) (f := Pval a)
      (Finset.mem_univ i)
    calc
      -Pval a i + ∑ j, Pval a j =
          ∑ j ∈ Finset.univ.erase i, Pval a j := by rw [← hsum]; ring
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [h, Ne.symm hji]
  · rw [if_neg h]
    symm
    rw [Finset.sum_eq_single (label a)]
    · simp [h]
    · intro j hj hne
      simp [h, Ne.symm hne]
    · simp [h]

/-- Pair terms with equal labels cancel by finite skew symmetrization.
The diagonal is automatically zero; no order or arbitrary pairing of
the tensor variables is used. -/
theorem equal_label_pairs_cancel {A : Type*} [CharZero K]
    (S : Finset A) (y : A → K) :
    (∑ a ∈ S, ∑ b ∈ S, (y a-y b)⁻¹) = 0 := by
  let z := ∑ a ∈ S, ∑ b ∈ S, (y a-y b)⁻¹
  have hs : z = -z := calc
    z = ∑ b ∈ S, ∑ a ∈ S, (y a-y b)⁻¹ :=
      Finset.sum_comm
    _ = -(∑ b ∈ S, ∑ a ∈ S, (y b-y a)⁻¹) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro b hb
      rw [← inv_neg, neg_sub]
    _ = -z := rfl
  have h2 : (2 : K) * z = 0 := by
    rw [two_mul, add_eq_zero_iff_eq_neg]
    exact hs
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Combining the one-variable and distinct-label pair contributions
recovers the coefficients of the actual monomial double commutator. -/
theorem occupancy_coefficient_assembly (a b : ℕ) (r rm rp : K) :
    ((a : K)*(r-rm)+(b : K)*(r-rp)) +
      ((a : K)*(b : K))*(2*r-rm-rp) =
      (a : K)*(1+b)*(r-rm)+(b : K)*(1+a)*(r-rp) := by ring

end Kernel

section Circular

variable {K : Type*} [Field K]

/-- Coefficient of H(z)/(1-zu). This is a finite convolution; no
analytic convergence or choice of branch is implicit. -/
def B (H : ℕ → K) (i : ℕ) (u : K) : K :=
  ∑ a ∈ Finset.range (i+1), H (i-a) * u^a

/-- Polynomial of degree i for homogeneous weighted coefficients H_j.
This is the exact scaling property used in the degree-sD argument. -/
theorem B_homogeneous (H : ℕ → K) (t u : K) (i : ℕ) :
    B (fun j => t^j * H j) i (t*u) = t^i * B H i u := by
  unfold B
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hle : a ≤ i := by
    have := Finset.mem_range.mp ha
    omega
  rw [mul_pow]
  calc
    t ^ (i-a) * H (i-a) * (t^a*u^a) =
        (t^(i-a)*t^a) * (H (i-a)*u^a) := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hle]


/-- Each term in eq:high-G is in total degree sD, independent of
the particular value of the circular moment. -/
theorem product_B_homogeneous {s D : ℕ} (H : ℕ → K)
    (t : K) (u : Fin s → K) (occ : Fin s → ℕ)
    (h : ∑ a, occ a = s*D) :
    (∏ a, B (fun j => t^j * H j) (occ a) (t*u a)) =
      t^(s*D) * (∏ a, B H (occ a) (u a)) := by
  simp_rw [B_homogeneous]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h]

/-- A Laurent moment is all that the finite construction needs from
the normalized circular integral. Analytic existence and integration
by parts are not asserted by this definition. -/
structure CircularMoments (K : Type*) [Field K] (s : ℕ) where
  value : (Fin s → ℤ) → K
  normalized : value (fun _ => 0) = 1
  symmetric : ∀ (σ : Equiv.Perm (Fin s)) (p : Fin s → ℤ),
    value (p ∘ σ) = value p
  rotation : ∀ p, (∑ a, p a) ≠ 0 → value p = 0

/-- Coefficients of the finite sum (eq:high-G); each occupancy is
enumerated once since every index is ≤ sD. -/
noncomputable def G {s D : ℕ} (mom : CircularMoments K s)
    (H : ℕ → K) (u : Fin s → K) : K :=
  ∑ v : Fin s → Fin (s*D+1),
    if (∑ a, (v a : ℕ)) = s*D then
      mom.value (fun a => ((v a : ℕ) : ℤ) - D) *
        (∏ a, B H (v a) (u a))
    else 0

theorem G_homogeneous {s D : ℕ} (mom : CircularMoments K s)
    (H : ℕ → K) (u : Fin s → K) (t : K) :
    G (D := D) mom (fun j => t^j*H j) (fun a => t*u a) =
      t^(s*D) * G (D := D) mom H u := by
  unfold G
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  split_ifs with h
  · rw [product_B_homogeneous H t u (fun a => (v a : ℕ)) h]
    ring
  · simp

/-- Reindexing the complete finite coefficient sum under permutation
of the tensor factors, not simply a declaration of symmetry. -/
theorem G_symmetric {s D : ℕ} (mom : CircularMoments K s)
    (H : ℕ → K) (u : Fin s → K) (σ : Equiv.Perm (Fin s)) :
    G (D := D) mom H (u ∘ σ) = G (D := D) mom H u := by
  unfold G
  let E : (Fin s → Fin (s*D+1)) ≃ (Fin s → Fin (s*D+1)) := {
    toFun := fun v => v ∘ σ.symm
    invFun := fun v => v ∘ σ
    left_inv := fun v => by funext a; simp
    right_inv := fun v => by funext a; simp }
  apply Fintype.sum_equiv E
  intro v
  have hs : (∑ a, (E v a : ℕ)) = ∑ a, (v a : ℕ) :=
    σ.symm.sum_comp (fun a => (v a : ℕ))
  rw [hs]
  split_ifs
  · let g : Fin s → ℤ := fun a => ((v a : ℕ) : ℤ) - D
    have hm : mom.value (fun a => ((E v a : ℕ) : ℤ) - D) = mom.value g :=
      mom.symmetric σ.symm g
    rw [hm]
    congr 1
    apply Fintype.prod_equiv σ
    intro a
    change B H (v a) (u (σ a)) =
      B H (v (σ.symm (σ a))) (u (σ a))
    rw [Equiv.symm_apply_apply]
  · rfl

/-- If all index terms except the balanced tuple vanish, the finite
sum reduces to that tuple with exactly coefficient one. -/
theorem G_single_term {s D : ℕ} (mom : CircularMoments K s)
    (H : ℕ → K) (u : Fin s → K)
    (hv : ∀ v : Fin s → Fin (s*D+1),
      (∑ a, (v a : ℕ)) = s*D → (∃ a, (v a : ℕ) ≠ D) →
        ∏ a, B H (v a) (u a) = 0)
    (hD : D < s*D+1) :
    G (D := D) mom H u = ∏ a, B H D (u a) := by
  unfold G
  let v0 : Fin s → Fin (s*D+1) := fun _ => ⟨D,hD⟩
  rw [Finset.sum_eq_single v0]
  · have hSum : (∑ a, (v0 a : ℕ)) = s*D := by simp [v0]
    rw [if_pos hSum]
    have hexp : (fun a => ((v0 a : ℕ) : ℤ) - D) = (fun _ => 0) := by funext a; simp [v0]
    rw [hexp, mom.normalized, one_mul]
  · intro v hv' hne
    split_ifs with h
    · have hne' : ∃ a, (v a : ℕ) ≠ D := by
        by_contra h'
        apply hne
        funext a
        apply Fin.ext
        simpa [v0] using not_exists.mp h' a
      simp [hv v h hne']
    · rfl
  · simp

/-- The cutoff used for eq:high-G-matrix: if every index is at most
D and their sum is sD then all are D. -/
theorem balanced_indices_constant {s D : ℕ} (occ : Fin s → ℕ)
    (hBound : ∀ a, occ a ≤ D) (hSum : ∑ a, occ a = s*D) :
    ∀ a, occ a = D := by
  intro a
  by_contra hne
  have hlt : occ a < D := lt_of_le_of_ne (hBound a) hne
  have h := Finset.sum_lt_sum (fun x hx => hBound x)
    ⟨a, Finset.mem_univ a, hlt⟩
  simp [hSum] at h

/-- Without the upper bound, either all indices are D or at least
one is larger than D. This permits the surviving-term argument. -/
theorem sum_index_dichotomy {s D : ℕ} (occ : Fin s → ℕ)
    (hSum : ∑ a, occ a = s*D) :
    (∀ a, occ a = D) ∨ ∃ a, D < occ a := by
  classical
  by_cases h : ∃ a, D < occ a
  · exact Or.inr h
  · apply Or.inl
    exact balanced_indices_constant occ (fun a =>
      Nat.le_of_not_gt (fun ha => h ⟨a, ha⟩)) hSum

/-- The recurrence following from a polynomial H: B_{i+1}(u)
is H_{i+1}+u B_i(u). -/
theorem B_succ (H : ℕ → K) (i : ℕ) (u : K) :
    B H (i+1) u = H (i+1) + u * B H i u := by
  unfold B
  rw [Finset.mul_sum, Finset.sum_range_succ']
  simp only [Nat.sub_zero, pow_zero, mul_one]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  rw [show i+1-(a+1)=i-a by omega, pow_succ]
  ring

/-- In the construction, after residual multiplicity concentration H
is a polynomial of degree < D. This is the exact finite recurrence
used later in Proposition high-test. -/
theorem B_tail (H : ℕ → K) (D j : ℕ) (u : K)
    (hH : ∀ i, D < i → H i = 0) : B H (D+j) u = u^j * B H D u := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, B_succ, hH (D+j+1) (by omega), zero_add, ih, pow_succ]
    ring

/-- The equality of Euler degree singles out j=s among 0≤j≤s.
It genuinely uses the strict positivity of c and n≥2. -/
theorem euler_unique_top (c : ℚ) (n s j : ℕ) (hc : 0 < c)
    (hn : 2 ≤ n) (hjs : j ≤ s)
    (he : c * (j : ℚ) * ((n : ℚ)+j-1) =
       c * (s : ℚ) * ((n : ℚ)+s-1)) : j = s := by
  have hc' : c ≠ 0 := ne_of_gt hc
  have hf : (j : ℚ)*((n : ℚ)+j-1) =
      (s : ℚ)*((n : ℚ)+s-1) := by
    apply mul_left_cancel₀ hc'
    simpa only [mul_assoc] using he
  by_contra hneq
  have hlt : (j : ℚ) < (s : ℚ) := by exact_mod_cast lt_of_le_of_ne hjs hneq
  have hpos : 0 < (n : ℚ) + j + s - 1 := by
    have hn' : (2 : ℚ) ≤ n := by exact_mod_cast hn
    linarith [show (0:ℚ) ≤ j by exact_mod_cast Nat.zero_le j, show (0:ℚ) ≤ s by exact_mod_cast Nat.zero_le s]
  have hz : ((s : ℚ)-j) * ((n : ℚ)+j+s-1) = 0 := by nlinarith [hf]
  exact (ne_of_gt (mul_pos (sub_pos.mpr hlt) hpos)) hz

end Circular

end TypeAAV.Radial
