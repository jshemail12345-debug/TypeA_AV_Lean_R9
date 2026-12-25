import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Ideal.Lattice
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
Section 3, Small representations and alternating tensors.
The Cherednik-module classification and intersection theorem (ES/BGS) and
the passage to an actual polynomial action on tensor space are identified
as external inputs. The finite block argument is proved with quantified
assignments, not by assuming the desired rank bound.
-/
namespace AVCheck.Small

open scoped BigOperators Matrix
open Finset

section Allocation

variable {U : Type*} [Fintype U]

/-- If m disjoint p-tuples fit among the eigenspaces, the total capacity
is exactly m, because the ambient size is mp+r with r<p. -/
theorem capacity_eq (p m r : ℕ) (a d : U → ℕ)
    (hp : 0 < p) (hr : r < p)
    (dim : (∑ u, (p * a u + d u)) = p * m + r)
    (fit : m ≤ ∑ u, a u) :
    (∑ u, a u) = m ∧ (∑ u, d u) = r := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at dim
  have hle : (∑ u, a u) ≤ m := by
    by_contra! h
    have h' : m + 1 ≤ ∑ u, a u := h
    have hmul := Nat.mul_le_mul_left p h'
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have heq : (∑ u, a u) = m := Nat.le_antisymm hle fit
  rw [heq] at dim
  exact ⟨heq, by omega⟩

/-- A surviving disjoint block choice uses all the capacity of every
eigenvalue once total capacity is exactly the number of blocks. -/
theorem surviving_choice (a b : U → ℕ)
    (h : ∀ u, b u ≤ a u)
    (sum_eq : (∑ u, b u) = ∑ u, a u) :
    ∀ u, b u = a u := by
  classical
  intro u
  apply Nat.le_antisymm (h u)
  have ha := Finset.sum_erase_add (s := (Finset.univ : Finset U)) a
    (Finset.mem_univ u)
  have hb := Finset.sum_erase_add (s := (Finset.univ : Finset U)) b
    (Finset.mem_univ u)
  have hh : (∑ v ∈ (Finset.univ : Finset U).erase u, b v) ≤
      ∑ v ∈ (Finset.univ : Finset U).erase u, a v :=
    Finset.sum_le_sum fun v _ => h v
  omega

end Allocation

section ChainCapacity

variable {R B : Type*} [Fintype R] [Fintype B]

/-- If each block contains at most q positions of every chain,
the combined deficit of that chain fits in the unassigned positions. -/
theorem chain_excess_le_leftovers (q : ℕ) (l e : R → ℕ)
    (count : B → R → ℕ)
    (split : ∀ i, l i = (∑ b, count b i) + e i)
    (small : ∀ b i, count b i ≤ q) :
    ∑ i, (l i - q * Fintype.card B) ≤ ∑ i, e i := by
  classical
  apply Finset.sum_le_sum
  intro i _
  have hsum : (∑ b, count b i) ≤ ∑ _b : B, q :=
    Finset.sum_le_sum fun b _ => small b i
  simpa [Finset.sum_const, nsmul_eq_mul, Nat.mul_comm] using
    (show l i - q * Fintype.card B ≤ e i from by
      have hq : (∑ _b : B, q) = q * Fintype.card B := by
        simp [Finset.sum_const, nsmul_eq_mul, Nat.mul_comm]
      rw [hq] at hsum
      rw [split i]
      omega)

/-- Pigeonhole step of the necessity proof: a violation of the rank bound
forces an overfull (q+1 or more) chain in some p-block. -/
theorem overfull_chain (q d : ℕ) (l e : R → ℕ) (count : B → R → ℕ)
    (split : ∀ i, l i = (∑ b, count b i) + e i)
    (leftovers : ∑ i, e i = d)
    (bad : d < ∑ i, (l i - q * Fintype.card B)) :
    ∃ b i, q < count b i := by
  classical
  by_contra! h
  have hle := chain_excess_le_leftovers q l e count split h
  rw [leftovers] at hle
  omega

end ChainCapacity

section DeterminantCoefficient

/-- Contribution to the bottom tensor after applying the term of the
Vandermonde determinant indexed by t to the alternant term indexed by s.
In the Jordan-chain basis, a bottom component is nonzero exactly when
the exponent in each slot equals its basis index.  The two signs then
cancel. -/
def bottomWeight {l : ℕ} (s t : Equiv.Perm (Fin l)) : ℤ :=
  if s = t then (↑(Equiv.Perm.sign s) : ℤ) * (↑(Equiv.Perm.sign t) : ℤ) else 0

theorem bottomWeight_of_powers {l : ℕ} (s t : Equiv.Perm (Fin l)) :
    bottomWeight s t =
      if ∀ i, (s i).val = (t i).val then
        (↑(Equiv.Perm.sign s) : ℤ) * (↑(Equiv.Perm.sign t) : ℤ) else 0 := by
  classical
  by_cases h : s = t
  · subst t
    simp [bottomWeight]
  · have h' : ¬ ∀ i, (s i).val = (t i).val := by
      intro e
      apply h
      ext i
      exact e i
    simp [bottomWeight, h, h']

/-- The determinant expansion of the chain Vandermonde has bottom
coefficient l!, with no possible cancellation in characteristic zero. -/
theorem chain_bottom_coefficient (l : ℕ) :
    ∑ s : Equiv.Perm (Fin l), ∑ t : Equiv.Perm (Fin l), bottomWeight s t =
      (l.factorial : ℤ) := by
  classical
  have h (s : Equiv.Perm (Fin l)) : ∑ t : Equiv.Perm (Fin l), bottomWeight s t = 1 := by
    rw [Finset.sum_eq_single s]
    · simp [bottomWeight, Int.isUnit_mul_self (Equiv.Perm.sign s).isUnit]
    · intro t ht hne
      simp [bottomWeight, Ne.symm hne]
    · simp
  simp [h, Fintype.card_perm]

theorem chain_bottom_nonzero (l : ℕ) :
    (∑ s : Equiv.Perm (Fin l), ∑ t : Equiv.Perm (Fin l), bottomWeight s t) ≠ 0 := by
  rw [chain_bottom_coefficient l]
  exact_mod_cast Nat.factorial_ne_zero l

/-- Explicit coefficient model of a Jordan-chain tensor. A shift with
exponent t_i from basis coordinate s_i has coefficient one at output
coordinate w_i exactly when s_i=t_i+w_i, else it is zero. Summing the
determinant and alternant permutations gives the actual tensor
coefficient in this basis model (all signs are genuine permutation
signs). -/
def chainDetExpansion {l : ℕ} (w : Fin l → Fin l) : ℤ :=
  ∑ s : Equiv.Perm (Fin l), ∑ t : Equiv.Perm (Fin l),
    if ∀ i, (s i).val = (t i).val + (w i).val then
      (↑(Equiv.Perm.sign s) : ℤ) * (↑(Equiv.Perm.sign t) : ℤ) else 0

/-- Full determinant-action computation in the chain-coordinate model:
only the all-bottom coordinate survives, with coefficient (l+1)!.
In every other coordinate the total sum of the exponent permutation
equals the total sum of the input permutation and leaves no amount for
a positive output coordinate. -/
theorem chainDetExpansion_eq (l : ℕ) (w : Fin (l+1) → Fin (l+1)) :
    chainDetExpansion w =
      if ∀ i, w i = 0 then ((l+1).factorial : ℤ) else 0 := by
  classical
  by_cases h : ∀ i, w i = 0
  · rw [if_pos h, ← chain_bottom_coefficient (l+1)]
    unfold chainDetExpansion
    apply Finset.sum_congr rfl
    intro s hs
    apply Finset.sum_congr rfl
    intro t ht
    rw [bottomWeight_of_powers]
    simp [h]
  · rw [if_neg h, chainDetExpansion]
    apply Finset.sum_eq_zero
    intro s hs
    apply Finset.sum_eq_zero
    intro t ht
    apply if_neg
    intro E
    have hsum : (∑ i, (s i).val) = ∑ i, ((t i).val + (w i).val) :=
      Finset.sum_congr rfl fun i _ => E i
    rw [Finset.sum_add_distrib, Equiv.sum_comp s Fin.val, Equiv.sum_comp t Fin.val] at hsum
    have z : (∑ i, (w i).val) = 0 := by omega
    apply h
    intro i
    apply Fin.ext
    change (w i).val = 0
    have hi : (w i).val ≤ ∑ j, (w j).val :=
      Finset.single_le_sum (f := fun j => (w j).val) (fun j hj => Nat.zero_le _) (Finset.mem_univ i)
    omega

theorem chainDetExpansion_nonzero (l : ℕ) :
    chainDetExpansion (fun _ : Fin (l+1) => (0 : Fin (l+1))) ≠ 0 := by
  rw [chainDetExpansion_eq]
  simp [Nat.factorial_ne_zero]

end DeterminantCoefficient

section MonicVandermonde

variable {A : Type*} [CommRing A]

/-- A kernel vector with one coordinate equal to one forces the
determinant to vanish even over a ring with zero-divisors, as required
for the generally nonreduced quotient A/J_B. -/
theorem det_zero_of_monic_kernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι A) (c : ι → A) (j : ι)
    (monic : c j = 1) (ann : V *ᵥ c = 0) : V.det = 0 := by
  have h : Matrix.adjugate V *ᵥ (V *ᵥ c) = 0 := by rw [ann, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec_assoc,
    Matrix.one_mulVec] at h
  have hj := congrFun h j
  change V.det * c j = 0 at hj
  simpa [monic] using hj

/-- The power matrix is the square Vandermonde matrix; the columns are
powers 0 through q. -/
def powerMatrix (q : ℕ) (x : Fin (q+1) → A) :
    Matrix (Fin (q+1)) (Fin (q+1)) A :=
  Matrix.of fun i j => x i ^ j.val

theorem powerMatrix_det_zero (q : ℕ) (x c : Fin (q+1) → A)
    (monic : c (Fin.last q) = 1)
    (roots : ∀ i, ∑ j, x i ^ j.val * c j = 0) :
    (powerMatrix q x).det = 0 := by
  apply det_zero_of_monic_kernel _ c (Fin.last q) monic
  funext i
  exact roots i

/-- Exact block-ideal membership of the determinant witness: q+1
selected chain coordinates satisfy a common monic degree-q relation
modulo J, hence their Vandermonde determinant lies in J. -/
theorem powerMatrix_det_mem_ideal (q : ℕ) (x c : Fin (q+1) → A)
    (J : Ideal A) (monic : c (Fin.last q) = 1)
    (roots : ∀ i, (∑ j, x i ^ j.val * c j) ∈ J) :
    (powerMatrix q x).det ∈ J := by
  let f : A →+* A ⧸ J := Ideal.Quotient.mk J
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f (powerMatrix q x).det = 0
  rw [RingHom.map_det]
  have heq : f.mapMatrix (powerMatrix q x) = powerMatrix q (fun i => f (x i)) := by
    ext i j
    simp [powerMatrix, RingHom.mapMatrix_apply]
  rw [heq]
  apply powerMatrix_det_zero q _ (fun i => f (c i))
  · simp [monic]
  · intro i
    have h : f (∑ j, x i ^ j.val * c j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (roots i)
    simpa only [map_sum, map_mul, map_pow] using h


/-- The ordered pairs contributing the difference product. -/
def orderedPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun ij => ij.1 < ij.2

/-- Ordered pairs within the original Jordan chains (only these pairs
appear in the global Vandermonde witness). -/
def chainPairs {R : Type*} [DecidableEq R] {n : ℕ} (chain : Fin n → R) :
    Finset (Fin n × Fin n) :=
  (orderedPairs n).filter fun ij => chain ij.1 = chain ij.2

def chainDifferenceProduct {R : Type*} [DecidableEq R] {n : ℕ}
    (chain : Fin n → R) (x : Fin n → A) : A :=
  ∏ ij ∈ chainPairs chain, (x ij.2 - x ij.1)

/-- The overfull-chain argument's actual ideal membership. The only
Vandermonde fact not reconstructed here is the standard identity
det(x_i^j) = ∏(x_j-x_i), expressed for the selected q+1 coordinates.
An increasing embedding of the selected positions into one chain
makes its pair product divide the global chain difference product. -/
theorem chainDifferenceProduct_mem {R : Type*} [DecidableEq R] {n : ℕ}
    (chain : Fin n → R) (x : Fin n → A) (q : ℕ)
    (sel : Fin (q+1) ↪ Fin n) (hmono : StrictMono sel)
    (oneChain : ∀ i j, chain (sel i) = chain (sel j))
    (c : Fin (q+1) → A) (J : Ideal A)
    (monic : c (Fin.last q) = 1)
    (roots : ∀ i, (∑ j, x (sel i) ^ j.val * c j) ∈ J)
    (det_formula : (powerMatrix q (fun i => x (sel i))).det =
        ∏ ij ∈ orderedPairs (q+1), (x (sel ij.2) - x (sel ij.1))) :
    chainDifferenceProduct chain x ∈ J := by
  let e := sel.prodMap sel
  have sub : (orderedPairs (q+1)).map e ⊆ chainPairs chain := by
    intro ij h
    obtain ⟨ij', hmem, rfl⟩ := Finset.mem_map.mp h
    have hlt : ij'.1 < ij'.2 := (Finset.mem_filter.mp hmem).2
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono hlt⟩, oneChain _ _⟩
  have H : (∏ ij ∈ ((orderedPairs (q+1)).map e), (x ij.2 - x ij.1)) ∈ J := by
    rw [Finset.prod_map]
    change (∏ ij ∈ orderedPairs (q+1), (x (sel ij.2) - x (sel ij.1))) ∈ J
    rw [← det_formula]
    exact powerMatrix_det_mem_ideal q _ c J monic roots
  rw [chainDifferenceProduct, ← Finset.prod_sdiff sub]
  exact J.mul_mem_left _ H


/-- Select q+1 increasing positions from an overfull finite set. -/
theorem overfull_selection {n : ℕ} (S : Finset (Fin n)) (q : ℕ)
    (h : q < S.card) :
    ∃ sel : Fin (q+1) ↪ Fin n, StrictMono sel ∧ ∀ i, sel i ∈ S := by
  let e := S.orderEmbOfFin rfl
  let sel := (Fin.castLEEmb (Nat.succ_le_of_lt h)).trans e.toEmbedding
  refine ⟨sel, ?_, ?_⟩
  · intro i j hij
    exact e.strictMono (show (Fin.castLE (Nat.succ_le_of_lt h) i) <
      (Fin.castLE (Nat.succ_le_of_lt h) j) from hij)
  · intro i
    exact S.orderEmbOfFin_mem rfl (Fin.castLE (Nat.succ_le_of_lt h) i)

/-- The coefficient of [z^q] H(z)/(1-zT), with H supplied by the
formal product over the block. Writing powers in increasing order
makes the highest coefficient H₀ explicit. -/
def blockGenerator (q : ℕ) (H : ℕ → A) (T : A) : A :=
  ∑ j : Fin (q+1), T ^ j.val * H (q-j.val)

def blockIdeal {n : ℕ} (S : Finset (Fin n)) (q : ℕ) (H : ℕ → A)
    (x : Fin n → A) : Ideal A :=
  Ideal.span {a | ∃ i ∈ S, a = blockGenerator q H (x i)}

theorem blockGenerator_mem {n : ℕ} (S : Finset (Fin n)) (q : ℕ)
    (H : ℕ → A) (x : Fin n → A) (i : Fin n) (hi : i ∈ S) :
    blockGenerator q H (x i) ∈ blockIdeal S q H x :=
  Ideal.subset_span ⟨i, hi, rfl⟩

/-- Overfull positions in the same chain and block imply global
Vandermonde membership in the block ideal. The standard Vandermonde
determinant product identity is the only premise beyond the explicit
normalized generators and finite positions. -/
theorem global_vandermonde_mem_blockIdeal {R : Type*} [DecidableEq R] {n : ℕ}
    (chain : Fin n → R) (x : Fin n → A) (q : ℕ)
    (S T : Finset (Fin n)) (Tsub : T ⊆ S)
    (overfull : q < T.card)
    (inChain : ∀ i ∈ T, ∀ j ∈ T, chain i = chain j)
    (H : ℕ → A) (H0 : H 0 = 1)
    (det_formula : ∀ sel : Fin (q+1) ↪ Fin n,
      (powerMatrix q (fun i => x (sel i))).det =
        ∏ ij ∈ orderedPairs (q+1), (x (sel ij.2) - x (sel ij.1))) :
    chainDifferenceProduct chain x ∈ blockIdeal S q H x := by
  obtain ⟨sel, hmono, hmem⟩ := overfull_selection T q overfull
  apply chainDifferenceProduct_mem chain x q sel hmono
    (fun i j => inChain (sel i) (hmem i) (sel j) (hmem j))
    (fun j => H (q-j.val)) (blockIdeal S q H x)
  · simpa using H0
  · intro i
    exact blockGenerator_mem S q H x (sel i) (Tsub (hmem i))
  · exact det_formula sel

end MonicVandermonde

section BlockCoefficient

variable {A : Type*} [CommRing A]

/-- Literal coefficient of z^q in (1-uz)^q(1-zX)^(-1), obtained
by multiplying the finite binomial expansion by the geometric series. -/
def blockCoefficient (q : ℕ) (u X : A) : A :=
  ∑ j ∈ Finset.range (q + 1),
    (-u)^j * X^(q-j) * (Nat.choose q j : A)

theorem blockCoefficient_eq (q : ℕ) (u X : A) :
    blockCoefficient q u X = (X-u)^q := by
  rw [blockCoefficient, sub_eq_add_neg, add_comm X (-u), add_pow]

/-- The q-power vanishing condition annihilates the normalized
coefficient generator, even for an arbitrary ring representation. -/
theorem blockCoefficient_annihilates {M : Type*} [AddCommGroup M] [Module A M]
    (q : ℕ) (u X : A) (v : M) (h : (X-u)^q • v = 0) :
    blockCoefficient q u X • v = 0 := by
  rw [blockCoefficient_eq, h]


/-- After the alternant-line determinant specialization H(z)=(1-uz)^q,
the actual block generator becomes (X-u)^q. The only normalization
premise is the explicit binomial coefficients of that specialization. -/
theorem blockGenerator_normalized (q : ℕ) (H : ℕ → A) (u X : A)
    (normalized : ∀ j ≤ q, H j = (-u)^j * (Nat.choose q j : A)) :
    blockGenerator q H X = (X-u)^q := by
  rw [blockGenerator, Fin.sum_univ_eq_sum_range (fun j : ℕ => X ^ j * H (q-j)), sub_eq_add_neg, add_pow]
  apply Finset.sum_congr rfl
  intro j hj
  rw [normalized _ (Nat.sub_le q j), Nat.choose_symm (by
    have := Finset.mem_range.mp hj
    omega), ← mul_assoc]

end BlockCoefficient

section IntersectionBridge

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- An element kills the distinguished tensor if it is in its annihilator.
The annihilator is an ideal because the polynomial operators commute. -/
def tensorAnnihilator (v : M) : Ideal A where
  carrier := {a | a • v = 0}
  zero_mem' := zero_smul _ _
  add_mem' := by
    intro a b ha hb
    change (a + b) • v = 0
    rw [add_smul, ha, hb, add_zero]
  smul_mem' := by
    intro a b hb
    change (a * b) • v = 0
    rw [mul_smul, hb, smul_zero]

theorem mem_tensorAnnihilator (v : M) (a : A) :
    a ∈ tensorAnnihilator v ↔ a • v = 0 := Iff.rfl

/-- A surviving block's generator test extends from the coordinate
generators to its entire block ideal. -/
theorem span_annihilates (v : M) (S : Set A) (h : ∀ a ∈ S, a • v = 0) :
    Ideal.span S ≤ tensorAnnihilator v :=
  Ideal.span_le.mpr h


/-- The normalized individual block ideal acts by zero on a projected
alternating tensor, assuming the explicit q-power nilpotence in every
selected block slot. -/
theorem normalized_blockIdeal_annihilates {n : ℕ} (S : Finset (Fin n))
    (v : M) (x : Fin n → A) (q : ℕ) (H : ℕ → A) (u : A)
    (normalized : ∀ j ≤ q, H j = (-u)^j * (Nat.choose q j : A))
    (nilpotent : ∀ i ∈ S, (x i-u)^q • v = 0) :
    blockIdeal S q H x ≤ tensorAnnihilator v := by
  apply span_annihilates
  rintro _ ⟨i, hi, rfl⟩
  rw [blockGenerator_normalized q H u _ normalized, nilpotent i hi]

/-- Converse on each assignment: an ideal contained in the sum of the
selected block ideals annihilates the projected alternant, if each block
ideal annihilates it. This uses the actual ideal sum, not a vanishing premise
for the global ideal. -/
theorem block_sum_annihilates {B : Type*} (v : M)
    (I : Ideal A) (J : B → Ideal A)
    (containment : I ≤ ⨆ b, J b)
    (each_local : ∀ b, J b ≤ tensorAnnihilator v) :
    I ≤ tensorAnnihilator v :=
  containment.trans (iSup_le each_local)

/-- Necessity: the localized BGS intersection carries a concrete
Vandermonde witness into the common annihilator if every surviving
choice contains it. Contradiction then follows from the bottom coefficient.
The equality here is the localized ES/BGS input, not a rank-bound input. -/
theorem intersection_witness_contradiction {C : Type*} (v : M)
    (I : Ideal A) (J : C → Ideal A) (delta : A)
    (intersection : I = ⨅ c, J c)
    (kills : I ≤ tensorAnnihilator v)
    (membership : ∀ c, delta ∈ J c)
    (nonzero : delta • v ≠ 0) : False := by
  have dmem : delta ∈ I := by
    rw [intersection]
    exact Ideal.mem_iInf.mpr membership
  exact nonzero (kills dmem)


/-- The entire finite rank-bound argument, for one eigenvalue. The
localized choices and their block occupancy data are arbitrary. A
single overfull chain in a choice forces the global Vandermonde into
that choice's ideal; no rank bound is included in the input data. -/
theorem rank_bound_from_intersection {R C : Type*} [Fintype R]
    (a q d : ℕ) (l : R → ℕ) (v : M) (I : Ideal A)
    (J : C → Ideal A) (delta : A)
    (e : C → R → ℕ) (count : C → Fin a → R → ℕ)
    (split : ∀ c i, l i = (∑ b, count c b i) + e c i)
    (leftovers : ∀ c, ∑ i, e c i = d)
    (intersection : I = ⨅ c, J c)
    (kills : I ≤ tensorAnnihilator v)
    (overfull_vandermonde : ∀ c b i, q < count c b i → delta ∈ J c)
    (nonzero : delta • v ≠ 0) :
    ∑ i, (l i - q * a) ≤ d := by
  classical
  by_contra! h
  have membership (c : C) : delta ∈ J c := by
    obtain ⟨b, i, hbi⟩ :=
      overfull_chain q d l (e c) (count c) (split c) (leftovers c)
        (by simpa using h)
    exact overfull_vandermonde c b i hbi
  exact intersection_witness_contradiction v I J delta intersection kills membership nonzero


/-- Full local rank necessity from explicit block-position subsets,
the normalized block generators, and the BGS intersection of sums
of their ideals. The remaining representation-theoretic input is
that the polynomial operators annihilate the assigned alternant and
its chain Vandermonde action is nonzero. -/
theorem rank_bound_from_block_ideals {R C : Type*} [Fintype R] [DecidableEq R]
    {n : ℕ} (a q d : ℕ) (l : R → ℕ) (v : M) (I : Ideal A)
    (chain : Fin n → R) (x : Fin n → A)
    (S : C → Fin a → Finset (Fin n)) (H : C → Fin a → ℕ → A)
    (e : C → R → ℕ)
    (split : ∀ c i, l i = (∑ b, ((S c b).filter (fun j => chain j = i)).card) + e c i)
    (leftovers : ∀ c, ∑ i, e c i = d)
    (monic : ∀ c b, H c b 0 = 1)
    (intersection : I = ⨅ c, ⨆ b, blockIdeal (S c b) q (H c b) x)
    (kills : I ≤ tensorAnnihilator v)
    (det_formula : ∀ sel : Fin (q+1) ↪ Fin n,
      (powerMatrix q (fun i => x (sel i))).det =
        ∏ ij ∈ orderedPairs (q+1), (x (sel ij.2) - x (sel ij.1)))
    (nonzero : chainDifferenceProduct chain x • v ≠ 0) :
    ∑ i, (l i - q*a) ≤ d := by
  let J : C → Ideal A := fun c => ⨆ b, blockIdeal (S c b) q (H c b) x
  let count : C → Fin a → R → ℕ :=
    fun c b i => ((S c b).filter (fun j => chain j = i)).card
  apply rank_bound_from_intersection a q d l v I J
    (chainDifferenceProduct chain x) e count split leftovers intersection kills _ nonzero
  intro c b i overfull
  let T := (S c b).filter (fun j => chain j = i)
  have hmem : chainDifferenceProduct chain x ∈ blockIdeal (S c b) q (H c b) x := by
    apply global_vandermonde_mem_blockIdeal chain x q (S c b) T
      (Finset.filter_subset _ _) overfull
    · intro j hj k hk
      exact (Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk).2.symm
    · exact monic c b
    · exact det_formula
  exact (le_iSup (fun b => blockIdeal (S c b) q (H c b) x) b) hmem

/-- Assembly of the converse from projected alternants: the original
tensor is their sum and each projection's block-ideal argument gives
annihilation. -/
theorem sum_of_assignments_annihilates {C : Type*} [Fintype C]
    (v : M) (vs : C → M) (I : Ideal A)
    (sum_v : (∑ c, vs c) = v)
    (local_kill : ∀ c, I ≤ tensorAnnihilator (vs c)) :
    I ≤ tensorAnnihilator v := by
  intro a ha
  change a • v = 0
  rw [← sum_v, Finset.smul_sum]
  exact Finset.sum_eq_zero fun c _ => local_kill c ha

end IntersectionBridge

end AVCheck.Small
