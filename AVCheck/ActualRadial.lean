import AVCheck.Radial
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace TypeAAV.ActualRadial

open TypeAAV.Radial
open scoped BigOperators

/-!
The true permutation sum in Section 4.1. We first work without its
normalizing denominator. Replacing a label in any one occurrence
has a well-defined symmetrized value. The paired contribution is
proved by an actual involution of the permutation index set.
-/

variable {A I K : Type*} [Fintype A] [DecidableEq A] [DecidableEq I] [Field K]

/-- The unsymmetrized rational kernel, on an arbitrary finite set of slots. -/
def kernel (x : I → K) (y : A → K) (l : A → I) : K :=
  ∏ a, P (x (l a)) (y a)

def permKernel (x : I → K) (y : A → K) (l : A → I)
    (σ : Equiv.Perm A) : K := kernel x y (l ∘ σ)

def kernelSum (x : I → K) (y : A → K) (l : A → I) : K :=
  ∑ σ : Equiv.Perm A, permKernel x y l σ

def occurrences (l : A → I) (i : I) : Finset A :=
  Finset.univ.filter (fun a => l a = i)

@[simp] theorem mem_occurrences (l : A → I) (i : I) (a : A) :
    a ∈ occurrences l i ↔ l a = i := by simp [occurrences]

def relabel (l : A → I) (a : A) (j : I) : A → I :=
  Function.update l a j

@[simp] theorem relabel_same (l : A → I) (a : A) (j : I) :
    relabel l a j a = j := by simp [relabel]

theorem relabel_of_ne (l : A → I) (a b : A) (j : I) (h : b ≠ a) :
    relabel l a j b = l b := by simp [relabel, h]

theorem relabel_comp (l : A → I) (σ : Equiv.Perm A) (a : A) (j : I) :
    relabel (l ∘ σ) (σ.symm a) j = relabel l a j ∘ σ := by
  funext b
  by_cases h : b = σ.symm a
  · subst b
    simp
  · have h' : σ b ≠ a := by
      intro hb
      exact h (by rw [← hb, Equiv.symm_apply_apply])
    simp [relabel, h, h']

/-- The replacement of either of two equal labels gives the same
kernel sum, via swapping their original positions. -/
theorem relabel_swap_equal (l : A → I) (a b : A) (j : I)
    (h : l a = l b) :
    relabel l a j ∘ Equiv.swap a b = relabel l b j := by
  by_cases hab : a = b
  · subst b
    simp
  funext k
  by_cases hka : k = a
  · subst k
    simp [Equiv.swap_apply_left, relabel, hab, Ne.symm hab, h]
  · by_cases hkb : k = b
    · subst k
      simp [Equiv.swap_apply_right]
    · simp [Equiv.swap_apply_of_ne_of_ne hka hkb, relabel, hka, hkb]

/-- Composition of the summation permutations with a fixed permutation
is genuinely a bijection; hence the kernel sum is order independent. -/
theorem kernelSum_comp (x : I → K) (y : A → K) (l : A → I)
    (τ : Equiv.Perm A) :
    kernelSum x y (l ∘ τ) = kernelSum x y l := by
  unfold kernelSum
  let E : Equiv.Perm A ≃ Equiv.Perm A := {
    toFun := fun σ => σ.trans τ
    invFun := fun σ => σ.trans τ.symm
    left_inv := fun σ => by ext a; simp
    right_inv := fun σ => by ext a; simp }
  apply Fintype.sum_equiv E
  intro σ
  rfl

theorem kernelSum_relabel_equal (x : I → K) (y : A → K) (l : A → I)
    (a b : A) (j : I) (h : l a = l b) :
    kernelSum x y (relabel l a j) = kernelSum x y (relabel l b j) := by
  rw [← relabel_swap_equal l a b j h, kernelSum_comp]

/-- The exact value attached to the reweighted label list. If the
source multiplicity is zero, its coefficient vanishes, so the choice
of value is immaterial; we use the original kernel sum. -/
noncomputable def changedSum (x : I → K) (y : A → K) (l : A → I)
    (i j : I) : K :=
  if h : ∃ a, l a = i then
    kernelSum x y (relabel l (Classical.choose h) j)
  else kernelSum x y l

theorem changedSum_eq (x : I → K) (y : A → K) (l : A → I)
    (i j : I) (a : A) (ha : l a = i) :
    changedSum x y l i j = kernelSum x y (relabel l a j) := by
  classical
  unfold changedSum
  have he : ∃ a, l a = i := ⟨a,ha⟩
  rw [dif_pos he]
  exact kernelSum_relabel_equal x y l _ _ j ((Classical.choose_spec he).trans ha.symm)

/-- Factor the product at its single selected slot. -/
def restOne (x : I → K) (y : A → K) (l : A → I) (a : A) : K :=
  ∏ b ∈ Finset.univ.erase a, P (x (l b)) (y b)

theorem kernel_factor_one (x : I → K) (y : A → K) (l : A → I)
    (a : A) :
    kernel x y l = restOne x y l a * P (x (l a)) (y a) := by
  symm
  exact Finset.prod_erase_mul Finset.univ (fun b => P (x (l b)) (y b)) (Finset.mem_univ a)

theorem restOne_relabel (x : I → K) (y : A → K) (l : A → I)
    (a : A) (j : I) :
    restOne x y (relabel l a j) a = restOne x y l a := by
  unfold restOne
  apply Finset.prod_congr rfl
  intro b hb
  rw [relabel_of_ne l a b j (Finset.mem_erase.mp hb).1]

/-- Exact one-slot partial-fraction identity, with the other kernel
factors retained, not an abstract relation between unknown moments. -/
theorem kernel_single_fraction (x : I → K) (y : A → K) (l : A → I)
    (a : A) (i j : I) (hij : x i ≠ x j) (ha : l a = i)
    (hai : y a ≠ x i) (haj : y a ≠ x j) :
    kernel x y l * P (x j) (y a) =
      (kernel x y l - kernel x y (relabel l a j)) / (x i - x j) := by
  rw [kernel_factor_one x y l a, kernel_factor_one x y (relabel l a j) a,
    restOne_relabel, ha, relabel_same]
  rw [mul_assoc, single_partial_fraction _ _ _ hij hai haj]
  ring

/-- Simultaneous factors at two different slots. -/
def restTwo (x : I → K) (y : A → K) (l : A → I) (a b : A) : K :=
  ∏ c ∈ (Finset.univ.erase a).erase b, P (x (l c)) (y c)

theorem kernel_factor_two (x : I → K) (y : A → K) (l l' : A → I)
    (a b : A) (hab : a ≠ b)
    (hout : ∀ c, c ≠ a → c ≠ b → l' c = l c) :
    kernel x y l' = (restTwo x y l a b) * P (x (l' a)) (y a) * P (x (l' b)) (y b) := by
  let f := fun c => P (x (l' c)) (y c)
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
  have h1 := Finset.prod_erase_mul Finset.univ f (Finset.mem_univ a)
  have h2 := Finset.prod_erase_mul (Finset.univ.erase a) f hb
  have hrest : (∏ c ∈ (Finset.univ.erase a).erase b, f c) = restTwo x y l a b := by
    unfold restTwo
    apply Finset.prod_congr rfl
    intro c hc
    have hc' := Finset.mem_erase.mp hc
    have hc'' := Finset.mem_erase.mp hc'.2
    exact congrArg (fun u => P (x u) (y c)) (hout c hc''.1 hc'.1)
  change (∏ c, f c) = _
  rw [← h1, ← h2, hrest]
  dsimp [f]
  ring

/-- Exact two-slot identity after retaining the complete product of
all untouched kernel factors. This is the manuscript's pairwise
averaging calculation before summing over permutations. -/
theorem kernel_pair_fraction (x : I → K) (y : A → K) (l : A → I)
    (a b : A) (hab : a ≠ b) (i j : I) (ha : l a = i) (hb : l b = j)
    (hij : x i ≠ x j) (hy : y a ≠ y b)
    (hai : y a ≠ x i) (haj : y a ≠ x j)
    (hbi : y b ≠ x i) (hbj : y b ≠ x j) :
    (kernel x y l - kernel x y (l ∘ Equiv.swap a b)) / (y a-y b) =
      (kernel x y l + kernel x y (l ∘ Equiv.swap a b) -
      kernel x y (relabel l b i) - kernel x y (relabel l a j)) / (x i-x j) := by
  have h0 := kernel_factor_two x y l l a b hab (by simp)
  have hs := kernel_factor_two x y l (l ∘ Equiv.swap a b) a b hab
    (by intro c hca hcb; simp [Equiv.swap_apply_of_ne_of_ne hca hcb])
  have hi := kernel_factor_two x y l (relabel l b i) a b hab
    (by intro c hca hcb; simp [relabel, hcb])
  have hj := kernel_factor_two x y l (relabel l a j) a b hab
    (by intro c hca hcb; simp [relabel, hca])
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    relabel_same, relabel_of_ne l b a i hab, relabel_of_ne l a b j (Ne.symm hab),
    ha, hb] at h0 hs hi hj
  rw [h0,hs,hi,hj]
  rw [show (restTwo x y l a b * P (x i) (y a) * P (x j) (y b) -
      restTwo x y l a b * P (x j) (y a) * P (x i) (y b)) /
      (y a-y b) =
      restTwo x y l a b *
        ((P (x i) (y a) * P (x j) (y b) -
         P (x i) (y b) * P (x j) (y a)) / (y a-y b)) by ring]
  rw [pair_partial_fraction _ _ _ _ hij hy hai haj hbi hbj]
  ring

/-- Summation over the complete permutation group may be reindexed
by right composition with any fixed permutation. -/
theorem sum_perm_trans (τ : Equiv.Perm A) (f : Equiv.Perm A → K) :
    (∑ σ : Equiv.Perm A, f (σ.trans τ)) = ∑ σ, f σ := by
  let E : Equiv.Perm A ≃ Equiv.Perm A := {
    toFun := fun σ => σ.trans τ
    invFun := fun σ => σ.trans τ.symm
    left_inv := fun σ => by ext a; simp
    right_inv := fun σ => by ext a; simp }
  exact E.sum_comp f

/-- The original position b is in the analytic slot σ⁻¹(b). -/
def singleAt (x : I → K) (y : A → K) (l : A → I)
    (b : A) (j : I) (σ : Equiv.Perm A) : K :=
  permKernel x y l σ * P (x j) (y (σ.symm b))

theorem singleAt_fraction (x : I → K) (y : A → K) (l : A → I)
    (b : A) (i j : I) (σ : Equiv.Perm A) (hij : x i ≠ x j)
    (ha : l b = i) (hxy : ∀ a u, y a ≠ x u) :
    singleAt x y l b j σ =
      (permKernel x y l σ - permKernel x y (relabel l b j) σ) / (x i-x j) := by
  unfold singleAt permKernel
  have ha' : (l ∘ σ) (σ.symm b) = i := by simp [ha]
  rw [kernel_single_fraction x y (l ∘ σ) (σ.symm b) i j hij ha'
    (hxy _ _) (hxy _ _), relabel_comp]

/-- Summing over all occurrences of the source label produces its
multiplicity as a literal cardinality (valid also when that number is
zero). -/
def singleTotal (x : I → K) (y : A → K) (l : A → I) (i j : I) : K :=
  ∑ b ∈ occurrences l i, ∑ σ, singleAt x y l b j σ

theorem singleTotal_fraction (x : I → K) (y : A → K) (l : A → I)
    (i j : I) (hij : x i ≠ x j) (hxy : ∀ a u, y a ≠ x u) :
    singleTotal x y l i j =
      ((occurrences l i).card : K) * (kernelSum x y l - changedSum x y l i j) /
        (x i - x j) := by
  unfold singleTotal
  rw [mul_div_assoc]
  calc
    (∑ b ∈ occurrences l i, ∑ σ, singleAt x y l b j σ) =
      ∑ b ∈ occurrences l i, (kernelSum x y l - changedSum x y l i j) / (x i-x j) := by
        apply Finset.sum_congr rfl
        intro b hb
        have hbi := (mem_occurrences l i b).mp hb
        simp_rw [singleAt_fraction x y l b i j _ hij hbi hxy]
        rw [← Finset.sum_div, Finset.sum_sub_distrib, changedSum_eq x y l i j b hbi]
        rfl
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The swap of analytic slots is conjugate to the swap of original
label positions via the indexing permutation σ. -/
theorem swap_slots (σ : Equiv.Perm A) (b c a : A) :
    σ (Equiv.swap (σ.symm b) (σ.symm c) a) =
      Equiv.swap b c (σ a) := by
  by_cases hb : a = σ.symm b
  · subst a
    simp
  · by_cases hc : a = σ.symm c
    · subst a
      simp
    · have hb' : σ a ≠ b := by intro h; exact hb (by rw [← h, Equiv.symm_apply_apply])
      have hc' : σ a ≠ c := by intro h; exact hc (by rw [← h, Equiv.symm_apply_apply])
      rw [Equiv.swap_apply_of_ne_of_ne hb hc, Equiv.swap_apply_of_ne_of_ne hb' hc']

theorem swap_label_comp (l : A → I) (σ : Equiv.Perm A) (b c : A) :
    (l ∘ σ) ∘ Equiv.swap (σ.symm b) (σ.symm c) =
      l ∘ (σ.trans (Equiv.swap b c)) := by
  funext a
  exact congrArg l (swap_slots σ b c a)

/-- Contribution of an ordered pair of original labels to the
logarithmic derivative in its actual analytic slots. -/
def pairAt (x : I → K) (y : A → K) (l : A → I)
    (b c : A) (σ : Equiv.Perm A) : K :=
  permKernel x y l σ / (y (σ.symm b)- y (σ.symm c))

theorem pairAt_swap (x : I → K) (y : A → K) (l : A → I)
    (b c : A) (σ : Equiv.Perm A) :
    pairAt x y l b c (σ.trans (Equiv.swap b c)) =
      - (permKernel x y l (σ.trans (Equiv.swap b c)) /
        (y (σ.symm b)- y (σ.symm c))) := by
  unfold pairAt
  simp only [Equiv.symm_trans_apply, Equiv.symm_swap,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [← neg_sub, div_neg]

/-- One local pair identity after swapping the original positions
inside the actual permutation list. -/
theorem pairAt_fraction (x : I → K) (y : A → K) (l : A → I)
    (b c : A) (i j : I) (σ : Equiv.Perm A)
    (hb : l b = i) (hc : l c = j) (hij : x i ≠ x j)
    (hy : Function.Injective y) (hxy : ∀ a u, y a ≠ x u) :
    (permKernel x y l σ - permKernel x y l (σ.trans (Equiv.swap b c))) /
        (y (σ.symm b)-y (σ.symm c)) =
      (permKernel x y l σ + permKernel x y l (σ.trans (Equiv.swap b c)) -
        permKernel x y (relabel l c i) σ - permKernel x y (relabel l b j) σ) /
        (x i-x j) := by
  have hbc : b ≠ c := by
    intro he
    apply hij
    rw [← hb, ← hc, he]
  have hbc' : σ.symm b ≠ σ.symm c := σ.symm.injective.ne hbc
  have hb' : (l ∘ σ) (σ.symm b) = i := by simp [hb]
  have hc' : (l ∘ σ) (σ.symm c) = j := by simp [hc]
  have hh := kernel_pair_fraction x y (l ∘ σ) _ _ hbc' i j hb' hc' hij (hy.ne hbc')
    (hxy _ _) (hxy _ _) (hxy _ _) (hxy _ _)
  rw [swap_label_comp, relabel_comp, relabel_comp] at hh
  exact hh

/-- The pairwise averaging operation: pair positions are swapped by
an involution on the complete permutation group. The factor 2 in
the logarithmic derivative is retained and the final formula has
exactly two changed-label terms. -/
theorem pairSum_fraction (x : I → K) (y : A → K) (l : A → I)
    (b c : A) (i j : I) (hb : l b = i) (hc : l c = j) (hij : x i ≠ x j)
    (hy : Function.Injective y) (hxy : ∀ a u, y a ≠ x u) :
    2 * (∑ σ, pairAt x y l b c σ) =
      (2*kernelSum x y l - kernelSum x y (relabel l c i) -
        kernelSum x y (relabel l b j)) / (x i-x j) := by
  calc
    2 * (∑ σ, pairAt x y l b c σ) =
        (∑ σ, pairAt x y l b c σ) +
          (∑ σ : Equiv.Perm A, pairAt x y l b c (σ.trans (Equiv.swap b c))) := by
            rw [sum_perm_trans, two_mul]
    _ = ∑ σ, (permKernel x y l σ - permKernel x y l (σ.trans (Equiv.swap b c))) /
         (y (σ.symm b)-y (σ.symm c)) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro σ hσ
          rw [pairAt_swap]
          unfold pairAt
          rw [sub_div]
          exact (sub_eq_add_neg _ _).symm
    _ = ∑ σ, (permKernel x y l σ + permKernel x y l (σ.trans (Equiv.swap b c)) -
        permKernel x y (relabel l c i) σ - permKernel x y (relabel l b j) σ) /
        (x i-x j) := by
          apply Finset.sum_congr rfl
          intro σ hσ
          exact pairAt_fraction x y l b c i j σ hb hc hij hy hxy
    _ = _ := by
          rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
            Finset.sum_add_distrib, sum_perm_trans]
          unfold kernelSum
          rw [two_mul]

def pairTotal (x : I → K) (y : A → K) (l : A → I) (i j : I) : K :=
  ∑ b ∈ occurrences l i, ∑ c ∈ occurrences l j, ∑ σ, pairAt x y l b c σ

/-- Exactly β_i β_j distinct-label pairs contribute, with each
normalized replacement moment the same by the symmetry proof. -/
theorem pairTotal_fraction (x : I → K) (y : A → K) (l : A → I)
    (i j : I) (hij : x i ≠ x j) (hy : Function.Injective y)
    (hxy : ∀ a u, y a ≠ x u) :
    2 * pairTotal x y l i j =
      (((occurrences l i).card : K) * ((occurrences l j).card : K)) *
      (2*kernelSum x y l - changedSum x y l j i - changedSum x y l i j) /
        (x i-x j) := by
  unfold pairTotal
  rw [mul_div_assoc]
  calc
    2*(∑ b ∈ occurrences l i, ∑ c ∈ occurrences l j, ∑ σ, pairAt x y l b c σ) =
      ∑ b ∈ occurrences l i, ∑ c ∈ occurrences l j, 2 * (∑ σ, pairAt x y l b c σ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b hb
        rw [Finset.mul_sum]
    _ =
      ∑ b ∈ occurrences l i, ∑ c ∈ occurrences l j,
        (2*kernelSum x y l - changedSum x y l j i - changedSum x y l i j) /
          (x i-x j) := by
            apply Finset.sum_congr rfl
            intro b hb
            apply Finset.sum_congr rfl
            intro c hc
            have hb' := (mem_occurrences l i b).mp hb
            have hc' := (mem_occurrences l j c).mp hc
            rw [pairSum_fraction x y l b c i j hb' hc' hij hy hxy,
              changedSum_eq x y l j i c hc', changedSum_eq x y l i j b hb']
    _ = _ := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring

/-- The entire fixed-i,j logarithmic contribution in the original
permutation-average kernel equals the occupancy action numerator
verified in R1, divided by x_i-x_j. Every sum here is explicit. -/
theorem averaged_kernel_ij (x : I → K) (y : A → K) (l : A → I)
    (i j : I) (hij : x i ≠ x j) (hy : Function.Injective y)
    (hxy : ∀ a u, y a ≠ x u) :
    singleTotal x y l i j - singleTotal x y l j i + 2*pairTotal x y l i j =
      (((occurrences l i).card : K) * (1+((occurrences l j).card : K)) *
        (kernelSum x y l - changedSum x y l i j) +
      ((occurrences l j).card : K) * (1+((occurrences l i).card : K)) *
        (kernelSum x y l - changedSum x y l j i)) / (x i-x j) := by
  rw [singleTotal_fraction x y l i j hij hxy,
    singleTotal_fraction x y l j i (Ne.symm hij) hxy,
    pairTotal_fraction x y l i j hij hy hxy]
  rw [← neg_sub (x i) (x j), div_neg]
  ring

section Complete

variable [Fintype I] [CharZero K]

/-- Reindexing a label-restricted sum from analytic slots to original
positions. This proves that all previous calculations apply to the
literal sums in the hypergeometric integrand. -/
theorem sum_occurrences_comp (l : A → I) (i : I) (σ : Equiv.Perm A)
    (f : A → K) :
    ∑ a ∈ occurrences (l ∘ σ) i, f a =
      ∑ b ∈ occurrences l i, f (σ.symm b) := by
  apply Finset.sum_equiv σ
  · intro a
    simp
  · intro a ha
    simp

/-- Partition a sum into label fibres. -/
theorem sum_over_occurrences (l : A → I) (f : A → K) :
    ∑ j : I, ∑ a ∈ occurrences l j, f a = ∑ a, f a := by
  unfold occurrences
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_eq_single (l a)]
  · simp
  · intro b hb hne
    simp [Ne.symm hne]
  · simp

/-- The exact single-variable log derivative sum after cancelling the
derivatives of the rational factors K against one another. -/
def singleLog (x : I → K) (y : A → K) (l : A → I) (i : I) : K :=
  ∑ a, (-P (x i) (y a) +
      if l a = i then ∑ j, P (x j) (y a) else 0)

/-- The full ordered-pair term in the logarithmic derivative. The erased
diagonal could be inserted here since inv(0)=0. -/
def pairLog (y : A → K) (l : A → I) (i : I) : K :=
  ∑ a ∈ occurrences l i, ∑ b, (y a-y b)⁻¹

theorem pairLog_erase_diagonal (y : A → K) (l : A → I) (i : I) :
    pairLog y l i =
      ∑ a ∈ occurrences l i, ∑ b ∈ Finset.univ.erase a, (y a-y b)⁻¹ := by
  unfold pairLog
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.sum_erase_add Finset.univ (fun b => (y a-y b)⁻¹) (Finset.mem_univ a)]
  simp

theorem singleLog_group (x : I → K) (y : A → K) (l : A → I) (i : I) :
    singleLog x y l i = ∑ j ∈ Finset.univ.erase i,
      ((∑ a ∈ occurrences l i, P (x j) (y a)) -
       (∑ a ∈ occurrences l j, P (x i) (y a))) := by
  unfold singleLog
  rw [single_log_derivative_split l (fun a j => P (x j) (y a)) i]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_sub_distrib]
  simp only [occurrences, Finset.sum_filter]

theorem pairLog_group (y : A → K) (l : A → I) (i : I) :
    pairLog y l i = ∑ j ∈ Finset.univ.erase i,
      ∑ a ∈ occurrences l i, ∑ b ∈ occurrences l j, (y a-y b)⁻¹ := by
  unfold pairLog
  simp_rw [← sum_over_occurrences l (fun b => (y _-y b)⁻¹)]
  rw [Finset.sum_comm]
  rw [← Finset.sum_erase_add Finset.univ
    (fun j => ∑ a ∈ occurrences l i, ∑ b ∈ occurrences l j, (y a-y b)⁻¹)
    (Finset.mem_univ i)]
  rw [equal_label_pairs_cancel (occurrences l i) y, add_zero]

/-- Unnormalized average of the complete stripped logarithmic derivative
(the derivative of Phi multiplies the rational kernel, after the
derivatives of the rational factors themselves are cancelled).
Here the logarithmic derivatives are evaluated on analytic slots. -/
def completeLogSum (x : I → K) (y : A → K) (l : A → I) (i : I) : K :=
  ∑ σ : Equiv.Perm A, permKernel x y l σ *
    (singleLog x y (l ∘ σ) i + 2 * pairLog y (l ∘ σ) i)

/-- For a fixed pair of labels, transfer the actual analytic-slot sum
to the explicit original-position sums already verified. -/
theorem singleSlotSum (x : I → K) (y : A → K) (l : A → I) (i j : I) :
    (∑ σ : Equiv.Perm A, permKernel x y l σ *
      (∑ a ∈ occurrences (l ∘ σ) i, P (x j) (y a))) =
      singleTotal x y l i j := by
  unfold singleTotal singleAt
  simp_rw [sum_occurrences_comp l i, Finset.mul_sum]
  exact Finset.sum_comm

theorem pairSlotSum (x : I → K) (y : A → K) (l : A → I) (i j : I) :
    (∑ σ : Equiv.Perm A, permKernel x y l σ *
      (∑ a ∈ occurrences (l ∘ σ) i, ∑ b ∈ occurrences (l ∘ σ) j, (y a-y b)⁻¹)) =
      pairTotal x y l i j := by
  unfold pairTotal pairAt
  simp_rw [sum_occurrences_comp l j, sum_occurrences_comp l i, Finset.mul_sum, div_eq_mul_inv]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  exact Finset.sum_comm

/-- Reduce the true full log derivative sum to the proved i,j local
identities. The sum over j is precisely the sum excluding the
singular denominator x_i-x_i. -/
theorem completeLogSum_group (x : I → K) (y : A → K) (l : A → I) (i : I) :
    completeLogSum x y l i =
      ∑ j ∈ Finset.univ.erase i,
        (singleTotal x y l i j - singleTotal x y l j i + 2*pairTotal x y l i j) := by
  unfold completeLogSum
  simp_rw [singleLog_group, pairLog_group]
  calc
    _ = ∑ σ : Equiv.Perm A, ∑ j ∈ Finset.univ.erase i,
        (permKernel x y l σ * (∑ a ∈ occurrences (l ∘ σ) i, P (x j) (y a)) -
         permKernel x y l σ * (∑ a ∈ occurrences (l ∘ σ) j, P (x i) (y a)) +
         2 * (permKernel x y l σ *
            (∑ a ∈ occurrences (l ∘ σ) i, ∑ b ∈ occurrences (l ∘ σ) j, (y a-y b)⁻¹))) := by
          apply Finset.sum_congr rfl
          intro σ hσ
          rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, mul_left_comm (permKernel x y l σ),
            Finset.mul_sum, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          rw [mul_sub]
    _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            singleSlotSum, singleSlotSum, pairSlotSum]

/-- Exact full algebraic kernel identity (unnormalized). This is the
combinatorial part of equation (eq:exact) after cancelling the K
derivatives and extracting the common logarithmic factor c Phi. -/
theorem completeLogSum_identity (x : I → K) (y : A → K) (l : A → I) (i : I)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ a u, y a ≠ x u) :
    completeLogSum x y l i =
      ∑ j ∈ Finset.univ.erase i,
      (((occurrences l i).card : K) * (1+((occurrences l j).card : K)) *
        (kernelSum x y l - changedSum x y l i j) +
      ((occurrences l j).card : K) * (1+((occurrences l i).card : K)) *
        (kernelSum x y l - changedSum x y l j i)) / (x i-x j) := by
  rw [completeLogSum_group]
  apply Finset.sum_congr rfl
  intro j hj
  exact averaged_kernel_ij x y l i j (hx.ne (Ne.symm (Finset.mem_erase.mp hj).1)) hy hxy

/-- Literal normalization by the cardinality of the permutation group,
which is s! for A=Fin s. No choice of ordering of the labels enters. -/
def kernelAverage (x : I → K) (y : A → K) (l : A → I) : K :=
  kernelSum x y l / (Fintype.card (Equiv.Perm A) : K)

noncomputable def changedAverage (x : I → K) (y : A → K) (l : A → I)
    (i j : I) : K :=
  changedSum x y l i j / (Fintype.card (Equiv.Perm A) : K)

theorem normalization_nonzero : (Fintype.card (Equiv.Perm A) : K) ≠ 0 := by
  have : Nonempty (Equiv.Perm A) := ⟨Equiv.refl A⟩
  exact_mod_cast Fintype.card_ne_zero

/-- Complete normalized logarithmic identity, matching the rational
kernel R in the manuscript. Analytic differentiation and contour
integration are separate: no contour identities are assumed here. -/
theorem normalized_log_kernel_identity (x : I → K) (y : A → K) (l : A → I)
    (i : I) (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ a u, y a ≠ x u) :
    completeLogSum x y l i / (Fintype.card (Equiv.Perm A) : K) =
      ∑ j ∈ Finset.univ.erase i,
      (((occurrences l i).card : K) * (1+((occurrences l j).card : K)) *
        (kernelAverage x y l - changedAverage x y l i j) +
      ((occurrences l j).card : K) * (1+((occurrences l i).card : K)) *
        (kernelAverage x y l - changedAverage x y l j i)) / (x i-x j) := by
  rw [completeLogSum_identity x y l i hx hy hxy, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  unfold kernelAverage changedAverage
  ring

end Complete

section Analytic

open MeasureTheory Set intervalIntegral
open scoped Real Interval

/-- The collision singularity in the derivative is integrable for
every positive coupling c, including 0<c<1/2. This proves directly the
local majorant claim about the exponent 2c-1. -/
theorem collision_majorant_integrable (c t d : ℝ) (hc : 0 < c) (hd : 0 ≤ d) :
    IntervalIntegrable (fun θ : ℝ => |θ-t| ^ (2*c-1)) volume (t-d) (t+d) := by
  have hbase : IntervalIntegrable (fun θ : ℝ => θ ^ (2*c-1)) volume 0 d :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hright : IntervalIntegrable (fun θ : ℝ => (θ-t) ^ (2*c-1)) volume t (t+d) := by
    simpa [add_comm] using hbase.comp_sub_right t
  have hleft : IntervalIntegrable (fun θ : ℝ => (t-θ) ^ (2*c-1)) volume (t-d) t := by
    simpa using (hbase.comp_sub_left t).symm
  have hAR : IntervalIntegrable (fun θ : ℝ => |θ-t| ^ (2*c-1)) volume t (t+d) := by
    apply hright.congr
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
    rw [uIoc_of_le (by linarith : t ≤ t+d)] at hθ
    rw [abs_of_nonneg (sub_nonneg.mpr hθ.1.le)]
  have hAL : IntervalIntegrable (fun θ : ℝ => |θ-t| ^ (2*c-1)) volume (t-d) t := by
    apply hleft.congr
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
    rw [uIoc_of_le (by linarith : t-d ≤ t)] at hθ
    rw [abs_of_nonpos (sub_nonpos.mpr hθ.2), neg_sub]
  exact hAL.trans hAR

/-- The local bound used to justify the improper derivative integral
implies actual interval integrability in Mathlib. -/
theorem collision_dominated_integrable {E : Type*} [NormedAddCommGroup E]
    (g : ℝ → E) (c t d M : ℝ) (hc : 0 < c) (hd : 0 ≤ d)
    (hmeas : AEStronglyMeasurable g (volume.restrict (Set.uIoc (t-d) (t+d))))
    (hbound : (fun θ => ‖g θ‖) ≤ᵐ[volume.restrict (Set.uIoc (t-d) (t+d))]
      (fun θ => M * |θ-t| ^ (2*c-1))) :
    IntervalIntegrable g volume (t-d) (t+d) :=
  ((collision_majorant_integrable c t d hc hd).const_mul M).mono_fun' hmeas hbound

/-- A positive collision weight is continuous and is zero exactly at
a collision of its two arguments (only the zero direction is needed). -/
theorem collision_weight_continuous (c : ℝ) (hc : 0 < c)
    (u v : ℝ → ℂ) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun θ : ℝ => ‖u θ-v θ‖ ^ (2*c)) :=
  (Real.continuous_rpow_const (show 0 ≤ 2*c by positivity)).comp ((hu.sub hv).norm)

theorem collision_weight_zero (c : ℝ) (hc : 0 < c) (z w : ℂ) (h : z=w) :
    ‖z-w‖ ^ (2*c) = (0:ℝ) := by
  rw [h, sub_self, norm_zero]
  exact Real.zero_rpow (ne_of_gt (show 0 < 2*c by positivity))

/-- Fundamental theorem on finitely many collision-free arcs with
a continuous global primitive and a summably integrable derivative.
Breakpoints are allowed to coincide. The derivative need not exist
at a collision. -/
theorem piecewise_integral_derivative {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f f' : ℝ → E) (t : ℕ → ℝ)
    (hmono : Monotone t) (n : ℕ) (hcont : Continuous f)
    (hderiv : ∀ j < n, ∀ x ∈ Ioo (t j) (t (j+1)), HasDerivAt f (f' x) x)
    (hint : ∀ j < n, IntervalIntegrable f' volume (t j) (t (j+1))) :
    IntervalIntegrable f' volume (t 0) (t n) ∧
      (∫ x in (t 0)..(t n), f' x) = f (t n)-f (t 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := ih (fun j hj => hderiv j (Nat.lt.step hj))
      (fun j hj => hint j (Nat.lt.step hj))
    have hseg := hint n (Nat.lt_succ_self n)
    have hs := integral_eq_sub_of_hasDerivAt_of_le (hmono (Nat.le_succ n))
      hcont.continuousOn (hderiv n (Nat.lt_succ_self n)) hseg
    refine ⟨hp.1.trans hseg, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hp.1 hseg, hp.2, hs]
    abel

/-- The periodic boundary term is zero even with finitely many collision
points: this is the actual interval-integral IBP/FTC step used on each
circle once the local derivative estimates are available. -/
theorem piecewise_periodic_derivative_integral_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f f' : ℝ → E) (t : ℕ → ℝ)
    (hmono : Monotone t) (n : ℕ) (hcont : Continuous f)
    (hderiv : ∀ j < n, ∀ x ∈ Ioo (t j) (t (j+1)), HasDerivAt f (f' x) x)
    (hint : ∀ j < n, IntervalIntegrable f' volume (t j) (t (j+1)))
    (hperiod : f (t n) = f (t 0)) :
    (∫ x in (t 0)..(t n), f' x) = 0 := by
  rw [(piecewise_integral_derivative f f' t hmono n hcont hderiv hint).2,
    hperiod, sub_self]

/-- Derivative of the rational kernel factor with respect to its x
variable, away from the pole. -/
theorem P_hasDerivAt_x (x y : ℂ) (h : y ≠ x) :
    HasDerivAt (fun z : ℂ => P z y) (P x y ^ 2) x := by
  have hd : HasDerivAt (fun z : ℂ => y-z) (-1) x := by
    simpa using (hasDerivAt_const x y).sub (hasDerivAt_id x)
  have hh := hd.inv (sub_ne_zero.mpr h)
  convert hh using 1
  simp [P, div_eq_mul_inv, ← inv_pow]

/-- Derivative of the rational kernel factor with respect to its y
variable. The sign is the opposite one. -/
theorem P_hasDerivAt_y (x y : ℂ) (h : y ≠ x) :
    HasDerivAt (fun z : ℂ => P x z) (-(P x y ^ 2)) y := by
  have hd : HasDerivAt (fun z : ℂ => z-x) 1 y := by
    simpa using (hasDerivAt_id y).sub_const x
  have hh := hd.inv (sub_ne_zero.mpr h)
  convert hh using 1
  simp [P, div_eq_mul_inv, ← inv_pow]

/-- Actual analytic product rule in logarithmic-derivative form.
It does not require division by the factors and hence remains valid
if any factor is zero. -/
theorem hasDerivAt_product_log (f : A → ℂ → ℂ) (g : A → ℂ) (z : ℂ)
    (h : ∀ a, HasDerivAt (f a) (f a z * g a) z) :
    HasDerivAt (fun w => ∏ a, f a w) ((∏ a, f a z)*(∑ a, g a)) z := by
  convert HasDerivAt.finset_prod (u := Finset.univ) (fun a _ => h a) using 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.prod_erase_mul Finset.univ (fun b => f b z) ha, smul_eq_mul]
  ring

/-- Actual x_i derivative of the whole rational product K. -/
theorem kernel_hasDerivAt_x (x : I → ℂ) (y : A → ℂ) (l : A → I) (i : I)
    (hxy : ∀ a j, y a ≠ x j) :
    HasDerivAt (fun z => kernel (Function.update x i z) y l)
      (kernel x y l * ∑ a ∈ occurrences l i, P (x i) (y a)) (x i) := by
  let f : A → ℂ → ℂ := fun a z => P ((Function.update x i z) (l a)) (y a)
  let g : A → ℂ := fun a => if l a = i then P (x i) (y a) else 0
  have hx : Function.update x i (x i) = x := by
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [h]
  have hval : ∀ a, f a (x i) = P (x (l a)) (y a) := by
    intro a
    simp [f, hx]
  have hd : ∀ a, HasDerivAt (f a) (f a (x i) * g a) (x i) := by
    intro a
    by_cases h : l a = i
    · have h' := P_hasDerivAt_x (x i) (y a) (hxy a i)
      have hf : f a = (fun z => P z (y a)) := by
        funext z
        dsimp [f]
        rw [h, Function.update_self]
      rw [hf]
      simpa [g,h,pow_two] using h'
    · simpa [f, g, h] using (hasDerivAt_const (x i) (P (x (l a)) (y a)))
  have hc := hasDerivAt_product_log f g (x i) hd
  change HasDerivAt (fun z => ∏ a, P ((Function.update x i z) (l a)) (y a)) _ _ at hc
  simp only [hval, g] at hc
  simpa only [occurrences, Finset.sum_filter] using hc

/-- Actual y_a derivative of the whole rational product K. -/
theorem kernel_hasDerivAt_y (x : I → ℂ) (y : A → ℂ) (l : A → I) (a : A)
    (hxy : ∀ b j, y b ≠ x j) :
    HasDerivAt (fun z => kernel x (Function.update y a z) l)
      (-(kernel x y l * P (x (l a)) (y a))) (y a) := by
  let f : A → ℂ → ℂ := fun b z => P (x (l b)) ((Function.update y a z) b)
  let g : A → ℂ := fun b => if b = a then -P (x (l a)) (y a) else 0
  have hy : Function.update y a (y a) = y := by
    funext b
    by_cases h : b = a
    · subst b; simp
    · simp [h]
  have hval : ∀ b, f b (y a) = P (x (l b)) (y b) := by
    intro b
    simp [f, hy]
  have hd : ∀ b, HasDerivAt (f b) (f b (y a) * g b) (y a) := by
    intro b
    by_cases h : b = a
    · subst b
      have h' := P_hasDerivAt_y (x (l a)) (y a) (hxy a (l a))
      simpa [f, g, pow_two] using h'
    · simpa [f, g, h] using hasDerivAt_const (y a) (P (x (l b)) (y b))
  have hc := hasDerivAt_product_log f g (y a) hd
  change HasDerivAt (fun z => ∏ b, P (x (l b)) ((Function.update y a z) b)) _ _ at hc
  simp only [hval, g] at hc
  have hsum : (∑ b : A, if b=a then -P (x (l a)) (y a) else 0) =
      -P (x (l a)) (y a) := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b hb hne
      simp [hne]
    · simp
  rw [hsum, mul_neg] at hc
  exact hc

/-- Exact cancellation of the actual derivatives of K in equation
(eq:exact). The remaining terms are precisely derivatives of the
multivalued weight Phi, whose logarithmic calculation is checked by
normalized_log_kernel_identity. -/
theorem rational_product_derivatives_cancel (x : I → ℂ) (y : A → ℂ)
    (l : A → I) (i : I) (hxy : ∀ a j, y a ≠ x j) :
    deriv (fun z => kernel (Function.update x i z) y l) (x i) +
      ∑ a ∈ occurrences l i,
        deriv (fun z => kernel x (Function.update y a z) l) (y a) = 0 := by
  rw [(kernel_hasDerivAt_x x y l i hxy).deriv]
  have hs : (∑ a ∈ occurrences l i, deriv (fun z => kernel x (Function.update y a z) l) (y a)) =
      ∑ a ∈ occurrences l i, -(kernel x y l * P (x i) (y a)) := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [(kernel_hasDerivAt_y x y l a hxy).deriv, (mem_occurrences l i a).mp ha]
  rw [hs, Finset.sum_neg_distrib, ← Finset.mul_sum, add_neg_cancel]

/-- Logarithmic derivative of an actual local principal branch of a
complex power, on Mathlib's slit plane. Other local branches differ
by a locally constant multiplier; global continuation is not assumed. -/
theorem hasDerivAt_cpow_log {f : ℂ → ℂ} {f' z : ℂ} (c : ℂ)
    (hf : HasDerivAt f f' z) (hslit : f z ∈ Complex.slitPlane) :
    HasDerivAt (fun w => f w ^ c) (f z ^ c * (c*f'/f z)) z := by
  convert hf.cpow_const (c := c) hslit using 1
  rw [Complex.cpow_sub _ _ (Complex.slitPlane_ne_zero hslit), Complex.cpow_one]
  ring

section Phi

variable [Fintype I] [LinearOrder A]

/-- The two types of factors of Phi, including the harmless unit
factors at non-increasing pairs for uniform finite indexing. -/
abbrev PhiIndex (A I : Type*) := (A × I) ⊕ (A × A)

def phiArg (x : I → ℂ) (y : A → ℂ) : PhiIndex A I → ℂ
  | .inl (a,i) => y a-x i
  | .inr (a,b) => if a < b then y b-y a else 1

def phiExponent (c : ℂ) : PhiIndex A I → ℂ
  | .inl _ => c
  | .inr _ => 2*c

noncomputable def phiWeight (c : ℂ) (x : I → ℂ) (y : A → ℂ) : ℂ :=
  ∏ p : PhiIndex A I, (phiArg x y p) ^ (phiExponent c p)

def phiSlopeX (i : I) : PhiIndex A I → ℂ
  | .inl (_,j) => if j=i then -1 else 0
  | .inr _ => 0

def phiSlopeY (a : A) : PhiIndex A I → ℂ
  | .inl (b,_) => if b=a then 1 else 0
  | .inr (b,d) => if b < d then (if d=a then 1 else 0) - (if b=a then 1 else 0) else 0

theorem phiArg_update_x (x : I → ℂ) (y : A → ℂ) (i : I) (z : ℂ)
    (p : PhiIndex A I) :
    phiArg (Function.update x i z) y p =
      phiArg x y p + phiSlopeX i p * (z-x i) := by
  rcases p with ⟨a,j⟩ | ⟨a,b⟩
  · by_cases h : j=i
    · subst j
      simp [phiArg,phiSlopeX]
    · simp [phiArg,phiSlopeX,h]
  · simp [phiArg,phiSlopeX]

theorem phiArg_update_y (x : I → ℂ) (y : A → ℂ) (a : A) (z : ℂ)
    (p : PhiIndex A I) :
    phiArg x (Function.update y a z) p =
      phiArg x y p + phiSlopeY a p * (z-y a) := by
  rcases p with ⟨b,j⟩ | ⟨b,d⟩
  · by_cases h : b=a
    · subst b
      simp [phiArg,phiSlopeY]
    · simp [phiArg,phiSlopeY,h]
  · have hu : ∀ k, Function.update y a z k = y k + (if k=a then z-y a else 0) := by
      intro k
      by_cases h : k=a
      · subst k; simp
      · simp [h]
    simp only [phiArg,phiSlopeY]
    by_cases hbd : b < d
    · rw [if_pos hbd, if_pos hbd, if_pos hbd, hu b, hu d]
      by_cases hb : b=a <;> by_cases hd : d=a <;>
        simp only [hb,hd,if_true,if_false] <;> ring
    · simp [hbd]

/-- Exact principal-branch derivative of the literal finite Phi product
in the x_i coordinate, with explicit slit-plane conditions for every
active factor. -/
theorem phiWeight_hasDerivAt_x (c : ℂ) (x : I → ℂ) (y : A → ℂ) (i : I)
    (hslit : ∀ p, phiArg x y p ∈ Complex.slitPlane) :
    HasDerivAt (fun z => phiWeight c (Function.update x i z) y)
      (phiWeight c x y * ∑ p, phiExponent c p * phiSlopeX i p / phiArg x y p)
      (x i) := by
  let f : PhiIndex A I → ℂ → ℂ := fun p z =>
    (phiArg (Function.update x i z) y p) ^ (phiExponent c p)
  let g : PhiIndex A I → ℂ := fun p => phiExponent c p * phiSlopeX i p / phiArg x y p
  have hval : ∀ p, f p (x i) = (phiArg x y p) ^ (phiExponent c p) := by
    intro p
    simp [f, phiArg_update_x]
  have hd : ∀ p, HasDerivAt (f p) (f p (x i)*g p) (x i) := by
    intro p
    have harg : HasDerivAt (fun z => phiArg (Function.update x i z) y p)
        (phiSlopeX i p) (x i) := by
      simp_rw [phiArg_update_x x y i]
      simpa using (((hasDerivAt_id (x i)).sub_const (x i)).const_mul (phiSlopeX i p)).const_add (phiArg x y p)
    have hs : phiArg (Function.update x i (x i)) y p ∈ Complex.slitPlane := by
      simpa [phiArg_update_x] using hslit p
    have hh := hasDerivAt_cpow_log (phiExponent c p) harg hs
    simpa [f, g, phiArg_update_x x y i] using hh
  have h := hasDerivAt_product_log f g (x i) hd
  simp only [hval, g] at h
  exact h

/-- Exact principal-branch derivative in the y_a coordinate. -/
theorem phiWeight_hasDerivAt_y (c : ℂ) (x : I → ℂ) (y : A → ℂ) (a : A)
    (hslit : ∀ p, phiArg x y p ∈ Complex.slitPlane) :
    HasDerivAt (fun z => phiWeight c x (Function.update y a z))
      (phiWeight c x y * ∑ p, phiExponent c p * phiSlopeY a p / phiArg x y p)
      (y a) := by
  let f : PhiIndex A I → ℂ → ℂ := fun p z =>
    (phiArg x (Function.update y a z) p) ^ (phiExponent c p)
  let g : PhiIndex A I → ℂ := fun p => phiExponent c p * phiSlopeY a p / phiArg x y p
  have hval : ∀ p, f p (y a) = (phiArg x y p) ^ (phiExponent c p) := by
    intro p
    simp [f, phiArg_update_y]
  have hd : ∀ p, HasDerivAt (f p) (f p (y a)*g p) (y a) := by
    intro p
    have harg : HasDerivAt (fun z => phiArg x (Function.update y a z) p)
        (phiSlopeY a p) (y a) := by
      simp_rw [phiArg_update_y x y a]
      simpa using (((hasDerivAt_id (y a)).sub_const (y a)).const_mul (phiSlopeY a p)).const_add (phiArg x y p)
    have hs : phiArg x (Function.update y a (y a)) p ∈ Complex.slitPlane := by
      simpa [phiArg_update_y] using hslit p
    have hh := hasDerivAt_cpow_log (phiExponent c p) harg hs
    simpa [f,g,phiArg_update_y x y a] using hh
  have h := hasDerivAt_product_log f g (y a) hd
  simp only [hval,g] at h
  exact h

/-- Match the exact finite x-log derivative with the manuscript's
formula minus c times the sum of the rational P factors. -/
theorem phiLog_x (c : ℂ) (x : I → ℂ) (y : A → ℂ) (i : I) :
    (∑ p : PhiIndex A I, phiExponent c p * phiSlopeX i p / phiArg x y p) =
      -c * ∑ a, P (x i) (y a) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [phiExponent,phiSlopeX,phiArg, mul_zero, zero_div, Finset.sum_const_zero, add_zero]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_eq_single i]
  · simp [P,div_eq_mul_inv]
  · intro j hj hne
    simp [hne]
  · simp

/-- An ordered pair contributes exactly at one of its two endpoints.
The two signs produce the same inverse difference at that endpoint. -/
theorem phiPairLog_entry (c : ℂ) (x : I → ℂ) (y : A → ℂ) (a b d : A) :
    phiExponent c (.inr (b,d) : PhiIndex A I) *
      phiSlopeY a (.inr (b,d) : PhiIndex A I) / phiArg x y (.inr (b,d)) =
      (if d=a then (if b<a then 2*c/(y a-y b) else 0) else 0) +
      (if b=a then (if a<d then 2*c/(y a-y d) else 0) else 0) := by
  by_cases hb : b=a
  · subst b
    by_cases hd : d=a
    · subst d; simp [phiArg, phiExponent, phiSlopeY]
    · by_cases hlt : a<d
      · simp [phiArg, phiExponent, phiSlopeY, hd, hlt]
        rw [← neg_sub (y a) (y d), div_neg]
        ring
      · simp [phiArg, phiExponent, phiSlopeY, hd, hlt]
  · by_cases hd : d=a
    · subst d
      by_cases hlt : b<a <;> simp [phiArg, phiExponent, phiSlopeY, hb, hlt]
    · by_cases hlt : b<d <;> simp [phiArg, phiExponent, phiSlopeY, hb, hd, hlt]

/-- Summing the two endpoint contributions yields the complete sum
over the other y-variables; the diagonal term equals zero. -/
theorem phiPairLog_sum (c : ℂ) (x : I → ℂ) (y : A → ℂ) (a : A) :
    (∑ p : A × A, phiExponent c (.inr p : PhiIndex A I) *
      phiSlopeY a (.inr p : PhiIndex A I) / phiArg x y (.inr p)) =
      2*c * ∑ b, (y a-y b)⁻¹ := by
  rw [Fintype.sum_prod_type]
  simp_rw [phiPairLog_entry, Finset.sum_add_distrib]
  have h1 : (∑ b : A, ∑ d : A, if d=a then
      (if b<a then 2*c/(y a-y b) else 0) else 0) =
      ∑ b, if b<a then 2*c/(y a-y b) else 0 := by
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.sum_eq_single a]
    · simp
    · intro d hd hne; simp [hne]
    · simp
  have h2 : (∑ b : A, ∑ d : A, if b=a then
      (if a<d then 2*c/(y a-y d) else 0) else 0) =
      ∑ d, if a<d then 2*c/(y a-y d) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.sum_eq_single a]
    · simp
    · intro b hb hne; simp [hne]
    · simp
  rw [h1,h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rcases lt_trichotomy b a with h | h | h
  · simp [h,not_lt_of_gt h,div_eq_mul_inv]
  · subst b; simp
  · simp [h,not_lt_of_gt h,div_eq_mul_inv]

/-- The full y-log derivative equals the precise ordinary and pair
terms appearing in the manuscript. -/
theorem phiLog_y (c : ℂ) (x : I → ℂ) (y : A → ℂ) (a : A) :
    (∑ p : PhiIndex A I, phiExponent c p * phiSlopeY a p / phiArg x y p) =
      c * (∑ j, P (x j) (y a)) + 2*c * ∑ b, (y a-y b)⁻¹ := by
  rw [Fintype.sum_sum_type, phiPairLog_sum, Fintype.sum_prod_type, Finset.sum_comm]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_eq_single a]
  · simp [phiArg, phiExponent, phiSlopeY,P,div_eq_mul_inv]
  · intro b hb hne; simp [phiArg, phiExponent, phiSlopeY,hne]
  · simp

/-- Exact differential of the local branch Phi times the rational
kernel. The factorwise x and y derivatives of K cancel, and the other
terms equal the log multiplier computed by the permutation proof. -/
theorem phiKernel_differential (c : ℂ) (x : I → ℂ) (y : A → ℂ) (l : A → I)
    (i : I) (hslit : ∀ p, phiArg x y p ∈ Complex.slitPlane)
    (hxy : ∀ a j, y a ≠ x j) :
    deriv (fun z => phiWeight c (Function.update x i z) y *
      kernel (Function.update x i z) y l) (x i) +
      ∑ a ∈ occurrences l i, deriv (fun z =>
        phiWeight c x (Function.update y a z) * kernel x (Function.update y a z) l) (y a) =
      c * phiWeight c x y * kernel x y l * (singleLog x y l i + 2 * pairLog y l i) := by
  have hx : Function.update x i (x i) = x := by
    funext j; by_cases h:j=i <;> simp [h]
  have hy : ∀ a, Function.update y a (y a) = y := by
    intro a; funext b; by_cases h:b=a <;> simp [h]
  rw [((phiWeight_hasDerivAt_x c x y i hslit).mul (kernel_hasDerivAt_x x y l i hxy)).deriv,
    hx,phiLog_x]
  have hyder : ∀ a ∈ occurrences l i, deriv (fun z =>
      phiWeight c x (Function.update y a z) * kernel x (Function.update y a z) l) (y a) =
      (phiWeight c x y * (c * (∑ j, P (x j) (y a)) + 2*c * ∑ b, (y a-y b)⁻¹)) *
      kernel x y l + phiWeight c x y * (-(kernel x y l * P (x i) (y a))) := by
    intro a ha
    rw [((phiWeight_hasDerivAt_y c x y a hslit).mul (kernel_hasDerivAt_y x y l a hxy)).deriv,
      hy,phiLog_y,(mem_occurrences l i a).mp ha]
  rw [Finset.sum_congr rfl hyder, Finset.sum_add_distrib]
  have h1 : (∑ a ∈ occurrences l i,
      phiWeight c x y * (c * (∑ j, P (x j) (y a)) +
        2*c * ∑ b, (y a-y b)⁻¹) * kernel x y l) =
      phiWeight c x y * (c*(∑ a ∈ occurrences l i, ∑ j, P (x j) (y a)) +
        2*c*(∑ a ∈ occurrences l i, ∑ b, (y a-y b)⁻¹)) * kernel x y l := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  have h2 : (∑ a ∈ occurrences l i,
      phiWeight c x y * (-(kernel x y l * P (x i) (y a)))) =
      -(phiWeight c x y * kernel x y l * (∑ a ∈ occurrences l i, P (x i) (y a))) := by
    simp only [mul_neg, Finset.sum_neg_distrib, ← mul_assoc, ← Finset.mul_sum]
  rw [h1,h2]
  unfold singleLog pairLog
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_filter]
  simp only [occurrences]
  ring

/-- Fully checked local principal-branch differential identity for the
normalized actual permutation sum. Derivatives are written inside
the finite average, so that no analytic exchange with an infinite
integral is presumed. Local branch multipliers constant in the
variables preserve the identity by scalar multiplication. -/
theorem normalized_phiKernel_differential (c : ℂ)
    (x : I → ℂ) (y : A → ℂ) (l : A → I) (i : I)
    (hslit : ∀ p, phiArg x y p ∈ Complex.slitPlane)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ a j, y a ≠ x j) :
    (∑ σ : Equiv.Perm A,
      (deriv (fun z => phiWeight c (Function.update x i z) y *
        kernel (Function.update x i z) y (l ∘ σ)) (x i) +
      ∑ a ∈ occurrences (l ∘ σ) i, deriv (fun z =>
        phiWeight c x (Function.update y a z) * kernel x (Function.update y a z) (l ∘ σ)) (y a))) /
        (Fintype.card (Equiv.Perm A) : ℂ) =
      c * phiWeight c x y *
        (∑ j ∈ Finset.univ.erase i,
          (((occurrences l i).card : ℂ) * (1+((occurrences l j).card : ℂ)) *
            (kernelAverage x y l - changedAverage x y l i j) +
          ((occurrences l j).card : ℂ) * (1+((occurrences l i).card : ℂ)) *
            (kernelAverage x y l - changedAverage x y l j i)) / (x i-x j)) := by
  have hsum :
      (∑ σ : Equiv.Perm A,
        (deriv (fun z => phiWeight c (Function.update x i z) y *
          kernel (Function.update x i z) y (l ∘ σ)) (x i) +
        ∑ a ∈ occurrences (l ∘ σ) i, deriv (fun z =>
          phiWeight c x (Function.update y a z) * kernel x (Function.update y a z) (l ∘ σ)) (y a))) =
          c * phiWeight c x y * completeLogSum x y l i := by
    unfold completeLogSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ hσ
    rw [phiKernel_differential c x y (l ∘ σ) i hslit hxy]
    unfold permKernel
    ring
  rw [hsum, mul_div_assoc, normalized_log_kernel_identity x y l i hx hy hxy]

end Phi

end Analytic

end TypeAAV.ActualRadial
