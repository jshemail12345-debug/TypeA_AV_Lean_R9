import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push

/-!
# Appendix: algebraic uniqueness of the radial polynomial solution

The actual analytic period transport, independence at the collapsing-ray
limit, and the two coefficients of analytic contour exchange must be supplied
by the appendix.  This file proves the complete finite-composition argument
from the *specific* exchange support and the two nonvanishing coefficients
of the appendix, not from a pre-assumed uniqueness assertion.
-/

namespace AVCheck.Uniqueness

open scoped BigOperators
open Classical

def Valid (L s : Nat) (l : List Nat) : Prop :=
  l.length = L ∧ l.sum = s

def pair (pre post : List Nat) (a d : Nat) : List Nat :=
  pre ++ [a,d] ++ post

def support : List Nat → Nat
  | [] => 0
  | a :: l => (if a = 0 then 0 else 1) + support l

def binary (l : List Nat) : Prop := ∀ a ∈ l, a ≤ 1

def canon (L s : Nat) : List Nat :=
  List.replicate s 1 ++ List.replicate (L-s) 0

theorem support_append (l r : List Nat) :
    support (l ++ r) = support l + support r := by
  induction l with
  | nil => simp [support]
  | cons a l ih => simp [support, ih, Nat.add_assoc]

theorem support_le_sum (l : List Nat) : support l ≤ l.sum := by
  induction l with
  | nil => simp [support]
  | cons a l ih =>
    simp only [support, List.sum_cons]
    split <;> omega

theorem support_le_length (l : List Nat) : support l ≤ l.length := by
  induction l with
  | nil => simp [support]
  | cons a l ih =>
    simp only [support, List.length_cons]
    split <;> omega

theorem binary_iff_support_eq_sum (l : List Nat) :
    binary l ↔ support l = l.sum := by
  induction l with
  | nil => simp [binary,support]
  | cons a l ih =>
    have H : binary (a :: l) ↔ a ≤ 1 ∧ binary l := by
      simp [binary, List.mem_cons, forall_eq_or_imp]
    rw [H, ih]
    simp only [support, List.sum_cons]
    have hb := support_le_sum l
    split <;> omega

theorem sum_le_length_of_binary {l : List Nat} (h : binary l) :
    l.sum ≤ l.length := by
  rw [← (binary_iff_support_eq_sum l).mp h]
  exact support_le_length l

theorem zero_mem_of_support_lt_length (l : List Nat)
    (h : support l < l.length) : 0 ∈ l := by
  induction l with
  | nil => simp [support] at h
  | cons a l ih =>
    by_cases ha : a = 0
    · simp [ha]
    · have h' : support l < l.length := by
        simp only [support, if_neg ha, List.length_cons] at h
        omega
      exact List.mem_cons_of_mem _ (ih h')

theorem exists_high_of_not_binary (l : List Nat)
    (h : ¬ binary l) : ∃ a ∈ l, 2 ≤ a := by
  by_contra hc
  push_neg at hc
  apply h
  intro a ha
  have := hc a ha
  omega

theorem split_mem {a : Nat} {l : List Nat} (h : a ∈ l) :
    ∃ pre post, l = pre ++ [a] ++ post := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.mp h with hab | ht
    · subst b
      exact ⟨[], l, rfl⟩
    · obtain ⟨pre, post, heq⟩ := ih ht
      exact ⟨b :: pre, post, by simp [heq]⟩

theorem valid_pair_reverse (L s : Nat) (pre post : List Nat) (h : Nat) :
    Valid L s (pair pre post 0 h) ↔ Valid L s (pair pre post h 0) := by
  simp [Valid,pair,List.sum_append, Nat.add_assoc, Nat.add_comm]

theorem valid_pair_total (L s : Nat) (pre post : List Nat) (h a b : Nat)
    (ha : a ≤ h) (hb : b ≤ h) :
    Valid L s (pair pre post a (h-a)) ↔
      Valid L s (pair pre post b (h-b)) := by
  simp only [Valid,pair,List.length_append,List.length_cons,List.length_nil,
    List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
  constructor <;> intro H <;> exact ⟨H.1, by omega⟩

theorem support_pair (pre post : List Nat) (a d : Nat) :
    support (pair pre post a d) =
      support pre + (if a = 0 then 0 else 1) +
        (if d = 0 then 0 else 1) + support post := by
  simp [pair,support_append,support,Nat.add_assoc]

theorem support_pair_positive (pre post : List Nat) (h a : Nat) (ha : 0 < a)
    (hh : a < h) :
    support (pair pre post a (h-a)) =
      support (pair pre post h 0) + 1 := by
  have hpos : h ≠ 0 := by omega
  have apos : a ≠ 0 := by omega
  have dpos : h-a ≠ 0 := by omega
  simp [support_pair,hpos,apos,dpos]
  omega

/-- A predicate stable under adjacent exchanges involving a zero. -/
def ZeroSwapStable (T : List Nat → Prop) : Prop :=
  ∀ pre post h, T (pair pre post 0 h) ↔ T (pair pre post h 0)

theorem move_zero (T : List Nat → Prop) (H : ZeroSwapStable T)
    (pre mid post : List Nat) :
    T (pre ++ [0] ++ mid ++ post) ↔ T (pre ++ mid ++ [0] ++ post) := by
  induction mid generalizing pre with
  | nil => simp
  | cons a l ih =>
    calc
      T (pre ++ [0] ++ (a::l) ++ post) ↔ T (pair pre (l++post) 0 a) := by
        simp [pair,List.append_assoc]
      _ ↔ T (pair pre (l++post) a 0) := H pre (l++post) a
      _ ↔ T ((pre++[a]) ++ [0] ++ l ++ post) := by simp [pair,List.append_assoc]
      _ ↔ T ((pre++[a]) ++ l ++ [0] ++ post) := ih (pre++[a])
      _ ↔ T (pre ++ (a::l) ++ [0] ++ post) := by simp [List.append_assoc]

/-- Binary compositions of equal length and weight are connected by the
zero--one adjacent moves; this is their explicit normal form. -/
theorem binary_normal (T : List Nat → Prop) (H : ZeroSwapStable T)
    (pre l post : List Nat) (hb : binary l) :
    T (pre ++ l ++ post) ↔
      T (pre ++ List.replicate l.sum 1 ++ List.replicate (l.length-l.sum) 0 ++ post) := by
  induction l generalizing pre post with
  | nil => simp
  | cons a l ih =>
    have ha : a ≤ 1 := hb a (by simp)
    have ht : binary l := fun b hb' => hb b (List.mem_cons_of_mem _ hb')
    have hle := sum_le_length_of_binary ht
    by_cases hz : a = 0
    · subst a
      have H1 := move_zero T H pre l post
      have H2 := ih pre (0::post) ht
      have H3 : l.length + 1 - l.sum = (l.length-l.sum)+1 := by omega
      calc
        T (pre ++ (0::l) ++ post) ↔ T (pre ++ l ++ [0] ++ post) := by
          simpa [List.append_assoc] using H1
        _ ↔ T (pre ++ List.replicate l.sum 1 ++ List.replicate (l.length-l.sum) 0 ++ (0::post)) := by
          simpa [List.append_assoc] using H2
        _ ↔ T (pre ++ List.replicate (0::l).sum 1 ++
            List.replicate ((0::l).length-(0::l).sum) 0 ++ post) := by
          have H4 (d : Nat) : List.replicate d 0 ++ [0] = List.replicate (d+1) 0 := by
            induction d with
            | zero => rfl
            | succ d ih => simp [List.replicate_succ, ih]
          simp only [List.sum_cons,Nat.zero_add,List.length_cons,H3]
          rw [← H4]
          simp [List.append_assoc]
    · have ho : a = 1 := by omega
      subst a
      have H1 := ih (pre++[1]) post ht
      have H2 : l.length+1 - (1+l.sum) = l.length-l.sum := by omega
      have H3 : 1 + l.sum = l.sum+1 := by omega
      simpa [List.append_assoc,List.sum_cons,List.length_cons,H2,H3,List.replicate_succ] using H1

/-- Using only zero swaps, move a present zero to immediately after a high
entry, retaining the support size of the original composition. -/
theorem adjacent_high_zero (T : List Nat → Prop) (H : ZeroSwapStable T)
    (l : List Nat) (hT : T l) (hzero : 0 ∈ l)
    {h : Nat} (hm : h ∈ l) (hh : 2 ≤ h) :
    ∃ pre post, T (pair pre post h 0) ∧
      support (pair pre post h 0) = support l := by
  obtain ⟨a,b,hab⟩ := split_mem hzero
  have hne : h ≠ 0 := by omega
  have hmem : h ∈ a ∨ h ∈ b := by
    rw [hab] at hm
    simpa [hne] using hm
  rcases hmem with ha | hb
  · obtain ⟨p,q,Haq⟩ := split_mem ha
    have HE : l = (p++[h]) ++ q ++ [0] ++ b := by
      simp [hab,Haq,List.append_assoc]
    refine ⟨p,q++b,?_,?_⟩
    · have Hmove := move_zero T H (p++[h]) q b
      rw [HE] at hT
      simpa [pair,List.append_assoc] using Hmove.mpr hT
    · rw [HE]
      simp [pair,support_append,support,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  · obtain ⟨p,q,Hbp⟩ := split_mem hb
    have HE : l = a ++ [0] ++ (p++[h]) ++ q := by
      simp [hab,Hbp,List.append_assoc]
    refine ⟨a++p,q,?_,?_⟩
    · have Hmove := move_zero T H a (p++[h]) q
      rw [HE] at hT
      simpa [pair,List.append_assoc] using Hmove.mp hT
    · rw [HE]
      simp [pair,support_append,support,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- Increment the first occupancy of a positive-length composition. -/
def headIncrement : List Nat → List Nat
  | [] => []
  | a::l => (a+1)::l

theorem headIncrement_injective : Function.Injective headIncrement := by
  intro l r h
  cases l <;> cases r <;> simp [headIncrement] at h ⊢
  exact h

/-- Exact enumeration of weak compositions.  Splitting the first part
into zero versus positive gives the stars-and-bars recurrence. -/
def enumComps : Nat → Nat → List (List Nat)
  | L, 0 => [List.replicate L 0]
  | 0, _+1 => []
  | L+1, s+1 => (enumComps L (s+1)).map (0 :: ·) ++
      (enumComps (L+1) s).map headIncrement

theorem eq_replicate_zero_of_sum_zero (l : List Nat) (h : l.sum = 0) :
    l = List.replicate l.length 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.sum_cons] at h
    have ha : a = 0 := by omega
    have ht : l.sum = 0 := by omega
    subst a
    simpa [List.replicate_succ] using congrArg (List.cons 0) (ih ht)

theorem mem_enumComps : ∀ L s l, l ∈ enumComps L s ↔ Valid L s l
  | L, 0, l => by
    rw [enumComps, List.mem_singleton]
    constructor
    · rintro rfl
      simp [Valid]
    · intro h
      rw [eq_replicate_zero_of_sum_zero l h.2, h.1]
  | 0, s+1, l => by
    simp only [enumComps,List.not_mem_nil,false_iff]
    intro H
    have hl := H.1
    simp [Valid,List.length_eq_zero_iff.mp hl] at H
  | L+1, s+1, l => by
    rw [enumComps,List.mem_append,List.mem_map,List.mem_map]
    constructor
    · rintro (⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩)
      · have H := (mem_enumComps L (s+1) a).mp ha
        simp [Valid,H.1,H.2]
      · have H := (mem_enumComps (L+1) s a).mp ha
        cases a with
        | nil => simp [Valid] at H
        | cons a l =>
          simp only [Valid,List.length_cons,List.sum_cons] at H
          simp only [headIncrement,Valid,List.length_cons,List.sum_cons]
          constructor <;> omega
    · intro h
      cases l with
      | nil => simp [Valid] at h
      | cons a l =>
        cases a with
        | zero =>
          refine Or.inl ⟨l,(mem_enumComps L (s+1) l).mpr ?_,rfl⟩
          simp only [Valid,List.length_cons,List.sum_cons,Nat.zero_add] at h
          exact ⟨by omega,h.2⟩
        | succ a =>
          refine Or.inr ⟨a::l,(mem_enumComps (L+1) s (a::l)).mpr ?_,rfl⟩
          simp only [Valid,List.length_cons,List.sum_cons] at h ⊢
          exact ⟨h.1, by omega⟩
termination_by L s _ => L+s

theorem enumComps_nodup : ∀ L s, (enumComps L s).Nodup
  | L, 0 => by simp [enumComps]
  | 0, s+1 => by simp [enumComps]
  | L+1, s+1 => by
    rw [enumComps]
    apply List.Nodup.append
    · exact (enumComps_nodup L (s+1)).map (by intro a b h; simpa using h)
    · exact (enumComps_nodup (L+1) s).map headIncrement_injective
    · intro a h1 h2
      obtain ⟨p,hp,hp'⟩ := List.mem_map.mp h1
      obtain ⟨q,hq,hq'⟩ := List.mem_map.mp h2
      have H : (0::p) = headIncrement q := hp'.trans hq'.symm
      cases q <;> simp [headIncrement] at H
termination_by L s => L+s

theorem enumComps_length : ∀ L s, (enumComps L s).length = Nat.multichoose L s
  | L, 0 => by simp [enumComps]
  | 0, s+1 => by simp [enumComps]
  | L+1, s+1 => by
    rw [enumComps,List.length_append,List.length_map,List.length_map,
      enumComps_length L (s+1),enumComps_length (L+1) s,Nat.multichoose_succ_succ]
termination_by L s => L+s

/-- The exact size of the row/column indexing set of the period matrix. -/
theorem weak_composition_count (L s : Nat) :
    (enumComps L s).length = Nat.choose (L+s-1) s := by
  rw [enumComps_length,Nat.multichoose_eq]

/-- The actual finite indexing type used by the period matrix. -/
def Composition (L s : Nat) := {l : List Nat // Valid L s l}

def compositionEquiv (L s : Nat) :
    {l : List Nat // l ∈ (enumComps L s).toFinset} ≃ Composition L s where
  toFun a := ⟨a.1,(mem_enumComps L s a.1).mp (List.mem_toFinset.mp a.2)⟩
  invFun a := ⟨a.1,List.mem_toFinset.mpr ((mem_enumComps L s a.1).mpr a.2)⟩
  left_inv := fun _ => Subtype.ext rfl
  right_inv := fun _ => Subtype.ext rfl

instance compositionFintype (L s : Nat) : Fintype (Composition L s) :=
  Fintype.ofEquiv _ (compositionEquiv L s)

theorem card_composition (L s : Nat) :
    Fintype.card (Composition L s) = Nat.choose (L+s-1) s := by
  rw [← Fintype.card_congr (compositionEquiv L s),Fintype.card_coe,
    List.toFinset_card_of_nodup (enumComps_nodup L s),weak_composition_count]

theorem canon_valid {L s : Nat} (h : s ≤ L) :
    Valid L s (canon L s) := by
  simp [Valid,canon,List.sum_append,show s+(L-s)=L by omega]

/-- In the appendix the zero-weight dimension is the difference of two
consecutive weak-composition counts for n and s-1. -/
theorem top_zero_weight_count (n s : Nat) (hn : 1 ≤ n) (hs : 1 ≤ s) :
    Nat.choose (n+s-1) s - Nat.choose (n+s-2) (s-1) =
      Nat.choose (n+s-2) s := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s≠0 by omega)
  have A : a+1+(b+1)-1 = a+b+1 := by omega
  have B : a+1+(b+1)-2 = a+b := by omega
  rw [A,B,show b+1-1=b by omega,Nat.choose_succ_succ']
  simp only [Nat.succ_eq_add_one]
  omega

section Scalar

variable {K : Type*} [Field K]

/-- Coefficients of the adjacent exchange, with exterior entries fixed,
total adjacent occupancy h, source first entry a and target first entry b. -/
abbrev Exchange := List Nat → List Nat → Nat → Nat → Nat → K

/-- Exactly the coefficient data used in the appendix's invariant-subspace
argument: a source [a,h-a] can contribute only when b ≥ h-a; the j=0
coefficient is nonzero, and at [h,0] the j=1 coefficient is nonzero for h≥2. -/
structure ExchangeData (M : Exchange (K:=K)) : Prop where
  supported : ∀ pre post h a b, a ≤ h → b ≤ h → b < h-a →
    M pre post h a b = 0
  leading : ∀ pre post h a, a ≤ h → M pre post h a (h-a) ≠ 0
  high : ∀ pre post h, 2 ≤ h → M pre post h h 1 ≠ 0

/-- The fixed-vector equation written on the literal finite composition
fiber with that exterior.  Values outside Valid will never be read. -/
def Fixed (L s : Nat) (M : Exchange (K:=K)) (v : List Nat → K) : Prop :=
  ∀ pre post h b, b ≤ h →
    Valid L s (pair pre post b (h-b)) →
      v (pair pre post b (h-b)) =
        ∑ a ∈ Finset.range (h+1), M pre post h a b *
          v (pair pre post a (h-a))

theorem zero_exchange {L s : Nat} {M : Exchange (K:=K)}
    (H : ExchangeData M) {v : List Nat → K} (hv : Fixed L s M v)
    (pre post : List Nat) (h : Nat)
    (hw : Valid L s (pair pre post 0 h)) :
    v (pair pre post 0 h) =
      M pre post h h 0 * v (pair pre post h 0) := by
  have W := hv pre post h 0 (Nat.zero_le _) (by simpa using hw)
  rw [Finset.sum_eq_single h] at W
  · simpa using W
  · intro a ha hne
    have hh : a < h+1 := Finset.mem_range.mp ha
    rw [H.supported pre post h a 0 (by omega) (by omega) (by omega), zero_mul]
  · intro hnot
    exfalso
    exact hnot (Finset.mem_range.mpr (by omega))

theorem support_nonzero_stable {L s : Nat} {M : Exchange (K:=K)}
    (H : ExchangeData M) {v : List Nat → K} (hv : Fixed L s M v) :
    ZeroSwapStable (fun l => Valid L s l ∧ v l ≠ 0) := by
  intro pre post h
  have N : M pre post h h 0 ≠ 0 := by
    simpa using H.leading pre post h h (le_refl _)
  have E := valid_pair_reverse L s pre post h
  constructor
  · rintro ⟨hh,hv0⟩
    refine ⟨E.mp hh,?_⟩
    intro hz
    apply hv0
    rw [zero_exchange H hv pre post h hh,hz,mul_zero]
  · rintro ⟨hh,hv0⟩
    have hh' := E.mpr hh
    exact ⟨hh', by rw [zero_exchange H hv pre post h hh']; exact mul_ne_zero N hv0⟩

theorem binary_zero_of_canon {L s : Nat} {M : Exchange (K:=K)}
    (H : ExchangeData M) {v : List Nat → K} (hv : Fixed L s M v)
    (hc : v (canon L s) = 0) (l : List Nat) (hl : Valid L s l)
    (hb : binary l) : v l = 0 := by
  by_contra hl0
  have hT : Valid L s l ∧ v l ≠ 0 := ⟨hl, hl0⟩
  have HH := binary_normal _ (support_nonzero_stable H hv) [] l [] hb
  simp only [List.nil_append,List.append_nil] at HH
  have Hc := HH.mp hT
  rw [hl.1, hl.2] at Hc
  exact Hc.2 hc

/-- The maximal-support contradiction of the appendix.  The only source
which can contribute at [1,h-1] without increasing support is [h,0]. -/
theorem high_zero_impossible {L s : Nat} {M : Exchange (K:=K)}
    (H : ExchangeData M) {v : List Nat → K} (hv : Fixed L s M v)
    (pre post : List Nat) (h : Nat) (hh : 2 ≤ h)
    (ht : Valid L s (pair pre post h 0)) (hn : v (pair pre post h 0) ≠ 0)
    (hmax : ∀ t, Valid L s t → v t ≠ 0 →
      support t ≤ support (pair pre post h 0)) : False := by
  have htarget : Valid L s (pair pre post 1 (h-1)) := by
    simpa using (valid_pair_total L s pre post h h 1 (le_refl _) (by omega)).mp
      (by simpa using ht)
  have htarget0 : v (pair pre post 1 (h-1)) = 0 := by
    by_contra e
    have := hmax _ htarget e
    rw [support_pair_positive pre post h 1 (by omega) (by omega)] at this
    omega
  have hfixed := hv pre post h 1 (by omega) htarget
  rw [htarget0,Finset.sum_eq_single h] at hfixed
  · have Hnz : M pre post h h 1 * v (pair pre post h 0) ≠ 0 :=
      mul_ne_zero (H.high pre post h hh) hn
    exact Hnz (by simpa using hfixed.symm)
  · intro a ha hne
    have ah : a < h := by have := Finset.mem_range.mp ha; omega
    by_cases az : a = 0
    · rw [H.supported pre post h a 1 (by omega) (by omega) (by omega),zero_mul]
    · have ht' : Valid L s (pair pre post a (h-a)) := by
        simpa using (valid_pair_total L s pre post h h a (le_refl _) (by omega)).mp
          (by simpa using ht)
      have hz : v (pair pre post a (h-a)) = 0 := by
        by_contra e
        have N := hmax _ ht' e
        rw [support_pair_positive pre post h a (by omega) ah] at N
        omega
      rw [hz,mul_zero]
  · intro hnot
    exfalso
    exact hnot (Finset.mem_range.mpr (by omega))

/-- A fixed vector with vanishing coefficient at one fixed binary
composition is identically zero on the composition fiber (s ≤ L).
The proof is the paper's maximal-support argument, using Nat.find
on the nonnegative support defect instead of a finite choice oracle. -/
theorem fixed_zero_of_canon {L s : Nat} (hs : s ≤ L)
    {M : Exchange (K:=K)} (H : ExchangeData M)
    {v : List Nat → K} (hv : Fixed L s M v)
    (hc : v (canon L s) = 0) :
    ∀ l, Valid L s l → v l = 0 := by
  intro l hl
  by_contra hnv
  let T (t : List Nat) := Valid L s t ∧ v t ≠ 0
  let P (d : Nat) := ∃ t, T t ∧ s-support t = d
  have hP : ∃ d, P d := ⟨s-support l,l,⟨hl,hnv⟩,rfl⟩
  obtain ⟨t, ht, hd⟩ := Nat.find_spec hP
  have hmax : ∀ u, T u → support u ≤ support t := by
    intro u hu
    have Hmin := Nat.find_min' hP (show P (s-support u) from ⟨u,hu,rfl⟩)
    have hsu := support_le_sum u
    have hst := support_le_sum t
    have Hsumu := hu.1.2
    have Hsumt := ht.1.2
    omega
  have hnb : ¬ binary t := fun hb =>
    ht.2 (binary_zero_of_canon H hv hc t ht.1 hb)
  have hlt : support t < s := by
    have Hneq : support t ≠ t.sum := fun e => hnb ((binary_iff_support_eq_sum t).mpr e)
    have Hle := support_le_sum t
    have Hsum := ht.1.2
    omega
  have hz : 0 ∈ t := zero_mem_of_support_lt_length t (by
    have := ht.1.1
    omega)
  obtain ⟨h, hhmem, hh⟩ := exists_high_of_not_binary t hnb
  obtain ⟨pre,post,hnew,heq⟩ :=
    adjacent_high_zero T (support_nonzero_stable H hv) t ht hz hhmem hh
  exact high_zero_impossible H hv pre post h hh hnew.1 hnew.2
    (fun u hu hvu => by rw [heq]; exact hmax u ⟨hu,hvu⟩)

theorem fixed_sub {L s : Nat} {M : Exchange (K:=K)}
    {v w : List Nat → K} (hv : Fixed L s M v) (hw : Fixed L s M w) :
    Fixed L s M (fun l => v l - w l) := by
  intro pre post h b hb ht
  simp only
  rw [hv pre post h b hb ht,hw pre post h b hb ht]
  simp only [mul_sub,Finset.sum_sub_distrib]

/-- Evaluation at the canonical binary composition is injective on the
common fixed subspace. Equality is on the actual composition fiber. -/
theorem fixed_extraction_injective {L s : Nat} (hs : s ≤ L)
    {M : Exchange (K:=K)} (H : ExchangeData M)
    {v w : List Nat → K} (hv : Fixed L s M v) (hw : Fixed L s M w)
    (hc : v (canon L s) = w (canon L s)) :
    ∀ l, Valid L s l → v l = w l := by
  have Hzero := fixed_zero_of_canon hs H (fixed_sub hv hw)
    (show v (canon L s) - w (canon L s) = 0 by rw [hc,sub_self])
  intro l hl
  exact sub_eq_zero.mp (Hzero l hl)

theorem fixed_scale {L s : Nat} {M : Exchange (K:=K)}
    {v : List Nat → K} (hv : Fixed L s M v) (a : K) :
    Fixed L s M (fun l => a * v l) := by
  intro pre post h b hb ht
  simp only
  rw [hv pre post h b hb ht,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- A nonzero fixed vector spans the common fixed space.  This is the
dimension-at-most-one conclusion without any finiteness assumption on an
ambient function space; all equalities are on the finite composition fiber. -/
theorem fixed_proportional {L s : Nat} (hs : s ≤ L)
    {M : Exchange (K:=K)} (H : ExchangeData M)
    {v w : List Nat → K} (hv : Fixed L s M v) (hw : Fixed L s M w)
    (h : v (canon L s) ≠ 0) :
    ∀ l, Valid L s l →
      w l = (w (canon L s) / v (canon L s)) * v l := by
  apply fixed_extraction_injective hs H hw (fixed_scale hv _)
  field_simp

/-- Addition preserves the fixed-vector equations. -/
theorem fixed_add {L s : Nat} {M : Exchange (K:=K)}
    {v w : List Nat → K} (hv : Fixed L s M v) (hw : Fixed L s M w) :
    Fixed L s M (fun l => v l + w l) := by
  intro pre post h b hb ht
  simp only
  rw [hv pre post h b hb ht,hw pre post h b hb ht]
  simp only [mul_add,Finset.sum_add_distrib]

/-- The common fixed subspace consists of those functions on the
composition fiber (extended by zero) satisfying every adjacent equation. -/
def commonFixed (L s : Nat) (M : Exchange (K:=K)) : Submodule K (List Nat → K) where
  carrier := {v | Fixed L s M v ∧ ∀ l, ¬Valid L s l → v l = 0}
  zero_mem' := by
    constructor
    · intro pre post h b hb ht
      simp
    · simp
  add_mem' := by
    rintro v w ⟨hv,hv'⟩ ⟨hw,hw'⟩
    constructor
    · exact fixed_add hv hw
    · intro l hl
      change v l + w l = 0
      rw [hv' l hl,hw' l hl,zero_add]
  smul_mem' := by
    rintro c v ⟨hv,hv'⟩
    constructor
    · exact fixed_scale hv c
    · intro l hl
      change c * v l = 0
      rw [hv' l hl,mul_zero]

/-- Extraction of the coefficient of the canonical binary list. -/
def extract (L s : Nat) (M : Exchange (K:=K)) :
    commonFixed L s M →ₗ[K] K where
  toFun v := v.1 (canon L s)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem extract_injective {L s : Nat} (hs : s ≤ L)
    {M : Exchange (K:=K)} (H : ExchangeData M) :
    Function.Injective (extract L s M) := by
  intro v w h
  apply Subtype.ext
  funext l
  by_cases hl : Valid L s l
  · exact fixed_extraction_injective hs H v.property.1 w.property.1 h l hl
  · rw [v.property.2 l hl,w.property.2 l hl]

/-- Literal linear-algebra conclusion: the common fixed subspace has
dimension at most one, conditional only on exact adjacent coefficients. -/
theorem common_fixed_finrank_le_one {L s : Nat} (hs : s ≤ L)
    {M : Exchange (K:=K)} (H : ExchangeData M) :
    Module.finrank K (commonFixed L s M) ≤ 1 := by
  simpa only [Module.finrank_self] using
    LinearMap.finrank_le_finrank_of_injective (extract_injective hs H)

/-- Functions on the actual finite composition fiber, extended by zero. -/
def supported (L s : Nat) : Submodule K (List Nat → K) where
  carrier := {v | ∀ l, ¬Valid L s l → v l = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw l hl
    change v l + w l = 0
    rw [hv l hl,hw l hl,zero_add]
  smul_mem' := by
    intro a v hv l hl
    change a * v l = 0
    rw [hv l hl,mul_zero]

/-- Exact source matrix coefficient formula for each actual adjacent
operator: no support bound or nonzero coefficient is smuggled into the
assertion. Those statements are separately in ExchangeData. -/
def ActualExchangeRows (L s : Nat) (M : Exchange (K:=K))
    (R : Nat → (supported (K:=K) L s →ₗ[K] supported (K:=K) L s)) : Prop :=
  ∀ v pre post h b, b ≤ h →
    Valid L s (pair pre post b (h-b)) →
      (R pre.length v).1 (pair pre post b (h-b)) =
        ∑ a ∈ Finset.range (h+1), M pre post h a b *
          v.1 (pair pre post a (h-a))

/-- Bridge from actual period coordinates.  The analytic obligations are
precise: independent period evaluation, uniqueness of solution from its
initial value, coordinate/evaluation identity, the explicit adjacent row
expansion, and after-loop restoration of evaluation by equivariance.
The fixed equations and one-dimensional bound are consequences, not
hypotheses. -/
theorem polynomial_solution_finrank_le_one
    {S W : Type*} [AddCommGroup S] [Module K S]
    [AddCommGroup W] [Module K W] {L s : Nat} (hs : s ≤ L)
    {M : Exchange (K:=K)} (H : ExchangeData M)
    (R : Nat → (supported (K:=K) L s →ₗ[K] supported (K:=K) L s))
    (hrows : ActualExchangeRows L s M R)
    (coordinates : S →ₗ[K] supported (K:=K) L s)
    (periods : supported (K:=K) L s →ₗ[K] W)
    (evaluation : S →ₗ[K] W)
    (hindependent : Function.Injective periods)
    (hinitial : Function.Injective evaluation)
    (hcoordinates : ∀ f, evaluation f = periods (coordinates f))
    (hloop : ∀ f i, i+1 < L →
      periods (coordinates f) = periods (R i (coordinates f))) :
    Module.finrank K S ≤ 1 := by
  have fixedCoordinates (f : S) : Fixed L s M (coordinates f).1 := by
    intro pre post h b hb hvalid
    have hbound : pre.length + 1 < L := by
      have e := hvalid.1
      simp only [pair,List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at e
      omega
    have he := hindependent (hloop f pre.length hbound)
    have hrow := hrows (coordinates f) pre post h b hb hvalid
    rw [← he] at hrow
    exact hrow
  let F : S →ₗ[K] commonFixed L s M :=
    { toFun := fun f => ⟨(coordinates f).1, fixedCoordinates f, (coordinates f).property⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        exact congrArg (fun z : supported (K:=K) L s => z.1) (coordinates.map_add a b)
      map_smul' := by
        intro a b
        apply Subtype.ext
        exact congrArg (fun z : supported (K:=K) L s => z.1) (coordinates.map_smul a b) }
  have hF : Function.Injective F := by
    intro f g he
    apply hinitial
    rw [hcoordinates f,hcoordinates g]
    have Hval : (coordinates f).1 = (coordinates g).1 :=
      congrArg (fun z : commonFixed L s M => z.1) he
    rw [show coordinates f = coordinates g from Subtype.ext Hval]
  have hInjective : Function.Injective ((extract L s M).comp F) :=
    (extract_injective hs H).comp hF
  simpa only [Module.finrank_self] using
    LinearMap.finrank_le_finrank_of_injective hInjective

/-- Nonvanishing of the j=1 coefficient once the phase comparison produces
eta*(1-zeta), eta nonzero and zeta nontrivial. -/
theorem high_coefficient_nonzero (eta zeta : K) (he : eta ≠ 0) (hz : zeta ≠ 1) :
    eta * (1-zeta) ≠ 0 :=
  mul_ne_zero he (fun h => hz (sub_eq_zero.mp h).symm)

/-- On the real c-axis the j=1 phase is nontrivial precisely away
from the integral resonances. -/
theorem complex_phase_nontrivial (c : Real) (hc : ∀ m : Int, c ≠ (m : Real)) :
    Complex.exp ((c : Complex) * (2 * Real.pi * Complex.I)) ≠ 1 := by
  intro he
  obtain ⟨m,hm⟩ := Complex.exp_eq_one_iff.mp he
  have hfactor : (2 * (Real.pi : Complex) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have E : (c : Complex) = (m : Complex) := (mul_right_cancel₀ hfactor) hm
  exact hc m (by exact_mod_cast E)

theorem complex_high_coefficient_nonzero (c : Real)
    (hc : ∀ m : Int, c ≠ (m : Real)) (eta : Complex) (he : eta ≠ 0) :
    eta * (1 - Complex.exp ((c : Complex) * (2 * Real.pi * Complex.I))) ≠ 0 :=
  high_coefficient_nonzero _ _ he (complex_phase_nontrivial c hc)

end Scalar

section Triangular

variable {I K : Type*} [Fintype I] [Field K]

/-- The finite block triangular argument in the independence proof.  Here
rows and columns are grouped by number of labels/points on the shrinking
ray.  The analytic limiting calculation gives entries zero for row grade <
column grade.  The recursive independence claim is only for each diagonal
block.  This proves injectivity of the entire limiting matrix. -/
theorem triangular_injective
    (B : I → I → K) (grade : I → Nat)
    (htri : ∀ i j, grade i < grade j → B i j = 0)
    (hdiag : ∀ k (x : I → K), (∀ j, grade j ≠ k → x j = 0) →
      (∀ i, grade i = k → ∑ j, B i j * x j = 0) →
      ∀ j, x j = 0)
    (x : I → K) (hx : ∀ i, ∑ j, B i j * x j = 0) :
    ∀ j, x j = 0 := by
  intro j
  by_contra hn
  let P (k : Nat) := ∃ j, grade j = k ∧ x j ≠ 0
  have hP : ∃ k, P k := ⟨grade j,j,rfl,hn⟩
  let k := Nat.find hP
  obtain ⟨j0, hj0, hn0⟩ := Nat.find_spec hP
  let y (j : I) : K := if grade j = k then x j else 0
  have hy : ∀ j, grade j ≠ k → y j = 0 := by
    intro j hj
    simp [y,hj]
  have hrow (i : I) (hi : grade i = k) : ∑ j, B i j * y j = 0 := by
    have E : ∑ j, B i j * y j = ∑ j, B i j * x j := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hjk : grade j = k
      · simp [y,hjk]
      · by_cases hlt : grade j < k
        · have hxj : x j = 0 := by
            by_contra h
            have Hmin := Nat.find_min' hP (show P (grade j) from ⟨j,rfl,h⟩)
            change k ≤ grade j at Hmin
            omega
          simp [y,hjk,hxj]
        · have hz : B i j = 0 := htri _ _ (by omega)
          simp [hz]
    rw [E,hx]
  have hzero := hdiag k y hy hrow j0
  have hjk : grade j0 = k := hj0
  exact hn0 (by simpa [y,hjk] using hzero)

end Triangular

end AVCheck.Uniqueness
