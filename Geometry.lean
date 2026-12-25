import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

/-!
# Type A associated varieties: the partition geometry and arithmetic

The partition is recorded as a decreasing finite list of nonnegative row
lengths. A trailing zero is immaterial. The rank of the e-th power of
a Jordan nilpotent is the sum of the positive row excesses over e.

The following theorems check the combinatorial step of the common-zero
locus proof, including the exact min identity. They also check the
arithmetic of the predicted orbit and the principal-reduction test.
No result from the VOA, radial, or Cherednik part of the proof is assumed
here. The passage from dominance to geometric nilpotent orbit closure,
dimension of the centralizer and DS associated-variety theorem are
separate cited geometry inputs, not axioms introduced by these proofs.
-/

namespace AVCheck.Geometry

def rowPrefix (rows : List Nat) (j : Nat) : Nat := (rows.take j).sum

def rankAt (rows : List Nat) (e : Nat) : Nat :=
  (rows.map (fun x => x - e)).sum

def descending (rows : List Nat) : Prop := rows.Pairwise (fun a b => b ≤ a)

theorem rankAt_zero_of_rows_le (rows : List Nat) (e : Nat)
    (h : ∀ x ∈ rows, x ≤ e) : rankAt rows e = 0 := by
  induction rows with
  | nil => rfl
  | cons a l ih =>
    have ha : a ≤ e := h a (by simp)
    have hl : ∀ x ∈ l, x ≤ e := by
      intro x hx
      exact h x (by simp [hx])
    simp [rankAt, Nat.sub_eq_zero_of_le ha,
      show (l.map (fun x => x-e)).sum = 0 from ih hl]

theorem rows_le_of_rankAt_zero (rows : List Nat) (e : Nat)
    (h : rankAt rows e = 0) : ∀ x ∈ rows, x ≤ e := by
  induction rows with
  | nil => simp
  | cons a l ih =>
    have hh : (a-e) + rankAt l e = 0 := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact ih (by omega) x hx

theorem prefix_le_total (rows : List Nat) (j : Nat) :
    rowPrefix rows j ≤ rows.sum := by
  induction rows generalizing j with
  | nil => simp [rowPrefix]
  | cons a l ih =>
    cases j with
    | zero => simp [rowPrefix]
    | succ j =>
      have h := ih j
      change a + rowPrefix l j ≤ a + l.sum
      omega

theorem prefix_le_rank (rows : List Nat) (e j : Nat) :
    rowPrefix rows j ≤ j*e + rankAt rows e := by
  induction j generalizing rows with
  | zero => simp [rowPrefix]
  | succ j ih =>
    cases rows with
    | nil => simp [rowPrefix, rankAt]
    | cons a l =>
      have h := ih l
      have ha : a ≤ e+(a-e) := by omega
      change a + rowPrefix l j ≤ (j+1)*e + ((a-e)+rankAt l e)
      rw [Nat.add_mul]
      simp only [Nat.one_mul]
      omega

/-- For a decreasing partition, a single prefix attains the rank excess.
This is the finite-list version of max_j(S_j-je). -/
theorem rank_attained (rows : List Nat) (e : Nat) (hs : descending rows) :
    ∃ j, rowPrefix rows j = j*e + rankAt rows e := by
  induction rows with
  | nil => exact ⟨0, by simp [rowPrefix, rankAt]⟩
  | cons a l ih =>
    have hp := List.pairwise_cons.mp hs
    by_cases ha : a ≤ e
    · have hz : rankAt (a :: l) e = 0 := by
        apply rankAt_zero_of_rows_le
        intro x hx
        rcases List.mem_cons.mp hx with rfl | h
        · exact ha
        · exact (hp.1 x h).trans ha
      exact ⟨0, by simp [rowPrefix, hz]⟩
    · obtain ⟨j, hj⟩ := ih hp.2
      refine ⟨j+1, ?_⟩
      change a + rowPrefix l j = (j+1)*e + ((a-e)+rankAt l e)
      rw [hj, Nat.add_mul]
      simp only [Nat.one_mul]
      omega

theorem rank_bound_iff_prefix (rows : List Nat) (e d : Nat) (hs : descending rows) :
    rankAt rows e ≤ d ↔ ∀ j, rowPrefix rows j ≤ j*e+d := by
  constructor
  · intro h j
    have h' := prefix_le_rank rows e j
    omega
  · intro h
    obtain ⟨j, hj⟩ := rank_attained rows e hs
    have hh := h j
    omega

/-- The exact minimum simplification from the proof of Theorem 5.1.
No assumption on x beyond being a natural number is needed. -/
theorem min_identity (a p d x : Nat) (hd : d ≤ p) :
    min (a*p+d) (min (a*x+d) ((a+1)*x)) =
      a*min p x + min d x := by
  by_cases hx : x ≤ d
  · have hp : x ≤ p := hx.trans hd
    have hmul : a*x ≤ a*p := Nat.mul_le_mul_left a hp
    have h1 : (a+1)*x ≤ a*p+d := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have h2 : (a+1)*x ≤ a*x+d := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [Nat.min_eq_right hp, Nat.min_eq_right hx,
      Nat.min_eq_right h2, Nat.min_eq_right h1, Nat.add_mul, Nat.one_mul]
  · by_cases hp : x ≤ p
    · have hmul : a*x ≤ a*p := Nat.mul_le_mul_left a hp
      have hd' : d ≤ x := by omega
      have h1 : a*x+d ≤ a*p+d := by omega
      have h2 : a*x+d ≤ (a+1)*x := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      rw [Nat.min_eq_right hp, Nat.min_eq_left hd',
        Nat.min_eq_left h2, Nat.min_eq_right h1]
    · have hp' : p ≤ x := by omega
      have hd' : d ≤ x := hd.trans hp'
      have hmul : a*p ≤ a*x := Nat.mul_le_mul_left a hp'
      have h1 : a*p+d ≤ a*x+d := by omega
      have h2 : a*x+d ≤ (a+1)*x := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      rw [Nat.min_eq_left hp', Nat.min_eq_left hd',
        Nat.min_eq_left h2, Nat.min_eq_left h1]

def sumRows (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => sumRows f j+f j

/-- Literal row lengths of ν_h(q), indexed from zero, padded by zeros. -/
def cappedRow (h q i : Nat) : Nat := min q (h-i*q)

def orbitRow (a p d q i : Nat) : Nat :=
  a*cappedRow p q i+cappedRow d q i

theorem capped_row_step (h q j : Nat) :
    min h ((j+1)*q) = min h (j*q)+cappedRow h q j := by
  unfold cappedRow
  rw [Nat.add_mul, Nat.one_mul]
  generalize j*q = b
  by_cases hb : h ≤ b
  · have hb' : h ≤ b+q := by omega
    rw [Nat.min_eq_left hb', Nat.min_eq_left hb,
      Nat.sub_eq_zero_of_le hb, Nat.min_zero, Nat.add_zero]
  · have hb' : b ≤ h := by omega
    rw [Nat.min_eq_right hb']
    by_cases hq : q ≤ h-b
    · have hbq : b+q ≤ h := by omega
      rw [Nat.min_eq_left hq, Nat.min_eq_right hbq]
    · have hbq : h ≤ b+q := by omega
      have hq' : h-b ≤ q := by omega
      rw [Nat.min_eq_right hq', Nat.min_eq_left hbq]
      omega

theorem capped_row_prefix (h q j : Nat) :
    sumRows (cappedRow h q) j = min h (j*q) := by
  induction j with
  | zero => simp [sumRows]
  | succ j ih =>
    rw [sumRows, ih]
    exact (capped_row_step h q j).symm

theorem orbit_row_prefix (a p d q j : Nat) :
    sumRows (orbitRow a p d q) j =
      a*min p (j*q)+min d (j*q) := by
  induction j with
  | zero => simp [sumRows]
  | succ j ih =>
    rw [sumRows, ih, capped_row_step p q j, capped_row_step d q j, orbitRow,
      Nat.mul_add]
    omega

/-- On Jordan partitions the two bounds in the manuscript are precisely
dominance by the coalesced maximal partition. The vanishing of the
higher nilpotent power is represented by rank zero. -/
theorem common_zero_partition_iff (rows : List Nat) (a p d q : Nat)
    (hs : descending rows) (hd : d ≤ p) (htot : rows.sum = a*p+d) :
    (rankAt rows (q*a) ≤ d ∧ rankAt rows (q*(a+1)) = 0) ↔
      ∀ j, rowPrefix rows j ≤ sumRows (orbitRow a p d q) j := by
  constructor
  · rintro ⟨hsmall, hhigh⟩ j
    rw [orbit_row_prefix, ← min_identity a p d (j*q) hd]
    have h1 := prefix_le_total rows j
    rw [htot] at h1
    have h2 := (rank_bound_iff_prefix rows (q*a) d hs).mp hsmall j
    have h3 := prefix_le_rank rows (q*(a+1)) j
    rw [hhigh, Nat.add_zero] at h3
    have e2 : j*(q*a) = a*(j*q) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (j*q) a]
    have e3 : j*(q*(a+1)) = (a+1)*(j*q) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (j*q) (a+1)]
    rw [e2] at h2
    rw [e3] at h3
    exact le_min h1 (le_min h2 h3)
  · intro h
    have hmin (j : Nat) := h j
    have h1 (j : Nat) : rowPrefix rows j ≤
        min (a*p+d) (min (a*(j*q)+d) ((a+1)*(j*q))) := by
      have hh := h j
      rw [orbit_row_prefix, ← min_identity a p d (j*q) hd] at hh
      exact hh
    have h2 : rankAt rows (q*a) ≤ d := by
      apply (rank_bound_iff_prefix rows (q*a) d hs).mpr
      intro j
      have hh := h1 j
      have b := hh.trans ((Nat.min_le_right _ _).trans (Nat.min_le_left _ _))
      simpa only [← Nat.mul_assoc, Nat.mul_comm (j*q) a] using b
    have h3 : rankAt rows (q*(a+1)) ≤ 0 := by
      apply (rank_bound_iff_prefix rows (q*(a+1)) 0 hs).mpr
      intro j
      have hh := h1 j
      have b := hh.trans ((Nat.min_le_right _ _).trans (Nat.min_le_right _ _))
      simpa only [Nat.add_zero, ← Nat.mul_assoc, Nat.mul_comm (j*q) (a+1)] using b
    exact ⟨h2, by omega⟩

/-- A single rank bound suffices if d = 0 or 1: a nilpotent with image
dimension at most one has one further power zero. This is a row argument
independent of the high representation. -/
theorem rank_high_of_rank_small (rows : List Nat) (e q d : Nat)
    (hq : 0 < q) (hd : d ≤ 1) (h : rankAt rows e ≤ d) :
    rankAt rows (e+q) = 0 := by
  apply rankAt_zero_of_rows_le
  intro x hx
  have row : x-e ≤ rankAt rows e := by
    induction rows with
    | nil => simp at hx
    | cons y l ih =>
      change x-e ≤ (y-e)+rankAt l e
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have hl : rankAt l e ≤ d := by
          change (y-e)+rankAt l e ≤ d at h
          omega
        have h' := ih hl hx
        omega
  omega

/-- All finite nilpotent partitions with size n have their first row
bounded by n. The regular partition occurs iff the computed first row
is at least n. This tests every positive rational level, including m=0. -/
theorem principal_first_row_iff (n p q m r : Nat) (_hp : 0 < p)
    (hr : r < p) (hn : n = m*p+r) :
    n ≤ sumRows (orbitRow m p r q) 1 ↔ min p n ≤ q := by
  rw [orbit_row_prefix, Nat.one_mul]
  by_cases hm : m=0
  · subst m
    simp only [Nat.zero_mul, Nat.zero_add] at hn ⊢
    subst n
    rw [Nat.min_eq_right (Nat.le_of_lt hr)]
    constructor
    · intro h
      exact h.trans (Nat.min_le_right _ _)
    · intro h
      simp [Nat.min_eq_left h]
  · have hm' : 0 < m := by omega
    have hpn : p ≤ n := by
      have hh := Nat.mul_le_mul_right p (show 1 ≤ m by omega)
      simp only [Nat.one_mul] at hh
      omega
    rw [Nat.min_eq_left hpn]
    constructor
    · intro h
      by_contra hq
      have hqp : q < p := by omega
      have hmul : m*q < m*p := Nat.mul_lt_mul_of_pos_left hqp hm'
      rw [Nat.min_eq_right (Nat.le_of_lt hqp)] at h
      have hmr := Nat.min_le_left r q
      omega
    · intro h
      rw [Nat.min_eq_left h, Nat.min_eq_left (le_trans (Nat.le_of_lt hr) h)]
      omega

/-- In the nonadmissible range m≥1, and the number of free eigenvalue
parameters is positive. -/
theorem positive_eigenvalue_parameters (n p m r : Nat)
    (hpn : p<n) (hr : r<p) (hn : n=m*p+r) :
    0 < m+(if r=0 then 0 else 1)-1 := by
  have hm : 0 < m := by
    by_contra hm
    have hm' : m=0 := by omega
    rw [hm', Nat.zero_mul, Nat.zero_add] at hn
    omega
  by_cases hz : r=0
  · have h2 : 2 ≤ m := by
      by_contra h2
      have hm1 : m=1 := by omega
      rw [hm1, Nat.one_mul, hz, Nat.add_zero] at hn
      omega
    simp [hz]
    omega
  · simp [hz]
    omega

/- The arithmetic centralizer dimension of ν_h(q): q columns, the
first B of height A+1, the remaining q-B of height A. -/
def columnSquare (A B j : Nat) : Nat :=
  if j<B then (A+1)*(A+1) else A*A

theorem columnSquare_sum (A B q : Nat) :
    sumRows (columnSquare A B) q = q*(A*A)+(2*A+1)*min B q := by
  induction q with
  | zero => simp [sumRows]
  | succ q ih =>
    rw [sumRows, ih, columnSquare]
    by_cases h : q<B
    · have hB : q+1≤B := by omega
      rw [if_pos h, Nat.min_eq_right (Nat.le_of_lt h), Nat.min_eq_right hB]
      ring
    · have hB : B≤q := by omega
      have hB' : B≤q+1 := by omega
      rw [if_neg h, Nat.min_eq_left hB, Nat.min_eq_left hB']
      ring

theorem capped_centralizer_dimension (h q : Nat) (hq : 0<q) :
    sumRows (columnSquare (h/q) (h%q)) q =
      q*(h/q)*(h/q)+(2*(h/q)+1)*(h%q) := by
  rw [columnSquare_sum, Nat.min_eq_left (Nat.le_of_lt (Nat.mod_lt h hq)), Nat.mul_assoc]

theorem codimension_nilpotent_intersection (n c m δ : Nat) (h : 1≤m+δ) :
    ((n*n-c)+m+δ-1)-(n*n-c) = m+δ-1 := by omega

/-! Exact polynomial collision identity for the companion construction:
at a coalesced eigenvalue all row factors specialize to powers of the
same linear polynomial. The separated Jordan type is the usual CRT
statement; this lemma establishes the actual specialization, not a
hypothesis asserting the limiting partition. -/
noncomputable def collisionPolynomial {R : Type*} [CommRing R]
    (u : R) (rows : List Nat) : Polynomial R :=
  (rows.map (fun l => (Polynomial.X - Polynomial.C u)^l)).prod

theorem collisionPolynomial_eq {R : Type*} [CommRing R]
    (u : R) (rows : List Nat) :
    collisionPolynomial u rows = (Polynomial.X - Polynomial.C u)^rows.sum := by
  induction rows with
  | nil => simp [collisionPolynomial]
  | cons l ls ih =>
    change (Polynomial.X - Polynomial.C u)^l * collisionPolynomial u ls =
      (Polynomial.X - Polynomial.C u)^(l+ls.sum)
    rw [ih, pow_add]

/- The literal partition ν_h(q) with a harmless padded trailing zero. -/
def cappedRows (h q : Nat) : List Nat :=
  List.replicate (h/q) q ++ [h%q]

theorem cappedRows_sum (h q : Nat) : (cappedRows h q).sum = h := by
  simp only [cappedRows, List.sum_append, List.sum_replicate_nat,
    List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [Nat.mul_comm (h/q) q, Nat.div_add_mod]

theorem cappedRows_descending (h q : Nat) (hq : 0<q) : descending (cappedRows h q) := by
  unfold descending cappedRows
  rw [List.pairwise_append]
  refine ⟨by simp [List.pairwise_replicate], by simp, ?_⟩
  intro a ha b hb
  have ha' := (List.mem_replicate.mp ha).2
  have hb' : b=h%q := by simpa using hb
  subst a
  subst b
  exact Nat.le_of_lt (Nat.mod_lt h hq)

theorem cappedRows_prefix (h q j : Nat) (hq : 0<q) :
    rowPrefix (cappedRows h q) j = min h (j*q) := by
  let A := h/q
  let B := h%q
  have hAB : A*q+B=h := by
    dsimp [A,B]
    rw [Nat.mul_comm (h/q) q, Nat.div_add_mod]
  have hB : B<q := Nat.mod_lt h hq
  change (List.take j (List.replicate A q ++ [B])).sum = _
  by_cases hj : j≤A
  · have h' : j≤(List.replicate A q).length := by simpa using hj
    rw [List.take_append_of_le_length h', List.take_replicate,
      List.sum_replicate_nat, Nat.min_eq_left hj]
    have hmul := Nat.mul_le_mul_right q hj
    rw [Nat.min_eq_right (show j*q≤h by omega)]
  · have h' : 1≤j-A := by omega
    have h'' : [B].length≤j-A := by simpa using h'
    rw [List.take_append_eq_append_take, List.length_replicate,
      List.take_replicate, List.sum_append, List.sum_replicate_nat,
      Nat.min_eq_right (show A≤j by omega), List.take_of_length_le h'']
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
    have hmul := Nat.mul_le_mul_right q (show A+1≤j by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [Nat.min_eq_left (show h≤j*q by omega), hAB]

def rowIndicator (a j : Nat) : Nat := if j<a then 1 else 0

def columnHeight (rows : List Nat) (j : Nat) : Nat :=
  (rows.map (fun a => rowIndicator a j)).sum

theorem rowIndicator_product (a b j : Nat) :
    rowIndicator a j*rowIndicator b j = rowIndicator (min a b) j := by
  by_cases ha : j<a <;> by_cases hb : j<b <;>
    simp [rowIndicator, ha, hb, lt_min_iff]

theorem rowIndicator_sum (a H : Nat) :
    sumRows (rowIndicator a) H = min a H := by
  induction H with
  | zero => simp [sumRows]
  | succ H ih =>
    rw [sumRows, ih, rowIndicator]
    by_cases h : H<a
    · rw [if_pos h, Nat.min_eq_right (Nat.le_of_lt h),
        Nat.min_eq_right (show H+1≤a by omega)]
    · rw [if_neg h, Nat.min_eq_left (show a≤H by omega),
        Nat.min_eq_left (show a≤H+1 by omega), Nat.add_zero]

theorem sumRows_add (f g : Nat→Nat) (H : Nat) :
    sumRows (fun j => f j+g j) H = sumRows f H+sumRows g H := by
  induction H with
  | zero => rfl
  | succ H ih =>
    change sumRows (fun j => f j+g j) H+(f H+g H) = (sumRows f H+f H)+(sumRows g H+g H)
    rw [ih]
    omega

theorem sumRows_congr (f g : Nat→Nat) (H : Nat)
    (h : ∀ j<H, f j=g j) : sumRows f H = sumRows g H := by
  induction H with
  | zero => rfl
  | succ H ih =>
    change sumRows f H+f H = sumRows g H+g H
    rw [ih (fun j hj => h j (Nat.lt.step hj)), h H (by omega)]

theorem sumRows_column_mul (rows : List Nat) (f : Nat→Nat) (H : Nat) :
    sumRows (fun j => columnHeight rows j*f j) H =
      (rows.map (fun a => sumRows (fun j => rowIndicator a j*f j) H)).sum := by
  induction rows with
  | nil =>
    have hz : sumRows (fun _ => 0) H = 0 := by
      induction H with
      | zero => rfl
      | succ H hh => simp [sumRows, hh]
    simpa [columnHeight] using hz
  | cons a l ih =>
    change sumRows (fun j => (rowIndicator a j+columnHeight l j)*f j) H =
      sumRows (fun j => rowIndicator a j*f j) H+
        (l.map (fun a => sumRows (fun j => rowIndicator a j*f j) H)).sum
    simp only [Nat.add_mul, sumRows_add, ih]

theorem sumRows_mul_column (rows : List Nat) (f : Nat→Nat) (H : Nat) :
    sumRows (fun j => f j*columnHeight rows j) H =
      (rows.map (fun a => sumRows (fun j => f j*rowIndicator a j) H)).sum := by
  simpa only [Nat.mul_comm] using sumRows_column_mul rows f H

def pairMinSum (rows₁ rows₂ : List Nat) : Nat :=
  (rows₁.map (fun a => (rows₂.map (fun b => min a b)).sum)).sum

/-- Hom(J_a,J_b) has dimension min(a,b), and the sum over all chains
equals the dot product of column lengths. This is the exact counting
identity for the centralizer calculation. -/
theorem pairMinSum_eq_columns (rows₁ rows₂ : List Nat) (H : Nat)
    (h₁ : ∀ a ∈ rows₁, a≤H) :
    pairMinSum rows₁ rows₂ =
      sumRows (fun j => columnHeight rows₁ j*columnHeight rows₂ j) H := by
  rw [sumRows_column_mul]
  unfold pairMinSum
  congr 1
  apply List.map_congr_left
  intro a ha
  rw [sumRows_mul_column]
  congr 1
  apply List.map_congr_left
  intro b hb
  have hh : (fun j => rowIndicator a j*rowIndicator b j) =
      rowIndicator (min a b) := by
    funext j
    exact rowIndicator_product a b j
  rw [hh, rowIndicator_sum, Nat.min_eq_left ((Nat.min_le_left _ _).trans (h₁ a ha))]

theorem cappedRows_column (h q j : Nat) (hj : j<q) :
    columnHeight (cappedRows h q) j =
      h/q+rowIndicator (h%q) j := by
  simp [columnHeight, cappedRows, List.map_append, List.map_replicate,
    List.sum_append, rowIndicator, hj]

/-- The complete arithmetic centralizer formula for the actual partition
ν_h(q), not just the two column-length multiplicities in isolation. -/
theorem centralizer_of_cappedRows (h q : Nat) (hq : 0<q) :
    pairMinSum (cappedRows h q) (cappedRows h q) =
      q*(h/q)*(h/q)+(2*(h/q)+1)*(h%q) := by
  have hw : ∀ a ∈ cappedRows h q, a≤q := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · have hh := (List.mem_replicate.mp ha).2
      omega
    · have hh : a=h%q := by simpa using ha
      rw [hh]
      exact Nat.le_of_lt (Nat.mod_lt h hq)
  rw [pairMinSum_eq_columns _ _ q hw]
  calc
    sumRows (fun j => columnHeight (cappedRows h q) j *
      columnHeight (cappedRows h q) j) q =
        sumRows (columnSquare (h/q) (h%q)) q := by
      apply sumRows_congr
      intro j hj
      rw [cappedRows_column h q j hj, columnSquare, rowIndicator]
      by_cases hh : j<h%q <;> simp [hh]
    _ = _ := capped_centralizer_dimension h q hq

/-- A family of polynomial factors with varying eigenvalues. Specializing
the coefficient ring to one where the eigenvalues all coincide gives
exactly the power associated with the sum of row lengths. -/
noncomputable def varyingPolynomial {R : Type*} [CommRing R]
    (factors : List (R × Nat)) : Polynomial R :=
  (factors.map (fun x => (Polynomial.X - Polynomial.C x.1)^x.2)).prod

theorem varyingPolynomial_specialized
    {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (u : S) (factors : List (R × Nat))
    (h : ∀ x ∈ factors, φ x.1=u) :
    Polynomial.map φ (varyingPolynomial factors) =
      (Polynomial.X - Polynomial.C u)^((factors.map Prod.snd).sum) := by
  induction factors with
  | nil => simp [varyingPolynomial]
  | cons a l ih =>
    have ha := h a (by simp)
    have hl : ∀ x ∈ l, φ x.1=u := fun x hx => h x (by simp [hx])
    change Polynomial.map φ ((Polynomial.X - Polynomial.C a.1)^a.2 * varyingPolynomial l) =
      (Polynomial.X - Polynomial.C u)^(a.2+(l.map Prod.snd).sum)
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, ha, ih hl, pow_add]

/- If the r-block is replaced by r singletons, the small locus allows
the remainder to be at different eigenvalues. Within each eigenvalue
the maximal partition adds all d singletons in its first row. -/
def smallOrbitRow (a p d q i : Nat) : Nat :=
  a*cappedRow p q i+(if i=0 then d else 0)

theorem smallOrbit_row_prefix (a p d q j : Nat) (hj : 0<j) :
    sumRows (smallOrbitRow a p d q) j = a*min p (j*q)+d := by
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      rw [sumRows, smallOrbitRow, if_pos rfl, cappedRow]
      simp [sumRows, min_comm]
    | succ j =>
      have h' := ih (by omega)
      rw [sumRows, h', smallOrbitRow, if_neg (Nat.succ_ne_zero _),
        Nat.add_zero, capped_row_step p q (j+1), Nat.mul_add]
      omega

theorem small_min_identity (a p d x : Nat) :
    min (a*p+d) (a*x+d) = a*min p x+d := by
  by_cases h : x≤p
  · have hmul := Nat.mul_le_mul_left a h
    rw [Nat.min_eq_right h, Nat.min_eq_right (by omega)]
  · have h' : p≤x := by omega
    have hmul := Nat.mul_le_mul_left a h'
    rw [Nat.min_eq_left h', Nat.min_eq_left (by omega)]

theorem small_only_partition_iff (rows : List Nat) (a p d q : Nat)
    (hs : descending rows) (htot : rows.sum=a*p+d) :
    rankAt rows (q*a)≤d ↔
      ∀ j, rowPrefix rows j ≤ sumRows (smallOrbitRow a p d q) j := by
  constructor
  · intro h j
    by_cases hj : j=0
    · simp [hj,rowPrefix,sumRows]
    · have hj' : 0<j := by omega
      rw [smallOrbit_row_prefix _ _ _ _ _ hj', ← small_min_identity]
      have h1 := prefix_le_total rows j
      rw [htot] at h1
      have h2 := (rank_bound_iff_prefix rows (q*a) d hs).mp h j
      have ee : j*(q*a)=a*(j*q) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (j*q) a]
      rw [ee] at h2
      exact le_min h1 h2
  · intro h
    apply (rank_bound_iff_prefix rows (q*a) d hs).mpr
    intro j
    by_cases hj : j=0
    · simp [hj,rowPrefix]
    · have h' := h j
      rw [smallOrbit_row_prefix _ _ _ _ _ (by omega), ← small_min_identity] at h'
      have hh := h'.trans (Nat.min_le_right _ _)
      simpa only [← Nat.mul_assoc, Nat.mul_comm (j*q) a] using hh

theorem positive_residual_count (ds : List Nat) :
    (ds.filter (fun d => decide (0<d))).length ≤ ds.sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    by_cases hd : 0<d
    · simp [hd]
      omega
    · simp [hd]
      omega

theorem residual_concentration_r_le_one (ds : List Nat) (r : Nat)
    (hs : ds.sum=r) (hr : r≤1) :
    (ds.filter (fun d => decide (0<d))).length≤1 := by
  have h := positive_residual_count ds
  omega

theorem residual_sum (pairs : List (Nat×Nat)) (p m r : Nat)
    (ha : (pairs.map Prod.fst).sum=m)
    (hn : (pairs.map (fun x => x.1*p+x.2)).sum=m*p+r) :
    (pairs.map Prod.snd).sum=r := by
  rw [List.sum_map_add, List.sum_map_mul_right, ha] at hn
  omega

theorem sumRows_monotone (f : Nat→Nat) : Monotone (sumRows f) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [sumRows]
  omega

/-- Principal nilpotent dominance, for the exact regular partition (n)
rather than only the first-row numerical test. -/
theorem principal_dominance_iff (n p q m r : Nat) (hp : 0<p)
    (hr : r<p) (hn : n=m*p+r) :
    (∀ j, rowPrefix [n] j ≤ sumRows (orbitRow m p r q) j) ↔ min p n≤q := by
  rw [← principal_first_row_iff n p q m r hp hr hn]
  constructor
  · intro h
    simpa [rowPrefix] using h 1
  · intro h j
    by_cases hj : j=0
    · simp [hj, rowPrefix, sumRows]
    · have hmono := sumRows_monotone (orbitRow m p r q) (show 1≤j by omega)
      have h' : rowPrefix [n] j=n := by
        have H : [n].length≤j := by simpa using (show 1≤j by omega)
        simp [rowPrefix, List.take_of_length_le H]
      rw [h']
      exact h.trans hmono

/-! Rowwise addition pads by zeros. The centralizer dimension of the
coalesced partition is the sum of centralizer dimensions of its factors.
A direct argument for descending lists avoids introducing partitions
as a quotient by trailing zeros. -/
def rowAdd : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x::xs, y::ys => (x+y)::rowAdd xs ys

theorem rowAdd_sum (xs ys : List Nat) :
    (rowAdd xs ys).sum=xs.sum+ys.sum := by
  induction xs generalizing ys with
  | nil => simp [rowAdd]
  | cons x xs ih =>
    cases ys with
    | nil => simp [rowAdd]
    | cons y ys => simp [rowAdd, ih]; omega

theorem rowAdd_le (xs ys : List Nat) (A B : Nat)
    (hx : ∀ x ∈ xs,x≤A) (hy : ∀ y ∈ ys,y≤B) :
    ∀ v ∈ rowAdd xs ys,v≤A+B := by
  induction xs generalizing ys with
  | nil =>
    intro v hv
    have h := hy v (by simpa [rowAdd] using hv)
    omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      intro v hv
      have h := hx v (by simpa [rowAdd] using hv)
      omega
    | cons y ys =>
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · have h1 := hx x (by simp)
        have h2 := hy y (by simp)
        omega
      · exact ih ys (fun a ha => hx a (by simp [ha]))
          (fun b hb => hy b (by simp [hb])) v hv

theorem rowAdd_descending (xs ys : List Nat)
    (hx : descending xs) (hy : descending ys) :
    descending (rowAdd xs ys) := by
  induction xs generalizing ys with
  | nil => simpa [rowAdd] using hy
  | cons x xs ih =>
    cases ys with
    | nil => exact hx
    | cons y ys =>
      have h1 := List.pairwise_cons.mp hx
      have h2 := List.pairwise_cons.mp hy
      apply List.pairwise_cons.mpr
      exact ⟨rowAdd_le xs ys x y h1.1 h2.1, ih ys h1.2 h2.2⟩

theorem rowAdd_prefix (xs ys : List Nat) (j : Nat) :
    rowPrefix (rowAdd xs ys) j=rowPrefix xs j+rowPrefix ys j := by
  induction j generalizing xs ys with
  | zero => simp [rowPrefix]
  | succ j ih =>
    cases xs with
    | nil => simp [rowAdd,rowPrefix]
    | cons x xs =>
      cases ys with
      | nil => simp [rowAdd,rowPrefix]
      | cons y ys =>
        change x+y+rowPrefix (rowAdd xs ys) j =
          x+rowPrefix xs j+(y+rowPrefix ys j)
        rw [ih]
        omega

def centralizerLinear : List Nat → Nat
  | [] => 0
  | a::rows => a + 2*rows.sum + centralizerLinear rows

theorem pairMinSum_eq_linear (rows : List Nat) (hs : descending rows) :
    pairMinSum rows rows=centralizerLinear rows := by
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    have h := List.pairwise_cons.mp hs
    have H (b : Nat) (hb : b∈rows) : b≤a := h.1 b hb
    have h1 : (rows.map (fun b => min a b)).sum=rows.sum := by
      congr 1
      calc
        rows.map (fun b => min a b) = rows.map id := by
          apply List.map_congr_left
          intro b hb
          exact Nat.min_eq_right (H b hb)
        _ = rows := List.map_id _
    have h2 : (rows.map (fun b => min b a)).sum=rows.sum := by
      congr 1
      calc
        rows.map (fun b => min b a) = rows.map id := by
          apply List.map_congr_left
          intro b hb
          exact Nat.min_eq_left (H b hb)
        _ = rows := List.map_id _
    change (min a a+(rows.map (fun b => min a b)).sum) +
      (rows.map (fun b => min b a+(rows.map (fun c => min b c)).sum)).sum =
        a+2*rows.sum+centralizerLinear rows
    rw [Nat.min_self, h1, List.sum_map_add, h2]
    change a+rows.sum+(rows.sum+pairMinSum rows rows) = _
    rw [ih h.2]
    omega

theorem centralizerLinear_add (xs ys : List Nat) :
    centralizerLinear (rowAdd xs ys)=centralizerLinear xs+centralizerLinear ys := by
  induction xs generalizing ys with
  | nil => simp [rowAdd,centralizerLinear]
  | cons x xs ih =>
    cases ys with
    | nil => simp [rowAdd,centralizerLinear]
    | cons y ys =>
      simp only [rowAdd, centralizerLinear, rowAdd_sum, ih]
      omega

theorem pairMinSum_rowAdd (xs ys : List Nat) (hx : descending xs) (hy : descending ys) :
    pairMinSum (rowAdd xs ys) (rowAdd xs ys) =
      pairMinSum xs xs+pairMinSum ys ys := by
  rw [pairMinSum_eq_linear _ (rowAdd_descending xs ys hx hy),
    pairMinSum_eq_linear xs hx, pairMinSum_eq_linear ys hy, centralizerLinear_add]

def mergedOrbitRows (p d q : Nat) : Nat→List Nat
  | 0 => cappedRows d q
  | a+1 => rowAdd (cappedRows p q) (mergedOrbitRows p d q a)

theorem mergedOrbitRows_descending (a p d q : Nat) (hq : 0<q) :
    descending (mergedOrbitRows p d q a) := by
  induction a with
  | zero => exact cappedRows_descending d q hq
  | succ a ih => exact rowAdd_descending _ _ (cappedRows_descending p q hq) ih

theorem mergedOrbitRows_sum (a p d q : Nat) :
    (mergedOrbitRows p d q a).sum=a*p+d := by
  induction a with
  | zero => simp [mergedOrbitRows,cappedRows_sum]
  | succ a ih =>
    rw [mergedOrbitRows,rowAdd_sum,cappedRows_sum,ih,Nat.add_mul,Nat.one_mul]
    omega

theorem mergedOrbitRows_prefix (a p d q j : Nat) (hq : 0<q) :
    rowPrefix (mergedOrbitRows p d q a) j=sumRows (orbitRow a p d q) j := by
  induction a with
  | zero =>
    rw [mergedOrbitRows, cappedRows_prefix d q j hq, orbit_row_prefix]
    simp
  | succ a ih =>
    rw [mergedOrbitRows, rowAdd_prefix, cappedRows_prefix p q j hq, ih,
      orbit_row_prefix, orbit_row_prefix, Nat.add_mul, Nat.one_mul]
    omega

theorem common_zero_partition_literal_iff (rows : List Nat) (a p d q : Nat)
    (hq : 0<q) (hs : descending rows) (hd : d≤p) (htot : rows.sum=a*p+d) :
    (rankAt rows (q*a)≤d ∧ rankAt rows (q*(a+1))=0) ↔
      ∀ j, rowPrefix rows j≤rowPrefix (mergedOrbitRows p d q a) j := by
  simp only [mergedOrbitRows_prefix a p d q _ hq]
  exact common_zero_partition_iff rows a p d q hs hd htot

theorem mergedOrbitRows_centralizer (a p d q : Nat) (hq : 0<q) :
    pairMinSum (mergedOrbitRows p d q a) (mergedOrbitRows p d q a) =
      a*pairMinSum (cappedRows p q) (cappedRows p q)+
        pairMinSum (cappedRows d q) (cappedRows d q) := by
  induction a with
  | zero => simp [mergedOrbitRows]
  | succ a ih =>
    rw [mergedOrbitRows, pairMinSum_rowAdd _ _ (cappedRows_descending p q hq)
      (mergedOrbitRows_descending a p d q hq), ih, Nat.add_mul, Nat.one_mul]
    omega

/-- The nilpotent intersection has exactly the centralizer contribution
m*C_q(p)+C_q(r), proving its arithmetic codimension identity. -/
theorem mergedOrbit_centralizer_closed_formula (a p d q : Nat) (hq : 0<q) :
    pairMinSum (mergedOrbitRows p d q a) (mergedOrbitRows p d q a) =
      a*(q*(p/q)*(p/q)+(2*(p/q)+1)*(p%q))+
        (q*(d/q)*(d/q)+(2*(d/q)+1)*(d%q)) := by
  rw [mergedOrbitRows_centralizer _ _ _ _ hq,
    centralizer_of_cappedRows _ _ hq, centralizer_of_cappedRows _ _ hq]

end AVCheck.Geometry
