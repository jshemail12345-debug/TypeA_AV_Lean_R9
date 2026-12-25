import AVCheck.CommonLocus
import AVCheck.Jordan
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

namespace AVCheck.Levels
open AVCheck.Geometry
open AVCheck.CommonLocus

/-- All rational shifted levels in the manuscript use positive
denominator and coprime numerator/denominator. -/
def NormalizedShift (z : ℂ) (p q : ℕ) : Prop :=
  0<q ∧ p.Coprime q ∧ z=(p:ℂ)/(q:ℂ)

def NonnegativeRationalShift (z : ℂ) : Prop :=
  ∃ p q : ℕ, 0<q ∧ z=(p:ℂ)/(q:ℂ)

theorem normalize_shift (z : ℂ) (h : NonnegativeRationalShift z) :
    ∃ p q : ℕ,NormalizedShift z p q := by
  obtain ⟨p,q,hq,E⟩ := h
  let d := p.gcd q
  have hd : 0<d := Nat.gcd_pos_of_pos_right p hq
  have dp : d∣p := Nat.gcd_dvd_left p q
  have dq : d∣q := Nat.gcd_dvd_right p q
  have Q : 0<q/d := Nat.div_pos (Nat.le_of_dvd hq dq) hd
  have C : (p/d).Coprime (q/d) := Nat.coprime_div_gcd_div_gcd hd
  refine ⟨p/d,q/d,Q,C,?_⟩
  have Ep : p/d*d=p := Nat.div_mul_cancel dp
  have Eq : q/d*d=q := Nat.div_mul_cancel dq
  have nz : (d:ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have nzq : (q/d:ℕ)≠0 := Nat.ne_of_gt Q
  calc
    z = (p:ℂ)/(q:ℂ) := E
    _ = ((p/d:ℕ):ℂ)*(d:ℂ)/(((q/d:ℕ):ℂ)*(d:ℂ)) := by
      have P : ((p/d:ℕ):ℂ)*(d:ℂ)=(p:ℂ) := by exact_mod_cast Ep
      have Q : ((q/d:ℕ):ℂ)*(d:ℂ)=(q:ℂ) := by exact_mod_cast Eq
      rw [P,Q]
    _ = _ := mul_div_mul_right _ _ nz

theorem normalized_zero_numerator (z : ℂ) (p q : ℕ) (H : NormalizedShift z p q) :
    z=0 ↔ p=0 := by
  rcases H with ⟨hq,hcop,E⟩
  rw [E]
  have nz : (q:ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  simp [div_eq_zero_iff,nz]

/-- Exhaustiveness of the five branches at an actual complex shifted
level. The rational branch is normalized rather than postulated. -/
inductive Branch (n : ℕ) (z : ℂ) : Type
  | generic : ¬NonnegativeRationalShift z → Branch n z
  | critical : z=0 → Branch n z
  | numeratorOne : (q : ℕ) → NormalizedShift z 1 q → Branch n z
  | admissible : (p q : ℕ) → n≤p → NormalizedShift z p q → Branch n z
  | nonAdmissible : (p q : ℕ) → 2≤p → p<n → NormalizedShift z p q → Branch n z

noncomputable def branchOf (n : ℕ) (z : ℂ) : Branch n z := by
  classical
  by_cases h : NonnegativeRationalShift z
  · have ex : ∃ pair : ℕ×ℕ,NormalizedShift z pair.1 pair.2 := by
      obtain ⟨p,q,H⟩ := normalize_shift z h
      exact ⟨(p,q),H⟩
    let pq := Classical.choose ex
    have H : NormalizedShift z pq.1 pq.2 := Classical.choose_spec ex
    by_cases h0 : pq.1=0
    · exact .critical ((normalized_zero_numerator z _ _ H).mpr h0)
    by_cases h1 : pq.1=1
    · exact .numeratorOne pq.2 (h1 ▸ H)
    by_cases hp : n≤pq.1
    · exact .admissible pq.1 pq.2 hp H
    · exact .nonAdmissible pq.1 pq.2 (by omega) (by omega) H
  · exact .generic h

/-- For an actual decreasing finite Jordan partition of total n,
the admissible nilpotent-power test is equivalent to the row
dominance inequalities for ν_n(q). -/
theorem admissible_rank_iff (rows : List ℕ) (n q : ℕ)
    (hs : descending rows) (hn : rows.sum=n) :
    rankAt rows q=0 ↔ ∀ j,rowPrefix rows j≤min n (j*q) := by
  constructor
  · intro h j
    have H := prefix_le_rank rows q j
    rw [h,Nat.add_zero] at H
    have T := prefix_le_total rows j
    rw [hn] at T
    exact le_min T H
  · intro h
    have H : rankAt rows q≤0 := (rank_bound_iff_prefix rows q 0 hs).mpr (fun j=>by
      simpa using (h j).trans (Nat.min_le_right _ _))
    omega

theorem row_formula_numerator_one (n q j : ℕ) (hq : 0<q) (hj : 0<j) :
    sumRows (orbitRow (n/1) 1 (n%1) q) j=n := by
  rw [orbit_row_prefix]
  have H : 1≤j*q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  simp [Nat.mod_one,Nat.min_eq_left H]

theorem row_formula_admissible (n p q j : ℕ) (hnp : n≤p) (hp : 0<p) :
    sumRows (orbitRow (n/p) p (n%p) q) j=min n (j*q) := by
  rw [orbit_row_prefix]
  by_cases eq : n=p
  · subst p
    simp [Nat.div_self hp,Nat.mod_self]
  · have lt : n<p := by omega
    simp [Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt]

end AVCheck.Levels
