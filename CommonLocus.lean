import AVCheck.Geometry
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators
namespace AVCheck.CommonLocus
open AVCheck.Geometry

/-- The Jordan rows of the generalized eigenspaces of a matrix.
The labels U are the distinct eigenvalues, and each row list is the
actual partition of that primary component. -/
structure PrimaryData (U : Type*) (p : ℕ) where
  rows : U → List ℕ
  a : U → ℕ
  d : U → ℕ
  sorted : ∀ u, descending (rows u)
  size : ∀ u, (rows u).sum = a u*p+d u
  remainder : ∀ u, d u < p

variable {U : Type*} [Fintype U] [DecidableEq U] {p : ℕ}

def SmallCondition (J : PrimaryData U p) (m q : ℕ) : Prop :=
  (∑ u, J.a u)=m ∧ ∀ u, rankAt (J.rows u) (q*J.a u)≤J.d u

def HighCondition (J : PrimaryData U p) (r q : ℕ) : Prop :=
  r≤1 ∨ ∃ b, J.d b=r ∧ rankAt (J.rows b) (q*(J.a b+1))=0

/-- The closed decomposition-class condition from the primary
partitions: exactly the p-block count, one residual block, and
componentwise dominance by the induced orbit. -/
def ClosureConditions (J : PrimaryData U p) (m r q : ℕ) : Prop :=
  (∑ u, J.a u)=m ∧
  (∀ u, J.d u=0 ∨ J.d u=r) ∧
  ∀ u j, rowPrefix (J.rows u) j ≤ sumRows (orbitRow (J.a u) p (J.d u) q) j

theorem residual_sum (J : PrimaryData U p) (m r : ℕ)
    (ht : (∑ u, (J.rows u).sum)=m*p+r)
    (ha : (∑ u, J.a u)=m) :
    (∑ u, J.d u)=r := by
  simp only [J.size,Finset.sum_add_distrib,←Finset.sum_mul,ha] at ht
  omega

theorem residual_le (J : PrimaryData U p) (r : ℕ)
    (hr : (∑ u, J.d u)=r) (u : U) : J.d u≤r := by
  rw [←hr]
  exact Finset.single_le_sum (f:=J.d) (fun _ _=>Nat.zero_le _) (Finset.mem_univ u)

theorem other_residual_zero (J : PrimaryData U p) (r : ℕ)
    (hr : (∑ u, J.d u)=r) (b : U) (hb : J.d b=r) :
    ∀ u, u≠b→J.d u=0 := by
  intro u ne
  have H := Finset.sum_erase_add (s:=Finset.univ) J.d (Finset.mem_univ b)
  rw [hr,hb] at H
  have Z : ∑ u ∈ Finset.univ.erase b, J.d u=0 := by omega
  have L := Finset.single_le_sum (s:=Finset.univ.erase b) (f:=J.d)
    (fun _ _=>Nat.zero_le _) (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ u⟩)
  omega

theorem residual_exists (J : PrimaryData U p) (r : ℕ)
    (hr : (∑ u,J.d u)=r) (hpos : 0<r) (hc : ∀ u, J.d u=0∨J.d u=r) :
    ∃ u, J.d u=r := by
  by_contra h
  have H : ∀ u,J.d u=0 := by
    intro u
    rcases hc u with z|e
    · exact z
    · exact False.elim (h ⟨u,e⟩)
  rw [Finset.sum_eq_zero (fun u _=>H u)] at hr
  omega

theorem high_from_small (J : PrimaryData U p) (q : ℕ) (hq : 0<q) (u : U)
    (hd : J.d u≤1) (h : rankAt (J.rows u) (q*J.a u)≤J.d u) :
    rankAt (J.rows u) (q*(J.a u+1))=0 := by
  rw [Nat.mul_add,Nat.mul_one]
  exact rank_high_of_rank_small _ _ _ _ hq hd h

/-- Section 5's common-zero proof: the two symbol tests are exactly
the primary Jordan rank/dominance conditions for the merged blocks,
including r=0,1 where no high symbol is present. No geometry theorem is
assumed in this arithmetic implication. -/
theorem common_zero_conditions_iff (J : PrimaryData U p) (m r q : ℕ)
    (hq : 0<q) (ht : (∑ u,(J.rows u).sum)=m*p+r) :
    (SmallCondition J m q ∧ HighCondition J r q) ↔ ClosureConditions J m r q := by
  constructor
  · rintro ⟨⟨ha,hsmall⟩,H⟩
    have hd := residual_sum J m r ht ha
    have hbnds : (∀ u, J.d u=0∨J.d u=r) ∧
        (∀ u,rankAt (J.rows u) (q*(J.a u+1))=0) := by
      rcases H with hr|⟨b,hb,hB⟩
      · constructor
        · intro u
          have h := residual_le J r hd u
          omega
        · intro u
          exact high_from_small J q hq u (by have := residual_le J r hd u; omega) (hsmall u)
      · have Z := other_residual_zero J r hd b hb
        constructor
        · intro u
          by_cases E : u=b
          · subst u; exact Or.inr hb
          · exact Or.inl (Z u E)
        · intro u
          by_cases E : u=b
          · subst u; exact hB
          · exact high_from_small J q hq u (by rw [Z u E]; omega) (hsmall u)
    refine ⟨ha,hbnds.1,?_⟩
    intro u j
    exact (common_zero_partition_iff (J.rows u) (J.a u) p (J.d u) q (J.sorted u)
      (Nat.le_of_lt (J.remainder u)) (J.size u)).mp ⟨hsmall u,hbnds.2 u⟩ j
  · rintro ⟨ha,hc,H⟩
    have T (u : U) := (common_zero_partition_iff (J.rows u) (J.a u) p (J.d u) q
      (J.sorted u) (Nat.le_of_lt (J.remainder u)) (J.size u)).mpr (H u)
    refine ⟨⟨ha,fun u=>(T u).1⟩,?_⟩
    by_cases hr : r≤1
    · exact Or.inl hr
    · obtain ⟨b,hb⟩ := residual_exists J r (residual_sum J m r ht ha) (by omega) hc
      exact Or.inr ⟨b,hb,(T b).2⟩

/-- On a matrix possessing the above primary data, the algebraic part
of both symbol tests and the geometric characterization by Jordan data
can be connected without asserting any unverified source as an axiom.
The three correspondences are explicit proof arguments: small/high
symbol tests and the orbit closure via Jordan degeneration. -/
theorem common_zero_locus_transport {X : Type*} (data : X→PrimaryData U p)
    (m r q : ℕ) (hq : 0<q)
    (total : ∀ x, (∑ u,((data x).rows u).sum)=m*p+r)
    (small high closure : Set X)
    (smallRead : ∀ x,x∈small ↔ SmallCondition (data x) m q)
    (highRead : ∀ x,x∈high ↔ HighCondition (data x) r q)
    (closureRead : ∀ x,x∈closure ↔ ClosureConditions (data x) m r q) :
    small ∩ high = closure := by
  ext x
  change (x∈small ∧ x∈high) ↔ x∈closure
  rw [smallRead,highRead,closureRead]
  exact common_zero_conditions_iff (data x) m r q hq (total x)

/-- The number of distinct eigenvalues can vary with the matrix.
This dependent-index version therefore covers the entire matrix
space rather than a stratum with a fixed eigenvalue count. -/
theorem common_zero_locus_variable_spectrum {X : Type*} (V : X→Type*)
    [∀ x,Fintype (V x)] [∀ x,DecidableEq (V x)]
    (data : ∀ x,PrimaryData (V x) p) (m r q : ℕ) (hq : 0<q)
    (total : ∀ x, (∑ u,((data x).rows u).sum)=m*p+r)
    (small high closure : Set X)
    (smallRead : ∀ x,x∈small ↔ SmallCondition (data x) m q)
    (highRead : ∀ x,x∈high ↔ HighCondition (data x) r q)
    (closureRead : ∀ x,x∈closure ↔ ClosureConditions (data x) m r q) :
    small ∩ high = closure := by
  ext x
  change (x∈small ∧ x∈high) ↔ x∈closure
  rw [smallRead,highRead,closureRead]
  exact common_zero_conditions_iff (data x) m r q hq (total x)

end AVCheck.CommonLocus
