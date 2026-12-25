import AVCheck.ActualSlotLocalization
import Mathlib.LinearAlgebra.Vandermonde

namespace AVCheck.ActualSmallRank
open scoped BigOperators Matrix
open AVCheck.ActualAlternant AVCheck.ActualSlotLocalization AVCheck.Small
variable {m n : ℕ}

/-- Convert the library Vandermonde determinant formula to the exact
ordered pair product in the manuscript's ideal membership argument. -/
theorem powerMatrix_det_formula {A : Type*} [CommRing A] (q : ℕ)
    (x : Fin (q+1)→A) :
    (powerMatrix q x).det = ∏ ij ∈ orderedPairs (q+1), (x ij.2-x ij.1) := by
  change (Matrix.vandermonde x).det=_
  rw [Matrix.det_vandermonde]
  unfold orderedPairs
  rw [Finset.prod_filter,←Finset.univ_product_univ,Finset.prod_product]
  apply Finset.prod_congr rfl
  intro i hi
  rw [←Finset.prod_filter]
  apply Finset.prod_congr
  · ext j; simp
  · intro j hj; rfl

/-- Actual rank bound on an assigned tensor, from the original BGS
global intersection and the elementary block-position counts. Nonzero
evaluations of the discarded choices are sufficient; no assertion
about a localized ideal or its readout is assumed. -/
theorem actual_rank_bound_from_global_intersection {R C : Type*}
    [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
    (a q d : ℕ) (l : R→ℕ) (X : Fin m→Mat (n:=n)) (u : Fin m→ℂ)
    (hn : ∀ j,IsNilpotent (X j-algebraMap ℂ (Mat (n:=n)) (u j)))
    (v : TensorCoord ℂ m n)
    (I : Ideal (MvPolynomial (Fin m) ℂ))
    (J : C→Ideal (MvPolynomial (Fin m) ℂ))
    (good : C→Prop) [DecidablePred good]
    (chain : Fin m→R)
    (S : C→Fin a→Finset (Fin m)) (H : C→Fin a→ℕ→MvPolynomial (Fin m) ℂ)
    (e : C→R→ℕ)
    (split : ∀ c,good c→∀ i,l i=(∑ b,((S c b).filter (fun j=>chain j=i)).card)+e c i)
    (leftovers : ∀ c,good c→∑ i,e c i=d)
    (monic : ∀ c b,H c b 0=1)
    (goodRead : ∀ c,good c→(⨆ b,blockIdeal (S c b) q (H c b) MvPolynomial.X)≤J c)
    (intersection : I=⨅ c,J c)
    (kills : I≤actualAnnihilator X v)
    (discard : ∀ c,¬good c→∃ s∈J c,s.eval u≠0)
    (nonzero : slotEval X (chainDifferenceProduct chain MvPolynomial.X) *ᵥ v≠0) :
    ∑ i,(l i-q*a)≤d := by
  by_contra! h
  have membership (c : C) (hc : good c) : chainDifferenceProduct chain MvPolynomial.X∈J c := by
    obtain ⟨b,i,hbi⟩ := overfull_chain q d l (e c)
      (fun b i=>((S c b).filter (fun j=>chain j=i)).card)
      (split c hc) (leftovers c hc) (by simpa using h)
    let T := (S c b).filter (fun j=>chain j=i)
    have hmem : chainDifferenceProduct chain MvPolynomial.X∈
        blockIdeal (S c b) q (H c b) MvPolynomial.X := by
      apply global_vandermonde_mem_blockIdeal chain MvPolynomial.X q (S c b) T
        (Finset.filter_subset _ _) hbi
      · intro j hj k hk
        exact (Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk).2.symm
      · exact monic c b
      · intro sel
        exact powerMatrix_det_formula q (fun i=>MvPolynomial.X (sel i))
    exact goodRead c hc ((le_iSup (fun b=>blockIdeal (S c b) q (H c b) MvPolynomial.X) b) hmem)
  exact nonzero (actual_slot_pruned_intersection X u hn good v I J
    (chainDifferenceProduct chain MvPolynomial.X) intersection kills membership discard)

end AVCheck.ActualSmallRank
