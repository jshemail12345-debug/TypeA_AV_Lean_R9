import AVCheck.ActualPeriodSourceReduction

/-! The literal Appendix polynomial-solution space and its dimension
bound. All regular radial equations, the top contraction conditions
at every point and the Weyl label symmetry are imposed as linear
submodule conditions. A true period system supplies proportionality;
we prove finite spanning explicitly, not merely an inequality of
the default finrank of a potentially infinite module. -/
namespace AVCheck.ActualPolynomialUniquenessDimension
noncomputable section
open Set
open scoped BigOperators
open AVCheck.ActualTopSymbol AVCheck.ActualHighIdentification
open AVCheck.ActualSymmetricWeights AVCheck.ActualOccupancyCasimir
open AVCheck.ActualHighCollision AVCheck.ActualPeriodSourceReduction
set_option maxHeartbeats 150000
variable {n s : ℕ} {c : ℂ}

/-- The exact Weyl-equivariant radial polynomial submodule with values
in the actual top zero-weight contraction kernel at every point.
The occupation degree is s+1 (the paper's radial index). -/
def appendixRadialSpace (n s : ℕ) (c : ℂ) :
    Submodule ℂ (radialPolynomialSpace c (occPairMatrix (n:=n) (s:=s))) where
  carrier := {f |
    (∀ x : Fin n→ℂ, polynomialEvaluation c occPairMatrix x f∈TopCoords n s) ∧
    OccPermutationEquivariant f.val}
  zero_mem' := by
    constructor
    · intro x
      rw [map_zero]
      exact Submodule.zero_mem _
    · intro pi a x
      simp
  add_mem' := by
    intro f g hf hg
    constructor
    · intro x
      rw [map_add]
      exact Submodule.add_mem _ (hf.1 x) (hg.1 x)
    · intro pi a x
      change MvPolynomial.eval (x ∘ pi.symm) (f.val (permOcc pi a)+g.val (permOcc pi a)) =
        MvPolynomial.eval x (f.val a+g.val a)
      rw [map_add,map_add,hf.2 pi a x,hg.2 pi a x]
  smul_mem' := by
    intro lam f hf
    constructor
    · intro x
      rw [map_smul]
      exact Submodule.smul_mem _ _ (hf.1 x)
    · intro pi a x
      change MvPolynomial.eval (x ∘ pi.symm) (lam • f.val (permOcc pi a)) =
        MvPolynomial.eval x (lam • f.val a)
      simp only [MvPolynomial.smul_eq_C_mul,map_mul,MvPolynomial.eval_C]
      rw [hf.2 pi a x]

theorem appendixRadialSpace_mem (f : radialPolynomialSpace c (occPairMatrix (n:=n) (s:=s))) :
    f∈appendixRadialSpace n s c ↔
      (∀ x : Fin n→ℂ, polynomialEvaluation c occPairMatrix x f∈TopCoords n s) ∧
      OccPermutationEquivariant f.val := Iff.rfl

/-- A period system gives a common one-dimensional fixed line for
all nonzero members of the literal Appendix solution space. -/
theorem appendix_nonzero_proportional (hs : s+1≤n-1)
    (P : HighPeriodSystem n s c)
    (f g : appendixRadialSpace n s c) (hf : f≠0) (hg : g≠0) :
    ∃ lam : ℂ, lam≠0 ∧ g=lam•f := by
  have hf' : f.val≠0 := fun h => hf (Subtype.ext h)
  have hg' : g.val≠0 := fun h => hg (Subtype.ext h)
  have hTf : polynomialEvaluation c occPairMatrix P.base f.val∈TopCoords n s := f.property.1 P.base
  have hTg : polynomialEvaluation c occPairMatrix P.base g.val∈TopCoords n s := g.property.1 P.base
  obtain ⟨lam,hlam,hfg⟩ := polynomial_radial_nonzero_proportional hs c
    occPairMatrix occPairMatrix_symm P.base P.regular
    (TopCoords n s) f.val g.val hf' hg' hTf hTg P.exchange P.exchangeData
    P.rows P.rowData P.basis (P.loop f.val hTf f.property.2) (P.loop g.val hTg g.property.2)
  exact ⟨lam,hlam,Subtype.ext hfg⟩

/-- Every chosen nonzero member of the Appendix space spans the
entire literal solution space (in its own submodule type). -/
theorem appendix_span_of_nonzero (hs : s+1≤n-1)
    (P : HighPeriodSystem n s c) (f : appendixRadialSpace n s c) (hf : f≠0) :
    Submodule.span ℂ ({f}:Set (appendixRadialSpace n s c))=⊤ := by
  apply le_antisymm le_top
  intro g hg
  by_cases hz : g=0
  · rw [hz]
    exact Submodule.zero_mem _
  · obtain ⟨lam,hlam,he⟩ := appendix_nonzero_proportional hs P f g hf hz
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton f))

/-- The Appendix solution space admits a generating family of
cardinality at most one. This includes the zero-solution case, and
is genuine finite generation rather than only a finrank comparison. -/
theorem appendix_finset_spanning_le_one (hs : s+1≤n-1) (P : HighPeriodSystem n s c) :
    ∃ B : Finset (appendixRadialSpace n s c), B.card≤1 ∧
      Submodule.span ℂ (B:Set (appendixRadialSpace n s c))=⊤ := by
  classical
  by_cases h : ∃ f : appendixRadialSpace n s c, f≠0
  · obtain ⟨f,hf⟩ := h
    refine ⟨{f},by simp,?_⟩
    rw [Finset.coe_singleton]
    exact appendix_span_of_nonzero hs P f hf
  · push_neg at h
    refine ⟨∅,by simp,?_⟩
    rw [Finset.coe_empty,Submodule.span_empty]
    apply le_antisymm bot_le
    intro f hf
    rw [h f]
    exact Submodule.zero_mem _

theorem appendix_moduleFinite (hs : s+1≤n-1) (P : HighPeriodSystem n s c) :
    Module.Finite ℂ (appendixRadialSpace n s c) := by
  obtain ⟨B,hB,hspan⟩ := appendix_finset_spanning_le_one hs P
  exact Module.finite_def.mpr ⟨B,hspan⟩

/-- Exact Appendix uniqueness statement: the true space is
finite-dimensional and its dimension is at most one. -/
theorem appendix_finrank_le_one (hs : s+1≤n-1) (P : HighPeriodSystem n s c) :
    Module.finrank ℂ (appendixRadialSpace n s c)≤1 := by
  obtain ⟨B,hB,hspan⟩ := appendix_finset_spanning_le_one hs P
  have H := finrank_span_finset_le_card (R:=ℂ) B
  change Module.finrank ℂ (Submodule.span ℂ (B : Set (appendixRadialSpace n s c)))≤B.card at H
  rw [hspan,finrank_top] at H
  exact H.trans hB

/-- When a nonzero literal polynomial solution has been constructed,
the bound is sharp and any such solution is a basis vector. -/
theorem appendix_finrank_eq_one_of_nonzero (hs : s+1≤n-1)
    (P : HighPeriodSystem n s c) (f : appendixRadialSpace n s c) (hf : f≠0) :
    Module.finrank ℂ (appendixRadialSpace n s c)=1 := by
  have H := finrank_span_singleton (K:=ℂ) (v:=f) hf
  change Module.finrank ℂ (Submodule.span ℂ ({f}:Set (appendixRadialSpace n s c)))=1 at H
  rw [appendix_span_of_nonzero hs P f hf,finrank_top] at H
  exact H

/-- Application of the single constructive Appendix period-existence
source, at arbitrary positive nonintegral real coupling. The solution
space is actually finitely generated and has dimension at most one. -/
theorem appendix_uniqueness_from_periodExistence (H : PeriodExistence)
    (L s : ℕ) (hs : s+1≤L+1) (c : ℝ) (hc : 0<c)
    (hnon : ∀ z : ℤ,c≠(z:ℝ)) :
    (Module.Finite ℂ (appendixRadialSpace (L+2) s (c:ℂ))) ∧
    Module.finrank ℂ (appendixRadialSpace (L+2) s (c:ℂ))≤1 := by
  obtain ⟨P⟩ := H L s c hc hnon
  have hs' : s+1≤L+2-1 := by omega
  exact ⟨appendix_moduleFinite hs' P,appendix_finrank_le_one hs' P⟩

/-- Normalized rational coupling: the arithmetic source already
proved that 0<q/p and q/p is not an integer. -/
theorem appendix_uniqueness_normalized (H : PeriodExistence)
    (n p q s : ℕ) (hn : 2≤n) (hs : s+1≤n-1)
    (hp : 2≤p) (hq : 0<q) (hcoprime : p.Coprime q) :
    (Module.Finite ℂ (appendixRadialSpace n s ((q:ℂ)/(p:ℂ)))) ∧
      Module.finrank ℂ (appendixRadialSpace n s ((q:ℂ)/(p:ℂ)))≤1 := by
  obtain ⟨P⟩ := normalizedHighPeriod_exists H n p q s hn hp hq hcoprime
  exact ⟨appendix_moduleFinite hs P,appendix_finrank_le_one hs P⟩

/-- The manuscript's notation uses the number m of integrated
variables, while the occupancy modules use m-1 internally.
This is the actual space in the statement "1≤m<n, c positive
nonintegral". -/
abbrev polynomialUniquenessSpace (n m : ℕ) (c : ℂ) :=
  appendixRadialSpace n (m-1) c

/-- Manuscript polynomial-uniqueness theorem in precisely its
indexing range. The sole source here is the constructive period
existence theorem; finite generation is included explicitly. -/
theorem appendix_polynomial_uniqueness (H : PeriodExistence)
    (n m : ℕ) (hm : 1≤m) (hmn : m<n)
    (c : ℝ) (hc : 0<c) (hnon : ∀ z : ℤ,c≠(z:ℝ)) :
    Module.Finite ℂ (polynomialUniquenessSpace n m (c:ℂ)) ∧
    Module.finrank ℂ (polynomialUniquenessSpace n m (c:ℂ))≤1 := by
  have hn : 2≤n := by omega
  have hs : m-1+1≤n-1 := by omega
  have hP := H (n-2) (m-1) c hc hnon
  rw [show n-2+2=n by omega] at hP
  obtain ⟨P⟩ := hP
  exact ⟨appendix_moduleFinite hs P,appendix_finrank_le_one hs P⟩

end
end AVCheck.ActualPolynomialUniquenessDimension
