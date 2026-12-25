import AVCheck.ActualPolynomialUniquenessDimension

/-! Application of the exact Appendix one-dimensional solution space
to the actual high circle polynomial and source polynomial. The
Morris evaluation remains its explicitly cited nonvanishing input. -/
namespace AVCheck.ActualPolynomialUniquenessApplication
noncomputable section
open Set
open scoped BigOperators
open AVCheck.ActualTopSymbol AVCheck.ActualHighIdentification
open AVCheck.ActualSymmetricWeights AVCheck.ActualOccupancyCasimir
open AVCheck.ActualHighCollision AVCheck.ActualPolynomialUniquenessDimension
open AVCheck.ActualPeriodSourceReduction
set_option maxHeartbeats 150000
variable {n s D : ℕ} {c : ℂ}

/-- A polynomial with top-valued evaluations on regular configurations
has top-valued evaluations at every point. The cross-denominator
principal open is the same actual polynomial density already used
for the circle solution. -/
theorem polynomial_all_top_of_regular_top (f : Occ n (s+1)→MP (Fin n))
    (hreg : ∀ x : Fin n→ℂ, Function.Injective x →
      (fun a => MvPolynomial.eval x (f a))∈TopCoords n s)
    (x : Fin n→ℂ) :
    (fun a => MvPolynomial.eval x (f a))∈TopCoords n s := by
  change contraction (fun a=>MvPolynomial.eval x (f a))=0
  funext b
  let P : MP (Fin n) := ∑ i,MvPolynomial.C ((b.val i:ℂ)+1) * f (raiseOcc b i)
  have hP : P=0 := by
    apply AVCheck.ActualRestriction.polynomial_zero_of_principal_open _
      (crossDenom (id : Fin n→Fin n)) (regularDiagonal_ne_zero (Fin n))
    intro y hy
    have hinj : Function.Injective y := by
      intro i j hij
      by_contra hne
      apply hy
      rw [eval_crossDenom]
      apply Finset.prod_eq_zero (i:=(i,j))
      · simp [crossPairs,hne]
      · exact sub_eq_zero.mpr hij
    have he : contraction (fun a=>MvPolynomial.eval y (f a))=0 := hreg y hinj
    have h := congrFun he b
    simpa [P,contraction] using h
  have he := congrArg (MvPolynomial.eval x) hP
  simpa [P,contraction] using he

/-- Every actual nonzero source high symbol lies in the precise
Appendix submodule, including configurations with collisions. -/
theorem highSource_mem_appendix (p q : ℕ) (hp : 0<p) (hq : 0<q)
    (hD : (D:ℂ)=((q:ℂ)/(p:ℂ))*((n:ℂ)+s))
    (F : HighSymbolSource n s D p q) (i0 : Fin n) :
    (⟨F.covariant.diagonalPolynomial,F.radial⟩ :
      radialPolynomialSpace ((q:ℂ)/(p:ℂ)) (occPairMatrix (n:=n) (s:=s)))∈
      appendixRadialSpace n s ((q:ℂ)/(p:ℂ)) := by
  constructor
  · intro x
    exact polynomial_all_top_of_regular_top F.covariant.diagonalPolynomial
      (fun y hy => F.diagonal_top p q hp hq hD i0 y hy) x
  · exact F.covariant.diagonal_equivariant

/-- The literal circle polynomial is a nonzero member of the
Appendix solution space at the actual high generator degree. -/
theorem circle_appendix_nonzero_member (p q m r : ℕ) (hn : n=m*p+r)
    (hp : 0<p) (hq : 0<q) (hcop : p.Coprime q) (hr : 2≤r) (hrp : r<p)
    (hMorris : MorrisHigh p q m r) :
    ∃ f : appendixRadialSpace n (p-r) ((q:ℂ)/(p:ℂ)),
      f≠0 ∧ f.val.val=circleOccPolynomial p q n (p-r) ((m+1)*q) := by
  have hN : 0<n := by omega
  let i0 : Fin n := ⟨0,hN⟩
  have hDR := highDegree_relation p q m r hn hp hrp
  let g : radialPolynomialSpace ((q:ℂ)/(p:ℂ)) (occPairMatrix (n:=n) (s:=p-r)) :=
    ⟨circleOccPolynomial p q n (p-r) ((m+1)*q),circleOcc_radial p q hp hq hDR⟩
  have hmem : g∈appendixRadialSpace n (p-r) ((q:ℂ)/(p:ℂ)) := by
    constructor
    · intro x
      exact circleOcc_top p q hp hq hDR i0 x
    · change OccPermutationEquivariant (circleOccPolynomial p q n (p-r) ((m+1)*q))
      rw [←circleHighCovariant_diag n p q m r hp]
      exact (circleHighCovariant n p q m r).diagonal_equivariant
  refine ⟨⟨g,hmem⟩,?_,rfl⟩
  intro he
  exact circleOcc_nonzero p q m r hn hp hq hcop hr hrp hMorris
    (congrArg Subtype.val (congrArg Subtype.val he))

/-- Actual high-degree circle polynomial spans *all* solutions in
the Appendix space. In this range the dimension is exactly one,
not merely at most one. The two explicit sources are constructive
period existence and the cited Morris nonvanishing evaluation. -/
theorem appendix_high_circle_spans (H : PeriodExistence)
    (p q m r : ℕ) (hn : n=m*p+r)
    (hp : 0<p) (hq : 0<q) (hcop : p.Coprime q) (hr : 2≤r) (hrp : r<p) (hpn : p<n)
    (hMorris : MorrisHigh p q m r) :
    ∃ f : appendixRadialSpace n (p-r) ((q:ℂ)/(p:ℂ)),
      f≠0 ∧ f.val.val=circleOccPolynomial p q n (p-r) ((m+1)*q) ∧
      Submodule.span ℂ ({f}:Set (appendixRadialSpace n (p-r) ((q:ℂ)/(p:ℂ))))=⊤ ∧
      Module.finrank ℂ (appendixRadialSpace n (p-r) ((q:ℂ)/(p:ℂ)))=1 := by
  obtain ⟨P⟩ := normalizedHighPeriod_exists H n p q (p-r) (by omega) (by omega) hq hcop
  have hs : p-r+1≤n-1 := by omega
  obtain ⟨f,hf,hfEq⟩ := circle_appendix_nonzero_member p q m r hn hp hq hcop hr hrp hMorris
  exact ⟨f,hf,hfEq,appendix_span_of_nonzero hs P f hf,appendix_finrank_eq_one_of_nonzero hs P f hf⟩

end
end AVCheck.ActualPolynomialUniquenessApplication
