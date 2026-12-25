import AVCheck.ActualGeneratorColumnComplete
import AVCheck.ActualPeriodSourceReduction
import AVCheck.ActualPolynomialUniquenessDimension
import AVCheck.ActualAllLevelDS
import AVCheck.ActualSYZPartition

/-! Final connection of the actual Appendix construction to the
main theorem. The period system is now a theorem, not a source
parameter. The remaining inputs are explicit representation/VOA
and cited standard geometric and analytic source interfaces. -/
namespace AVCheck.ActualMainKernelCertificate
noncomputable section
open Set Complex
open scoped BigOperators
open AVCheck.ActualGeneratorColumnComplete AVCheck.ActualCanonicalExchangeInitial
open AVCheck.ActualPeriodSourceReduction AVCheck.ActualPolynomialUniquenessDimension
open AVCheck.ActualHighIdentification AVCheck.ActualFinalAssembly
open AVCheck.ActualAllLevelDS AVCheck.ActualSYZPartition
open AVCheck.ActualMatrixCertificate AVCheck.ActualSeparatedClass AVCheck.ActualGroupedGeometry
open AVCheck.ActualDegeneration
open AVCheck.ActualSymmetricWeights AVCheck.Uniqueness
open AVCheck.Geometry AVCheck.Levels AVCheck.Certificate
set_option maxHeartbeats 500000

/-- The internal Appendix period existence theorem: at every positive
noninteger parameter, there are actual canonical radii and the
complete joined adjacent contour motions. No exchange or period
system is a hypothesis of this theorem. -/
theorem actualPeriodExistence : PeriodExistence := by
  intro L k c hc hnon
  obtain ⟨D⟩ := canonicalExchangeInitial_exists L k c hc
  exact ⟨actualHighPeriodSystem D hc hnon⟩

/-- The precise Appendix uniqueness theorem in the manuscript's
indexing: the equivariant top-valued radial polynomial space is
finite and has complex dimension at most one. -/
theorem polynomial_uniqueness (n m : ℕ) (hm : 1≤m) (hmn : m<n)
    (c : ℝ) (hc : 0<c) (hnon : ∀ z : ℤ,c≠(z:ℝ)) :
    Module.Finite ℂ (polynomialUniquenessSpace n m (c:ℂ)) ∧
    Module.finrank ℂ (polynomialUniquenessSpace n m (c:ℂ))≤1 :=
  appendix_polynomial_uniqueness actualPeriodExistence n m hm hmn c hc hnon

/-- Actual high symbol identification at the literature Morris
evaluation. The needed internal polynomial uniqueness and actual
period geometry no longer occur in the premises. -/
theorem actual_high_symbol_identification (n p q m r : ℕ) (hn : n=m*p+r)
    (hp : 0<p) (hq : 0<q) (hc : p.Coprime q) (hr : 2≤r) (hrp : r<p) (hpn : p<n)
    (F : HighSymbolSource n (p-r) ((m+1)*q) p q)
    (hMorris : MorrisHigh p q m r) :
    ∃ lam : ℂ,lam≠0 ∧ ∀ T,F.covariant.value T=
      lam•(circleHighCovariant n p q m r).value T := by
  obtain ⟨P⟩ := normalizedHighPeriod_exists actualPeriodExistence n p q (p-r)
    (by omega) (by omega) hq hc
  exact highSymbol_identify p q m r hn hp hq hc hr hrp hpn F P hMorris

/-- The actual normalized non-admissible branch, without any
hypothesis of a high-period system or the Appendix conclusion. -/
theorem nonadmissible_associated_variety (source : NilpotentDominanceSource ℂ)
    (n p q : ℕ) (hp : 2≤p) (hpn : p<n) (hq : 0<q) (hc : p.Coprime q)
    (AV : Set (Matrix (Fin n) (Fin n) ℂ)) (d : NonAdmissibleSymbolInput n p q AV) :
    AV=nonAdmissibleOrbit n p q :=
  normalized_nonadmissible_from_symbolInput actualPeriodExistence source n p q hp hpn hq hc AV d

/-- Main all-complex-level classification of the manuscript, in a
source interface with the explicit VOA/representation identities
and cited facts but no remaining internal period-system assumption. -/
theorem main_all_levels (n : ℕ) (AV : ℂ→Set (Matrix (Fin n) (Fin n) ℂ))
    (source : NilpotentDominanceSource ℂ) (NF : NilpotentJordanSource n)
    (known : KnownActualLevelSource n AV)
    (nonadm : ∀ z p q,2≤p→p<n→NormalizedShift z p q→NonAdmissibleSymbolInput n p q (AV z))
    (z : ℂ) :
    AV z=branchPrediction traceZeroMatrices (nilpotentCone n) (admissibleOrbit n)
      (nonAdmissibleOrbit n) (branchOf n z) :=
  all_levels_from_symbolInputs actualPeriodExistence n AV source NF known nonadm z

/-- Exact nilpotent intersection for the new branch. -/
theorem nonadmissible_nilpotent_intersection
    (source : NilpotentDominanceSource ℂ) (n p q : ℕ)
    (NF : NilpotentJordanSource n) (hp : 2≤p) (hpn : p<n) (hq : 0<q) (hc : p.Coprime q)
    (AV : Set (Matrix (Fin n) (Fin n) ℂ)) (d : NonAdmissibleSymbolInput n p q AV)
    (ht : (mergedOrbitRows p (n%p) q (n/p)).sum=n) :
    AV∩nilpotentCone n=polynomialClosure (matrixOrbit
      (partitionJordanOn (mergedOrbitRows p (n%p) q (n/p)) n ht (0:ℂ))) :=
  normalized_nilpotentIntersection source n p q NF hp hpn hq hc AV
    (NonAdmissibleSymbolInput.toSource actualPeriodExistence n p q hp hpn hq hc AV d) ht

/-- The positive rational DS theorem, with the genuine Appendix proved
and the standard external Arakawa nonvanishing identification explicit. -/
theorem all_rational_ds_nonzero (source : NilpotentDominanceSource ℂ) (n : ℕ) (hn : 2≤n)
    (AV : ℂ→Set (Matrix (Fin n) (Fin n) ℂ)) (known : KnownActualLevelSource n AV)
    (nonadm : ∀ z p q,2≤p→p<n→NormalizedShift z p q→NonAdmissibleSymbolInput n p q (AV z))
    (z : ℂ) (p q : ℕ) (hp : 0<p) (hshift : NormalizedShift z p q)
    (rows : List ℕ) (hs : descending rows) (ht : rows.sum=n)
    (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A∈matrixOrbit (partitionJordanOn rows n ht (0:ℂ)))
    (DSnonzero : Prop) (arakawa : DSnonzero ↔ A∈AV z) :
    DSnonzero ↔ ∀ j,rowPrefix rows j≤rowPrefix (mergedOrbitRows p (n%p) q (n/p)) j :=
  rational_ds_nonzero_iff actualPeriodExistence source n hn AV known nonadm z p q hp hshift
    rows hs ht A hA DSnonzero arakawa

/-- The precise principal reduction threshold at every normalized
positive rational shifted level. -/
theorem all_rational_principal_ds_nonzero
    (source : NilpotentDominanceSource ℂ) (n : ℕ) (hn : 2≤n)
    (AV : ℂ→Set (Matrix (Fin n) (Fin n) ℂ)) (known : KnownActualLevelSource n AV)
    (nonadm : ∀ z p q,2≤p→p<n→NormalizedShift z p q→NonAdmissibleSymbolInput n p q (AV z))
    (z : ℂ) (p q : ℕ) (hp : 0<p) (hshift : NormalizedShift z p q)
    (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A∈matrixOrbit (partitionJordanOn [n] n (by simp) (0:ℂ)))
    (DSnonzero : Prop) (arakawa : DSnonzero ↔ A∈AV z) :
    DSnonzero ↔ min p n≤q :=
  rational_principal_ds_iff actualPeriodExistence source n hn AV known nonadm z p q hp hshift
    A hA DSnonzero arakawa

end
end AVCheck.ActualMainKernelCertificate
