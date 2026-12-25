import AVCheck.ActualFinalAssembly
import AVCheck.ActualGeneratorPhaseChoice

/-! The last internal analytic input is a single constructive period
system theorem for positive nonintegral coupling. No per-VOA choice
of monodromy data is a source assumption in the reduced interface. -/
namespace AVCheck.ActualPeriodSourceReduction
noncomputable section
open Set Complex
open scoped BigOperators
open AVCheck.ActualFinalAssembly AVCheck.ActualHighIdentification
open AVCheck.ActualCanonicalExchangeInitial AVCheck.ActualGeneratorPhaseChoice
open AVCheck.ActualCanonicalExchangeAssembly AVCheck.ActualExchangeChambers
open AVCheck.ActualSymmetricWeights AVCheck.Uniqueness
open AVCheck.Certificate AVCheck.Levels AVCheck.Symbols
open AVCheck.ActualGroupedGeometry AVCheck.ActualSeparatedClass AVCheck.ActualMatrixCertificate
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- The statement to be supplied once by the actual Appendix
construction, for each positive nonintegral parameter. -/
def PeriodExistence : Prop :=
  ∀ (L k : ℕ) (c : ℝ),0<c → (∀ z : ℤ,c≠(z:ℝ)) →
    Nonempty (HighPeriodSystem (L+2) k (c:ℂ))

/-- Exact arithmetic for the non-admissible branch: no extra
nonintegrality premise is needed at the normalized rational level. -/
theorem normalizedCoupling_positive (p q : ℕ) (hp : 2≤p) (hq : 0<q) :
    0 < (q:ℝ)/(p:ℝ) :=
  div_pos (by exact_mod_cast hq) (by exact_mod_cast (show 0<p by omega))

theorem normalizedCoupling_nonintegral (p q : ℕ) (hp : 2≤p) (hq : 0<q)
    (hc : p.Coprime q) (z : ℤ) :
    (q:ℝ)/(p:ℝ) ≠ (z:ℝ) := by
  intro H
  have hpos := normalizedCoupling_positive p q hp hq
  have hz : 0≤z := Int.cast_nonneg.mp (H ▸ hpos.le)
  have hp0 : (p:ℝ)≠0 := by exact_mod_cast (show p≠0 by omega)
  have h := (div_eq_iff hp0).mp H
  have h' : (q:ℝ) = (z.toNat:ℝ)*(p:ℝ) := by
    have E : (z.toNat:ℝ)=(z:ℝ) := by
      rw [←Int.cast_natCast,Int.toNat_of_nonneg hz]
    rwa [E]
  have Hnat : q=z.toNat*p := by exact_mod_cast h'
  have hd : p∣q := ⟨z.toNat,by rw [Hnat,Nat.mul_comm]⟩
  have hg := hc.gcd_eq_one
  rw [Nat.gcd_eq_left hd] at hg
  omega

/-- A period system in the precise dimension of the source tensor,
obtained from the single real-coupling Appendix theorem. -/
theorem normalizedHighPeriod_exists (H : PeriodExistence)
    (n p q s : ℕ) (hn : 2≤n) (hp : 2≤p) (hq : 0<q) (hc : p.Coprime q) :
    Nonempty (HighPeriodSystem n s ((q:ℂ)/(p:ℂ))) := by
  have E := H (n-2) s ((q:ℝ)/(p:ℝ)) (normalizedCoupling_positive p q hp hq)
    (normalizedCoupling_nonintegral p q hp hq hc)
  rw [show n-2+2=n by omega,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast] at E
  exact E

/-- Construct period existence from actual generator geometry and
column comparisons. The nonsingular canonical radius configuration
is constructed internally, not assumed of the source. -/
theorem periodExistence_from_actual_columns
    (H : ∀ L k (c : ℝ),0<c → (∀ z : ℤ,c≠(z:ℝ)) →
      ∀ D : CanonicalExchangeInitial L k c,
        ∃ G : ∀ i, i+1<L+1 → CanonicalGeneratorGeometry D i,
          ∀ i (hi : i+1<L+1) pre post a d
            (hv : Valid (L+1) (k+1) (pair pre post a d)),
              pre.length=i→ColumnPhaseData D (G i hi) pre post a d hv) :
    PeriodExistence := by
  intro L k c hc hnon
  obtain ⟨D⟩ := canonicalExchangeInitial_exists L k c hc
  obtain ⟨G,hG⟩ := H L k c hc hnon D
  exact ⟨canonicalHighPeriodSystem_from_column_data hc hnon G hG⟩

section ReducedSource
variable {D M : Type} [Fintype D] [DecidableEq D] [AddCommGroup M] [Module ℂ M]
variable {n : ℕ}

/-- Only the nonzero homogeneous radial symbol, its span, and the
cited Morris evaluation remain as sources for the high generator.
The previous per-level period field is deliberately absent. -/
inductive HighGeneratorSymbolInput (e : D≃Fin n) (p m r q : ℕ)
    (π : M→ₗ[ℂ] MvPolynomial (D×D) ℂ) (T : Set M)
  | absent (hr : r≤1) (symbolSpan : Submodule.span ℂ (π '' T)=⊥)
  | present (hr : 2≤r) (F : HighSymbolSource n (p-r) ((m+1)*q) p q)
      (morris : MorrisHigh p q m r)
      (symbolSpan : Submodule.span ℂ (π '' T)=
        Submodule.span ℂ (Set.range (fun ij : Occ n (p-r+1)×Occ n (p-r+1) =>
          pullbackFin e (F.covariant.polynomial ij.1 ij.2))))

def HighGeneratorSymbolInput.toSource (H : PeriodExistence)
    (e : D≃Fin n) (p m r q : ℕ) (hp : 2≤p) (hpn : p<n) (hq : 0<q) (hc : p.Coprime q)
    (π : M→ₗ[ℂ] MvPolynomial (D×D) ℂ) (T : Set M)
    (F : HighGeneratorSymbolInput e p m r q π T) :
    HighGeneratorSource e p m r q π T := by
  classical
  cases F with
  | absent hr hs => exact .absent hr hs
  | present hr src hm hs =>
    exact .present hr src (Classical.choice (normalizedHighPeriod_exists H n p q (p-r)
      (by omega) hp hq hc)) hm hs

/-- The paper's actual matrix proof then uses no user-supplied
high-period system depending on the VOA generator. -/
theorem actual_matrixSymbolTests_from_symbolInputs (H : PeriodExistence)
    (source : NilpotentDominanceSource ℂ)
    (e : D≃Fin n) (p m r q : ℕ) (hp : 2≤p) (hq : 0<q) (hc : p.Coprime q)
    (hr : r<p) (hpn : p<n) (hn : n=m*p+r)
    (π : M→ₗ[ℂ] MvPolynomial (D×D) ℂ) (S T : Set M)
    (small : SmallSymbolSource e p m q π S) (high : HighGeneratorSymbolInput e p m r q π T) :
    MatrixSymbolTests p m r q π S T :=
  actual_matrixSymbolTests source e p m r q (by omega) hq hc hr hpn hn π S T small
    (HighGeneratorSymbolInput.toSource H e p m r q hp hpn hq hc π T high)

end ReducedSource

/-- VOA/source hypotheses only, with the high monodromy system
removed. Other geometry and level source interfaces retain their
precise meaning from the earlier whole-level certificate. -/
structure NonAdmissibleSymbolInput (n p q : ℕ) (AV : Set (Matrix (Fin n) (Fin n) ℂ)) where
  States : Type
  [group : AddCommGroup States]
  [module : Module ℂ States]
  currentIndex : Type
  action : ℕ→currentIndex→States→ₗ[ℂ] States
  projection : States→ₗ[ℂ] MvPolynomial (Fin n×Fin n) ℂ
  maximalIdeal : Submodule ℂ States
  smallSeeds : Set States
  highSeeds : Set States
  jin : maximalIdeal=negativeGenerated action (smallSeeds∪highSeeds)
  pbw : TraceZeroCurrentSource currentIndex action projection
  associatedVariety : AV=projectedStateVariety projection maximalIdeal
  small : SmallSymbolSource (Equiv.refl (Fin n)) p (n/p) q projection smallSeeds
  high : HighGeneratorSymbolInput (Equiv.refl (Fin n)) p (n/p) (n%p) q projection highSeeds
  normalForm : JordanNormalFormSource (Fin n) p

def NonAdmissibleSymbolInput.toSource (H : PeriodExistence)
    (n p q : ℕ) (hp : 2≤p) (hpn : p<n) (hq : 0<q) (hc : p.Coprime q)
    (AV : Set (Matrix (Fin n) (Fin n) ℂ)) (d : NonAdmissibleSymbolInput n p q AV) :
    NonAdmissibleActualSource n p q AV := by
  letI := d.group
  letI := d.module
  exact { States := d.States
          group := d.group
          module := d.module
          currentIndex := d.currentIndex
          action := d.action
          projection := d.projection
          maximalIdeal := d.maximalIdeal
          smallSeeds := d.smallSeeds
          highSeeds := d.highSeeds
          jin := d.jin
          pbw := d.pbw
          associatedVariety := d.associatedVariety
          small := d.small
          high := HighGeneratorSymbolInput.toSource H _ p (n/p) (n%p) q hp hpn hq hc _ _ d.high
          normalForm := d.normalForm }

theorem normalized_nonadmissible_from_symbolInput (H : PeriodExistence)
    (source : NilpotentDominanceSource ℂ) (n p q : ℕ)
    (hp : 2≤p) (hpn : p<n) (hq : 0<q) (hc : p.Coprime q)
    (AV : Set (Matrix (Fin n) (Fin n) ℂ)) (d : NonAdmissibleSymbolInput n p q AV) :
    AV=nonAdmissibleOrbit n p q :=
  normalized_nonadmissible_actual source n p q hp hpn hq hc AV (NonAdmissibleSymbolInput.toSource H n p q hp hpn hq hc AV d)

theorem all_levels_from_symbolInputs (H : PeriodExistence)
    (n : ℕ) (AV : ℂ→Set (Matrix (Fin n) (Fin n) ℂ))
    (source : NilpotentDominanceSource ℂ) (NF : NilpotentJordanSource n)
    (known : KnownActualLevelSource n AV)
    (nonadm : ∀ z p q,2≤p→p<n→NormalizedShift z p q→NonAdmissibleSymbolInput n p q (AV z))
    (z : ℂ) :
    AV z=branchPrediction traceZeroMatrices (nilpotentCone n) (admissibleOrbit n)
      (nonAdmissibleOrbit n) (branchOf n z) := by
  apply actual_all_levels n AV source NF known _ z
  intro x p q hp hpn hx
  exact NonAdmissibleSymbolInput.toSource H n p q hp hpn hx.1 hx.2.1 (AV x) (nonadm x p q hp hpn hx)

end
end AVCheck.ActualPeriodSourceReduction
