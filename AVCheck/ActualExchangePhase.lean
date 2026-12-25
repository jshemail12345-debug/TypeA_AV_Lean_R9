import AVCheck.ActualExchangeLimit
import AVCheck.ActualEpsilonMotion
import AVCheck.ActualPeriodBasisBridge

/-!
# Actual branch factors in a relabelled exchange chamber

The branch factors are the genuine puncture and unordered pair arguments.
A permutation of the variable coordinates permutes their factor indices;
the only signs are the explicitly reversed pair orientations. This
gives a row-independent limiting phase on the entire chamber, including
all exterior variables.
-/
noncomputable section
open Set Filter MeasureTheory Metric Complex
open scoped Topology BigOperators Real
namespace AVCheck.ActualExchangePhase
open AVCheck.ActualExchangeChambers AVCheck.ActualExchangeLimit AVCheck.ActualContourTransport
open AVCheck.ActualMovingContour AVCheck.ActualPeriods AVCheck.ActualPeriodBasis
open AVCheck.ActualPeriodBasisBridge AVCheck.ActualPeriodDilation AVCheck.ActualPeriodIndependence
open TypeAAV.ActualRadial
set_option maxHeartbeats 1000000

section FactorPermutation
variable {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]

/-- Ordered representative of every unordered pair, for a literal
numbering of all integration variables including exterior variables. -/
def orderedPairsBy (key : A → ℕ) : Finset (A×A) :=
  Finset.univ.filter (fun p=>key p.1<key p.2)

theorem orderedPairsBy_iff (key : A → ℕ) (p : A×A) :
    p∈orderedPairsBy key ↔ key p.1<key p.2 := by simp [orderedPairsBy]

/-- Canonically orient the image pair after a permutation of variables. -/
def pairImage (key : A → ℕ) (hkey : Function.Injective key) (τ : Equiv.Perm A)
    (p : {p : A×A // p∈orderedPairsBy key}) : {p : A×A // p∈orderedPairsBy key} := by
  have hp := (orderedPairsBy_iff key p.val).mp p.property
  by_cases h : key (τ p.val.1)<key (τ p.val.2)
  · exact ⟨(τ p.val.1,τ p.val.2),(orderedPairsBy_iff key _).mpr h⟩
  · have hne : key (τ p.val.1) ≠ key (τ p.val.2) :=
      fun h' => hp.ne (congrArg key (τ.injective (hkey h')))
    exact ⟨(τ p.val.2,τ p.val.1),(orderedPairsBy_iff key _).mpr
      (lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hne))⟩

theorem pairImage_pos (key : A → ℕ) (hkey : Function.Injective key) (τ : Equiv.Perm A)
    (p : {p : A×A // p∈orderedPairsBy key}) (h : key (τ p.val.1)<key (τ p.val.2)) :
    (pairImage key hkey τ p).val = (τ p.val.1,τ p.val.2) := by
  simp [pairImage,h]

theorem pairImage_neg (key : A → ℕ) (hkey : Function.Injective key) (τ : Equiv.Perm A)
    (p : {p : A×A // p∈orderedPairsBy key}) (h : ¬key (τ p.val.1)<key (τ p.val.2)) :
    (pairImage key hkey τ p).val = (τ p.val.2,τ p.val.1) := by
  simp [pairImage,h]

theorem pairImage_symm (key : A → ℕ) (hkey : Function.Injective key) (τ : Equiv.Perm A)
    (p : {p : A×A // p∈orderedPairsBy key}) :
    pairImage key hkey τ.symm (pairImage key hkey τ p) = p := by
  apply Subtype.ext
  have hp := (orderedPairsBy_iff key p.val).mp p.property
  by_cases h : key (τ p.val.1)<key (τ p.val.2)
  · have H := pairImage_pos key hkey τ p h
    rw [pairImage_pos key hkey τ.symm _ (by simpa [H] using hp)]
    simp [H]
  · have H := pairImage_neg key hkey τ p h
    rw [pairImage_neg key hkey τ.symm _ (by simpa [H] using not_lt_of_gt hp)]
    simp [H]

def pairPerm (key : A → ℕ) (hkey : Function.Injective key) (τ : Equiv.Perm A) :
    Equiv.Perm {p : A×A // p∈orderedPairsBy key} :=
  ⟨pairImage key hkey τ,pairImage key hkey τ.symm,pairImage_symm key hkey τ,
    by intro p; simpa using pairImage_symm key hkey τ.symm p⟩

/-- Actual permutation of all puncture and pair-log factors. -/
def factorPerm (key : A → ℕ) (hkey : Function.Injective key) (τ : Equiv.Perm A) :
    Equiv.Perm (PeriodFactors (I:=I) (orderedPairsBy key)) :=
  Equiv.sumCongr (Equiv.prodCongr τ (Equiv.refl I)) (pairPerm key hkey τ)

/-- The precise pair-sign correction for the sorted representative after
relabeling. Puncture arguments never acquire this sign. -/
def factorFlip (key : A → ℕ) (τ : Equiv.Perm A) :
    PeriodFactors (I:=I) (orderedPairsBy key) → Bool
  | Sum.inl _ => false
  | Sum.inr p => decide (¬key (τ p.val.1)<key (τ p.val.2))

theorem factorPerm_preserves_powers (key : A → ℕ) (hkey : Function.Injective key)
    (τ : Equiv.Perm A) (c : ℝ) (f : PeriodFactors (I:=I) (orderedPairsBy key)) :
    actualFactorPowers (orderedPairsBy key) c (factorPerm key hkey τ f) =
       actualFactorPowers (orderedPairsBy key) c f := by
  cases f <;> rfl

/-- Genuine difference of a puncture/ordered-pair factor. We use the
canonical convention y_j-y_i on ordered pairs i<j, matching R5. -/
def factorArgument (key : A → ℕ) (x : I → ℂ) (y : A → ℂ) :
    PeriodFactors (I:=I) (orderedPairsBy key) → ℂ
  | Sum.inl p => y p.1-x p.2
  | Sum.inr p => y p.val.2-y p.val.1

theorem factorArgument_relabel (key : A → ℕ) (hkey : Function.Injective key)
    (τ : Equiv.Perm A) (x : I → ℂ) (y z : A → ℂ)
    (hy : ∀ i,z (τ i)=y i) (f : PeriodFactors (I:=I) (orderedPairsBy key)) :
    factorArgument key x y f =
      (if factorFlip (I:=I) key τ f then -1 else 1) *
        factorArgument key x z (factorPerm key hkey τ f) := by
  rcases f with p|p
  · simp [factorArgument,factorFlip,factorPerm,hy]
  · by_cases h : key (τ p.val.1)<key (τ p.val.2)
    · have E := pairImage_pos key hkey τ p h
      simp [factorArgument,factorFlip,factorPerm,pairPerm,E,h,hy]
    · have E := pairImage_neg key hkey τ p h
      simp [factorArgument,factorFlip,factorPerm,pairPerm,E,h,hy]

/-- Opposite pair convention, used by the R6 whole-kernel majorant.
Changing conventions only toggles the pair sign. -/
def factorArgumentOpp (key : A → ℕ) (x : I → ℂ) (y : A → ℂ) :
    PeriodFactors (I:=I) (orderedPairsBy key) → ℂ
  | Sum.inl p => y p.1-x p.2
  | Sum.inr p => y p.val.1-y p.val.2

def factorFlipOpp (key : A → ℕ) (τ : Equiv.Perm A) :
    PeriodFactors (I:=I) (orderedPairsBy key) → Bool
  | Sum.inl _ => false
  | Sum.inr p => !(factorFlip (I:=I) key τ (Sum.inr p))

theorem factorArgumentOpp_relabel (key : A → ℕ) (hkey : Function.Injective key)
    (τ : Equiv.Perm A) (x : I → ℂ) (y z : A → ℂ)
    (hy : ∀ i,z (τ i)=y i) (f : PeriodFactors (I:=I) (orderedPairsBy key)) :
    factorArgumentOpp key x y f =
      (if factorFlipOpp (I:=I) key τ f then -1 else 1) *
        factorArgument key x z (factorPerm key hkey τ f) := by
  rcases f with p|p
  · simp [factorArgumentOpp,factorArgument,factorFlipOpp,factorPerm,hy]
  · by_cases h : key (τ p.val.1)<key (τ p.val.2)
    · have E := pairImage_pos key hkey τ p h
      simp [factorArgumentOpp,factorArgument,factorFlipOpp,factorFlip,factorPerm,pairPerm,E,h,hy]
    · have E := pairImage_neg key hkey τ p h
      simp [factorArgumentOpp,factorArgument,factorFlipOpp,factorFlip,factorPerm,pairPerm,E,h,hy]

/-- The actual relabelled logarithm family has exactly the signed
exponentiation relation used for sample phases, including every
exterior pair. -/
theorem actualLogs_signed_relabel (key : A → ℕ) (hkey : Function.Injective key)
    (τ : Equiv.Perm A) (x : I → ℂ) (y z : A → ℂ) (hy : ∀ i,z (τ i)=y i)
    (L M : PeriodFactors (I:=I) (orderedPairsBy key) → ℂ)
    (hL : ∀ f,Complex.exp (L f)=factorArgument key x y f)
    (hM : ∀ f,Complex.exp (M f)=factorArgument key x z f) :
    ∀ f, Complex.exp (L f) = (if factorFlip (I:=I) key τ f then -1 else 1) *
      Complex.exp (M (factorPerm key hkey τ f)) := by
  intro f
  rw [hL,hM,factorArgument_relabel key hkey τ x y z hy f]

theorem actualLogsOpp_signed_relabel (key : A → ℕ) (hkey : Function.Injective key)
    (τ : Equiv.Perm A) (x : I → ℂ) (y z : A → ℂ) (hy : ∀ i,z (τ i)=y i)
    (L M : PeriodFactors (I:=I) (orderedPairsBy key) → ℂ)
    (hL : ∀ f,Complex.exp (L f)=factorArgumentOpp key x y f)
    (hM : ∀ f,Complex.exp (M f)=factorArgument key x z f) :
    ∀ f, Complex.exp (L f) = (if factorFlipOpp (I:=I) key τ f then -1 else 1) *
      Complex.exp (M (factorPerm key hkey τ f)) := by
  intro f
  rw [hL,hM,factorArgumentOpp_relabel key hkey τ x y z hy f]

end FactorPermutation


section FullChamber
variable {d j b : ℕ} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def targetInterior (d j b : ℕ) : Set (Chart d j b) :=
  {t | (∀ i,t i∈Ioo (0:ℝ) 1) ∧ t∈targetRegion d j b}

def fullChamber (ch : ChamberIndex d j) (S : Set E) : Set (Chart d j b × E) :=
  chamberInterior (b:=b) ch.2 ×ˢ S

def fullTarget (d j b : ℕ) (S : Set E) : Set (Chart d j b × E) :=
  targetInterior d j b ×ˢ S

def sortPair (ch : ChamberIndex d j) (t : Chart d j b × E) : Chart d j b × E :=
  (sortMap ch.2 t.1,t.2)

theorem fullChamber_convex (ch : ChamberIndex d j) {S : Set E} (hS : Convex ℝ S) :
    Convex ℝ (fullChamber (b:=b) ch S) :=
  (chamberInterior_convex ch.2).prod hS

theorem sortPair_continuous (ch : ChamberIndex d j) :
    Continuous (sortPair (b:=b) (E:=E) ch) := by
  unfold sortPair
  apply Continuous.prodMk _ continuous_snd
  apply continuous_pi
  intro i
  simp only [sortMap_apply]
  exact (continuous_apply _).comp continuous_fst

theorem sortPair_mapsTo_fullTarget (ch : ChamberIndex d j) (S : Set E) :
    MapsTo (sortPair (b:=b) ch) (fullChamber ch S) (fullTarget d j b S) := by
  intro t ht
  refine ⟨⟨?_,?_⟩,ht.2⟩
  · intro i
    simpa [sortPair,sortMap_apply] using ht.1.1 (shuffleEquiv ch.2 i)
  · change sortMap ch.2 t.1 ∈ targetRegion d j b
    rw [←Set.mem_preimage,sortMap_preimage_target]
    exact ht.1.2

def fullSample (ch : ChamberIndex d j) (e0 : E) : Chart d j b × E :=
  (chamberPoint ch.2,e0)

theorem fullSample_mem (ch : ChamberIndex d j) {S : Set E} {e0 : E} (he : e0∈S) :
    fullSample (b:=b) ch e0∈fullChamber ch S := ⟨chamberPoint_mem ch.2,he⟩

variable {J : Type*} [Fintype J]

/-- A constant phase evaluated at an actual interior point of the
complete product of adjacent and exterior chambers. -/
def fullSamplePhase (powers : J→ℝ) (ch : ChamberIndex d j) (e0 : E)
    (L M : (Chart d j b × E)→J→ℂ) : ℂ :=
  branchPhase powers (L (fullSample ch e0)) (M (fullSample ch e0))

theorem fullSamplePhase_ne_zero (powers : J→ℝ) (ch : ChamberIndex d j) (e0 : E)
    (L M : (Chart d j b × E)→J→ℂ) :
    fullSamplePhase powers ch e0 L M≠0 := branchPhase_ne_zero _ _ _

theorem fullSamplePhase_const (powers : J→ℝ) (flip : J→Bool)
    (ch : ChamberIndex d j) {S : Set E} (hS : Convex ℝ S) {e0 : E} (he0 : e0∈S)
    (L M : (Chart d j b × E)→J→ℂ)
    (hL : ∀ f,ContinuousOn (fun t=>L t f) (fullChamber ch S))
    (hM : ∀ f,ContinuousOn (fun t=>M t f) (fullChamber ch S))
    (hexp : ∀ t∈fullChamber ch S,∀ f,Complex.exp (L t f) =
      (if flip f then -1 else 1)*Complex.exp (M t f))
    {t : Chart d j b × E} (ht : t∈fullChamber ch S) :
    branchPhase powers (L t) (M t) = fullSamplePhase powers ch e0 L M :=
  branchPhase_const (fullChamber_convex ch hS) powers flip
    (fun f t=>L t f) (fun f t=>M t f) hL hM (fun f t ht=>hexp t ht f) ht (fullSample_mem ch he0)

theorem fullSamplePhase_norm_one (powers : J→ℝ) (flip : J→Bool)
    (ch : ChamberIndex d j) {S : Set E} {e0 : E} (he0 : e0∈S)
    (L M : (Chart d j b × E)→J→ℂ)
    (hexp : ∀ t∈fullChamber ch S,∀ f,Complex.exp (L t f) =
      (if flip f then -1 else 1)*Complex.exp (M t f)) :
    ‖fullSamplePhase powers ch e0 L M‖=1 :=
  branchPhase_norm powers flip _ _ (hexp _ (fullSample_mem ch he0))

end FullChamber

section ActualFullChamber
variable {d j b : ℕ} {E T I : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]

abbrev FullSlots (d j b : ℕ) (T : Type*) := (Fin (d+j) ⊕ Fin b) ⊕ T

def fullPointPermutation (ch : ChamberIndex d j) : Equiv.Perm (FullSlots d j b T) :=
  (Equiv.sumCongr (shuffleEquiv ch.2) (Equiv.refl T)).symm

def fullPhysicalPoints (A B : ℂ) (outside : E→T→ℂ) (t : Chart d j b × E) :
    FullSlots d j b T→ℂ :=
  Sum.elim (physicalPoints A B t.1) (outside t.2)

theorem fullPhysicalPoints_relabel (ch : ChamberIndex d j)
    (A B : ℂ) (outside : E→T→ℂ) (t : Chart d j b × E) (i : FullSlots d j b T) :
    fullPhysicalPoints A B outside (sortPair ch t) (fullPointPermutation ch i) =
      fullPhysicalPoints A B outside t i := by
  have H : fullPhysicalPoints A B outside (sortPair ch t) =
      fullPhysicalPoints A B outside t ∘ (fullPointPermutation ch).symm := by
    funext i
    cases i <;> simp [fullPhysicalPoints,sortPair,fullPointPermutation,physicalPoints_relabel,Function.comp_def]
  rw [H,Function.comp_apply,Equiv.symm_apply_apply]

def fullRawTangent (A B : ℂ) (outV : T→ℂ) (ch : ChamberIndex d j) :
    FullSlots d j b T→ℂ :=
  Sum.elim (rawTangent A B ch.1) outV

def fullTargetTangent (A B : ℂ) (outV : T→ℂ) :
    FullSlots d j b T→ℂ :=
  Sum.elim (targetTangent A B) outV

theorem fullRawTangent_product (A B : ℂ) (outV : T→ℂ) (ch : ChamberIndex d j) :
    (∏ i,fullRawTangent (b:=b) A B outV ch i) =
      orientation ch*(∏ i,fullTargetTangent (d:=d) (j:=j) (b:=b) A B outV i) := by
  unfold fullRawTangent fullTargetTangent
  rw [Fintype.prod_sum_type (Sum.elim (rawTangent (b:=b) A B ch.1) outV),
    Fintype.prod_sum_type (Sum.elim (targetTangent (d:=d) (j:=j) (b:=b) A B) outV)]
  simp only [Sum.elim_inl,Sum.elim_inr]
  rw [rawTangent_product A B ch]
  ring

variable (key : FullSlots d j b T→ℕ) (hkey : Function.Injective key)
abbrev FullFactors := PeriodFactors (I:=I) (orderedPairsBy key)

/-- Canonical target logs with the actual chamber-coordinate shuffle and
actual pair-factor permutation, not an independent sheet. -/
def pulledTargetLogs (ch : ChamberIndex d j)
    (M : (Chart d j b × E)→FullFactors (I:=I) key→ℂ) (t : Chart d j b × E) :
    FullFactors (I:=I) key→ℂ :=
  M (sortPair ch t) ∘ factorPerm key hkey (fullPointPermutation ch)

def actualFullSamplePhase (c : ℝ) (ch : ChamberIndex d j) (e0 : E)
    (L M : (Chart d j b × E)→FullFactors (I:=I) key→ℂ) : ℂ :=
  fullSamplePhase (actualFactorPowers (orderedPairsBy key) c) ch e0 L
    (pulledTargetLogs key hkey ch M)

theorem pulledTargetLogs_continuousOn (ch : ChamberIndex d j) (S : Set E)
    (M : (Chart d j b × E)→FullFactors (I:=I) key→ℂ)
    (hM : ∀ f,ContinuousOn (fun t=>M t f) (fullTarget d j b S)) :
    ∀ f, ContinuousOn (fun t=>pulledTargetLogs key hkey ch M t f) (fullChamber ch S) :=
  fun f => (hM (factorPerm key hkey (fullPointPermutation ch) f)).comp
    (sortPair_continuous ch).continuousOn (sortPair_mapsTo_fullTarget ch S)

theorem actualFullSamplePhase_ne_zero (c : ℝ) (ch : ChamberIndex d j) (e0 : E)
    (L M : (Chart d j b × E)→FullFactors (I:=I) key→ℂ) :
    actualFullSamplePhase key hkey c ch e0 L M≠0 :=
  fullSamplePhase_ne_zero _ _ _ _ _

/-- The actual limiting branch family and the pulled canonical
target family differ by the signed argument relation derived from the
finite coordinate permutation. This gives the exact coefficient for the
complete rational kernel, independent of its row labels. The raw pair
convention here is y_i-y_j; the target is canonical y_j-y_i. -/
theorem actualFull_kernel_phase (c : ℝ) (ch : ChamberIndex d j)
    {S : Set E} (hS : Convex ℝ S) {e0 : E} (he0 : e0∈S)
    (A B : ℂ) (outV : T→ℂ) (outside : E→T→ℂ) (x : I→ℂ)
    (rowLabel : FullSlots d j b T→I)
    (L M : (Chart d j b × E)→FullFactors (I:=I) key→ℂ)
    (hL : ∀ f,ContinuousOn (fun t=>L t f) (fullChamber ch S))
    (hM : ∀ f,ContinuousOn (fun t=>M t f) (fullTarget d j b S))
    (hl : ∀ t∈fullChamber ch S,∀ f,Complex.exp (L t f)=
      factorArgumentOpp key x (fullPhysicalPoints A B outside t) f)
    (hm : ∀ t∈fullTarget d j b S,∀ f,Complex.exp (M t f)=
      factorArgument key x (fullPhysicalPoints A B outside t) f)
    {t : Chart d j b × E} (ht : t∈fullChamber ch S) :
    branchWeight (actualFactorPowers (orderedPairsBy key) c) (L t)*
      kernelAverage x (fullPhysicalPoints A B outside t) rowLabel *
      (∏ i,fullRawTangent (b:=b) A B outV ch i) =
    (orientation ch*actualFullSamplePhase key hkey c ch e0 L M)*
      (branchWeight (actualFactorPowers (orderedPairsBy key) c) (M (sortPair ch t))*
        kernelAverage x (fullPhysicalPoints A B outside (sortPair ch t)) rowLabel*
        (∏ i,fullTargetTangent (d:=d) (j:=j) (b:=b) A B outV i)) := by
  let powers := actualFactorPowers (I:=I) (orderedPairsBy key) c
  let τ := fullPointPermutation (T:=T) (b:=b) ch
  let M' := pulledTargetLogs key hkey ch M
  have he : ∀ v∈fullChamber ch S,∀ f,Complex.exp (L v f) =
      (if factorFlipOpp (I:=I) key τ f then -1 else 1)*Complex.exp (M' v f) := by
    intro v hv
    exact actualLogsOpp_signed_relabel key hkey τ x
      (fullPhysicalPoints A B outside v) (fullPhysicalPoints A B outside (sortPair ch v))
      (fullPhysicalPoints_relabel ch A B outside v) (L v) (M (sortPair ch v)) (hl v hv)
      (hm _ (sortPair_mapsTo_fullTarget ch S hv))
  have H := fullSamplePhase_const powers (factorFlipOpp (I:=I) key τ) ch hS he0 L M' hL
    (pulledTargetLogs_continuousOn key hkey ch S M hM) he ht
  have hw := branchWeight_eq_phase_mul powers (L t) (M' t)
  rw [H] at hw
  have hrw : branchWeight powers (M' t)=branchWeight powers (M (sortPair ch t)) :=
    branchWeight_relabel powers _ (factorPerm key hkey τ)
      (factorPerm_preserves_powers key hkey τ c)
  rw [hrw] at hw
  have hkernel : kernelAverage x (fullPhysicalPoints A B outside (sortPair ch t)) rowLabel =
      kernelAverage x (fullPhysicalPoints A B outside t) rowLabel :=
    averagedKernel_full_relabel ch.2 x A B t.1 (outside t.2) rowLabel
  change branchWeight powers (L t)*_*_ = _
  rw [hw,fullRawTangent_product A B outV ch,hkernel]
  unfold actualFullSamplePhase M' powers
  ring

end ActualFullChamber


section LocalSheetLimit
variable {X : Type*} [PseudoMetricSpace X]

/-- A genuine local limiting sheet is obtained from the transported
logarithm by measuring its integer-period shift at a positive parameter.
The fixed rotation is chosen from the nonzero limiting difference at
the centre of the local chart, rather than assumed to work globally. -/
theorem transportedLog_local_limit
    (S : Set X) (D : Set (ℝ×X)) (z L : ℝ×X→ℂ)
    (hz : Continuous z) (hL : ContinuousOn L D)
    (hexp : ∀ q∈D,Complex.exp (L q)=z q)
    (hnz : ∀ t∈S,z (0,t)≠0)
    (hD : ∀ t∈S, ∃ δ : ℝ, 0<δ ∧ ∀ e∈Ioo (0:ℝ) δ, ∀ u∈ball t δ∩S, (e,u)∈D)
    (eps : ℕ→ℝ) (he : ∀ m,0<eps m) (hlim : Tendsto eps atTop (𝓝 0))
    (t : X) (ht : t∈S) :
    ∃ δ : ℝ, 0<δ ∧ ∃ F : X→ℂ, ContinuousOn F (ball t δ∩S) ∧
      ∀ u∈ball t δ∩S, Complex.exp (F u)=z (0,u) ∧
        Tendsto (fun m=>L (eps m,u)) atTop (𝓝 (F u)) := by
  let rot := (starRingEnd ℂ) (z (0,t))
  have hrot : rot≠0 := by simpa only [rot,starRingEnd_apply,star_ne_zero] using hnz t ht
  have hp : 0<(rot*z (0,t)).re := by
    rw [show rot*z (0,t) = (Complex.normSq (z (0,t)):ℂ) by
      rw [Complex.normSq_eq_conj_mul_self]]
    exact_mod_cast Complex.normSq_pos.mpr (hnz t ht)
  have ho : IsOpen {p : ℝ×X | 0<(rot*z p).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_const.mul hz))
  obtain ⟨δ1,hδ1,H1⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hp)
  obtain ⟨δ2,hδ2,H2⟩ := hD t ht
  let δ := min δ1 δ2
  have hδ : 0<δ := lt_min hδ1 hδ2
  have hδa : δ≤δ1 := min_le_left _ _
  have hδb : δ≤δ2 := min_le_right _ _
  let U := ball t δ∩S
  let e0 := δ/2
  have he0 : e0∈Ioo (0:ℝ) δ := ⟨by dsimp [e0]; linarith,by dsimp [e0]; linarith⟩
  have Hpos (e : ℝ) (he : 0≤e) (he' : e<δ) (u : X) (hu : u∈U) :
      0<(rot*z (e,u)).re := by
    apply H1
    rw [mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg he]
    exact max_lt_iff.mpr ⟨he'.trans_le hδa,hu.1.trans_le hδa⟩
  have HD (e : ℝ) (he : e∈Ioo (0:ℝ) δ) (u : X) (hu : u∈U) : (e,u)∈D :=
    H2 e ⟨he.1,he.2.trans_le hδb⟩ u ⟨ball_subset_ball hδb hu.1,hu.2⟩
  let F := fun u => halfplaneLog rot (z (0,u))+(L (e0,u)-halfplaneLog rot (z (e0,u)))
  refine ⟨δ,hδ,F,?_,?_⟩
  · have hZ0 : ContinuousOn (fun u=>z (0,u)) U :=
      (hz.comp (Continuous.prodMk continuous_const continuous_id)).continuousOn
    have hZref : ContinuousOn (fun u=>z (e0,u)) U :=
      (hz.comp (Continuous.prodMk continuous_const continuous_id)).continuousOn
    have hLref : ContinuousOn (fun u=>L (e0,u)) U :=
      hL.comp (Continuous.prodMk continuous_const continuous_id).continuousOn (fun u hu => HD e0 he0 u hu)
    exact limiting_sheet_continuous rot _ _ _ hZ0 hZref hLref
      (fun u hu => (Hpos 0 le_rfl hδ u hu).le)
      (fun u hu => mul_ne_zero hrot (hnz u hu.2))
      (fun u hu=> Hpos e0 he0.1.le he0.2 u hu)
  · intro u hu
    have hzε : ContinuousOn (fun e:ℝ=>z (e,u)) (Ioo (0:ℝ) δ) :=
      (hz.comp (Continuous.prodMk continuous_id continuous_const)).continuousOn
    have hLε : ContinuousOn (fun e:ℝ=>L (e,u)) (Ioo (0:ℝ) δ) :=
      hL.comp (Continuous.prodMk continuous_id continuous_const).continuousOn (fun e he => HD e he u hu)
    have hseq : Tendsto (fun m=>z (eps m,u)) atTop (𝓝 (z (0,u))) :=
      (hz.comp (Continuous.prodMk continuous_id continuous_const)).continuousAt.tendsto.comp hlim
    have H := transported_cut_sheet_limit δ e0 he0 rot (z (0,u)) hrot (hnz u hu.2)
      (fun e=>z (e,u)) (fun e=>L (e,u)) hzε hLε (fun e he=>hexp _ (HD e he u hu))
      (fun e he=>Hpos e he.1.le he.2 u hu) eps he hlim hseq
    exact ⟨limiting_sheet_exp hrot (hnz u hu.2) (Hpos 0 le_rfl hδ u hu).le H.1,H.2⟩

/-- Jointly continuous transported sheets with nonzero limiting
arguments have actual continuous limiting sheets on each chamber.
This derives the entire-sheet limit and continuity, without requiring
one common rotation for all variables or assuming the limiting phase. -/
theorem transportedLog_limit (S : Set X) (D : Set (ℝ×X)) (z L : ℝ×X→ℂ)
    (hz : Continuous z) (hL : ContinuousOn L D) (hexp : ∀ q∈D,Complex.exp (L q)=z q)
    (hnz : ∀ t∈S,z (0,t)≠0)
    (hD : ∀ t∈S, ∃ δ : ℝ, 0<δ ∧ ∀ e∈Ioo (0:ℝ) δ, ∀ u∈ball t δ∩S, (e,u)∈D)
    (eps : ℕ→ℝ) (he : ∀ m,0<eps m) (hlim : Tendsto eps atTop (𝓝 0)) :
    ∃ L0 : X→ℂ, ContinuousOn L0 S ∧ ∀ t∈S,
      Complex.exp (L0 t)=z (0,t) ∧ Tendsto (fun m=>L (eps m,t)) atTop (𝓝 (L0 t)) := by
  classical
  have H (t : X) (ht : t∈S) := transportedLog_local_limit S D z L hz hL hexp hnz hD eps he hlim t ht
  have Hpt (t : X) (ht : t∈S) : ∃ v : ℂ,
      Complex.exp v=z (0,t) ∧ Tendsto (fun m=>L (eps m,t)) atTop (𝓝 v) := by
    obtain ⟨δ,hδ,F,hF,h⟩ := H t ht
    exact ⟨F t,h t ⟨mem_ball_self hδ,ht⟩⟩
  choose f hf1 hf2 using Hpt
  let L0 t := if ht:t∈S then f t ht else 0
  have hL0 (t : X) (ht : t∈S) : Complex.exp (L0 t)=z (0,t) ∧
      Tendsto (fun m=>L (eps m,t)) atTop (𝓝 (L0 t)) := by
    simp only [L0,dif_pos ht]
    exact ⟨hf1 t ht,hf2 t ht⟩
  refine ⟨L0,?_,hL0⟩
  intro t ht
  obtain ⟨δ,hδ,F,hF,h⟩ := H t ht
  have Hsame (u : X) (hu : u∈ball t δ∩S) : L0 u=F u :=
    tendsto_nhds_unique (hL0 u hu.2).2 (h u hu).2
  have J := (hF.congr Hsame) t ⟨mem_ball_self hδ,ht⟩
  exact J.mono_of_mem_nhdsWithin (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hδ))
    self_mem_nhdsWithin)

end LocalSheetLimit


section ConcreteComparisonPath
open AVCheck.ActualMovingCells AVCheck.ActualMovingCells.GrowthStage AVCheck.ActualEpsilonMotion
open AVCheck.ActualMovingContour.ExchangeParams AVCheck.ActualExchangeLimit.ExchangeCoords

/-- Actual global traversal parameter on the three comparison legs.
The closing segment is not a piece of the long arc. -/
def comparisonLongParam (p : ExchangeParams) (t : ℝ) :
    LoopParams.Leg→ℝ→ℝ
  | .low => fun s => LoopParams.coord (t/p.x) 1 s
  | .circ => fun s => 1+s
  | .up => fun s => 2+LoopParams.coord 0 (returnParam p t) s
  | .shut => fun _ => 0

theorem comparisonLongParam_continuous (p : ExchangeParams) (t : ℝ) (l : LoopParams.Leg) :
    Continuous (comparisonLongParam p t l) := by
  cases l
  · exact LoopParams.continuous_coord _ _
  · exact continuous_const.add continuous_id
  · exact continuous_const.add (LoopParams.continuous_coord _ _)
  · exact continuous_const

theorem comparisonLongParam_range (p : ExchangeParams) (t : ℝ) (ht : t∈Ioo p.r p.x)
    (l : LoopParams.Leg) (hl : l≠.shut) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    0 < comparisonLongParam p t l s ∧ comparisonLongParam p t l s < 3 := by
  cases l with
  | low =>
    have h := comparison_lower_param_mem p t ht hs
    have h0 : 0<t/p.x := div_pos (p.r_pos.trans ht.1) p.x_pos
    have h1 : t/p.x≤1 := (div_le_iff₀ p.x_pos).mpr (by simpa using ht.2.le)
    have H := LoopParams.coord_between h1 hs
    exact ⟨h0.trans_le H.1,by dsimp [comparisonLongParam]; linarith [h.2]⟩
  | circ => simp only [comparisonLongParam]; constructor <;> linarith [hs.1,hs.2]
  | up =>
    have H := returnParam_mem p ht
    have G := LoopParams.coord_between H.1.le hs
    simp only [comparisonLongParam]
    constructor <;> linarith [G.1,G.2,H.2]
  | shut => exact (hl rfl).elim

@[simp] theorem comparisonLongParam_low_circ (p : ExchangeParams) (t : ℝ) :
    comparisonLongParam p t .low 1 = comparisonLongParam p t .circ 0 := by
  simp [comparisonLongParam,LoopParams.coord]

@[simp] theorem comparisonLongParam_circ_up (p : ExchangeParams) (t : ℝ) :
    comparisonLongParam p t .circ 1 = comparisonLongParam p t .up 0 := by
  norm_num [comparisonLongParam,LoopParams.coord]

/-- The comparison path is literally a subarc of the actual
five-piece epsilon family, including its two shared corners. -/
theorem comparisonGlobalPath_eq {E : Type*} [DecidableEq E]
    (F : EpsilonFamily E) (e : ℝ) (he : e∈F.interval)
    (t : ℝ) (ht : t∈Ioo e F.x) (l : LoopParams.Leg) (hl : l≠.shut)
    {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    F.epsArcPath none e (comparisonLongParam (F.params e he) t l s) =
      (comparisonLoop (F.params e he) t ht).segment l s := by
  let p := F.params e he
  have h0 : 0<arcPieces F.reference (none:ArcLabel E) := by change 0<5; norm_num
  have h1 : 1<arcPieces F.reference (none:ArcLabel E) := by change 1<5; norm_num
  have h2 : 2<arcPieces F.reference (none:ArcLabel E) := by change 2<5; norm_num
  cases l with
  | low =>
    have Hu := comparison_lower_param_mem p t ht hs
    rw [F.epsArcPath_on_closed_cell none (k:=0) h0 e (by simpa [comparisonLongParam] using Hu)]
    simp only [slotAt,pieceAt,EpsilonFamily.epsSlotPath,LoopParams.segment,Nat.cast_zero]
    change F.epsCurve .low e (comparisonLongParam p t .low s-0) =
      (comparisonLoop p t ht).lower s
    rw [sub_zero,F.epsCurve_eq_piece e he,comparison_lower_eq p t ht]
    rfl
  | circ =>
    have Hu : 1+s∈Icc (1:ℝ) (1+1) := ⟨by linarith [hs.1],by linarith [hs.2]⟩
    rw [F.epsArcPath_on_closed_cell none (k:=1) h1 e (by simpa [comparisonLongParam] using Hu)]
    simp only [slotAt,pieceAt,EpsilonFamily.epsSlotPath,LoopParams.segment,Nat.cast_one,comparisonLongParam]
    change F.epsCurve .circ e (1+s-1) = (comparisonLoop p t ht).arc s
    rw [show 1+s-1=s by ring,F.epsCurve_eq_piece e he,comparison_circle_eq p t ht]
    rfl
  | up =>
    have Hu := comparison_upper_param_mem p t ht hs
    have H : 2+LoopParams.coord 0 (returnParam p t) s ∈ Icc (2:ℝ) (2+1) :=
      ⟨by linarith [Hu.1],by linarith [Hu.2]⟩
    rw [F.epsArcPath_on_closed_cell none (k:=2) h2 e (by simpa [comparisonLongParam] using H)]
    simp only [slotAt,pieceAt,EpsilonFamily.epsSlotPath,LoopParams.segment,comparisonLongParam]
    change F.epsCurve .up e (2+LoopParams.coord 0 (returnParam p t) s-2) =
      (comparisonLoop p t ht).upper s
    rw [show 2+LoopParams.coord 0 (returnParam p t) s-2=LoopParams.coord 0 (returnParam p t) s by ring,
      F.epsCurve_eq_piece e he,comparison_upper_eq p t ht]
    rfl
  | shut => exact (hl rfl).elim

/-- With only one moving point on the adjacent passes, and every other
long-arc point in the final tail, the actual comparison subpath lies
entirely inside the same ordered integration chamber. -/
theorem comparison_update_in_domain {E : Type*} [DecidableEq E] {n : ℕ}
    (F : EpsilonFamily E) (e : ℝ) (he : e∈F.interval)
    (a : Fin n→ArcLabel E) (f : Fin n) (ha : a f=none)
    (v : Fin n→ℝ) (hv : v∈globalChamber (fun i=>arcPieces F.reference (a i)) (arcOrder a))
    (hothers : ∀ i : Fin n, i ≠ f → a i = none → f < i ∧ 4 < v i)
    (t : ℝ) (ht : t∈Ioo e F.x) (l : LoopParams.Leg) (hl : l≠.shut)
    {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    (e,Function.update v f (comparisonLongParam (F.params e he) t l s))∈F.epsDomain a := by
  let u := comparisonLongParam (F.params e he) t l s
  have hu := comparisonLongParam_range (F.params e he) t ht l hl hs
  refine ⟨he,⟨?_,?_⟩⟩
  · intro i
    by_cases h : i=f
    · subst i
      simp only [Function.update_self,ha,show arcPieces F.reference (none:ArcLabel E)=5 by rfl]
      constructor
      · exact hu.1
      · exact hu.2.trans (by norm_num)
    · simpa [Function.update_of_ne h] using hv.1 i
  · intro i j hij
    rcases hij with ⟨hij,hij'⟩
    have hne : i≠j := hij.ne
    by_cases hi : i=f
    · subst i
      simp only [Function.update_self,Function.update_of_ne hne.symm]
      have hj := hothers j hne.symm (hij'.symm.trans ha)
      linarith [hu.2,hj.2]
    · by_cases hj : j=f
      · subst j
        exact (lt_asymm hij (hothers i hi (hij'.trans ha)).1).elim
      · simpa [Function.update_of_ne hi,Function.update_of_ne hj] using hv.2 i j ⟨hij,hij'⟩

/-- Restrict a genuinely continuous global logarithm to the actual
comparison subpath. Its endpoint increment is forced to be that of
any legitimate comparison loop logarithm with the same center. -/
theorem comparison_globalLog_increment {E : Type*} [DecidableEq E] {n : ℕ}
    (F : EpsilonFamily E) (e : ℝ) (he : e∈F.interval)
    (a : Fin n→ArcLabel E) (f : Fin n) (ha : a f=none)
    (v : Fin n→ℝ) (hv : v∈globalChamber (fun i=>arcPieces F.reference (a i)) (arcOrder a))
    (hothers : ∀ i : Fin n, i ≠ f → a i = none → f < i ∧ 4 < v i)
    (t : ℝ) (ht : t∈Ioo e F.x) (w : ℂ)
    (G : ℝ×(Fin n→ℝ)→ℂ) (hG : ContinuousOn G (F.epsDomain a))
    (hexp : ∀ l : LoopParams.Leg, l≠.shut → ∀ s∈Icc (0:ℝ) 1,
      Complex.exp (G (e,Function.update v f (comparisonLongParam (F.params e he) t l s))) =
        F.epsArcPath (a f) e (comparisonLongParam (F.params e he) t l s)-w)
    (LL : (comparisonLoop (F.params e he) t ht).LoopLog w) :
    G (e,Function.update v f (comparisonLongParam (F.params e he) t .up 1)) -
      G (e,Function.update v f (comparisonLongParam (F.params e he) t .low 0)) = LL.longIncrement := by
  let p := F.params e he
  let q := comparisonLoop p t ht
  let U (l : LoopParams.Leg) (s : ℝ) := (e,Function.update v f (comparisonLongParam p t l s))
  have hU (l : LoopParams.Leg) : Continuous (U l) := by
    apply Continuous.prodMk continuous_const
    apply continuous_pi
    intro i
    by_cases hi : i=f
    · subst i
      simpa [U,Function.update_self] using comparisonLongParam_continuous p t l
    · simp [U,Function.update_of_ne hi]
      exact continuous_const
  have HD (l : LoopParams.Leg) (hl : l≠.shut) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      U l s∈F.epsDomain a :=
    comparison_update_in_domain F e he a f ha v hv hothers t ht l hl hs
  have HC (l : LoopParams.Leg) (hl : l≠.shut) :
      ContinuousOn (fun s=>G (U l s)) (Icc (0:ℝ) 1) :=
    hG.comp (hU l).continuousOn (HD l hl)
  have HE (l : LoopParams.Leg) (hl : l≠.shut) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      Complex.exp (G (U l s))=q.relative w l s := by
    change Complex.exp (G (e,Function.update v f (comparisonLongParam p t l s))) = _
    rw [hexp l hl s hs]
    simp only [ha,LoopParams.relative]
    rw [comparisonGlobalPath_eq F e he t ht l hl hs]
  have H (l : LoopParams.Leg) (hl : l≠.shut) :
      G (U l 1)-LL.val l 1 = G (U l 0)-LL.val l 0 :=
    logarithm_lift_difference_const _ _ (HC l hl) (LL.continuous_lift l)
      (fun s hs => (HE l hl s hs).trans (LL.exp_eq l s hs).symm)
      (by norm_num) (by norm_num)
  have A := H .low (by decide)
  have B := H .circ (by decide)
  have C := H .up (by decide)
  have E1 : U .low 1=U .circ 0 := by simp [U]
  have E2 : U .circ 1=U .up 0 := by simp [U]
  rw [E1,LL.low_circ] at A
  rw [E2,LL.circ_up] at B
  change G (U .up 1)-G (U .low 0)=_
  unfold LoopParams.LoopLog.longIncrement
  linear_combination A+B+C


/-- A factor not depending on the moving slot has zero logarithmic
increment. This follows from continuous lift uniqueness along the
actual three-piece comparison path. -/
theorem comparison_constLog_increment {E : Type*} [DecidableEq E] {n : ℕ}
    (F : EpsilonFamily E) (e : ℝ) (he : e∈F.interval)
    (a : Fin n→ArcLabel E) (f : Fin n) (ha : a f=none)
    (v : Fin n→ℝ) (hv : v∈globalChamber (fun i=>arcPieces F.reference (a i)) (arcOrder a))
    (hothers : ∀ i : Fin n, i ≠ f → a i = none → f < i ∧ 4 < v i)
    (t : ℝ) (ht : t∈Ioo e F.x) (w : ℂ)
    (G : ℝ×(Fin n→ℝ)→ℂ) (hG : ContinuousOn G (F.epsDomain a))
    (hexp : ∀ l : LoopParams.Leg, l≠.shut → ∀ s∈Icc (0:ℝ) 1,
      Complex.exp (G (e,Function.update v f (comparisonLongParam (F.params e he) t l s)))=w) :
    G (e,Function.update v f (comparisonLongParam (F.params e he) t .up 1)) -
      G (e,Function.update v f (comparisonLongParam (F.params e he) t .low 0)) = 0 := by
  let p := F.params e he
  let U (l : LoopParams.Leg) (s : ℝ) := (e, Function.update v f (comparisonLongParam p t l s))
  have hU (l : LoopParams.Leg) : Continuous (U l) := by
    apply Continuous.prodMk continuous_const
    apply continuous_pi
    intro i
    by_cases hi : i=f
    · subst i
      simpa [U,Function.update_self] using comparisonLongParam_continuous p t l
    · simp [U,Function.update_of_ne hi]
      exact continuous_const
  have HD (l : LoopParams.Leg) (hl : l≠.shut) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      U l s∈F.epsDomain a :=
    comparison_update_in_domain F e he a f ha v hv hothers t ht l hl hs
  have H (l : LoopParams.Leg) (hl : l≠.shut) : G (U l 1)=G (U l 0) := by
    have Hc : ContinuousOn (fun s=>G (U l s)) (Icc (0:ℝ) 1) :=
      hG.comp (hU l).continuousOn (HD l hl)
    have J := logarithm_lift_difference_const (fun s=>G (U l s)) (fun _=>G (U l 0))
      Hc continuousOn_const (fun s hs=>(hexp l hl s hs).trans (hexp l hl 0 (by norm_num)).symm)
      (show (1:ℝ)∈Icc 0 1 by norm_num) (show (0:ℝ)∈Icc 0 1 by norm_num)
    exact sub_eq_zero.mp (by simpa using J)
  change G (U .up 1)-G (U .low 0)=0
  have E1 : U .low 1=U .circ 0 := by simp [U]
  have E2 : U .circ 1=U .up 0 := by simp [U]
  rw [H .up (by decide),←E2,H .circ (by decide),←E1,H .low (by decide),sub_self]

/-- Actual outward and return sample configurations: identical exterior
and B-tail parameters, with the single first variable traversing the
comparison loop along the long arc. -/
def comparisonConfiguration {E : Type*} [DecidableEq E] {n : ℕ}
    (F : EpsilonFamily E) (e : ℝ) (he : e∈F.interval) (f : Fin n)
    (v : Fin n→ℝ) (t : ℝ) (ret : Bool) : ℝ×(Fin n→ℝ) :=
  (e,Function.update v f (if ret then comparisonLongParam (F.params e he) t .up 1
    else comparisonLongParam (F.params e he) t .low 0))

theorem comparisonConfiguration_mem {E : Type*} [DecidableEq E] {n : ℕ}
    (F : EpsilonFamily E) (e : ℝ) (he : e∈F.interval)
    (a : Fin n→ArcLabel E) (f : Fin n) (ha : a f=none)
    (v : Fin n→ℝ) (hv : v∈globalChamber (fun i=>arcPieces F.reference (a i)) (arcOrder a))
    (hothers : ∀ i : Fin n, i ≠ f → a i = none → f < i ∧ 4 < v i)
    (t : ℝ) (ht : t∈Ioo e F.x) (ret : Bool) :
    comparisonConfiguration F e he f v t ret∈F.epsDomain a := by
  cases ret
  · exact comparison_update_in_domain F e he a f ha v hv hothers t ht .low (by decide)
      (by norm_num : (0:ℝ)∈Icc 0 1)
  · exact comparison_update_in_domain F e he a f ha v hv hothers t ht .up (by decide)
      (by norm_num : (1:ℝ)∈Icc 0 1)

/-- The distinguished puncture's actual global-log increment converges
to one full turn, because the restriction to the three comparison
legs is the genuine winding-one loop. -/
theorem comparison_globalLog_increment_one {E : Type*} [DecidableEq E] {n : ℕ}
    (F : EpsilonFamily E) (eps : ℕ→ℝ) (he : ∀ m,eps m∈F.interval)
    (hlim : Tendsto eps atTop (𝓝 0))
    (a : Fin n→ArcLabel E) (f : Fin n) (ha : a f=none)
    (v : ℕ→Fin n→ℝ) (hv : ∀ m,v m∈globalChamber (fun i=>arcPieces F.reference (a i)) (arcOrder a))
    (hothers : ∀ m i, i ≠ f → a i = none → f < i ∧ 4 < v m i)
    (t : ℝ) (ht : ∀ m,t∈Ioo (eps m) F.x)
    (G : ℝ×(Fin n→ℝ)→ℂ) (hG : ContinuousOn G (F.epsDomain a))
    (hexp : ∀ m (l : LoopParams.Leg), l≠.shut → ∀ s∈Icc (0:ℝ) 1,
      Complex.exp (G (eps m,Function.update (v m) f (comparisonLongParam (F.params (eps m) (he m)) t l s)))=
        F.epsArcPath (a f) (eps m) (comparisonLongParam (F.params (eps m) (he m)) t l s)-(F.x:ℂ)) :
    Tendsto (fun m => G (comparisonConfiguration F (eps m) (he m) f (v m) t true) -
      G (comparisonConfiguration F (eps m) (he m) f (v m) t false))
      atTop (𝓝 (2*(Real.pi:ℂ)*Complex.I)) := by
  have hpos : ∀ m,0<eps m := fun m=>(he m).1
  have ht0 : 0<t := (hpos 0).trans (ht 0).1
  have htx : t<F.x := (ht 0).2
  let P (m : ℕ) := sequenceParams t F.x ht0 htx eps hpos m
  let LL (m : ℕ) := (P m).referenceLift
  have H := long_increment_tendsto_one t F.x ht0 htx eps hpos hlim LL
  apply H.congr'
  filter_upwards with m
  exact (comparison_globalLog_increment F (eps m) (he m) a f ha (v m) (hv m)
    (hothers m) t (ht m) (F.x:ℂ) G hG (hexp m) (LL m)).symm

/-- Every other moving comparison centre whose limit lies off the
real compact segment has zero limiting global-log increment.
The comparison loop need only exclude the centre eventually. -/
theorem comparison_globalLog_increment_zero {E : Type*} [DecidableEq E] {n : ℕ}
    (F : EpsilonFamily E) (eps : ℕ→ℝ) (he : ∀ m,eps m∈F.interval)
    (hlim : Tendsto eps atTop (𝓝 0))
    (a : Fin n→ArcLabel E) (f : Fin n) (ha : a f=none)
    (v : ℕ→Fin n→ℝ) (hv : ∀ m,v m∈globalChamber (fun i=>arcPieces F.reference (a i)) (arcOrder a))
    (hothers : ∀ m i, i ≠ f → a i = none → f < i ∧ 4 < v m i)
    (t : ℝ) (ht : ∀ m,t∈Ioo (eps m) F.x)
    (w : ℕ→ℂ) (w0 : ℂ) (hw : Tendsto w atTop (𝓝 w0))
    (hoff : LoopParams.OffRealSegment t F.x w0)
    (G : ℝ×(Fin n→ℝ)→ℂ) (hG : ContinuousOn G (F.epsDomain a))
    (hexp : ∀ m (l : LoopParams.Leg), l≠.shut → ∀ s∈Icc (0:ℝ) 1,
      Complex.exp (G (eps m,Function.update (v m) f (comparisonLongParam (F.params (eps m) (he m)) t l s)))=
        F.epsArcPath (a f) (eps m) (comparisonLongParam (F.params (eps m) (he m)) t l s)-w m) :
    Tendsto (fun m => G (comparisonConfiguration F (eps m) (he m) f (v m) t true) -
      G (comparisonConfiguration F (eps m) (he m) f (v m) t false))
      atTop (𝓝 0) := by
  have hpos : ∀ m,0<eps m := fun m=>(he m).1
  have ht0 : 0<t := (hpos 0).trans (ht 0).1
  have htx : t<F.x := (ht 0).2
  let P (m : ℕ) := sequenceParams t F.x ht0 htx eps hpos m
  have hw0 : (t:ℂ)≠w0 := offSegment_ne_start htx hoff
  let rot := (starRingEnd ℂ) ((t:ℂ)-w0)
  have hrot : rot≠0 := by
    simpa only [rot,starRingEnd_apply,star_ne_zero] using sub_ne_zero.mpr hw0
  have hslit := (P 0).closing_center_slit w0 hw0
  have H (s : ℝ) : Tendsto (fun m=>rot*(P m).relative (w m) .shut s) atTop
      (𝓝 (rot*((t:ℂ)-w0))) :=
    tendsto_const_nhds.mul ((closing_path_point_tendsto t F.x ht0 htx eps hpos hlim s).sub hw)
  have J := ((H 0).clog hslit).sub ((H 1).clog hslit)
  rw [sub_self] at J
  apply J.congr'
  filter_upwards [moving_center_eventual_gap t F.x eps hlim w w0 hw hoff,
    moving_center_closer_slit t F.x ht0 htx eps hpos hlim w w0 hw hw0] with m hgap hclose
  obtain ⟨LL,hLL⟩ := (P m).exists_other_point_zero_lift (w m) hgap
  have Hinc := comparison_globalLog_increment F (eps m) (he m) a f ha (v m) (hv m)
    (hothers m) t (ht m) (w m) G hG (hexp m) LL
  have Hd := LL.increment_decompose
  rw [hLL] at Hd
  unfold LoopParams.LoopLog.closingIncrement at Hd
  rw [LoopParams.LoopLog.leg_increment (P m) LL .shut rot hrot hclose] at Hd
  change _ = G (comparisonConfiguration F (eps m) (he m) f (v m) t true) -
    G (comparisonConfiguration F (eps m) (he m) f (v m) t false)
  unfold comparisonConfiguration
  simp only [if_true,Bool.false_eq_true,if_false]
  rw [Hinc]
  change _ = LoopParams.LoopLog.longIncrement (P m) LL
  linear_combination Hd


theorem epsilonPuncture_off_segment {E : Type*} [DecidableEq E]
    (F : EpsilonFamily E) (t : ℝ) (ht : 0<t)
    (q : StagePuncture E) (hq : q≠Sum.inr none) :
    LoopParams.OffRealSegment t F.x (F.xPoint q) := by
  have hb : 0<F.b := F.δpos.trans_le F.δb
  have hR : 0<F.R := F.δpos.trans_le F.δR
  rcases q with q|q
  · cases q
    · exact Or.inl (by simpa [EpsilonFamily.xPoint] using ht)
    · exact ray_off_segment_of_slope hb.ne' hR
  · rcases q with _|q
    · exact (hq rfl).elim
    · have hn : F.slope q≠0 := by
        rcases F.external q with H|H
        · linarith [F.δpos]
        · linarith
      exact ray_off_segment_of_slope hn (F.length_pos q)

/-- Every puncture and ordered pair factor has its actual comparison
increment. Only the moving variable's A-endpoint puncture winds.
For a pair with reversed orientation, adding πi converts it to the
same moving-minus-centre lift and cancels in the increment. -/
theorem actualFactor_comparison_increment {E : Type*} [Fintype E] [DecidableEq E]
    {n : ℕ} (F : EpsilonFamily E) (eps : ℕ→ℝ) (he : ∀ m,eps m∈F.interval)
    (hlim : Tendsto eps atTop (𝓝 0))
    (a : Fin n→ArcLabel E) (f : Fin n) (ha : a f=none)
    (v : ℕ→Fin n→ℝ) (hv : ∀ m,v m∈globalChamber (fun i=>arcPieces F.reference (a i)) (arcOrder a))
    (hothers : ∀ m i, i ≠ f → a i = none → f < i ∧ 4 < v m i)
    (t : ℝ) (ht : ∀ m,t∈Ioo (eps m) F.x)
    (w0 : Fin n→ℂ)
    (hw : ∀ i,i≠f→Tendsto (fun m => F.epsArcPath (a i) (eps m) (v m i)) atTop (𝓝 (w0 i)))
    (hoff : ∀ i,i≠f→LoopParams.OffRealSegment t F.x (w0 i))
    (pairs : Finset (Fin n×Fin n)) (hpairs : ∀ p∈pairs,p.1<p.2)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
    (hL : ∀ i q, ContinuousOn (fun z=>L z i q) (F.epsDomain a))
    (hLP : ∀ p∈pairs, ContinuousOn (fun z=>LP z p) (F.epsDomain a))
    (hlexp : ∀ z∈F.epsDomain a,∀ i q,Complex.exp (L z i q)=F.epsGlobalPunctureDistance a z i q)
    (hpexp : ∀ z∈F.epsDomain a,∀ p∈pairs,Complex.exp (LP z p)=F.epsGlobalPairDistance a z p)
    (q : PeriodFactors (I:=StagePuncture E) pairs) :
    Tendsto (fun m =>
      actualFactorLogs pairs (L (comparisonConfiguration F (eps m) (he m) f (v m) t true))
        (LP (comparisonConfiguration F (eps m) (he m) f (v m) t true)) q -
      actualFactorLogs pairs (L (comparisonConfiguration F (eps m) (he m) f (v m) t false))
        (LP (comparisonConfiguration F (eps m) (he m) f (v m) t false)) q)
      atTop (𝓝 (if q=Sum.inl (f,Sum.inr none) then 2*(Real.pi:ℂ)*Complex.I else 0)) := by
  classical
  let cfg (m : ℕ) (ret : Bool) := comparisonConfiguration F (eps m) (he m) f (v m) t ret
  let U (m : ℕ) (l : LoopParams.Leg) (s : ℝ) :=
    (eps m,Function.update (v m) f (comparisonLongParam (F.params (eps m) (he m)) t l s))
  have hd (m : ℕ) (l : LoopParams.Leg) (hl : l≠.shut) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      U m l s∈F.epsDomain a :=
    comparison_update_in_domain F (eps m) (he m) a f ha (v m) (hv m)
      (hothers m) t (ht m) l hl hs
  have hLp (m : ℕ) (l : LoopParams.Leg) (hl : l≠.shut) (s : ℝ) (hs : s∈Icc (0:ℝ) 1)
      (i : Fin n) (q : StagePuncture E) :
      Complex.exp (L (U m l s) i q) =
        F.epsArcPath (a i) (eps m) ((U m l s).2 i)-F.xPoint q :=
    hlexp _ (hd m l hl s hs) i q
  have hPP (m : ℕ) (l : LoopParams.Leg) (hl : l≠.shut) (s : ℝ) (hs : s∈Icc (0:ℝ) 1)
      (p : Fin n×Fin n) (hp : p∈pairs) :
      Complex.exp (LP (U m l s) p) =
        F.epsArcPath (a p.1) (eps m) ((U m l s).2 p.1)-
          F.epsArcPath (a p.2) (eps m) ((U m l s).2 p.2) :=
    hpexp _ (hd m l hl s hs) p hp
  rcases q with ⟨i,q⟩|p
  · simp only [actualFactorLogs,Sum.elim_inl,Sum.inl.injEq,Prod.mk.injEq]
    by_cases hi : i=f
    · subst i
      simp only [true_and]
      by_cases hq : q=Sum.inr none
      · subst q
        rw [if_pos rfl]
        apply comparison_globalLog_increment_one F eps he hlim a f ha v hv hothers t ht
          (fun z=>L z f (Sum.inr none)) (hL f _)
        intro m l hl s hs
        simpa only [U,Function.update_self,EpsilonFamily.xPoint,ray,Complex.ofReal_zero,zero_mul,
          add_zero,mul_one] using hLp m l hl s hs f (Sum.inr none)
      · rw [if_neg hq]
        apply comparison_globalLog_increment_zero F eps he hlim a f ha v hv hothers t ht
          (fun _=>F.xPoint q) (F.xPoint q) tendsto_const_nhds
          (epsilonPuncture_off_segment F t ((he 0).1.trans (ht 0).1) q hq)
          (fun z=>L z f q) (hL f q)
        intro m l hl s hs
        simpa only [U,Function.update_self] using hLp m l hl s hs f q
    · rw [if_neg (fun h=>hi h.1)]
      have H (m : ℕ) : L (cfg m true) i q-L (cfg m false) i q=0 := by
        apply comparison_constLog_increment F (eps m) (he m) a f ha (v m) (hv m)
          (hothers m) t (ht m) (F.epsArcPath (a i) (eps m) (v m i)-F.xPoint q)
          (fun z=>L z i q) (hL i q)
        intro l hl s hs
        simpa only [U,Function.update_of_ne hi] using hLp m l hl s hs i q
      simpa only [cfg,H] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0:ℂ)) atTop (𝓝 0))
  · simp only [actualFactorLogs,Sum.elim_inr,Sum.inr_ne_inl,if_false]
    have hp := hpairs p.val p.property
    by_cases h1 : p.val.1=f
    · have h2 : p.val.2≠f := fun h => hp.ne (h1.trans h.symm)
      apply comparison_globalLog_increment_zero F eps he hlim a f ha v hv hothers t ht
        (fun m=>F.epsArcPath (a p.val.2) (eps m) (v m p.val.2)) (w0 p.val.2)
        (hw _ h2) (hoff _ h2) (fun z=>LP z p.val) (hLP p.val p.property)
      intro m l hl s hs
      have hh := hPP m l hl s hs p.val p.property
      simp only [U,Prod.snd,Function.update_of_ne h2] at hh
      rw [h1,Function.update_self] at hh
      exact hh
    · by_cases h2 : p.val.2=f
      · have H := comparison_globalLog_increment_zero F eps he hlim a f ha v hv hothers t ht
          (fun m=>F.epsArcPath (a p.val.1) (eps m) (v m p.val.1)) (w0 p.val.1)
          (hw _ h1) (hoff _ h1) (fun z=>LP z p.val+(Real.pi:ℂ)*Complex.I)
          ((hLP p.val p.property).add continuousOn_const) (by
            intro m l hl s hs
            rw [Complex.exp_add,Complex.exp_pi_mul_I]
            have hh := hPP m l hl s hs p.val p.property
            simp only [U,Prod.snd,Function.update_of_ne h1] at hh
            rw [h2,Function.update_self] at hh
            rw [hh]
            ring)
        apply H.congr'
        exact Eventually.of_forall fun m=>by ring
      · have H (m : ℕ) : LP (cfg m true) p.val-LP (cfg m false) p.val=0 := by
          apply comparison_constLog_increment F (eps m) (he m) a f ha (v m) (hv m)
            (hothers m) t (ht m)
            (F.epsArcPath (a p.val.1) (eps m) (v m p.val.1)-
              F.epsArcPath (a p.val.2) (eps m) (v m p.val.2))
            (fun z=>LP z p.val) (hLP p.val p.property)
          intro l hl s hs
          simpa only [U,Function.update_of_ne h1,Function.update_of_ne h2] using hPP m l hl s hs p.val p.property
        simpa only [cfg,H] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0:ℂ)) atTop (𝓝 0))


/-- The winding comparison at the level of all finite branch factors,
with a common target sample. The limits of the two actual sheets and
of their computed increments uniquely fix their relative phase. -/
theorem phase_ratio_of_increment_limit {J : Type*} [Fintype J] [DecidableEq J]
    (powers : J→ℝ) (k : J) (Lout Lret : ℕ→J→ℂ) (O R M : J→ℂ)
    (ho : ∀ q,Tendsto (fun m=>Lout m q) atTop (𝓝 (O q)))
    (hr : ∀ q,Tendsto (fun m=>Lret m q) atTop (𝓝 (R q)))
    (hinc : ∀ q,Tendsto (fun m=>Lret m q-Lout m q) atTop
      (𝓝 (if q=k then 2*(Real.pi:ℂ)*Complex.I else 0))) :
    branchPhase powers R M=branchPhase powers O M*
      Complex.exp ((powers k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)) := by
  let D (q : J) : ℂ := if q=k then 2*(Real.pi:ℂ)*Complex.I else 0
  have H (q : J) : R q=O q+D q := by
    have E := tendsto_nhds_unique ((hr q).sub (ho q)) (hinc q)
    linear_combination E
  rw [branchPhase_return_ratio powers O R M D H]
  congr 1
  unfold branchWeight D
  rw [Finset.prod_eq_single k]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

/-- Actual outward and return global logarithms yield exactly the
winding ratio of the manuscript, with no phase-ratio assumption.
All puncture and pair contributions have been computed above. -/
theorem actualComparison_phase_ratio {E : Type*} [Fintype E] [DecidableEq E]
    {n : ℕ} (F : EpsilonFamily E) (eps : ℕ→ℝ) (he : ∀ m,eps m∈F.interval)
    (hlim : Tendsto eps atTop (𝓝 0))
    (a : Fin n→ArcLabel E) (f : Fin n) (ha : a f=none)
    (v : ℕ→Fin n→ℝ) (hv : ∀ m,v m∈globalChamber (fun i=>arcPieces F.reference (a i)) (arcOrder a))
    (hothers : ∀ m i, i ≠ f → a i = none → f < i ∧ 4 < v m i)
    (t : ℝ) (ht : ∀ m,t∈Ioo (eps m) F.x)
    (w0 : Fin n→ℂ)
    (hw : ∀ i,i≠f→Tendsto (fun m => F.epsArcPath (a i) (eps m) (v m i)) atTop (𝓝 (w0 i)))
    (hoff : ∀ i,i≠f→LoopParams.OffRealSegment t F.x (w0 i))
    (pairs : Finset (Fin n×Fin n)) (hpairs : ∀ p∈pairs,p.1<p.2)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
    (hL : ∀ i q, ContinuousOn (fun z=>L z i q) (F.epsDomain a))
    (hLP : ∀ p∈pairs, ContinuousOn (fun z=>LP z p) (F.epsDomain a))
    (hlexp : ∀ z∈F.epsDomain a,∀ i q,Complex.exp (L z i q)=F.epsGlobalPunctureDistance a z i q)
    (hpexp : ∀ z∈F.epsDomain a,∀ p∈pairs,Complex.exp (LP z p)=F.epsGlobalPairDistance a z p)
    (O R M : PeriodFactors (I:=StagePuncture E) pairs→ℂ)
    (ho : ∀ q, Tendsto (fun m =>
      actualFactorLogs pairs (L (comparisonConfiguration F (eps m) (he m) f (v m) t false))
        (LP (comparisonConfiguration F (eps m) (he m) f (v m) t false)) q) atTop (𝓝 (O q)))
    (hr : ∀ q, Tendsto (fun m =>
      actualFactorLogs pairs (L (comparisonConfiguration F (eps m) (he m) f (v m) t true))
        (LP (comparisonConfiguration F (eps m) (he m) f (v m) t true)) q) atTop (𝓝 (R q)))
    (c : ℝ) :
    branchPhase (actualFactorPowers pairs c) R M=
      branchPhase (actualFactorPowers pairs c) O M*Complex.exp ((c:ℂ)*(2*(Real.pi:ℂ)*Complex.I)) := by
  exact phase_ratio_of_increment_limit (actualFactorPowers pairs c) (Sum.inl (f,Sum.inr none))
    _ _ O R M ho hr
    (actualFactor_comparison_increment F eps he hlim a f ha v hv hothers t ht w0 hw hoff
      pairs hpairs L LP hL hLP hlexp hpexp)

theorem actual_return_minus_outward_coefficient_ne_zero {J : Type*} [Fintype J]
    (powers : J→ℝ) (O R M : J→ℂ) (c : ℝ)
    (hc : ∀ m : ℤ,c≠(m:ℝ))
    (h : branchPhase powers R M=branchPhase powers O M*Complex.exp ((c:ℂ)*(2*(Real.pi:ℂ)*Complex.I))) :
    branchPhase powers O M-branchPhase powers R M≠0 := by
  rw [h,←mul_one_sub]
  apply mul_ne_zero (branchPhase_ne_zero _ _ _)
  intro H
  have he : Complex.exp ((c:ℂ)*(2*(Real.pi:ℂ)*Complex.I))=1 := (sub_eq_zero.mp H).symm
  obtain ⟨m,hm⟩ := Complex.exp_eq_one_iff.mp he
  have hn : (2*(Real.pi:ℂ)*Complex.I)≠0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  exact hc m (by exact_mod_cast mul_right_cancel₀ hn hm)


/-- The comparison samples can be taken at fixed physical coordinates.
Only the tail's global traversal parameter varies with epsilon. -/
def comparisonSampleParams {E : Type*} [DecidableEq E] {n : ℕ}
    (F : EpsilonFamily E) (e : ℝ) (he : e∈F.interval)
    (a : Fin n→ArcLabel E) (f : Fin n) (u : Fin n→ℝ) (t : ℝ) : Fin n→ℝ :=
  fun i => if i=f then t/F.x else
    if a i=none then 4+tailParam (F.params e he) (F.R*u i) else u i

def comparisonSampleCenter {E : Type*} {n : ℕ} (F : EpsilonFamily E)
    (a : Fin n→ArcLabel E) (u : Fin n→ℝ) (i : Fin n) : ℂ :=
  match a i with
  | none => ray F.b (F.R*u i)
  | some none => ray 0 (F.x*u i)
  | some (some q) => ray (F.slope q) (F.length q*u i)

theorem comparisonSampleParams_inner_tail {E : Type*} [DecidableEq E] {n : ℕ}
    (F : EpsilonFamily E) (e : ℝ) (he : e∈F.interval)
    (a : Fin n→ArcLabel E) (f i : Fin n) (u : Fin n→ℝ) (t : ℝ)
    (hi : i≠f) (hai : a i=none) (hu : u i∈Ioo (0:ℝ) 1) (heU : e<F.R*u i) :
    comparisonSampleParams F e he a f u t i∈Ioo (4:ℝ) 5 := by
  have hR : 0<F.R := F.δpos.trans_le F.δR
  have HT : F.R*u i∈Ioo (F.params e he).r (F.params e he).R :=
    ⟨heU,by simpa using (mul_lt_mul_of_pos_left hu.2 hR)⟩
  have H := tailParam_mem (F.params e he) HT
  unfold comparisonSampleParams
  rw [if_neg hi,if_pos hai]
  constructor <;> linarith [H.1,H.2]

theorem comparisonSampleParams_domain {E : Type*} [DecidableEq E] {n : ℕ}
    (F : EpsilonFamily E) (e : ℝ) (he : e∈F.interval)
    (a : Fin n→ArcLabel E) (f : Fin n) (ha : a f=none)
    (u : Fin n→ℝ) (hu : ∀ i,u i∈Ioo (0:ℝ) 1)
    (horder : ∀ i j,arcOrder a i j→u i<u j)
    (hfirst : ∀ i : Fin n, i ≠ f → a i = none → f < i)
    (heU : ∀ i,i≠f→a i=none→e<F.R*u i)
    (t : ℝ) (ht : t∈Ioo e F.x) :
    comparisonSampleParams F e he a f u t∈
      globalChamber (fun i=>arcPieces F.reference (a i)) (arcOrder a) := by
  let v := comparisonSampleParams F e he a f u t
  have hX : 0<F.x := F.δpos.trans_le F.δx
  have hR : 0<F.R := F.δpos.trans_le F.δR
  have hf : v f∈Ioo (0:ℝ) 1 := by
    simp only [v,comparisonSampleParams,if_pos rfl]
    exact ⟨div_pos (he.1.trans ht.1) hX,(div_lt_iff₀ hX).mpr (by simpa using ht.2)⟩
  refine ⟨?_,?_⟩
  · intro i
    by_cases hi : i=f
    · subst i
      change v f∈Ioo (0:ℝ) (arcPieces F.reference (a f):ℝ)
      rw [ha]
      change v f∈Ioo (0:ℝ) 5
      exact ⟨hf.1,hf.2.trans (by norm_num)⟩
    · cases h : a i with
      | none =>
        have H := comparisonSampleParams_inner_tail F e he a f i u t hi h (hu i) (heU i hi h)
        change v i∈Ioo (0:ℝ) (arcPieces F.reference (a i):ℝ)
        rw [h]
        change v i∈Ioo (0:ℝ) 5
        exact ⟨(by norm_num : (0:ℝ)<4).trans H.1,H.2⟩
      | some o =>
        change v i∈Ioo (0:ℝ) (arcPieces F.reference (a i):ℝ)
        rw [h]
        simp only [arcPieces,Nat.cast_one]
        simpa [v,comparisonSampleParams,hi,h] using hu i
  · intro i j hij
    obtain ⟨hij,hij'⟩ := hij
    by_cases hi : i=f
    · subst i
      have H := comparisonSampleParams_inner_tail F e he a f j u t hij.ne' (hij'.symm.trans ha)
        (hu j) (heU j hij.ne' (hij'.symm.trans ha))
      exact hf.2.trans ((by norm_num : (1:ℝ)<4).trans H.1)
    · by_cases hj : j=f
      · subst j
        exact (lt_asymm hij (hfirst i hi (hij'.trans ha))).elim
      · cases h : a i with
        | none =>
          have hj' : a j=none := hij'.symm.trans h
          simp only [v,comparisonSampleParams,if_neg hi,if_neg hj,h,hj',if_pos rfl]
          apply add_lt_add_left
          unfold tailParam
          apply div_lt_div_of_pos_right
          · exact sub_lt_sub_right (mul_lt_mul_of_pos_left (horder i j ⟨hij,hij'⟩) hR) _
          · exact sub_pos.mpr (he.2.trans_le F.δR)
        | some o =>
          have hj' : a j=some o := hij'.symm.trans h
          simpa [v,comparisonSampleParams,hi,hj,h,hj'] using horder i j ⟨hij,hij'⟩

theorem comparisonSampleParams_other_path {E : Type*} [DecidableEq E] {n : ℕ}
    (F : EpsilonFamily E) (e : ℝ) (he : e∈F.interval)
    (a : Fin n→ArcLabel E) (f i : Fin n) (u : Fin n→ℝ) (t : ℝ)
    (hi : i≠f) (hu : u i∈Ioo (0:ℝ) 1) (heU : a i=none→e<F.R*u i) :
    F.epsArcPath (a i) e (comparisonSampleParams F e he a f u t i) =
      comparisonSampleCenter F a u i := by
  unfold comparisonSampleParams
  rw [if_neg hi]
  cases h : a i with
  | none =>
    rw [if_pos rfl]
    have hR : 0<F.R := F.δpos.trans_le F.δR
    have H := tailParam_mem (F.params e he)
      (show F.R*u i∈Ioo (F.params e he).r (F.params e he).R from
        ⟨heU h,by simpa using (mul_lt_mul_of_pos_left hu.2 hR)⟩)
    have h5 : 4<arcPieces F.reference (none:ArcLabel E) := by change 4<5; norm_num
    rw [F.epsArcPath_on_closed_cell none (k:=4) h5 e
      (by change 4+tailParam (F.params e he) (F.R*u i)∈Icc (4:ℝ) (4+1);
          exact ⟨by linarith [H.1],by linarith [H.2]⟩)]
    change F.epsCurve .tail e (4+tailParam (F.params e he) (F.R*u i)-4)=_
    rw [show 4+tailParam (F.params e he) (F.R*u i)-4=tailParam (F.params e he) (F.R*u i) by ring,
      F.epsCurve_eq_piece e he]
    change (F.params e he).tail (tailParam (F.params e he) (F.R*u i)) = _
    rw [tail_physical]
    simp [comparisonSampleCenter,h]
    rfl
  | some o =>
    rw [if_neg (by simp)]
    have h1 : 0<arcPieces F.reference (some o:ArcLabel E) := by change 0<1; norm_num
    rw [F.epsArcPath_on_closed_cell (some o) (k:=0) h1 e (by
      simpa using (show u i∈Icc (0:ℝ) 1 from ⟨hu.1.le,hu.2.le⟩))]
    cases o <;> simp [slotAt,EpsilonFamily.epsSlotPath,comparisonSampleCenter,h]

theorem comparisonSampleCenter_off_segment {E : Type*} [DecidableEq E] {n : ℕ}
    (F : EpsilonFamily E) (a : Fin n→ArcLabel E) (u : Fin n→ℝ) (i : Fin n)
    (hu : 0<u i) (hNoA : a i≠some none) (t : ℝ) :
    LoopParams.OffRealSegment t F.x (comparisonSampleCenter F a u i) := by
  have hR : 0<F.R := F.δpos.trans_le F.δR
  have hB : 0<F.b := F.δpos.trans_le F.δb
  cases h : a i with
  | none => simpa [comparisonSampleCenter,h] using (ray_off_segment_of_slope (t:=t) (x:=F.x) hB.ne' (mul_pos hR hu))
  | some o =>
    cases o with
    | none => exact (hNoA h).elim
    | some q =>
      have hs : F.slope q≠0 := by
        rcases F.external q with H|H
        · linarith [F.δpos]
        · linarith
      simpa [comparisonSampleCenter,h] using (ray_off_segment_of_slope (t:=t) (x:=F.x) hs (mul_pos (F.length_pos q) hu))

/-- At these actual physical samples the other centers are fixed for the
entire epsilon family, hence both the noncollision and limit premises of
the winding computation are automatic. -/
theorem comparisonSampleCenters_tendsto {E : Type*} [DecidableEq E] {n : ℕ}
    (F : EpsilonFamily E) (eps : ℕ→ℝ) (he : ∀ m,eps m∈F.interval)
    (a : Fin n→ArcLabel E) (f : Fin n) (u : Fin n→ℝ)
    (hu : ∀ i,u i∈Ioo (0:ℝ) 1) (hNoA : ∀ i,i≠f→a i≠some none)
    (heU : ∀ m i,i≠f→a i=none→eps m<F.R*u i)
    (t : ℝ) (i : Fin n) (hi : i≠f) :
    Tendsto (fun m=>F.epsArcPath (a i) (eps m)
      (comparisonSampleParams F (eps m) (he m) a f u t i))
      atTop (𝓝 (comparisonSampleCenter F a u i)) ∧
    LoopParams.OffRealSegment t F.x (comparisonSampleCenter F a u i) := by
  refine ⟨?_,comparisonSampleCenter_off_segment F a u i (hu i).1 (hNoA i hi) t⟩
  simp_rw [comparisonSampleParams_other_path F (eps _) (he _) a f i u t hi (hu i) (heU _ i hi)]
  exact tendsto_const_nhds


/-- The winding ratio at the literal outward/return physical samples
of the h,0 source and j=1 target. All other centres are the actual
constant B-tail and exterior-ray points. Thus no winding, separation,
or moving-centre assumption remains beyond the explicit chamber
ordering and the continuous transported branch sheets themselves. -/
theorem actualSample_phase_ratio {E : Type*} [Fintype E] [DecidableEq E]
    {n : ℕ} (F : EpsilonFamily E) (eps : ℕ→ℝ) (he : ∀ m,eps m∈F.interval)
    (hlim : Tendsto eps atTop (𝓝 0))
    (a : Fin n→ArcLabel E) (f : Fin n) (ha : a f=none)
    (u : Fin n→ℝ) (hu : ∀ i,u i∈Ioo (0:ℝ) 1)
    (horder : ∀ i j,arcOrder a i j→u i<u j)
    (hfirst : ∀ i : Fin n,i≠f→a i=none→f < i)
    (hNoA : ∀ i,i≠f→a i≠some none)
    (heU : ∀ m i,i≠f→a i=none→eps m<F.R*u i)
    (t : ℝ) (ht : ∀ m,t∈Ioo (eps m) F.x)
    (pairs : Finset (Fin n×Fin n)) (hpairs : ∀ p∈pairs,p.1<p.2)
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
    (hL : ∀ i q, ContinuousOn (fun z=>L z i q) (F.epsDomain a))
    (hLP : ∀ p∈pairs, ContinuousOn (fun z=>LP z p) (F.epsDomain a))
    (hlexp : ∀ z∈F.epsDomain a,∀ i q,Complex.exp (L z i q)=F.epsGlobalPunctureDistance a z i q)
    (hpexp : ∀ z∈F.epsDomain a,∀ p∈pairs,Complex.exp (LP z p)=F.epsGlobalPairDistance a z p)
    (O R M : PeriodFactors (I:=StagePuncture E) pairs→ℂ)
    (ho : ∀ q, Tendsto (fun m =>
      actualFactorLogs pairs
        (L (comparisonConfiguration F (eps m) (he m) f (comparisonSampleParams F (eps m) (he m) a f u t) t false))
        (LP (comparisonConfiguration F (eps m) (he m) f (comparisonSampleParams F (eps m) (he m) a f u t) t false)) q)
        atTop (𝓝 (O q)))
    (hr : ∀ q, Tendsto (fun m =>
      actualFactorLogs pairs
        (L (comparisonConfiguration F (eps m) (he m) f (comparisonSampleParams F (eps m) (he m) a f u t) t true))
        (LP (comparisonConfiguration F (eps m) (he m) f (comparisonSampleParams F (eps m) (he m) a f u t) t true)) q)
        atTop (𝓝 (R q)))
    (c : ℝ) :
    branchPhase (actualFactorPowers pairs c) R M=
      branchPhase (actualFactorPowers pairs c) O M*Complex.exp ((c:ℂ)*(2*(Real.pi:ℂ)*Complex.I)) := by
  let v m := comparisonSampleParams F (eps m) (he m) a f u t
  have hv (m : ℕ) := comparisonSampleParams_domain F (eps m) (he m) a f ha u hu horder hfirst (heU m) t (ht m)
  have htail (m : ℕ) (i : Fin n) (hi : i≠f) (hai : a i=none) : f < i ∧ 4 < v m i :=
    ⟨hfirst i hi hai,(comparisonSampleParams_inner_tail F (eps m) (he m) a f i u t
      hi hai (hu i) (heU m i hi hai)).1⟩
  have Hw (i : Fin n) (hi : i≠f) :=
    comparisonSampleCenters_tendsto F eps he a f u hu hNoA heU t i hi
  exact actualComparison_phase_ratio F eps he hlim a f ha v hv htail t ht
    (comparisonSampleCenter F a u) (fun i hi=>(Hw i hi).1) (fun i hi=>(Hw i hi).2)
    pairs hpairs L LP hL hLP hlexp hpexp O R M ho hr c

end ConcreteComparisonPath


section SingletonChamber
variable {b : ℕ} {E T I : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]

/-- The two singleton-A chambers have exactly the same sampled physical
coordinates and exactly the same variable sorting permutation. -/
theorem singleton_sample_return_eq_outward (e0 : E) :
    fullSample (b:=b) returnChamber e0 = fullSample (b:=b) outwardChamber e0 := by
  rfl

theorem singleton_permutation_return_eq_outward :
    fullPointPermutation (b:=b) (T:=T) returnChamber =
      fullPointPermutation (b:=b) (T:=T) outwardChamber := by
  rfl

theorem singleton_sortPair_return_eq_outward (t : Chart 0 1 b × E) :
    sortPair returnChamber t = sortPair outwardChamber t := by
  rfl

/-- Both limiting phases compare to literally the same target logarithms,
not two independently chosen target branch references. -/
theorem singleton_pulledTarget_return_eq_outward
    (key : FullSlots 0 1 b T→ℕ) (hkey : Function.Injective key)
    (M : (Chart 0 1 b × E)→FullFactors (I:=I) key→ℂ) (e0 : E) :
    pulledTargetLogs key hkey returnChamber M (fullSample returnChamber e0) =
      pulledTargetLogs key hkey outwardChamber M (fullSample outwardChamber e0) := by
  unfold pulledTargetLogs
  rw [singleton_sample_return_eq_outward e0,singleton_sortPair_return_eq_outward,
    singleton_permutation_return_eq_outward]

/-- As a result the genuine winding ratio at the common sample is the
ratio of the actual full chamber phases. -/
theorem singleton_actualFullSamplePhase_ratio
    (key : FullSlots 0 1 b T→ℕ) (hkey : Function.Injective key)
    (c : ℝ) (e0 : E) (O R M : (Chart 0 1 b × E)→FullFactors (I:=I) key→ℂ)
    (houtret : branchPhase (actualFactorPowers (orderedPairsBy key) c)
      (R (fullSample returnChamber e0)) (pulledTargetLogs key hkey returnChamber M (fullSample returnChamber e0)) =
      branchPhase (actualFactorPowers (orderedPairsBy key) c)
      (O (fullSample outwardChamber e0)) (pulledTargetLogs key hkey returnChamber M (fullSample returnChamber e0)) *
        Complex.exp ((c:ℂ)*(2*(Real.pi:ℂ)*Complex.I))) :
    actualFullSamplePhase key hkey c returnChamber e0 R M =
      actualFullSamplePhase key hkey c outwardChamber e0 O M*
        Complex.exp ((c:ℂ)*(2*(Real.pi:ℂ)*Complex.I)) := by
  unfold actualFullSamplePhase fullSamplePhase
  rw [←singleton_pulledTarget_return_eq_outward key hkey M e0]
  exact houtret

end SingletonChamber

end AVCheck.ActualExchangePhase
