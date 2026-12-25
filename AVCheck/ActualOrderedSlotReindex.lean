import AVCheck.ActualExchangeSourceOrder
import AVCheck.ActualCanonicalRotationGeometry

/-!
# Ordered slot matching and exact chamber measure reindexing
A permutation of ray labels induces an ordered matching of the actual
integration variables. The swapped canonical target's ordered
product chamber and restricted measure are thus identified by an
explicit coordinate permutation, not merely occupancy counts.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AVCheck.ActualOrderedSlotReindex
open AVCheck.ActualExchangeSourceOrder AVCheck.ActualExchangeGlobalLimit
open AVCheck.ActualExchangeChambers AVCheck.ActualPeriods AVCheck.ActualContourTransport
open AVCheck.ActualPeriodIndependence AVCheck.ActualPeriodBasis
open AVCheck.ActualPeriodBasisBridge AVCheck.ActualSymmetricWeights
open AVCheck.ActualExchangeLimit AVCheck.Uniqueness
set_option maxHeartbeats 800000

section Generic
variable {n K : ℕ}

/-- The new coordinate of an image slot is its old coordinate. -/
def slotReindex (π : Equiv.Perm (Fin n)) :
    (Fin n→ℝ)≃ᵐ(Fin n→ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _=>ℝ) π

theorem slotReindex_apply (π : Equiv.Perm (Fin n)) (t : Fin n→ℝ) (i : Fin n) :
    slotReindex π t (π i)=t i :=
  MeasurableEquiv.piCongrLeft_apply_apply π (β:=fun _=>ℝ) t i

theorem slotReindex_apply_symm (π : Equiv.Perm (Fin n)) (t : Fin n→ℝ) (i : Fin n) :
    slotReindex π t i=t (π.symm i) := by
  simpa using slotReindex_apply π t (π.symm i)

theorem slotReindex_eq (π : Equiv.Perm (Fin n)) (t : Fin n→ℝ) :
    slotReindex π t=t∘π.symm :=
  funext (slotReindex_apply_symm π t)

/-- Matching labels and preserving strict order within each fibre
identifies the actual product chambers. -/
theorem slotReindex_chamber (π : Equiv.Perm (Fin n)) (b b' : Fin n→Fin K)
    (hl : ∀ i,b' (π i)=b i)
    (ho : ∀ i k,b i=b k→(i<k ↔ π i<π k))
    (t : Fin n→ℝ) :
    slotReindex π t∈orderedRayChamber b' ↔ t∈orderedRayChamber b := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro i
      simpa only [slotReindex_apply] using h.1 (π i)
    · intro i k hik
      have he : b' (π i)=b' (π k) := by rw [hl,hl,hik.1]
      have H := h.2 (π i) (π k) ⟨he,(ho i k hik.1).mp hik.2⟩
      simpa only [slotReindex_apply] using H
  · intro h
    refine ⟨?_,?_⟩
    · intro i
      rw [slotReindex_apply_symm]
      exact h.1 (π.symm i)
    · intro i k hik
      have hi : b' i=b (π.symm i) := by simpa using hl (π.symm i)
      have hk : b' k=b (π.symm k) := by simpa using hl (π.symm k)
      have he : b (π.symm i)=b (π.symm k) := hi.symm.trans (hik.1.trans hk)
      have Hord : π (π.symm i)<π (π.symm k) := by simpa using hik.2
      have H := h.2 (π.symm i) (π.symm k) ⟨he,(ho _ _ he).mpr Hord⟩
      simpa only [slotReindex_apply_symm] using H

theorem slotReindex_preimage_chamber (π : Equiv.Perm (Fin n)) (b b' : Fin n→Fin K)
    (hl : ∀ i,b' (π i)=b i)
    (ho : ∀ i k,b i=b k→(i<k ↔ π i<π k)) :
    slotReindex π ⁻¹' orderedRayChamber b'=orderedRayChamber b := by
  ext t
  exact slotReindex_chamber π b b' hl ho t

theorem slotReindex_cube_preserving (π : Equiv.Perm (Fin n)) :
    MeasurePreserving (slotReindex π) (cubeMeasure n) (cubeMeasure n) :=
  measurePreserving_piCongrLeft
    (fun _ : Fin n=>volume.restrict (Ioo (0:ℝ) 1)) π

theorem slotReindex_measurePreserving (π : Equiv.Perm (Fin n)) (b b' : Fin n→Fin K)
    (hl : ∀ i,b' (π i)=b i)
    (ho : ∀ i k,b i=b k→(i<k ↔ π i<π k)) :
    MeasurePreserving (slotReindex π) ((cubeMeasure n).restrict (orderedRayChamber b))
      ((cubeMeasure n).restrict (orderedRayChamber b')) := by
  have H := (slotReindex_cube_preserving π).restrict_preimage (orderedRayChamber_open b').measurableSet
  rwa [slotReindex_preimage_chamber π b b' hl ho] at H

theorem slotReindex_integrable (π : Equiv.Perm (Fin n)) (b b' : Fin n→Fin K)
    (hl : ∀ i,b' (π i)=b i)
    (ho : ∀ i k,b i=b k→(i<k ↔ π i<π k))
    (Kf : (Fin n→ℝ)→ℂ) :
    IntegrableOn (Kf∘slotReindex π) (orderedRayChamber b) (cubeMeasure n) ↔
      IntegrableOn Kf (orderedRayChamber b') (cubeMeasure n) :=
  (slotReindex_measurePreserving π b b' hl ho).integrable_comp_emb (slotReindex π).measurableEmbedding

/-- Exact COV, with no sign or chamber factor from a permutation of
the real product parameters. -/
theorem slotReindex_integral (π : Equiv.Perm (Fin n)) (b b' : Fin n→Fin K)
    (hl : ∀ i,b' (π i)=b i)
    (ho : ∀ i k,b i=b k→(i<k ↔ π i<π k))
    (Kf : (Fin n→ℝ)→ℂ) :
    (∫ t in orderedRayChamber b, Kf (slotReindex π t) ∂cubeMeasure n)=
      ∫ t in orderedRayChamber b', Kf t ∂cubeMeasure n :=
  (slotReindex_measurePreserving π b b' hl ho).integral_comp' Kf

theorem orderedRayChamber_relabel {K' : ℕ} (ρ : Fin K→Fin K')
    (hρ : Function.Injective ρ) (b : Fin n→Fin K) :
    orderedRayChamber (ρ∘b)=orderedRayChamber b := by
  ext t
  simp only [orderedRayChamber,unitChamber,Set.mem_setOf_eq,Function.comp_apply,hρ.eq_iff]

/-- Ordered matching from actual occupancy counts. -/
theorem orderedSlotEquiv_exists (b b' : Fin n→Fin K)
    (hcount : ∀ k,count b k=count b' k) :
    ∃ π : Equiv.Perm (Fin n),(∀ i,b' (π i)=b i) ∧
      (∀ i j,b i=b j→(i<j ↔ π i<π j)) := by
  obtain ⟨π,hlabel,horder⟩ := ordered_label_equiv b b'
    (fun k=>by simpa only [count,Fintype.card_subtype] using hcount k)
  exact ⟨π,fun i=>(hlabel i).symm,horder⟩

end Generic

section CanonicalSwap
variable {K n a d : ℕ} (pre post : List ℕ)
variable (hv : Valid K n (pair pre post a d))

def canonicalPairRawLabels (j : Fin (a+1)) : Fin n→Fin K :=
  sortedRayAssignment (canonicalPairTarget pre post hv j)

def canonicalPairSwappedLabels (j : Fin (a+1)) : Fin n→Fin K :=
  Equiv.swap (exchangeB pre post hv) (exchangeA pre post hv) ∘
    canonicalPairRawLabels pre post hv j

def canonicalPairUltimateLabels (j : Fin (a+1)) : Fin n→Fin K :=
  sortedRayAssignment (targetComposition pre post a d hv
    ⟨d+j.val,by have hj:=j.isLt; omega⟩)

theorem canonicalPair_ordered_swap_exists (j : Fin (a+1)) :
    ∃ π : Equiv.Perm (Fin n),
      (∀ i,canonicalPairUltimateLabels pre post hv j (π i)=
        canonicalPairSwappedLabels pre post hv j i) ∧
      (∀ i k,canonicalPairSwappedLabels pre post hv j i=canonicalPairSwappedLabels pre post hv j k→
        (i<k ↔ π i<π k)) :=
  orderedSlotEquiv_exists _ _ (canonicalPairTarget_swap_count pre post hv j)

def canonicalPairTarget_ordered_swapEquiv (j : Fin (a+1)) : Equiv.Perm (Fin n) :=
  Classical.choose (canonicalPair_ordered_swap_exists pre post hv j)

theorem canonicalPairTarget_ordered_swapEquiv_label (j : Fin (a+1)) (i : Fin n) :
    canonicalPairUltimateLabels pre post hv j (canonicalPairTarget_ordered_swapEquiv pre post hv j i) =
      canonicalPairSwappedLabels pre post hv j i :=
  (Classical.choose_spec (canonicalPair_ordered_swap_exists pre post hv j)).1 i

theorem canonicalPairTarget_ordered_swapEquiv_order_swapped (j : Fin (a+1)) (i k : Fin n)
    (h : canonicalPairSwappedLabels pre post hv j i=canonicalPairSwappedLabels pre post hv j k) :
    i<k ↔ canonicalPairTarget_ordered_swapEquiv pre post hv j i<
      canonicalPairTarget_ordered_swapEquiv pre post hv j k :=
  (Classical.choose_spec (canonicalPair_ordered_swap_exists pre post hv j)).2 i k h

theorem canonicalPairTarget_ordered_swapEquiv_order (j : Fin (a+1)) (i k : Fin n)
    (h : canonicalPairRawLabels pre post hv j i=canonicalPairRawLabels pre post hv j k) :
    i<k ↔ canonicalPairTarget_ordered_swapEquiv pre post hv j i<
      canonicalPairTarget_ordered_swapEquiv pre post hv j k := by
  exact canonicalPairTarget_ordered_swapEquiv_order_swapped pre post hv j i k
    (congrArg (Equiv.swap (exchangeB pre post hv) (exchangeA pre post hv)) h)

theorem canonicalPairSwapped_chamber (j : Fin (a+1)) :
    orderedRayChamber (canonicalPairSwappedLabels pre post hv j)=
      orderedRayChamber (canonicalPairRawLabels pre post hv j) :=
  orderedRayChamber_relabel _ (Equiv.swap (exchangeB pre post hv) (exchangeA pre post hv)).injective _

theorem canonicalPairTarget_slotReindex_chamber (j : Fin (a+1)) (t : Fin n→ℝ) :
    slotReindex (canonicalPairTarget_ordered_swapEquiv pre post hv j) t∈
      orderedRayChamber (canonicalPairUltimateLabels pre post hv j) ↔
        t∈orderedRayChamber (canonicalPairRawLabels pre post hv j) := by
  rw [←canonicalPairSwapped_chamber pre post hv j]
  exact slotReindex_chamber _ _ _ (canonicalPairTarget_ordered_swapEquiv_label pre post hv j)
    (canonicalPairTarget_ordered_swapEquiv_order_swapped pre post hv j) t

theorem canonicalPairTarget_slotReindex_measurePreserving (j : Fin (a+1)) :
    MeasurePreserving (slotReindex (canonicalPairTarget_ordered_swapEquiv pre post hv j))
      ((cubeMeasure n).restrict (orderedRayChamber (canonicalPairRawLabels pre post hv j)))
      ((cubeMeasure n).restrict (orderedRayChamber (canonicalPairUltimateLabels pre post hv j))) := by
  rw [←canonicalPairSwapped_chamber pre post hv j]
  exact slotReindex_measurePreserving _ _ _ (canonicalPairTarget_ordered_swapEquiv_label pre post hv j)
    (canonicalPairTarget_ordered_swapEquiv_order_swapped pre post hv j)

theorem canonicalPairTarget_slotReindex_integral (j : Fin (a+1)) (Kf : (Fin n→ℝ)→ℂ) :
    (∫ t in orderedRayChamber (canonicalPairRawLabels pre post hv j),
      Kf (slotReindex (canonicalPairTarget_ordered_swapEquiv pre post hv j) t) ∂cubeMeasure n)=
      ∫ t in orderedRayChamber (canonicalPairUltimateLabels pre post hv j), Kf t ∂cubeMeasure n :=
  (canonicalPairTarget_slotReindex_measurePreserving pre post hv j).integral_comp' Kf

/-- Combined map from the actual joint survivor target chart to the
final canonical integration coordinates. This uses the *same* chosen
slot permutation as the scalar/log reindexing. -/
def canonicalPairJointToUltimate (j : Fin (a+1)) :
    JointChart d j.val (a-j.val) (canonicalPairExteriorCount pre post hv) ≃ᵐ
      (Fin n→ℝ) :=
  (jointToCanonical (canonicalPairTargetEquiv pre post hv j)).trans
    (slotReindex (canonicalPairTarget_ordered_swapEquiv pre post hv j))

theorem canonicalPairJointToUltimate_apply (j : Fin (a+1))
    (t : JointChart d j.val (a-j.val) (canonicalPairExteriorCount pre post hv)) (i : Fin n) :
    canonicalPairJointToUltimate pre post hv j t
      (canonicalPairTarget_ordered_swapEquiv pre post hv j i)=
      joinParams d j.val (a-j.val) (canonicalPairExteriorCount pre post hv) t
        (canonicalPairTargetEquiv pre post hv j i) := by
  rw [canonicalPairJointToUltimate,MeasurableEquiv.trans_apply,slotReindex_apply,jointToCanonical_apply]

theorem canonicalPairJointToUltimate_fullPreserving (j : Fin (a+1)) :
    MeasurePreserving (canonicalPairJointToUltimate pre post hv j)
      (jointMeasure d j.val (a-j.val) (canonicalPairExteriorCount pre post hv)) (cubeMeasure n) :=
  (slotReindex_cube_preserving _).comp (jointToCanonical_preserves _)

/-- Actual intermediate target domain, including all exterior arcs.
No unit-boundary factors or omitted exterior integrations. -/
def canonicalPairJointTargetRegion (j : Fin (a+1)) :
    Set (JointChart d j.val (a-j.val) (canonicalPairExteriorCount pre post hv)) :=
  targetRegion d j.val (a-j.val) ×ˢ exteriorRegion (canonicalPairExteriorArc pre post hv)

/-- The actual joint target's restricted product measure maps to the
final sorted canonical target column's chamber measure. -/
theorem canonicalPairJointToUltimate_preserving (j : Fin (a+1)) :
    MeasurePreserving (canonicalPairJointToUltimate pre post hv j)
      ((jointMeasure d j.val (a-j.val) (canonicalPairExteriorCount pre post hv)).restrict
        (canonicalPairJointTargetRegion pre post hv j))
      ((cubeMeasure n).restrict (orderedRayChamber (canonicalPairUltimateLabels pre post hv j))) := by
  let η := canonicalPairTargetEquiv pre post hv j
  let b := canonicalPairRawLabels pre post hv j
  have H := (jointToCanonical_preserves η).restrict_preimage (orderedRayChamber_open b).measurableSet
  have Hae := canonicalTarget_region_eq_ae η (exchangeA pre post hv) (exchangeB pre post hv)
    (Subtype.val ∘ canonicalPairExteriorArc pre post hv)
    b (canonicalPairTargetEquiv_compatible pre post hv j)
  have extReg : exteriorRegion (Subtype.val ∘ canonicalPairExteriorArc pre post hv) =
      exteriorRegion (canonicalPairExteriorArc pre post hv) := by
    ext t
    change (∀ i,t i∈Ioo (0:ℝ) 1) ∧
      (∀ i k,i<k ∧ (canonicalPairExteriorArc pre post hv i).val=
        (canonicalPairExteriorArc pre post hv k).val→t i<t k) ↔ _
    simp only [Subtype.val_inj]
    rfl
  rw [extReg] at Hae
  change canonicalPairJointTargetRegion pre post hv j =ᶠ[ae (jointMeasure d j.val (a-j.val) (canonicalPairExteriorCount pre post hv))]
      jointToCanonical η ⁻¹' orderedRayChamber b at Hae
  rw [←Measure.restrict_congr_set Hae] at H
  exact (canonicalPairTarget_slotReindex_measurePreserving pre post hv j).comp H

theorem canonicalPairJointToUltimate_integral (j : Fin (a+1)) (Kf : (Fin n→ℝ)→ℂ) :
    (∫ t in canonicalPairJointTargetRegion pre post hv j,
      Kf (canonicalPairJointToUltimate pre post hv j t)
        ∂jointMeasure d j.val (a-j.val) (canonicalPairExteriorCount pre post hv)) =
      ∫ t in orderedRayChamber (canonicalPairUltimateLabels pre post hv j), Kf t ∂cubeMeasure n :=
  (canonicalPairJointToUltimate_preserving pre post hv j).integral_comp' Kf

/-- The joint-to-final map is an actual reindexing of the unified slot
set (not just a measurable map with the same distribution). -/
def canonicalPairUltimateEquiv (j : Fin (a+1)) :
    Fin n≃JointIndex d j.val (a-j.val) (canonicalPairExteriorCount pre post hv) :=
  (canonicalPairTarget_ordered_swapEquiv pre post hv j).symm.trans
    (canonicalPairTargetEquiv pre post hv j)

theorem canonicalPairJointToUltimate_eq_jointToCanonical (j : Fin (a+1)) :
    canonicalPairJointToUltimate pre post hv j =
      jointToCanonical (canonicalPairUltimateEquiv pre post hv j) := by
  ext t i
  let π := canonicalPairTarget_ordered_swapEquiv pre post hv j
  have H := canonicalPairJointToUltimate_apply pre post hv j t (π.symm i)
  rw [Equiv.apply_symm_apply] at H
  rw [H,jointToCanonical_apply]
  rfl

/-- The variable matching after the fixed ray transposition also
satisfies the exact final target slot-order relation directly. -/
theorem canonicalPairJointArc_swap (j : Fin (a+1))
    (i : JointIndex d j.val (a-j.val) (canonicalPairExteriorCount pre post hv)) :
    Equiv.swap (exchangeB pre post hv) (exchangeA pre post hv)
      (jointTargetArc (exchangeA pre post hv) (exchangeB pre post hv)
        (Subtype.val ∘ canonicalPairExteriorArc pre post hv) i) =
      jointTargetArc (exchangeB pre post hv) (exchangeA pre post hv)
        (Subtype.val ∘ canonicalPairExteriorArc pre post hv) i := by
  rcases i with (i|i)|i
  · exact Equiv.swap_apply_right _ _
  · exact Equiv.swap_apply_left _ _
  · exact Equiv.swap_apply_of_ne_of_ne
      (canonicalPairExteriorArc pre post hv i).property.1
      (canonicalPairExteriorArc pre post hv i).property.2

theorem canonicalPairUltimateEquiv_compatible (j : Fin (a+1)) :
    targetOrderCompatibility (canonicalPairUltimateEquiv pre post hv j)
      (exchangeB pre post hv) (exchangeA pre post hv)
      (Subtype.val ∘ canonicalPairExteriorArc pre post hv)
      (canonicalPairUltimateLabels pre post hv j) := by
  let π := canonicalPairTarget_ordered_swapEquiv pre post hv j
  let η := canonicalPairTargetEquiv pre post hv j
  let b := canonicalPairRawLabels pre post hv j
  let b' := canonicalPairUltimateLabels pre post hv j
  let ρ := Equiv.swap (exchangeB pre post hv) (exchangeA pre post hv)
  have hlabel (i : Fin n) : b' i=ρ (b (π.symm i)) := by
    have H := canonicalPairTarget_ordered_swapEquiv_label pre post hv j (π.symm i)
    simpa [π,b,b',ρ,canonicalPairSwappedLabels] using H
  have hc := canonicalPairTargetEquiv_compatible pre post hv j
  refine ⟨?_,?_⟩
  · intro i
    change b' i=jointTargetArc (exchangeB pre post hv) (exchangeA pre post hv)
      (Subtype.val ∘ canonicalPairExteriorArc pre post hv) (η (π.symm i))
    rw [hlabel]
    change ρ (sortedRayAssignment (canonicalPairTarget pre post hv j) (π.symm i))=_
    rw [hc.1,canonicalPairJointArc_swap]
  · intro i k
    change b' i=b' k ∧ i<k ↔ jointTargetBefore (Subtype.val ∘ canonicalPairExteriorArc pre post hv)
      (η (π.symm i)) (η (π.symm k))
    have H (h : b (π.symm i)=b (π.symm k)) :
        π.symm i<π.symm k ↔ i<k := by
      have E := canonicalPairTarget_ordered_swapEquiv_order pre post hv j (π.symm i) (π.symm k) h
      simpa [π] using E
    rw [hlabel,hlabel,ρ.injective.eq_iff]
    exact (and_congr_right (fun h=>(H h).symm)).trans (hc.2 _ _)

end CanonicalSwap

section FinalGeometry
open AVCheck.ActualCanonicalBase AVCheck.ActualCanonicalEpsilonFamily
open AVCheck.ActualCanonicalRotationGeometry AVCheck.ActualEpsilonMotion
open AVCheck.ActualPeriodDilation AVCheck.ActualMovingContour
variable {K n a d : ℕ} (pre post : List ℕ) (hv : Valid K n (pair pre post a d))
variable (r : Fin K→ℝ) (hr : r∈positiveRadii K)

/-- The physical target points now use the rotated canonical base
without a further ray permutation: the final slot matching has
already absorbed the fixed swap. -/
theorem canonicalPairUltimate_hgeo (j : Fin (a+1))
    (i : JointIndex d j.val (a-j.val) (canonicalPairExteriorCount pre post hv)) :
    let A := exchangeA pre post hv
    let B := exchangeB pre post hv
    let F := canonicalEpsilonFamily r hr B A (exchangeB_lt_A pre post hv)
      (exchangeBA_adjacent pre post hv)
    rayEndpoints (fun k=>star (baseDirection B)*baseDirection k) r
      (jointTargetArc B A (Subtype.val ∘ canonicalPairExteriorArc pre post hv) i) =
        jointTargetTangents (d:=d) (j:=j.val) (b:=a-j.val)
          F.x F.R F.b (F.slope ∘ canonicalPairExteriorArc pre post hv)
          (F.length ∘ canonicalPairExteriorArc pre post hv) i := by
  dsimp only
  let A := exchangeA pre post hv
  let B := exchangeB pre post hv
  let F := canonicalEpsilonFamily r hr B A (exchangeB_lt_A pre post hv) (exchangeBA_adjacent pre post hv)
  let arc := canonicalPairExteriorArc pre post hv
  let q := jointTargetArc A B (Subtype.val ∘ arc) i
  have Hq := canonicalPairJointArc_swap pre post hv j i
  change rayEndpoints (fun k=>star (baseDirection B)*baseDirection k) r
      (jointTargetArc B A (Subtype.val ∘ arc) i) =
        jointTargetTangents F.x F.R F.b (F.slope ∘ arc) (F.length ∘ arc) i
  rw [←Hq]
  calc
    _ = star (baseDirection B)*rayEndpoints (@baseDirection K) r (Equiv.swap B A q) := by
      unfold rayEndpoints
      ring
    _ = exchangeEndpoint A B (exchangeAB_ne pre post hv) F q :=
      (canonicalExchangeEndpoint_aligned r hr B A (exchangeB_lt_A pre post hv)
        (exchangeBA_adjacent pre post hv) q).symm
    _ = _ := by
      rw [←exchangeEndpoint_normalized A B (exchangeAB_ne pre post hv) F]
      exact exchangeCanonical_hgeo A B (exchangeAB_ne pre post hv) F arc i

end FinalGeometry

section SlotRank
variable {n K : ℕ}

/-- Ordered fibre matching is unique. Thus the chosen slot map is a
determined finite map, independent of arbitrary choices of a
count-preserving permutation. -/
theorem orderedSlotEquiv_unique (b b' : Fin n→Fin K) (π ζ : Equiv.Perm (Fin n))
    (hp : ∀ i,b' (π i)=b i) (hz : ∀ i,b' (ζ i)=b i)
    (ho : ∀ i k,b i=b k→(i<k ↔ π i<π k))
    (hzord : ∀ i k,b i=b k→(i<k ↔ ζ i<ζ k)) :
    π=ζ := by
  classical
  let σ := π.trans ζ.symm
  have hLabel (i : Fin n) : b (σ i)=b i := by
    change b (ζ.symm (π i))=b i
    rw [←hz,Equiv.apply_symm_apply,hp]
  have hLabelInv (i : Fin n) : b (σ.symm i)=b i := by
    simpa only [Equiv.apply_symm_apply] using (hLabel (σ.symm i)).symm
  have hOrd (i k : Fin n) (h : b i=b k) : i<k ↔ σ i<σ k := by
    have he : b (σ i)=b (σ k) := by rw [hLabel,hLabel,h]
    have Hz := hzord (σ i) (σ k) he
    have eq (i : Fin n) : ζ (σ i)=π i := by simp [σ]
    rw [eq,eq] at Hz
    exact (ho i k h).trans Hz.symm
  have hFix (q : Fin K) (i : {i : Fin n // b i=q}) : σ i.val=i.val := by
    let F : {i : Fin n // b i=q} ≃ {i : Fin n // b i=q} := {
      toFun i := ⟨σ i.val,(hLabel i.val).trans i.property⟩
      invFun i := ⟨σ.symm i.val,(hLabelInv i.val).trans i.property⟩
      left_inv i := by apply Subtype.ext; exact σ.symm_apply_apply i.val
      right_inv i := by apply Subtype.ext; exact σ.apply_symm_apply i.val
    }
    have hStrict : StrictMono F := fun i k hik =>
      (hOrd i.val k.val (i.property.trans k.property.symm)).mp hik
    let O := hStrict.orderIsoOfSurjective F F.surjective
    have H : O=OrderIso.refl _ := Subsingleton.elim _ _
    exact congrArg (fun o : {i : Fin n // b i=q} ≃o _ => (o i).val) H
  apply Equiv.ext
  intro i
  exact ζ.symm_apply_eq.mp (hFix (b i) ⟨i,rfl⟩)

def fibreBeforeCard (f : Fin n→Fin K) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun k=>f k=f i ∧ k < i)).card

/-- The exact rank of a variable among earlier variables on its ray
is preserved by the ordered matching. -/
theorem fibreBeforeCard_preserved (b b' : Fin n→Fin K) (π : Equiv.Perm (Fin n))
    (hl : ∀ i,b' (π i)=b i)
    (ho : ∀ i k,b i=b k→(i<k ↔ π i<π k))
    (i : Fin n) :
    fibreBeforeCard b i=fibreBeforeCard b' (π i) := by
  unfold fibreBeforeCard
  simp_rw [Finset.card_filter]
  apply Fintype.sum_equiv π
  intro k
  rw [hl,hl]
  by_cases hk : b k=b i
  · simp [hk,ho k i hk]
  · simp [hk]

/-- Prefix count of all earlier ray labels. -/
def lowerPrefix (f : Fin n→Fin K) (q : Fin K) : ℕ :=
  (Finset.univ.filter (fun i=>f i<q)).card

theorem lowerPrefix_le (f : Fin n→Fin K) (q : Fin K) : lowerPrefix f q≤n :=
  (Finset.card_filter_le _ _).trans (by simp)

theorem lowerPrefix_iff (f : Fin n→Fin K) (hf : Monotone f) (q : Fin K) (i : Fin n) :
    f i<q ↔ i.val<lowerPrefix f q := by
  constructor
  · intro hi
    have E : Finset.Iic i ⊆ Finset.univ.filter (fun k=>f k < q) := by
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hf (Finset.mem_Iic.mp hk)).trans_lt hi⟩
    have H := Finset.card_mono E
    rw [Fin.card_Iic] at H
    exact H
  · intro hi
    by_contra hn
    have E : Finset.univ.filter (fun k=>f k < q) ⊆ Finset.Iio i := by
      intro k hk
      apply Finset.mem_Iio.mpr
      by_contra hi'
      have H := hf (le_of_not_gt hi')
      exact hn (H.trans_lt (Finset.mem_filter.mp hk).2)
    have H := Finset.card_mono E
    rw [Fin.card_Iio] at H
    exact (not_le.mpr hi) H

theorem lowerPrefix_le_index (f : Fin n→Fin K) (hf : Monotone f) (i : Fin n) :
    lowerPrefix f (f i) ≤ i.val :=
  le_of_not_gt (fun H=>lt_irrefl (f i) ((lowerPrefix_iff f hf (f i) i).mpr H))

/-- For a sorted ray assignment, each fibre occupies one contiguous
block, and the internal rank is the literal index minus the prefix
size. -/
theorem fibreBeforeCard_eq_index_sub_prefix (f : Fin n→Fin K)
    (hf : Monotone f) (i : Fin n) :
    fibreBeforeCard f i=i.val-lowerPrefix f (f i) := by
  have H (k : Fin n) : f k=f i ∧ k < i ↔
      lowerPrefix f (f i) ≤ k.val ∧ k.val < i.val := by
    constructor
    · rintro ⟨he,hk⟩
      refine ⟨?_,hk⟩
      apply le_of_not_gt
      intro hn
      have h := (lowerPrefix_iff f hf (f i) k).mpr hn
      exact (lt_irrefl (f i)) (he ▸ h)
    · rintro ⟨hp,hk⟩
      have hnot : ¬f k<f i := fun h=>(not_lt_of_ge hp) ((lowerPrefix_iff f hf (f i) k).mp h)
      exact ⟨le_antisymm (hf hk.le) (le_of_not_gt hnot),hk⟩
  unfold fibreBeforeCard
  simp_rw [H]
  exact card_band_fin n _ _ i.isLt.le (lowerPrefix_le_index f hf i)

/-- The exact numerical coordinate invariant of any ordered
matching between monotone assignments after an injective label map. -/
theorem orderedSlot_position_rank (b b' : Fin n→Fin K) (ρ : Equiv.Perm (Fin K))
    (π : Equiv.Perm (Fin n))
    (hb : Monotone b) (hb' : Monotone b')
    (hl : ∀ i,b' (π i)=ρ (b i))
    (ho : ∀ i k,b i=b k→(i<k ↔ π i<π k))
    (i : Fin n) :
    i.val-lowerPrefix b (b i)=(π i).val-lowerPrefix b' (ρ (b i)) := by
  have hRank : fibreBeforeCard b i=fibreBeforeCard b' (π i) := by
    unfold fibreBeforeCard
    simp_rw [Finset.card_filter]
    apply Fintype.sum_equiv π
    intro k
    simp only [hl,ρ.injective.eq_iff]
    by_cases hk : b k=b i
    · simp [hk,ho k i hk]
    · simp [hk]
  rw [fibreBeforeCard_eq_index_sub_prefix b hb i,
    fibreBeforeCard_eq_index_sub_prefix b' hb' (π i),hl] at hRank
  exact hRank

/-- Counting all variables on rays below q commutes with the actual
slot map and a ray relabelling. -/
theorem lowerPrefix_reindex (b b' : Fin n→Fin K) (ρ : Equiv.Perm (Fin K))
    (π : Equiv.Perm (Fin n)) (hl : ∀ i,b' (π i)=ρ (b i)) (q : Fin K) :
    lowerPrefix b' q=(Finset.univ.filter (fun i=>ρ (b i)<q)).card := by
  unfold lowerPrefix
  simp_rw [Finset.card_filter]
  symm
  apply Fintype.sum_equiv π
  intro i
  rw [hl]

theorem count_reindex_ordered (b b' : Fin n→Fin K) (ρ : Equiv.Perm (Fin K))
    (π : Equiv.Perm (Fin n)) (hl : ∀ i,b' (π i)=ρ (b i)) (q : Fin K) :
    count b' q=count b (ρ.symm q) := by
  simp only [count,Fintype.card_subtype]
  simp_rw [Finset.card_filter]
  symm
  apply Fintype.sum_equiv π
  intro i
  simp only [hl,Equiv.apply_eq_iff_eq_symm_apply]

/-- For adjacent ray labels, the upper prefix is exactly the lower
prefix plus the number of variables on the lower ray. -/
theorem lowerPrefix_adjacent (b : Fin n→Fin K) (B A : Fin K)
    (h : A.val=B.val+1) :
    lowerPrefix b A=lowerPrefix b B+count b B := by
  have H (q : Fin K) : q < A ↔ q < B ∨ q=B := by
    change q.val < A.val ↔ q.val < B.val ∨ q=B
    rw [Fin.ext_iff]
    omega
  unfold lowerPrefix count
  rw [Fintype.card_subtype]
  let U := Finset.univ.filter (fun i=>b i < B)
  let V := Finset.univ.filter (fun i=>b i=B)
  have E : Finset.univ.filter (fun i=>b i < A)=U∪V := by
    ext i
    simp [U,V,H]
  have hdisj : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have H1 : b i < B := (Finset.mem_filter.mp hi).2
    have H2 : b i=B := (Finset.mem_filter.mp hj).2
    exact (lt_irrefl B) (H2 ▸ H1)
  rw [E,Finset.card_union_of_disjoint hdisj]

/-- The only prefix boundary changed by swapping two adjacent rays
is the boundary strictly between the two. -/
theorem adjacent_swap_lt_iff (B A q k : Fin K)
    (h : A.val=B.val+1) (hq : q≠A) :
    Equiv.swap B A k < q ↔ k < q := by
  have hqa : q.val≠A.val := fun H=>hq (Fin.ext H)
  by_cases hkB : k=B
  · subst k
    rw [Equiv.swap_apply_left]
    change A.val<q.val ↔ B.val<q.val
    omega
  · by_cases hkA : k=A
    · subst k
      rw [Equiv.swap_apply_right]
      change B.val<q.val ↔ A.val<q.val
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne hkB hkA]

theorem lowerPrefix_swap_unchanged (b b' : Fin n→Fin K) (B A : Fin K)
    (π : Equiv.Perm (Fin n)) (hl : ∀ i,b' (π i)=Equiv.swap B A (b i))
    (h : A.val=B.val+1) (q : Fin K) (hq : q≠A) :
    lowerPrefix b' q=lowerPrefix b q := by
  rw [lowerPrefix_reindex b b' (Equiv.swap B A) π hl q]
  unfold lowerPrefix
  simp_rw [adjacent_swap_lt_iff B A q _ h hq]

/-- Exact block-shift formula for an ordered relabelling of two
adjacent ray fibres in sorted assignments. -/
theorem orderedSwap_index (b b' : Fin n→Fin K) (B A : Fin K)
    (π : Equiv.Perm (Fin n)) (hb : Monotone b) (hb' : Monotone b')
    (hl : ∀ i,b' (π i)=Equiv.swap B A (b i))
    (ho : ∀ i k,b i=b k→(i<k ↔ π i<π k))
    (hAdj : A.val=B.val+1) (i : Fin n) :
    (π i).val =
      if b i=B then i.val+count b A
      else if b i=A then i.val-count b B else i.val := by
  have hBA : B≠A := fun H=> by have H' := congrArg Fin.val H; omega
  have Hrank := orderedSlot_position_rank b b' (Equiv.swap B A) π hb hb' hl ho i
  have Hlo := lowerPrefix_le_index b hb i
  have Hhi := lowerPrefix_le_index b' hb' (π i)
  rw [hl] at Hhi
  have HB := lowerPrefix_swap_unchanged b b' B A π hl hAdj B hBA
  have HA := lowerPrefix_adjacent b B A hAdj
  have HA' := lowerPrefix_adjacent b' B A hAdj
  have HC := count_reindex_ordered b b' (Equiv.swap B A) π hl B
  rw [Equiv.symm_swap,Equiv.swap_apply_left] at HC
  by_cases hiB : b i=B
  · rw [if_pos hiB]
    rw [hiB,Equiv.swap_apply_left] at Hrank Hhi
    rw [hiB] at Hlo
    rw [HA',HB,HC] at Hrank Hhi
    omega
  · by_cases hiA : b i=A
    · rw [if_neg hiB,if_pos hiA]
      rw [hiA,Equiv.swap_apply_right] at Hrank Hhi
      rw [hiA,HA] at Hlo
      rw [HA,HB] at Hrank
      rw [HB] at Hhi
      omega
    · simp only [hiB,hiA,if_false]
      rw [Equiv.swap_apply_of_ne_of_ne hiB hiA] at Hrank Hhi
      have H := lowerPrefix_swap_unchanged b b' B A π hl hAdj (b i) hiA
      rw [H] at Hrank Hhi
      omega

end SlotRank

section LiteralBlockShift
variable {K n a d : ℕ} (pre post : List ℕ) (hv : Valid K n (pair pre post a d))

/-- The two adjacent blocks are shifted by their exact occupancies;
all exterior variable indices are fixed. This is the literal finite
formula for the chosen ordered variable permutation. -/
theorem canonicalPairTarget_ordered_swapEquiv_index (j : Fin (a+1)) (i : Fin n) :
    (canonicalPairTarget_ordered_swapEquiv pre post hv j i).val =
      if canonicalPairRawLabels pre post hv j i=exchangeB pre post hv then i.val+(d+j.val)
      else if canonicalPairRawLabels pre post hv j i=exchangeA pre post hv then i.val-(a-j.val)
      else i.val := by
  have H := orderedSwap_index (canonicalPairRawLabels pre post hv j)
    (canonicalPairUltimateLabels pre post hv j) (exchangeB pre post hv) (exchangeA pre post hv)
    (canonicalPairTarget_ordered_swapEquiv pre post hv j)
    (sortedRayAssignment_monotone (canonicalPairTarget pre post hv j))
    (sortedRayAssignment_monotone (targetComposition pre post a d hv
      ⟨d+j.val,by have hj:=j.isLt; omega⟩))
    (canonicalPairTarget_ordered_swapEquiv_label pre post hv j)
    (canonicalPairTarget_ordered_swapEquiv_order pre post hv j) rfl i
  have HA : count (canonicalPairRawLabels pre post hv j) (exchangeA pre post hv)=d+j.val := by
    change count (sortedRayAssignment (canonicalPairTarget pre post hv j)) _=_
    rw [count,Fintype.card_subtype,sortedRayAssignment_filter_getD]
    exact pair_getD_A pre post (a-j.val) (d+j.val)
  have HB : count (canonicalPairRawLabels pre post hv j) (exchangeB pre post hv)=a-j.val := by
    change count (sortedRayAssignment (canonicalPairTarget pre post hv j)) _=_
    rw [count,Fintype.card_subtype,sortedRayAssignment_filter_getD]
    exact pair_getD_B pre post (a-j.val) (d+j.val)
  rwa [HA,HB] at H

end LiteralBlockShift

end AVCheck.ActualOrderedSlotReindex
