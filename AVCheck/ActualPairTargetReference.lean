import AVCheck.ActualCanonicalRotationGeometry
import AVCheck.ActualStraightScaledReference
import AVCheck.ActualTerminalPairColumn
import AVCheck.ActualCanonicalExchangeAssembly
import AVCheck.ActualSlotLogReindex
import AVCheck.ActualOrderedSlotReindex

/-! Actual target reference comparison. The aligned terminal target
column is a genuine normalized canonical-ray period in its physical
terminal coordinates. Rotating it back multiplies every row by the
same explicit scalar, and the lifted branches of the reindexed
canonical star differ by a single common exponent. -/
namespace AVCheck.ActualPairTargetReference
noncomputable section
open Set Complex
open scoped BigOperators
open AVCheck.ActualCanonicalRotationGeometry AVCheck.ActualCanonicalEpsilonFamily
open AVCheck.ActualCanonicalExchangeInitial AVCheck.ActualCanonicalExchangeAssembly
open AVCheck.ActualExchangeSourceOrder AVCheck.ActualExchangeCellLimits
open AVCheck.ActualCanonicalTargetOcc AVCheck.ActualTerminalPairColumn
open AVCheck.ActualCanonicalBase AVCheck.ActualCanonicalEndpoint
open AVCheck.ActualStraightTransport AVCheck.ActualStraightScaledReference
open AVCheck.ActualCurvedRotation AVCheck.ActualCurvedTarget AVCheck.ActualOccTopPerm
open AVCheck.ActualEpsilonMotion AVCheck.ActualPeriodBasis AVCheck.ActualPeriodBasisBridge
open AVCheck.ActualPeriodIndependence AVCheck.ActualPeriodDilation
open AVCheck.ActualHorizontalTransport AVCheck.ActualTransportODE
open AVCheck.ActualHighIdentification AVCheck.ActualSymmetricWeights AVCheck.Uniqueness
open AVCheck.ActualExchangeLimit
set_option maxHeartbeats 500000
set_option maxRecDepth 10000
variable {K n L k a d : ℕ}

/-- Unit, distinct directions with positive radii determine an actual
embedded straight star. No extra separation hypothesis on the source
geometric target is needed. -/
def normalizedReferenceStar (v : Fin K→ℂ) (hv : ∀ i,‖v i‖=1)
    (hinj : Function.Injective v) (r : Fin K→ℝ) (hr : r∈positiveRadii K) : StraightStar K where
  ends := rayEndpoints v r
  nonzero := rayEndpoints_ne_zero v hv r hr
  separate := by
    intro i j hij u w hu hw H
    have Hu : 0<u*r i := mul_pos hu (hr i)
    have Hw : 0<w*r j := mul_pos hw (hr j)
    have E : ((u*r i:ℝ):ℂ)*v i=((w*r j:ℝ):ℂ)*v j := by
      unfold rayEndpoints at H
      push_cast
      simpa only [mul_assoc] using H
    have hnorm := congrArg norm E
    have he : u*r i=w*r j := by
      simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Hu,abs_of_pos Hw,abs_of_pos hu,abs_of_pos hw,abs_of_pos (hr i),abs_of_pos (hr j),hv,mul_one] using hnorm
    rw [←he] at E
    exact hij (hinj (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Hu.ne') E))

variable {c₀ : ℝ} (D : CanonicalExchangeInitial L k c₀) (pre post : List ℕ)
variable (hv : Valid (L+1) (k+1) (pair pre post a d))

/-- The actual common canonical exchange family, exactly as in the
terminal epsilon calculation. -/
def pairReferenceFamily : EpsilonFamily (ExchangeExterior (exchangeA pre post hv) (exchangeB pre post hv)) :=
  canonicalEpsilonFamily D.radii D.positive (exchangeB pre post hv) (exchangeA pre post hv)
    (exchangeB_lt_A pre post hv) (exchangeBA_adjacent pre post hv)

/-- The physical terminal ray labels are restored by this adjacent
swap; the common origin stays fixed in the puncture permutation. -/
def pairReferenceSwap : Equiv.Perm (Fin (L+1)) :=
  Equiv.swap (exchangeB pre post hv) (exchangeA pre post hv)

def pairReferencePunctureSwap : Equiv.Perm (Fin (L+2)) :=
  extendPermutation (pairReferenceSwap pre post hv)

theorem pairReferencePunctureSwap_eq :
    pairReferencePunctureSwap pre post hv =
      Equiv.swap (exchangeB pre post hv).succ (exchangeA pre post hv).succ :=
  extendPermutation_swap _ _

theorem pairReferencePunctureSwap_symm :
    (pairReferencePunctureSwap pre post hv).symm=pairReferencePunctureSwap pre post hv := by
  rw [pairReferencePunctureSwap_eq]
  rfl

theorem pairReferencePunctureSwap_occ (x : Occ (L+2) (k+1)) :
    permOcc (pairReferencePunctureSwap pre post hv)
      (permOcc (pairReferencePunctureSwap pre post hv) x)=x := by
  have H := permOcc_inv (pairReferencePunctureSwap pre post hv) x
  rw [pairReferencePunctureSwap_symm pre post hv] at H
  exact H

/-- Inverse alignment is the same common scalar as the final curved
rotation, with the actual continuously chosen logarithm. -/
def pairReferenceScalar : ℂ := baseDirection (exchangeB pre post hv)

def pairReferenceLog : ℂ := Complex.log (pairReferenceScalar pre post hv)

theorem pairReferenceScalar_ne_zero : pairReferenceScalar pre post hv≠0 := by
  intro h
  have H := baseDirection_norm (exchangeB pre post hv)
  change ‖pairReferenceScalar pre post hv‖=1 at H
  rw [h,norm_zero] at H
  norm_num at H

theorem pairReferenceLog_exp :
    Complex.exp (pairReferenceLog pre post hv)=pairReferenceScalar pre post hv :=
  Complex.exp_log (pairReferenceScalar_ne_zero pre post hv)

/-- Literal homogeneous rotation exponent, with the tangent and
pole factors cancelling as in the actual curved column transport. -/
def pairReferenceRotationExponent : ℂ :=
  complexDegree (k+1) (L+2) * pairReferenceLog pre post hv

theorem pairReferenceRotationExponent_eq :
    pairReferenceRotationExponent pre post hv =
      pairReferenceLog pre post hv * (((k:ℂ)+1)*(((L:ℂ)+2)+k)) := by
  unfold pairReferenceRotationExponent
  rw [complexDegree_eq]
  push_cast
  ring

def pairReferenceDirections : Fin (L+1)→ℂ :=
  exchangeDirections (exchangeA pre post hv) (exchangeB pre post hv)
    (exchangeAB_ne pre post hv) (pairReferenceFamily D pre post hv)

def pairReferenceRadii : Fin (L+1)→ℝ :=
  exchangeRadii (exchangeA pre post hv) (exchangeB pre post hv)
    (exchangeAB_ne pre post hv) (pairReferenceFamily D pre post hv)

theorem pairReferenceDirections_unit : ∀ i,‖pairReferenceDirections D pre post hv i‖=1 :=
  exchangeDirections_unit _ _ _ _

theorem pairReferenceDirections_inj : Function.Injective (pairReferenceDirections D pre post hv) :=
  exchangeDirections_injective _ _ _ _

theorem pairReferenceRadii_pos : pairReferenceRadii D pre post hv∈positiveRadii (L+1) :=
  exchangeRadii_positive _ _ _ _

def pairReferenceStar : StraightStar (L+1) :=
  normalizedReferenceStar (pairReferenceDirections D pre post hv)
    (pairReferenceDirections_unit D pre post hv) (pairReferenceDirections_inj D pre post hv)
    (pairReferenceRadii D pre post hv) (pairReferenceRadii_pos D pre post hv)

def pairReferenceAssignment (j : Fin (a+1)) : Fin (k+1)→Fin (L+1) :=
  sortedRayAssignment (canonicalPairTarget pre post hv j)

def pairReferenceChart (j : Fin (a+1)) :
    CoherentChart (pairReferenceStar D pre post hv).ends (pairReferenceAssignment pre post hv j) :=
  canonicalCoherent (pairReferenceDirections D pre post hv)
    (pairReferenceDirections_unit D pre post hv) (pairReferenceDirections_inj D pre post hv)
    (pairReferenceAssignment pre post hv j) (pairReferenceRadii D pre post hv)
    (pairReferenceRadii_pos D pre post hv)

/-- The actual aligned target ends, after the inverse common rotation,
are exactly the original canonical ends with the two ray labels
interchanged, including their literal radii. -/
theorem pairReferenceStar_rotate :
    (fun i=>pairReferenceScalar pre post hv*(pairReferenceStar D pre post hv).ends i) =
      rayEndpoints baseDirection D.radii ∘ pairReferenceSwap pre post hv := by
  funext q
  unfold pairReferenceStar normalizedReferenceStar pairReferenceDirections pairReferenceRadii
  simp only
  rw [exchangeEndpoint_normalized]
  have H := canonicalExchangeEndpoint_aligned D.radii D.positive
    (exchangeB pre post hv) (exchangeA pre post hv)
    (exchangeB_lt_A pre post hv) (exchangeBA_adjacent pre post hv) q
  change exchangeEndpoint (exchangeA pre post hv) (exchangeB pre post hv)
      (exchangeAB_ne pre post hv) (pairReferenceFamily D pre post hv) q =
      star (pairReferenceScalar pre post hv)*
        rayEndpoints baseDirection D.radii (pairReferenceSwap pre post hv q) at H
  rw [H,←mul_assoc]
  have He : pairReferenceScalar pre post hv*star (pairReferenceScalar pre post hv)=1 := by
    rw [Complex.star_def,Complex.mul_conj]
    simp [Complex.normSq_eq_norm_sq,pairReferenceScalar,baseDirection_norm]
  rw [He,one_mul,Function.comp_apply]

def pairRotatedReferenceChart (j : Fin (a+1)) :
    CoherentChart (rayEndpoints baseDirection D.radii∘pairReferenceSwap pre post hv)
      (pairReferenceAssignment pre post hv j) :=
  (scaledCoherent (pairReferenceChart D pre post hv j) (pairReferenceScalar pre post hv)
    (pairReferenceLog pre post hv) (pairReferenceLog_exp pre post hv)).cast
      (pairReferenceStar_rotate D pre post hv)

theorem pairTargetValue_referenceColumn (j : Fin (a+1)) (x : Occ (L+2) (k+1)) (c : ℂ) :
    pairTargetValue pre post hv (pairReferenceFamily D pre post hv)
      (pairRowEquiv pre post hv ∘ representative x) (d+j.val) c =
      complexStraightColumn (pairReferenceChart D pre post hv j).toStraightBranchChart c x := by
  rw [pairTargetValue_at]
  unfold pairTargetRow
  have he : exchangePunctureEquiv (exchangeA pre post hv) (exchangeB pre post hv)
      (exchangeAB_ne pre post hv) ∘ (pairRowEquiv pre post hv∘representative x)=representative x := by
    funext t; simp [pairRowEquiv]
  rw [he]
  rw [canonicalTargetRow_occ _ _ _ _ _ (exchangeRadii_positive _ _ (exchangeAB_ne pre post hv) _),
    representative_occurrence]
  exact (congrFun (canonical_complexStraightColumn_weighted (pairReferenceDirections D pre post hv)
    (pairReferenceDirections_unit D pre post hv) (pairReferenceDirections_inj D pre post hv)
    (pairReferenceAssignment pre post hv j) (pairReferenceRadii D pre post hv)
    (pairReferenceRadii_pos D pre post hv) c) x).symm

/-- Literal common rotation of the actual pair target, with the
canonical exponent at its restored physical row. -/
theorem pairTargetValue_rotatedReference (j : Fin (a+1)) (x : Occ (L+2) (k+1))
    (c : ℂ) (hc : c∈rightHalfPlane) :
    Complex.exp (c*pairReferenceRotationExponent pre post hv) *
      pairTargetValue pre post hv (pairReferenceFamily D pre post hv)
        (pairRowEquiv pre post hv∘representative x) (d+j.val) c =
      complexStraightColumn (pairRotatedReferenceChart D pre post hv j).toStraightBranchChart c x := by
  rw [pairTargetValue_referenceColumn]
  have H := congrFun (complexScaled_column_eq (pairReferenceStar D pre post hv)
    (pairReferenceAssignment pre post hv j) (pairReferenceChart D pre post hv j)
    (pairReferenceScalar pre post hv) (pairReferenceLog pre post hv)
    (pairReferenceLog_exp pre post hv) c hc) x
  simp only [Pi.smul_apply,smul_eq_mul] at H
  unfold pairReferenceRotationExponent
  have E := complexStraightRow_cast (pairReferenceStar_rotate D pre post hv)
    (scaledCoherent (pairReferenceChart D pre post hv j) (pairReferenceScalar pre post hv)
      (pairReferenceLog pre post hv) (pairReferenceLog_exp pre post hv)) (representative x) c
  change complexStraightColumn (pairRotatedReferenceChart D pre post hv j).toStraightBranchChart c x =
      complexStraightColumn (scaledCoherent (pairReferenceChart D pre post hv j)
        (pairReferenceScalar pre post hv) (pairReferenceLog pre post hv)
        (pairReferenceLog_exp pre post hv)).toStraightBranchChart c x at E
  rw [E,H]
  congr 1
  ring

/-- Here the target assignment is the physical swap of the literal
terminal target tuple. It has the right ray occupations but is not
yet sorted by ray; this isolates the variable sorting step. -/
def unsortedRestoredTarget (j : Fin (a+1)) : Fin (k+1)→Fin (L+1) :=
  pairReferenceSwap pre post hv ∘ pairReferenceAssignment pre post hv j

theorem pairTarget_rotated_unsorted (j : Fin (a+1)) :
    ∃ T : ℂ,∀ c∈rightHalfPlane,∀ β : Occ (L+2) (k+1),
      Complex.exp (c*pairReferenceRotationExponent pre post hv) *
        pairTargetValue pre post hv (pairReferenceFamily D pre post hv)
          (pairRowEquiv pre post hv ∘ representative (permOcc (pairReferencePunctureSwap pre post hv) β))
          (d+j.val) c =
        Complex.exp (c*T) *
          (canonicalWeightedEndpoint baseDirection baseDirection_norm (baseDirection_injective (L+1))
            (unsortedRestoredTarget pre post hv j) D.radii D.positive).value c β := by
  obtain ⟨T,hT⟩ := final_reference_phase D.radii D.positive (pairReferenceSwap pre post hv)
    (pairReferenceAssignment pre post hv j) (pairRotatedReferenceChart D pre post hv j)
  refine ⟨T,fun c hc β=>?_⟩
  rw [pairTargetValue_rotatedReference D pre post hv j _ c hc]
  have H := hT c hc (permOcc (pairReferencePunctureSwap pre post hv) β)
  change _ = Complex.exp (c*T) *
    (canonicalWeightedEndpoint baseDirection baseDirection_norm (baseDirection_injective (L+1))
      (unsortedRestoredTarget pre post hv j) D.radii D.positive).value c
      (permOcc (pairReferencePunctureSwap pre post hv) (permOcc (pairReferencePunctureSwap pre post hv) β)) at H
  rw [pairReferencePunctureSwap_occ pre post hv β] at H
  exact H


open AVCheck.ActualSlotLogReindex AVCheck.ActualOrderedSlotReindex

/-- The sorted assignment of the genuine canonical target at occupancy
d+j, and the actual order-preserving permutation within each fibre. -/
def sortedRestoredTarget (j : Fin (a+1)) : Fin (k+1)→Fin (L+1) :=
  canonicalPairUltimateLabels pre post hv j

def targetSlotPermutation (j : Fin (a+1)) : Equiv.Perm (Fin (k+1)) :=
  canonicalPairTarget_ordered_swapEquiv pre post hv j

theorem targetSlotPermutation_labels (j : Fin (a+1)) (i : Fin (k+1)) :
    sortedRestoredTarget pre post hv j (targetSlotPermutation pre post hv j i) =
      unsortedRestoredTarget pre post hv j i :=
  canonicalPairTarget_ordered_swapEquiv_label pre post hv j i

theorem targetSlotPermutation_order (j : Fin (a+1)) (i i' : Fin (k+1))
    (h : unsortedRestoredTarget pre post hv j i=unsortedRestoredTarget pre post hv j i') :
    i < i' ↔ targetSlotPermutation pre post hv j i < targetSlotPermutation pre post hv j i' :=
  canonicalPairTarget_ordered_swapEquiv_order_swapped pre post hv j i i' h

def unsortedBaseChart (j : Fin (a+1)) :
    CoherentChart (rayEndpoints baseDirection D.radii) (unsortedRestoredTarget pre post hv j) :=
  canonicalCoherent baseDirection baseDirection_norm (baseDirection_injective (L+1))
    (unsortedRestoredTarget pre post hv j) D.radii D.positive

def sortedBaseChart (j : Fin (a+1)) :
    CoherentChart (rayEndpoints baseDirection D.radii) (sortedRestoredTarget pre post hv j) :=
  canonicalCoherent baseDirection baseDirection_norm (baseDirection_injective (L+1))
    (sortedRestoredTarget pre post hv j) D.radii D.positive

/-- A concrete row-independent exponent for the final actual variable
sorting step, evaluated once on the fixed ordered chamber sample.
In particular it is independent of the complex coupling parameter. -/
def pairSortExponent (j : Fin (a+1)) : ℂ :=
  slotCompareShift (targetSlotPermutation pre post hv j) (rayEndpoints baseDirection D.radii)
    (sortedBaseChart D pre post hv j) (unsortedBaseChart D pre post hv j)

theorem canonicalTargetValue_at_sortedCut (j : Fin (a+1)) (β : Occ (L+2) (k+1)) (c : ℂ) :
    canonicalTargetValue D pre post a d hv (d+j.val) β c =
      (canonicalWeightedEndpoint baseDirection baseDirection_norm (baseDirection_injective (L+1))
        (sortedRestoredTarget pre post hv j) D.radii D.positive).value c β := by
  classical
  have h : d+j.val<a+d+1 := by have hj:=j.isLt; omega
  unfold canonicalTargetValue
  rw [dif_pos h]
  rfl

/-- Exact final sorting of the reference target period. This uses the
literal slot permutation and its product-measure COV, including each
reversed-pair logarithm shift proved in ActualSlotLogReindex. -/
theorem unsortedTarget_sortedCut (j : Fin (a+1)) (β : Occ (L+2) (k+1)) (c : ℂ) :
    (canonicalWeightedEndpoint baseDirection baseDirection_norm (baseDirection_injective (L+1))
      (unsortedRestoredTarget pre post hv j) D.radii D.positive).value c β =
      Complex.exp (c*pairSortExponent D pre post hv j) *
        canonicalTargetValue D pre post a d hv (d+j.val) β c := by
  rw [canonicalTargetValue_at_sortedCut]
  rw [←canonical_complexStraightColumn_weighted baseDirection baseDirection_norm (baseDirection_injective (L+1))
      (unsortedRestoredTarget pre post hv j) D.radii D.positive c,
    ←canonical_complexStraightColumn_weighted baseDirection baseDirection_norm (baseDirection_injective (L+1))
      (sortedRestoredTarget pre post hv j) D.radii D.positive c]
  exact complexStraightRow_slot_reindex_phase_explicit (targetSlotPermutation pre post hv j)
    (targetSlotPermutation_labels pre post hv j) (targetSlotPermutation_order pre post hv j)
    (rayEndpoints baseDirection D.radii) (sortedBaseChart D pre post hv j)
    (unsortedBaseChart D pre post hv j) (representative β) c

/-- The actual pair target after the entire common inverse rotation
and literal variable sorting is the genuine canonical basis target,
up to one fixed exponential phase for the entire column. -/
theorem pairTarget_rotated_sorted (j : Fin (a+1)) :
    ∃ T : ℂ,∀ c∈rightHalfPlane,∀ β : Occ (L+2) (k+1),
      Complex.exp (c*pairReferenceRotationExponent pre post hv) *
        pairTargetValue pre post hv (pairReferenceFamily D pre post hv)
          (pairRowEquiv pre post hv ∘ representative (permOcc (pairReferencePunctureSwap pre post hv) β))
          (d+j.val) c =
        Complex.exp (c*T) * canonicalTargetValue D pre post a d hv (d+j.val) β c := by
  obtain ⟨T,hT⟩ := pairTarget_rotated_unsorted D pre post hv j
  refine ⟨T+pairSortExponent D pre post hv j,fun c hc β=>?_⟩
  rw [hT c hc β,unsortedTarget_sortedCut D pre post hv j β c,mul_add,Complex.exp_add]
  ring

/-- The same comparison before adding the common source rotation.
This is the exact form required by the cut-dependent chamber phase
assembly: the exponent is T_j minus the one common rotation exponent. -/
theorem pairTarget_unrotated_sorted (j : Fin (a+1)) :
    ∃ T : ℂ,∀ β : Occ (L+2) (k+1),∀ c∈rightHalfPlane,
      pairTargetValue pre post hv (pairReferenceFamily D pre post hv)
        (pairRowEquiv pre post hv ∘ representative (permOcc (pairReferencePunctureSwap pre post hv) β))
        (d+j.val) c =
      Complex.exp (c*T)*canonicalTargetValue D pre post a d hv (d+j.val) β c := by
  obtain ⟨T,hT⟩ := pairTarget_rotated_sorted D pre post hv j
  let R := pairReferenceRotationExponent pre post hv
  refine ⟨T-R,fun β c hc=>?_⟩
  have H := hT c hc β
  change Complex.exp (c*R)*_=_ at H
  have Hn : Complex.exp (c*R)≠0 := Complex.exp_ne_zero _
  apply mul_left_cancel₀ Hn
  rw [H,←mul_assoc,←Complex.exp_add]
  congr 1
  congr 1
  ring

/-- All cut comparison exponents are chosen once, uniformly for
every row and every complex parameter in the right half-plane. -/
theorem actual_pairTarget_rotated_comparisons :
    ∃ T : Fin (a+1)→ℂ,∀ j : Fin (a+1),∀ β : Occ (L+2) (k+1),∀ c∈rightHalfPlane,
      Complex.exp (c*pairReferenceRotationExponent pre post hv) *
      pairTargetValue pre post hv (pairReferenceFamily D pre post hv)
        (pairRowEquiv pre post hv ∘ representative (permOcc (pairReferencePunctureSwap pre post hv) β))
        (d+j.val) c =
        Complex.exp (c*T j)*canonicalTargetValue D pre post a d hv (d+j.val) β c := by
  choose T hT using fun j : Fin (a+1)=>pairTarget_rotated_sorted D pre post hv j
  exact ⟨T,fun j β c hc=>hT j c hc β⟩

theorem actual_pairTarget_unrotated_comparisons :
    ∃ T : Fin (a+1)→ℂ,∀ j : Fin (a+1),∀ β : Occ (L+2) (k+1),∀ c∈rightHalfPlane,
      pairTargetValue pre post hv (pairReferenceFamily D pre post hv)
        (pairRowEquiv pre post hv ∘ representative (permOcc (pairReferencePunctureSwap pre post hv) β))
        (d+j.val) c =
      Complex.exp (c*T j)*canonicalTargetValue D pre post a d hv (d+j.val) β c := by
  choose T hT using fun j : Fin (a+1)=>pairTarget_unrotated_sorted D pre post hv j
  exact ⟨T,hT⟩

end
end AVCheck.ActualPairTargetReference
