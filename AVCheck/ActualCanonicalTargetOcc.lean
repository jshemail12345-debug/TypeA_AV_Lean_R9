import AVCheck.ActualExchangeCellLimits
import AVCheck.ActualCanonicalBasis

namespace AVCheck.ActualCanonicalTargetOcc
noncomputable section
open MeasureTheory Set
open scoped BigOperators
open AVCheck.ActualCanonicalEndpoint AVCheck.ActualCanonicalAnalytic AVCheck.ActualCanonicalBasis
open AVCheck.ActualCanonicalFlux AVCheck.ActualPeriods AVCheck.ActualContourTransport
open AVCheck.ActualPeriodBasis AVCheck.ActualPeriodBasisBridge AVCheck.ActualPeriodIndependence
open AVCheck.ActualExchangeCellLimits AVCheck.ActualSymmetricWeights AVCheck.ActualTopSymbol
open AVCheck.ActualHorizontalTransport AVCheck.ActualOccupancyCasimir AVCheck.ActualTransportODE
variable {K n : ℕ}

theorem averagedParameterAmplitude_perm {a : Fin K→ℂ} {b : Fin n→Fin K}
    (S : ActualRaySheet a b) (l : Fin n→Fin (K+1)) (r : Fin K→ℝ) (t : Fin n→ℝ)
    (σ : Equiv.Perm (Fin n)) :
    averagedParameterAmplitude S (l∘σ) r t=averagedParameterAmplitude S l r t := by
  unfold averagedParameterAmplitude
  congr 1
  let E : Equiv.Perm (Equiv.Perm (Fin n)) := {
    toFun π:=π.trans σ
    invFun π:=π.trans σ.symm
    left_inv π:=by ext i; simp
    right_inv π:=by ext i; simp }
  exact Equiv.sum_comp E (fun π=>parameterAmplitude S (l∘π) r t)

theorem averagedParameterAmplitude_occ {a : Fin K→ℂ} {b : Fin n→Fin K}
    (S : ActualRaySheet a b) (l l' : Fin n→Fin (K+1)) (r : Fin K→ℝ) (t : Fin n→ℝ)
    (h : occurrence l=occurrence l') :
    averagedParameterAmplitude S l r t=averagedParameterAmplitude S l' r t := by
  obtain ⟨π,hπ⟩ := (count_eq_iff_perm l' l).mp (congrArg Subtype.val h.symm)
  have he : l'=l ∘ π := funext fun i=>(hπ i).symm
  rw [he,averagedParameterAmplitude_perm]

/-- The literal survivor target for an arbitrary row label is the
true occupation-coordinate canonical column, without a sorting
assumption on the row representatives. -/
theorem canonicalTargetRow_occ (a : Fin K→ℂ) (ha : ∀ i,‖a i‖=1)
    (hinj : Function.Injective a) (b : Fin (n+1)→Fin K)
    (r : Fin K→ℝ) (hr : r∈positiveRadii K) (l : Fin (n+1)→Fin (K+1)) (c : ℂ) :
    canonicalTargetRow a ha hinj b r l c =
      (canonicalWeightedEndpoint a ha hinj b r hr).value c (occurrence l) := by
  unfold canonicalTargetRow
  change (∫ t in orderedRayChamber b,weightedExp
    (averagedParameterAmplitude (canonicalRaySheet a ha hinj b) l r t)
    (parameterLog (canonicalRaySheet a ha hinj b) r t) c ∂cubeMeasure (n+1)) =
    ∫ t in orderedRayChamber b,weightedExp
      (averagedParameterAmplitude (canonicalRaySheet a ha hinj b) (representative (occurrence l)) r t)
      (parameterLog (canonicalRaySheet a ha hinj b) r t) c ∂cubeMeasure (n+1)
  simp_rw [averagedParameterAmplitude_occ (canonicalRaySheet a ha hinj b) l
      (representative (occurrence l)) r _ (representative_occurrence _).symm]

theorem canonicalWeightedEndpoint_top (a : Fin K→ℂ) (ha : ∀ i,‖a i‖=1)
    (hinj : Function.Injective a) (b : Fin (n+1)→Fin K)
    (r : Fin K→ℝ) (hr : r∈positiveRadii K) (c : ℂ) (hc : c∈rightHalfPlane) :
    contraction ((canonicalWeightedEndpoint a ha hinj b r hr).value c)=0 := by
  rw [canonicalWeightedEndpoint_complex a ha hinj b r hr c hc]
  exact canonicalColumn_complex_top_of_real_top a ha hinj b r hr
    (fun t ht=>canonical_straightColumn_top_gt_two t ht a ha hinj b r hr) c hc

end
end AVCheck.ActualCanonicalTargetOcc
