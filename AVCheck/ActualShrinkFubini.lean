import AVCheck.ActualShrinkDiagonal

/-! Measure-preserving split of the actual ordered-ray parameter cube,
and the literal Fubini factorization on its chambers. -/
namespace AVCheck.ActualShrinkFubini
noncomputable section
open MeasureTheory Set
open scoped BigOperators
open AVCheck.ActualShrinkDiagonal AVCheck.ActualPeriods AVCheck.ActualPeriodIndependence
open AVCheck.ActualPeriodBasis AVCheck.ActualContourTransport AVCheck.ActualPeriodBasisBridge
set_option maxHeartbeats 1000000

/-- Genuine measurable equivalence identifying the split variables
with the consecutive inner and outer coordinates. -/
def splitVarsEquiv (k m : ℕ) :
    ((Fin k→ℝ) × (Fin m→ℝ)) ≃ᵐ (Fin (k+m)→ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin m => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (k+m) => ℝ) finSumFinEquiv)

theorem splitVarsEquiv_apply {k m : ℕ} (u : Fin k→ℝ) (v : Fin m→ℝ) :
    splitVarsEquiv k m (u,v) = splitVars u v := by
  funext i
  refine Fin.addCases (fun i=>?_) (fun j=>?_) i
  · rw [splitVars_inner,←finSumFinEquiv_apply_left]
    unfold splitVarsEquiv
    rw [MeasurableEquiv.trans_apply,MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  · rw [splitVars_outer,←finSumFinEquiv_apply_right]
    unfold splitVarsEquiv
    rw [MeasurableEquiv.trans_apply,MeasurableEquiv.piCongrLeft_apply_apply]
    rfl

theorem splitVarsEquiv_measurePreserving (k m : ℕ) :
    MeasurePreserving (splitVarsEquiv k m) ((cubeMeasure k).prod (cubeMeasure m))
      (cubeMeasure (k+m)) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)
  haveI : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  unfold splitVarsEquiv cubeMeasure
  exact (measurePreserving_piCongrLeft (fun _ : Fin (k+m) => μ) finSumFinEquiv).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin k ⊕ Fin m => μ))

theorem splitVarsEquiv_preimage_chamber {k m L : ℕ} (b : Fin m → Fin L) :
    (splitVarsEquiv k m) ⁻¹' orderedRayChamber (splitRay k b) =
      orderedRayChamber (fun _ : Fin k => (0:Fin 1)) ×ˢ orderedRayChamber b := by
  ext uv
  rcases uv with ⟨u,v⟩
  change splitVarsEquiv k m (u,v) ∈ orderedRayChamber (splitRay k b) ↔ _
  rw [splitVarsEquiv_apply]
  exact split_chamber b u v

/-- The measure-preserving split restricts exactly to the product of
the ordered inner simplex and the ordered outer ray chamber. -/
theorem splitVarsEquiv_chamber_measurePreserving {k m L : ℕ} (b : Fin m → Fin L) :
    MeasurePreserving (splitVarsEquiv k m)
      (((cubeMeasure k).restrict (orderedRayChamber (fun _ : Fin k => (0:Fin 1)))).prod
        ((cubeMeasure m).restrict (orderedRayChamber b)))
      ((cubeMeasure (k+m)).restrict (orderedRayChamber (splitRay k b))) := by
  haveI : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) 1)) := ⟨by simp⟩
  haveI : IsFiniteMeasure (cubeMeasure k) := by unfold cubeMeasure; infer_instance
  haveI : IsFiniteMeasure (cubeMeasure m) := by unfold cubeMeasure; infer_instance
  have H := (splitVarsEquiv_measurePreserving k m).restrict_preimage
    (orderedRayChamber_open (splitRay k b)).measurableSet
  rw [splitVarsEquiv_preimage_chamber b,←Measure.prod_restrict] at H
  exact H

/-- If the integrand factors pointwise on the two ordered chambers,
its actual integral on the full split chamber is the product of the
two actual lower-dimensional integrals. No additional Jacobian or
measure-factor assumption is needed. -/
theorem split_chamber_integral_factor {k m L : ℕ} (b : Fin m → Fin L)
    (F : (Fin (k+m)→ℝ) → ℂ) (f : (Fin k→ℝ) → ℂ) (g : (Fin m→ℝ) → ℂ) (C : ℂ)
    (h : ∀ u ∈ orderedRayChamber (fun _ : Fin k => (0:Fin 1)), ∀ v ∈ orderedRayChamber b,
      F (splitVars u v) = C*(f u*g v)) :
    (∫ t in orderedRayChamber (splitRay k b), F t ∂(cubeMeasure (k+m))) =
      C*(∫ u in orderedRayChamber (fun _ : Fin k => (0:Fin 1)), f u ∂(cubeMeasure k))*
        (∫ v in orderedRayChamber b, g v ∂(cubeMeasure m)) := by
  let innerCh := orderedRayChamber (fun _ : Fin k => (0:Fin 1))
  let outerCh := orderedRayChamber b
  let μ := ((cubeMeasure k).restrict innerCh).prod ((cubeMeasure m).restrict outerCh)
  haveI : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) 1)) := ⟨by simp⟩
  haveI : IsFiniteMeasure (cubeMeasure k) := by unfold cubeMeasure; infer_instance
  haveI : IsFiniteMeasure (cubeMeasure m) := by unfold cubeMeasure; infer_instance
  have H : (∫ uv, F (splitVarsEquiv k m uv) ∂μ) =
      ∫ t in orderedRayChamber (splitRay k b), F t ∂(cubeMeasure (k+m)) :=
    (splitVarsEquiv_chamber_measurePreserving b).integral_comp' F
  rw [←H]
  have E : ∀ᵐ uv ∂μ, uv ∈ innerCh ×ˢ outerCh := by
    dsimp [μ]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem ((orderedRayChamber_open _).measurableSet.prod
      (orderedRayChamber_open b).measurableSet)
  calc
    _ = ∫ uv, C*f uv.1*g uv.2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [E] with uv huv
      rcases uv with ⟨u,v⟩
      rw [splitVarsEquiv_apply,h u huv.1 v huv.2,mul_assoc]
    _ = _ := separated_chamber_integral innerCh outerCh C f g

/-- The version with the inner ray chamber written as the ordinary
ordered simplex. -/
theorem split_chamber_integral_factor_ray {k m L : ℕ} (b : Fin m → Fin L)
    (F : (Fin (k+m)→ℝ) → ℂ) (f : (Fin k→ℝ) → ℂ) (g : (Fin m→ℝ) → ℂ) (C : ℂ)
    (h : ∀ u ∈ rayChamber k, ∀ v ∈ orderedRayChamber b,
      F (splitVars u v) = C*(f u*g v)) :
    (∫ t in orderedRayChamber (splitRay k b), F t ∂(cubeMeasure (k+m))) =
      C*(∫ u in rayChamber k, f u ∂(cubeMeasure k))*
        (∫ v in orderedRayChamber b, g v ∂(cubeMeasure m)) := by
  rw [←oneRay_chamber (fun _ : Fin k => (0:Fin 1))] at h ⊢
  exact split_chamber_integral_factor b F f g C h

end
end AVCheck.ActualShrinkFubini
