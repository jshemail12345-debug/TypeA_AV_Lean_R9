import AVCheck.ActualCanonicalBasis
import AVCheck.ActualTransportODE

namespace AVCheck.ActualCanonicalEndpoint
noncomputable section
set_option maxHeartbeats 500000
open Set Filter MeasureTheory
open scoped BigOperators
open AVCheck.ActualTransportODE AVCheck.ActualHorizontalTransport
open AVCheck.ActualCanonicalAnalytic AVCheck.ActualCanonicalBasis AVCheck.ActualCanonicalInduction
open AVCheck.ActualPeriodBasis AVCheck.ActualPeriodBasisBridge
open AVCheck.ActualPeriodIndependence AVCheck.ActualPeriodContraction AVCheck.ActualPeriods
open AVCheck.ActualSymmetricWeights AVCheck.Uniqueness AVCheck.ActualHighExchangePath
local instance (L n : ℕ) : DecidableEq (Composition L n) := Classical.decEq _

/-- Canonical averaged amplitude is independent of c, and the common
logarithm coefficient is independent of the row permutation. -/
def averagedParameterAmplitude {n L : ℕ} {a : Fin L→ℂ} {b : Fin n→Fin L}
    (S : ActualRaySheet a b) (label : Fin n→Fin (L+1)) (r : Fin L→ℝ)
    (t : Fin n→ℝ) : ℂ :=
  ((n.factorial:ℂ)⁻¹)*∑ π : Equiv.Perm (Fin n), parameterAmplitude S (label ∘ π) r t

theorem averagedParameterAmplitude_continuousOn {n L : ℕ} {a : Fin L→ℂ} {b : Fin n→Fin L}
    (S : ActualRaySheet a b) (label : Fin n→Fin (L+1)) (r : Fin L→ℝ) (hr : r∈positiveRadii L) :
    ContinuousOn (averagedParameterAmplitude S label r) (orderedRayChamber b) := by
  unfold averagedParameterAmplitude
  exact continuousOn_const.mul (continuousOn_finset_sum _ (fun p _ =>
    parameterAmplitude_continuousOn S (label ∘ p) r hr))

theorem averagedParameterAmplitude_weightedExp {n L : ℕ} {a : Fin L→ℂ} {b : Fin n→Fin L}
    (S : ActualRaySheet a b) (label : Fin n→Fin (L+1)) (r : Fin L→ℝ)
    (t : Fin n→ℝ) (c : ℂ) :
    weightedExp (averagedParameterAmplitude S label r t) (parameterLog S r t) c =
      ((n.factorial:ℂ)⁻¹)*∑ π : Equiv.Perm (Fin n),
        weightedExp (parameterAmplitude S (label ∘ π) r t) (parameterLog S r t) c := by
  unfold averagedParameterAmplitude weightedExp
  rw [mul_assoc,Finset.sum_mul]

/-- Every initial column of the exchange path admits the concrete
weighted-period endpoint structure. Its analyticity and positive-real
integrability are proved from the actual ray branch chart. -/
def canonicalWeightedEndpoint {L k : ℕ} (a : Fin L→ℂ) (ha : ∀ i, ‖a i‖=1)
    (hinj : Function.Injective a) (b : Fin (k+1)→Fin L) (r : Fin L→ℝ) (hr : r∈positiveRadii L) :
    WeightedPeriodEndpoint (Occ (L+1) (k+1)) (Fin (k+1)→ℝ) where
  measure _ := (cubeMeasure (k+1)).restrict (orderedRayChamber b)
  K x := averagedParameterAmplitude (canonicalRaySheet a ha hinj b) (representative x) r
  logs _ := parameterLog (canonicalRaySheet a ha hinj b) r
  upper _ := (∑ f : RayFactor (k+1) L,parameterSlope f)*max 0 (Real.log (2*(1+∑ i,r i)))
  argUpper _ := (∑ f : RayFactor (k+1) L,parameterSlope f)*(2*Real.pi)
  measurable_K x := (averagedParameterAmplitude_continuousOn (canonicalRaySheet a ha hinj b) (representative x) r hr).aestronglyMeasurable
    (orderedRayChamber_open b).measurableSet
  measurable_logs _ := (parameterLog_continuousOn (canonicalRaySheet a ha hinj b) r hr).aestronglyMeasurable
    (orderedRayChamber_open b).measurableSet
  upper_nonneg _ := mul_nonneg (Finset.sum_nonneg (fun f _ => parameterSlope_nonneg f)) (le_max_left _ _)
  argUpper_nonneg _ := mul_nonneg (Finset.sum_nonneg (fun f _ => parameterSlope_nonneg f)) (by positivity)
  chartBound _ := by
    filter_upwards [ae_restrict_mem (μ:=cubeMeasure (k+1)) (orderedRayChamber_open b).measurableSet] with t ht
    exact canonical_parameterLog_bounds a ha hinj b r hr t ht
  real_integrable x c hc := by
    let S := canonicalRaySheet a ha hinj b
    let μ := (cubeMeasure (k+1)).restrict (orderedRayChamber b)
    let F (π : Equiv.Perm (Fin (k+1))) (t : Fin (k+1)→ℝ) :=
      actualRayKernel S (fun _=>c) (representative x ∘ π) c r t
    have hp (π : Equiv.Perm (Fin (k+1))) : Integrable (F π) μ :=
      actualRayKernel_integrable S ha hinj (fun _=>c) (fun _=>hc) (representative x ∘ π) hc hr
    have hsum : Integrable (fun t => ∑ π : Equiv.Perm (Fin (k+1)), F π t) μ :=
      integrable_finset_sum _ (fun π _ => hp π)
    apply (hsum.const_mul (((k+1).factorial:ℂ)⁻¹)).congr
    apply Filter.Eventually.of_forall
    intro t
    change (((k+1).factorial:ℂ)⁻¹)*∑ π, F π t =
      weightedExp (averagedParameterAmplitude S (representative x) r t) (parameterLog S r t) (c:ℂ)
    rw [averagedParameterAmplitude_weightedExp]
    congr 1
    apply Finset.sum_congr rfl
    intro π _
    exact actualRayKernel_parameter S (representative x ∘ π) r t c

theorem canonicalWeightedEndpoint_real {L k : ℕ} (a : Fin L→ℂ) (ha : ∀ i, ‖a i‖=1)
    (hinj : Function.Injective a) (b : Fin (k+1)→Fin L) (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (c : ℝ) (hc : 0<c) :
    (canonicalWeightedEndpoint a ha hinj b r hr).value (c:ℂ) =
      complexCanonicalColumn a ha hinj b r (c:ℂ) := by
  funext x
  change (∫ t in orderedRayChamber b, weightedExp
      (averagedParameterAmplitude (canonicalRaySheet a ha hinj b) (representative x) r t)
      (parameterLog (canonicalRaySheet a ha hinj b) r t) (c:ℂ) ∂(cubeMeasure (k+1))) = _
  simp_rw [averagedParameterAmplitude_weightedExp,←actualRayKernel_parameter]
  rw [←averagedRayIntegral_eq_integral_average (canonicalRaySheet a ha hinj b) ha hinj
    (fun _=>c) (fun _=>hc) (representative x) hc r hr]
  exact (complexAveragedIntegral_real _ _ _ _).symm

theorem canonicalWeightedEndpoint_complex {L k : ℕ} (a : Fin L→ℂ) (ha : ∀ i, ‖a i‖=1)
    (hinj : Function.Injective a) (b : Fin (k+1)→Fin L) (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (c : ℂ) (hc : c∈rightHalfPlane) :
    (canonicalWeightedEndpoint a ha hinj b r hr).value c =
      complexCanonicalColumn a ha hinj b r c := by
  funext x
  have han := weightedPeriodEndpoint_holomorphic (canonicalWeightedEndpoint a ha hinj b r hr)
  have H := horizontal_transport_analytic_continuation
    ((analyticOnNhd_pi_iff.mp han) x)
    (complexCanonicalColumn_row_analytic a ha hinj b r hr x)
    (fun t ht => congrFun (canonicalWeightedEndpoint_real a ha hinj b r hr t (by linarith)) x)
  exact H hc

theorem canonicalWeightedEndpoint_basisUnit (L k : ℕ) (a : Fin L→ℂ) (ha : ∀ i, ‖a i‖=1)
    (hinj : Function.Injective a) (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (c : ℝ) (hc : 0<c) (hdet : (canonicalPeriodMatrix L (k+1) a ha hinj (fun _=>c) c r).det≠0)
    (y : Composition L (k+1)) :
    (canonicalWeightedEndpoint a ha hinj (sortedRayAssignment y) r hr).value (c:ℂ) =
      (actualCanonicalPeriodBasis L k a ha hinj r hr c hc hdet (supportedUnit y)).val := by
  rw [canonicalWeightedEndpoint_real a ha hinj _ r hr c hc,
    complexCanonicalColumn_real a ha hinj _ r hr hc,actualCanonicalPeriodBasis_unit]
  rfl

end
end AVCheck.ActualCanonicalEndpoint
