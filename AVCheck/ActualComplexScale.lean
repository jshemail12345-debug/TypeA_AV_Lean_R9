import AVCheck.ActualCanonicalBasis

namespace AVCheck.ActualComplexScale
noncomputable section
set_option maxHeartbeats 0
open scoped BigOperators
open MeasureTheory Set
open AVCheck.ActualPeriodDilation AVCheck.ActualPeriodContraction
open AVCheck.ActualHorizontalTransport AVCheck.ActualContourTransport
open AVCheck.ActualPeriods AVCheck.ActualPeriodIndependence
open AVCheck.ActualCanonicalBasis AVCheck.ActualOccupancyCasimir
open AVCheck.ActualSymmetricWeights

/-- The branch of a uniform complex scaling is specified by its
literal logarithm; the resulting common factor is nonzero. -/
def complexScaledChart {L k : ℕ} {endpoints : Fin L→ℂ} {assignment : Fin k→Fin L}
    (chart : StraightBranchChart endpoints assignment) (q z : ℂ) (hz : Complex.exp z=q) :
    StraightBranchChart (fun i=>q*endpoints i) assignment where
  logs t i j := z+chart.logs t i j
  pairLogs t ij := z+chart.pairLogs t ij
  puncture_log t ht i j := by
    rw [Complex.exp_add,hz,chart.puncture_log t ht i j,straightDiff_scale]
  pair_log t ht ij hij := by
    rw [Complex.exp_add,hz,chart.pair_log t ht ij hij,straightPairDiff_scale]

theorem periodKernel_with_tangent_complex_scale {N k : ℕ} (q z : ℂ) (hq : q≠0) (c : ℝ)
    (label : Fin k→Fin N) (d logs : Fin k→Fin N→ℂ)
    (pairLogs : (Fin k×Fin k)→ℂ) (tangent : Fin k→ℂ) :
    periodKernel (fun _ : Fin N=>c) label (fun i j=>q*d i j)
      (fun i j=>z+logs i j) c (innerPairs k) (fun ij=>z+pairLogs ij) * (∏ i,q*tangent i) =
      Complex.exp ((periodDegree N k c:ℝ)*z) *
        (periodKernel (fun _ : Fin N=>c) label d logs c (innerPairs k) pairLogs* ∏ i,tangent i) := by
  rw [periodKernel_as_weightedExp,periodKernel_as_weightedExp,periodLogSum_scale,rationalPoleProduct_scale]
  unfold weightedExp
  have he : (c:ℂ)*(((k:ℂ)*(N:ℂ)+2*((innerPairs k).card:ℂ))*z+
      periodLogSum logs (innerPairs k) pairLogs)=
        (periodDegree N k c:ℝ)*z+(c:ℂ)*periodLogSum logs (innerPairs k) pairLogs := by
    have hh := congrArg Complex.ofReal (dilationExponent_pair N k c)
    push_cast at hh
    linear_combination z*hh
  rw [he,Complex.exp_add,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hn := pow_ne_zero k hq
  field_simp
  ring

theorem straightIntegrand_complex_scale {L k : ℕ} (c : ℝ) (endpoints : Fin L→ℂ)
    (assignment : Fin k→Fin L) (label : Fin k→Fin (L+1))
    (logs : (Fin k→ℝ)→Fin k→Fin (L+1)→ℂ)
    (pairLogs : (Fin k→ℝ)→(Fin k×Fin k)→ℂ)
    (t : Fin k→ℝ) (q z : ℂ) (hq : q≠0) :
    straightIntegrand c (fun i=>q*endpoints i) assignment label
      (fun t i j=>z+logs t i j) (fun t ij=>z+pairLogs t ij) t =
      Complex.exp ((periodDegree (L+1) k c:ℝ)*z) *
        straightIntegrand c endpoints assignment label logs pairLogs t := by
  unfold straightIntegrand
  have hd : straightDiff (fun i=>q*endpoints i) assignment t =
      fun i j=>q*straightDiff endpoints assignment t i j :=
    funext fun i=>funext (straightDiff_scale q endpoints assignment t i)
  rw [hd]
  simp_rw [periodKernel_with_tangent_complex_scale q z hq c]
  rw [←Finset.mul_sum]
  ring

theorem straightIntegral_complex_scale {L k : ℕ} (c : ℝ) (endpoints : Fin L→ℂ)
    (assignment : Fin k→Fin L) (label : Fin k→Fin (L+1))
    (logs : (Fin k→ℝ)→Fin k→Fin (L+1)→ℂ)
    (pairLogs : (Fin k→ℝ)→(Fin k×Fin k)→ℂ)
    (q z : ℂ) (hq : q≠0) :
    straightIntegral c (fun i=>q*endpoints i) assignment label
      (fun t i j=>z+logs t i j) (fun t ij=>z+pairLogs t ij) =
      Complex.exp ((periodDegree (L+1) k c:ℝ)*z) *
        straightIntegral c endpoints assignment label logs pairLogs := by
  unfold straightIntegral
  simp_rw [straightIntegrand_complex_scale c endpoints assignment label logs pairLogs _ q z hq]
  rw [integral_const_mul]

theorem straightColumn_complex_scale {L k : ℕ} (c : ℝ) (endpoints : Fin L→ℂ)
    (assignment : Fin (k+1)→Fin L) (chart : StraightBranchChart endpoints assignment)
    (q z : ℂ) (hz : Complex.exp z=q) :
    straightColumn c (fun i=>q*endpoints i) assignment (complexScaledChart chart q z hz) =
      Complex.exp ((periodDegree (L+1) (k+1) c:ℝ)*z) • straightColumn c endpoints assignment chart := by
  funext a
  exact straightIntegral_complex_scale c endpoints assignment (representative a) chart.logs chart.pairLogs
    q z (hz ▸ Complex.exp_ne_zero z)

theorem scaledColumn_top {L k : ℕ} (c : ℝ) (endpoints : Fin L→ℂ)
    (assignment : Fin (k+1)→Fin L) (chart : StraightBranchChart endpoints assignment)
    (q z : ℂ) (hz : Complex.exp z=q)
    (h : contraction (straightColumn c endpoints assignment chart)=0) :
    contraction (straightColumn c (fun i=>q*endpoints i) assignment (complexScaledChart chart q z hz))=0 := by
  rw [straightColumn_complex_scale c endpoints assignment chart q z hz,map_smul,h,smul_zero]

/-- Uniform complex rotation/scaling of positions and velocities
leaves the actual path connection exactly unchanged. -/
theorem radialPathOperator_complex_scale {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (T : ℝ) (x v : ℝ→I→ℂ) (Q : I→I→J→J→ℂ)
    (q : ℂ) (hq : q≠0) (t : ℝ) :
    AVCheck.ActualTransportODE.radialPathOperator T (fun τ i=>q*x τ i)
      (fun τ i=>q*v τ i) Q t =
      AVCheck.ActualTransportODE.radialPathOperator T x v Q t := by
  unfold AVCheck.ActualTransportODE.radialPathOperator
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  dsimp
  rw [←mul_sub,mul_div_mul_left _ _ hq]


end
end AVCheck.ActualComplexScale
