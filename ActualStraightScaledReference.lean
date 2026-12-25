import AVCheck.ActualCurvedTarget
import AVCheck.ActualComplexScale

/-! A coherent reference straight contour under the same literal common
rotation as the terminal deformed contour. The holomorphic scale factor
is fixed by the continued scalar logarithm and is independent of the row. -/
namespace AVCheck.ActualStraightScaledReference
noncomputable section
open Set Complex
open scoped BigOperators
open AVCheck.ActualStraightTransport AVCheck.ActualCurvedRotation AVCheck.ActualCurvedTarget
open AVCheck.ActualComplexScale AVCheck.ActualPeriodDilation AVCheck.ActualPeriodIndependence
open AVCheck.ActualHorizontalTransport AVCheck.ActualCanonicalEndpoint AVCheck.ActualSymmetricWeights
set_option maxHeartbeats 300000
variable {L n k : ℕ}

def scaledStar (X : StraightStar L) (q : ℂ) (hq : q≠0) : StraightStar L where
  ends := fun i=>q*X.ends i
  nonzero := fun i=>mul_ne_zero hq (X.nonzero i)
  separate := by
    intro i j hij u v hu hv h
    apply X.separate i j hij u v hu hv
    apply mul_left_cancel₀ hq
    simpa only [mul_left_comm] using h

def scaledCoherent {E : Fin L→ℂ} {b : Fin n→Fin L} (C : CoherentChart E b)
    (q z : ℂ) (hz : Complex.exp z=q) : CoherentChart (fun i=>q*E i) b where
  toStraightBranchChart := complexScaledChart C.toStraightBranchChart q z hz
  punctContinuous := fun i j=>continuousOn_const.add (C.punctContinuous i j)
  pairContinuous := fun ij hij=>continuousOn_const.add (C.pairContinuous ij hij)

theorem complexScaled_column_eq (X : StraightStar L) (b : Fin (k+1)→Fin L)
    (C : CoherentChart X.ends b) (q z : ℂ) (hz : Complex.exp z=q) (c : ℂ)
    (hc : c∈rightHalfPlane) :
    complexStraightColumn (scaledCoherent C q z hz).toStraightBranchChart c =
      Complex.exp (c*complexDegree (k+1) (L+1)*z) • complexStraightColumn C.toStraightBranchChart c := by
  have hq : q≠0 := hz ▸ Complex.exp_ne_zero z
  funext x
  have hleft := (analyticOnNhd_pi_iff.mp
    (coherent_column_analytic (scaledStar X q hq) b (scaledCoherent C q z hz))) x
  have hright : AnalyticOnNhd ℂ (fun c : ℂ=>Complex.exp (c*complexDegree (k+1) (L+1)*z) *
      complexStraightColumn C.toStraightBranchChart c x) rightHalfPlane := by
    intro w hw
    apply AnalyticAt.mul
    · have hd : Differentiable ℂ (fun c : ℂ=>Complex.exp (c*complexDegree (k+1) (L+1)*z)) := by fun_prop
      exact hd.analyticAt w
    · exact (analyticOnNhd_pi_iff.mp (coherent_column_analytic X b C)) x w hw
  apply horizontal_transport_analytic_continuation hleft hright _ hc
  intro r hr
  rw [complexStraightColumn_real,complexStraightColumn_real]
  change straightIntegral r (fun i=>q*X.ends i) b (representative x)
      (fun t i j=>z+C.logs t i j) (fun t ij=>z+C.pairLogs t ij) =
    Complex.exp ((r:ℂ)*complexDegree (k+1) (L+1)*z) *
      straightIntegral r X.ends b (representative x) C.logs C.pairLogs
  rw [straightIntegral_complex_scale r X.ends b (representative x) C.logs C.pairLogs q z hq]
  congr 1
  unfold periodDegree
  rw [complexDegree_eq]
  push_cast
  ring

end
end AVCheck.ActualStraightScaledReference
