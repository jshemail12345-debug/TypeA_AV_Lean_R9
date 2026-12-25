import AVCheck.ActualGrowthOccTransport
import AVCheck.ActualComplexScale
import AVCheck.ActualStraightJoins

/-!
The terminal inverse rotation acts on the entire deformed star, including
its circular and returning pieces. The actual parameter cells and labels
remain unchanged; every point, puncture and tangent is multiplied by the
same nonzero complex scalar. The exact lifted logarithms give the common
complex scaling factor on the literal curved-star integrals.
-/
namespace AVCheck.ActualCurvedRotation
noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology BigOperators
open AVCheck.ActualMovingContour AVCheck.ActualMovingContour.ExchangeParams
open AVCheck.ActualMovingContour.ExchangeParams.GrowthStage
open AVCheck.ActualMovingCells AVCheck.ActualMovingCells.GrowthStage
open AVCheck.ActualMovingEndpoint AVCheck.ActualMovingGlobalODE AVCheck.ActualMovingChartBounds
open AVCheck.ActualMovingHorizontal AVCheck.ActualHorizontalTransport AVCheck.ActualContourTransport
open AVCheck.ActualPeriodDilation AVCheck.ActualPeriods AVCheck.ActualHighExchangePath
open AVCheck.ActualTransportODE AVCheck.ActualGrowthTransport
open AVCheck.ActualStraightJoins AVCheck.ActualStraightMotion AVCheck.ActualCanonicalBase
open AVCheck.ActualPeriodBasisBridge AVCheck.ActualPeriodIndependence
set_option maxHeartbeats 600000
variable {p : ExchangeParams} {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
variable (S : p.GrowthStage E)

/-- Literal rotated physical points, tangent differentials, and punctures
on every piece of the deformed star. -/
def rotatedPath (q : ℂ) (a : ArcLabel E) (u : ℝ) := q*arcPath S a u
def rotatedTangent (q : ℂ) (a : ArcLabel E) (u : ℝ) := q*arcTangent S a u
def rotatedPuncture (q : ℂ) (j : StagePuncture E) := q*S.puncture j

def rotatedPunctureDistance (q : ℂ) (a : Fin n→ArcLabel E)
    (t : Fin n→ℝ) (i : Fin n) (j : StagePuncture E) :=
  rotatedPath S q (a i) (t i)-rotatedPuncture S q j

def rotatedPairDistance (q : ℂ) (a : Fin n→ArcLabel E)
    (t : Fin n→ℝ) (ij : Fin n×Fin n) :=
  rotatedPath S q (a ij.1) (t ij.1)-rotatedPath S q (a ij.2) (t ij.2)

theorem rotatedPunctureDistance_eq (q : ℂ) (a : Fin n→ArcLabel E)
    (t : Fin n→ℝ) (i : Fin n) (j : StagePuncture E) :
    rotatedPunctureDistance S q a t i j=q*globalPunctureDistance S a t i j := by
  unfold rotatedPunctureDistance rotatedPath rotatedPuncture globalPunctureDistance; ring

theorem rotatedPairDistance_eq (q : ℂ) (a : Fin n→ArcLabel E)
    (t : Fin n→ℝ) (ij : Fin n×Fin n) :
    rotatedPairDistance S q a t ij=q*globalPairDistance S a t ij := by
  unfold rotatedPairDistance rotatedPath globalPairDistance; ring

theorem rotated_log_lift (q z : ℂ) (hz : Complex.exp z=q) (a : Fin n→ArcLabel E)
    (t : Fin n→ℝ) (i : Fin n) (j : StagePuncture E) (L : ℂ)
    (hL : Complex.exp L=globalPunctureDistance S a t i j) :
    Complex.exp (z+L)=rotatedPunctureDistance S q a t i j := by
  rw [Complex.exp_add,hz,hL,rotatedPunctureDistance_eq]

theorem rotated_pair_lift (q z : ℂ) (hz : Complex.exp z=q) (a : Fin n→ArcLabel E)
    (t : Fin n→ℝ) (ij : Fin n×Fin n) (L : ℂ)
    (hL : Complex.exp L=globalPairDistance S a t ij) :
    Complex.exp (z+L)=rotatedPairDistance S q a t ij := by
  rw [Complex.exp_add,hz,hL,rotatedPairDistance_eq]

/-- The actual rotated curved contour with all of its pieces present.
Only a uniform scalar has changed, not the contour parametrization. -/
def rotatedGlobalKernel (q z : ℂ) (a : Fin n→ArcLabel E)
    (l : Fin n→StagePuncture E)
    (L : (Fin n→ℝ)→Fin n→StagePuncture E→ℂ)
    (LP : (Fin n→ℝ)→(Fin n×Fin n)→ℂ)
    (c : ℂ) (t : Fin n→ℝ) : ℂ :=
  weightedExp ((∏ i,rotatedTangent S q (a i) (t i)) *
    rationalPoleProduct l (rotatedPunctureDistance S q a t))
    (periodLogSum (fun i j=>z+L t i j) (orderedPairs n) (fun ij=>z+LP t ij)) c

def complexDegree (n d : ℕ) : ℂ := (n:ℂ)*(d:ℂ)+2*((orderedPairs n).card:ℂ)

theorem complexDegree_eq (n d : ℕ) :
    complexDegree n d=(n:ℂ)*((d:ℂ)+(n:ℂ)-1) := by
  have H := dilationExponent_pair d n 1
  unfold periodDegree at H
  have HH := congrArg Complex.ofReal H
  push_cast at HH
  change (1:ℂ)*((n:ℂ)*(d:ℂ)+2*((orderedPairs n).card:ℂ))=
    (1:ℂ)*(n:ℂ)*((d:ℂ)+(n:ℂ)-1) at HH
  simpa [complexDegree] using HH

theorem rotatedGlobalKernel_scale (q z : ℂ) (hq : q≠0) (a : Fin n→ArcLabel E)
    (l : Fin n→StagePuncture E) (L : (Fin n→ℝ)→Fin n→StagePuncture E→ℂ)
    (LP : (Fin n→ℝ)→(Fin n×Fin n)→ℂ) (c : ℂ) (t : Fin n→ℝ) :
    rotatedGlobalKernel S q z a l L LP c t =
      Complex.exp (c*complexDegree n (Fintype.card (StagePuncture E))*z) *
        globalWeightedKernel S a l (orderedPairs n) L LP c t := by
  unfold rotatedGlobalKernel globalWeightedKernel rotatedTangent
  have HD : rotatedPunctureDistance S q a t=(fun i j=>q*globalPunctureDistance S a t i j) :=
    funext (fun i=>funext (rotatedPunctureDistance_eq S q a t i))
  have HL : periodLogSum (fun i j=>z+L t i j) (orderedPairs n) (fun ij=>z+LP t ij) =
      complexDegree n (Fintype.card (StagePuncture E))*z+periodLogSum (L t) (orderedPairs n) (LP t) := by
    unfold periodLogSum complexDegree
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have Hpole : rationalPoleProduct l (fun i j=>q*globalPunctureDistance S a t i j) =
      (q^n)⁻¹*rationalPoleProduct l (globalPunctureDistance S a t) := by
    unfold rationalPoleProduct
    simp_rw [mul_inv_rev]
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,←inv_pow]
    ring
  rw [HD,Hpole,HL,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  unfold weightedExp complexDegree
  rw [mul_add,Complex.exp_add]
  have hn := pow_ne_zero n hq
  field_simp
  ring

def rotatedGlobalCellPeriod (q z : ℂ) (a : Fin n→ArcLabel E) (l : Fin n→StagePuncture E)
    (L : (Fin n→ℝ)→Fin n→StagePuncture E→ℂ)
    (LP : (Fin n→ℝ)→(Fin n×Fin n)→ℂ) (c : ℂ) : ℂ :=
  ∑ k : cellOf S a,if admissibleCell (arcOrder a) k then
    ∫ t in unitChamber (mixedCellOrder (slotOf S a k)),
      rotatedGlobalKernel S q z a l L LP c (cellTranslate k t) ∂(cubeMeasure n)
    else 0

theorem rotatedGlobalCellPeriod_scale (q z : ℂ) (hq : q≠0) (a : Fin n→ArcLabel E)
    (l : Fin n→StagePuncture E) (L : (Fin n→ℝ)→Fin n→StagePuncture E→ℂ)
    (LP : (Fin n→ℝ)→(Fin n×Fin n)→ℂ) (c : ℂ) :
    rotatedGlobalCellPeriod S q z a l L LP c =
      Complex.exp (c*complexDegree n (Fintype.card (StagePuncture E))*z) *
        globalCellPeriod S a l (orderedPairs n) L LP c := by
  classical
  unfold rotatedGlobalCellPeriod globalCellPeriod
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases h:admissibleCell (arcOrder a) k
  · simp only [h,if_true,rotatedGlobalKernel_scale S q z hq,integral_const_mul]
  · simp [h]

/-- The literal full curved endpoint row, with the same factorial and
pair orientation convention as the moving-cell radial transport. -/
def rotatedTupleRow (e : Fin d ≃ StagePuncture E) (a : Fin (n+1)→ArcLabel E)
    (L : StageLogs E n) (LP : StagePairLogs n) (τ : ℝ) (hτ : τ∈Ioc (0:ℝ) 1)
    (q z c : ℂ) (l : Fin (n+1)→Fin d) : ℂ :=
  (((n+1).factorial:ℂ)*pairPhase (n+1) c) *
    (((n+1).factorial:ℂ)⁻¹)*∑ π : Equiv.Perm (Fin (n+1)),
      rotatedGlobalCellPeriod (stageAtTime S τ hτ) q z a ((e∘l)∘π)
        (fun t=>L (τ,t)) (fun t=>LP (τ,t)) c

theorem rotatedTupleRow_scale (e : Fin d ≃ StagePuncture E) (a : Fin (n+1)→ArcLabel E)
    (L : StageLogs E n) (LP : StagePairLogs n) (τ : ℝ) (hτ : τ∈Ioc (0:ℝ) 1)
    (q z c : ℂ) (hq : q≠0) :
    rotatedTupleRow S e a L LP τ hτ q z c =
      (Complex.exp (c*complexDegree (n+1) d*z)) • stageComplexRow S e a L LP τ hτ c := by
  funext l
  unfold rotatedTupleRow stageComplexRow globalAveragedCellPeriod
  simp_rw [rotatedGlobalCellPeriod_scale _ q z hq,←Finset.mul_sum,Fintype.card_congr e.symm]
  simp only [Pi.smul_apply,smul_eq_mul,Fintype.card_fin]
  ring

/-- Actual uniform scalar path with endpoints 1 and the inverse rotation
scalar. Its right half-plane condition rules out any collision at all
intermediate times and supplies a single continuous logarithm. -/
def rotationScalar (r : ℂ) (t : ℝ) := 1-(t:ℂ)+(t:ℂ)*r

theorem rotationScalar_re_pos (r : ℂ) (hr : 0<r.re) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    0<(rotationScalar r t).re := by
  have H := coord_pos (show (0:ℝ)<1 by norm_num) hr ht
  simp [rotationScalar,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,LoopParams.coord] at H ⊢
  linarith

theorem rotationScalar_ne_zero (r : ℂ) (hr : 0<r.re) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    rotationScalar r t≠0 := scalar_segment_nonzero r hr t ht

theorem rotationScalar_derivative (r : ℂ) (t : ℝ) :
    HasDerivAt (rotationScalar r) (r-1) t := by
  have E : rotationScalar r=(fun t : ℝ=>1+(r-1)*(t:ℂ)) := by
    funext u; unfold rotationScalar; ring
  rw [E]
  simpa using ((Complex.ofRealCLM.hasDerivAt (x:=t)).const_mul (r-1)).const_add 1

theorem rotationLog_derivative (r : ℂ) (hr : 0<r.re) (t : ℝ)
    (ht : t∈Icc (0:ℝ) 1) :
    HasDerivAt (fun u=>Complex.log (rotationScalar r u)) ((r-1)/rotationScalar r t) t := by
  have hslit : rotationScalar r t∈Complex.slitPlane := Or.inl (rotationScalar_re_pos r hr t ht)
  have HD := (Complex.hasDerivAt_log hslit).hasFDerivAt.restrictScalars ℝ
  simpa [div_eq_mul_inv,mul_comm] using HD.comp_hasDerivAt t (rotationScalar_derivative r t)

theorem rotationLog_exp (r : ℂ) (hr : 0<r.re) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    Complex.exp (Complex.log (rotationScalar r t))=rotationScalar r t :=
  Complex.exp_log (rotationScalar_ne_zero r hr t ht)

/-- The actual moving punctures of the uniformly rotating curved star.
The full curved contour has the same scalar path, not a substituted
straight contour. -/
def curvedRotationStage (e : Fin d ≃ StagePuncture E) (hS : Function.Injective S.puncture)
    (r : ℂ) (hr : 0<r.re) : ConcreteRadialStage d where
  duration := 1
  duration_nonneg := zero_le_one
  position t j := rotatedPuncture S (rotationScalar r t) (e j)
  velocity _ j := (r-1)*S.puncture (e j)
  position_continuous := (continuous_pi fun j=>((show Continuous (rotationScalar r) from by unfold rotationScalar; fun_prop).mul continuous_const)).continuousOn
  velocity_continuous := continuousOn_const
  regular := fun t ht i j h=>e.injective (hS (mul_left_cancel₀ (rotationScalar_ne_zero r hr t ht) h))
  differentiable := fun t ht j=>(rotationScalar_derivative r t).mul_const _

/-- Literal continuation of all global sheets of the rotated contour,
with no reset of the incoming branch. -/
theorem rotatedSheet_exp (e : Fin d ≃ StagePuncture E) (a : Fin (n+1)→ArcLabel E)
    (A : StageLogs E n) (AP : StagePairLogs n) (H : JointStageSheets S a A AP)
    (τ : ℝ) (hτ : τ∈Ioc (0:ℝ) 1) (r : ℂ) (hr : 0<r.re)
    (u : ℝ) (hu : u∈Icc (0:ℝ) 1) (t : Fin (n+1)→ℝ)
    (ht : t∈globalChamber (fun i=>arcPieces (stageAtTime S τ hτ) (a i)) (arcOrder a)) :
    (∀ i j,Complex.exp (Complex.log (rotationScalar r u)+A (τ,t) i j) =
      rotatedPunctureDistance (stageAtTime S τ hτ) (rotationScalar r u) a t i j) ∧
    (∀ q∈orderedPairs (n+1),Complex.exp (Complex.log (rotationScalar r u)+AP (τ,t) q) =
      rotatedPairDistance (stageAtTime S τ hτ) (rotationScalar r u) a t q) := by
  have hz : (τ,t)∈timeDomain S a := ⟨hτ,by simpa [arcPieces_stageAtTime] using ht⟩
  constructor
  · intro i j
    apply rotated_log_lift _ _ _ (rotationLog_exp r hr u hu)
    rw [H.punctureExp _ hz]
    unfold movingGlobalPunctureDistance globalPunctureDistance
    rw [movingArcPath_stageAtTime S _ _ _ hτ,←puncture_stageAtTime S _ _ hτ]
  · intro q hq
    apply rotated_pair_lift _ _ _ (rotationLog_exp r hr u hu)
    rw [H.pairExp _ hz q hq]
    unfold movingGlobalPairDistance globalPairDistance
    simp only [movingArcPath_stageAtTime S _ _ _ hτ]


open AVCheck.ActualGrowthOccTransport AVCheck.ActualHighIdentification AVCheck.ActualOccupancyCasimir
open AVCheck.ActualSymmetricWeights AVCheck.ActualTopSymbol

def rotatedOccRow (e : Fin d ≃ StagePuncture E) (a : Fin (n+1)→ArcLabel E)
    (A : StageLogs E n) (AP : StagePairLogs n) (τ : ℝ) (hτ : τ∈Ioc (0:ℝ) 1)
    (q z c : ℂ) (x : Occ d (n+1)) : ℂ :=
  (((n+1).factorial:ℂ)⁻¹)*rotatedTupleRow S e a A AP τ hτ q z c (representative x)

theorem rotatedOccRow_scale (e : Fin d ≃ StagePuncture E) (a : Fin (n+1)→ArcLabel E)
    (A : StageLogs E n) (AP : StagePairLogs n) (τ : ℝ) (hτ : τ∈Ioc (0:ℝ) 1)
    (q z c : ℂ) (hq : q≠0) :
    rotatedOccRow S e a A AP τ hτ q z c =
      Complex.exp (c*complexDegree (n+1) d*z) • growthOccRow S e a A AP τ hτ c := by
  funext x
  unfold rotatedOccRow growthOccRow
  rw [rotatedTupleRow_scale S e a A AP τ hτ q z c hq]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

end
end AVCheck.ActualCurvedRotation
