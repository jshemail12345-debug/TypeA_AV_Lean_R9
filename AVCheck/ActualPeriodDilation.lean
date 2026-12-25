import AVCheck.ActualPeriodCoordinates
import AVCheck.ActualHorizontalTransport

/-! Literal homogeneous dilation of the straight-ray period columns,
with all branch shifts and path differentials accounted for. This
is the analytic-degree input in the period-basis proof. -/

namespace AVCheck.ActualPeriodDilation
open scoped BigOperators
open Set MeasureTheory Filter
open AVCheck.ActualPeriods AVCheck.ActualContourTransport AVCheck.ActualHorizontalTransport
open AVCheck.ActualPeriodIndependence AVCheck.ActualSymmetricWeights
open AVCheck.ActualOccupancyCasimir AVCheck.ActualPeriodCoordinates
open AVCheck.Uniqueness

noncomputable section
variable {N k : ℕ}

/-- Total degree under dilation, with one pole and one path differential
per variable cancelling. -/
def periodDegree (N k : ℕ) (c : ℝ) : ℝ := c*k*(N+k-1)

theorem periodLogSum_scale (logs : Fin k→Fin N→ℂ)
    (pairs : (Fin k×Fin k)→ℂ) (z : ℂ) :
    periodLogSum (fun i j=>z+logs i j) (innerPairs k) (fun ij=>z+pairs ij) =
      (((k:ℕ):ℂ)*((N:ℕ):ℂ)+2*((innerPairs k).card:ℂ))*z+
        periodLogSum logs (innerPairs k) pairs := by
  unfold periodLogSum
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem dilationExponent_pair (N k : ℕ) (c : ℝ) :
    c*((k:ℝ)*(N:ℝ)+2*((innerPairs k).card:ℝ))=periodDegree N k c := by
  unfold periodDegree
  have h := inner_pair_exponent k c
  nlinarith

theorem rationalPoleProduct_scale (a : ℂ) (label : Fin k→Fin N)
    (z : Fin k→Fin N→ℂ) :
    rationalPoleProduct label (fun i j=>a*z i j)=
      (a^k)⁻¹*rationalPoleProduct label z := by
  unfold rationalPoleProduct
  simp_rw [mul_inv_rev]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,←inv_pow]
  ring

/-- Exact homogeneous scaling of one literal period kernel together
with the k tangent differentials. This works for any continuously
transported logarithm sheet, not only principal branches. -/
theorem periodKernel_with_tangent_scale (a : ℝ) (ha : 0<a) (c : ℝ)
    (label : Fin k→Fin N) (z logs : Fin k→Fin N→ℂ)
    (pairLogs : (Fin k×Fin k)→ℂ) (tangent : Fin k→ℂ) :
    periodKernel (fun _ : Fin N=>c) label (fun i j=>(a:ℂ)*z i j)
      (fun i j=>(Real.log a:ℂ)+logs i j) c (innerPairs k)
      (fun ij=>(Real.log a:ℂ)+pairLogs ij) * (∏ i,(a:ℂ)*tangent i) =
      (a^periodDegree N k c:ℝ) *
       (periodKernel (fun _ : Fin N=>c) label z logs c (innerPairs k) pairLogs*
          ∏ i,tangent i) := by
  rw [periodKernel_as_weightedExp,periodKernel_as_weightedExp,
    periodLogSum_scale,rationalPoleProduct_scale]
  unfold weightedExp
  have he : (c:ℂ)*(((k:ℂ)*(N:ℂ)+2*((innerPairs k).card:ℂ))*(Real.log a:ℂ)+
      periodLogSum logs (innerPairs k) pairLogs)=
        (periodDegree N k c:ℝ)*(Real.log a:ℂ)+
        (c:ℂ)*periodLogSum logs (innerPairs k) pairLogs := by
    have hh := congrArg Complex.ofReal (dilationExponent_pair N k c)
    push_cast at hh
    linear_combination (Real.log a:ℂ)*hh
  rw [he,Complex.exp_add,←Complex.ofReal_mul,←Complex.ofReal_exp,
      mul_comm (periodDegree N k c) (Real.log a),←Real.rpow_def_of_pos ha]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hne : (a:ℂ)^k ≠ 0 := pow_ne_zero _ (by exact_mod_cast ha.ne')
  field_simp
  ring

/-- Actual straight-ray parameterization, common puncture at zero.
The endpoints are supplied as complex vectors, so the same formula
handles positive dilation and arbitrary separated directions. -/
def straightPoint {L : ℕ} (endpoints : Fin L→ℂ) (assignment : Fin k→Fin L)
    (t : Fin k→ℝ) (i : Fin k) : ℂ := (t i:ℂ)*endpoints (assignment i)

def puncturePoint {L : ℕ} (endpoints : Fin L→ℂ) : Fin (L+1)→ℂ :=
  Fin.cases 0 endpoints

def straightDiff {L : ℕ} (endpoints : Fin L→ℂ) (assignment : Fin k→Fin L)
    (t : Fin k→ℝ) (i : Fin k) (j : Fin (L+1)) : ℂ :=
  straightPoint endpoints assignment t i-puncturePoint endpoints j

def straightPairDiff {L : ℕ} (endpoints : Fin L→ℂ) (assignment : Fin k→Fin L)
    (t : Fin k→ℝ) (ij : Fin k×Fin k) : ℂ :=
  straightPoint endpoints assignment t ij.2-straightPoint endpoints assignment t ij.1

theorem puncturePoint_scale {L : ℕ} (a : ℂ) (endpoints : Fin L→ℂ) (j : Fin (L+1)) :
    puncturePoint (fun i=>a*endpoints i) j=a*puncturePoint endpoints j := by
  refine Fin.cases ?_ (fun _=>?_) j <;> simp [puncturePoint]

theorem straightDiff_scale {L : ℕ} (a : ℂ) (endpoints : Fin L→ℂ)
    (assignment : Fin k→Fin L) (t : Fin k→ℝ) (i : Fin k) (j : Fin (L+1)) :
    straightDiff (fun j=>a*endpoints j) assignment t i j=a*straightDiff endpoints assignment t i j := by
  unfold straightDiff straightPoint
  rw [puncturePoint_scale]
  ring

theorem straightPairDiff_scale {L : ℕ} (a : ℂ) (endpoints : Fin L→ℂ)
    (assignment : Fin k→Fin L) (t : Fin k→ℝ) (ij : Fin k×Fin k) :
    straightPairDiff (fun j=>a*endpoints j) assignment t ij=a*straightPairDiff endpoints assignment t ij := by
  unfold straightPairDiff straightPoint
  ring

/-- All literal branch data of one straight-ray chamber. -/
structure StraightBranchChart {L k : ℕ} (endpoints : Fin L→ℂ) (assignment : Fin k→Fin L) where
  logs : (Fin k→ℝ)→Fin k→Fin (L+1)→ℂ
  pairLogs : (Fin k→ℝ)→(Fin k×Fin k)→ℂ
  puncture_log : ∀ t∈orderedRayChamber assignment, ∀ i j,
    Complex.exp (logs t i j)=straightDiff endpoints assignment t i j
  pair_log : ∀ t∈orderedRayChamber assignment, ∀ ij∈innerPairs k,
    Complex.exp (pairLogs t ij)=straightPairDiff endpoints assignment t ij

/-- The explicitly shifted logarithms are legitimate on the whole
same chamber under positive dilation. -/
def dilatedBranchChart {L k : ℕ} {endpoints : Fin L→ℂ} {assignment : Fin k→Fin L}
    (chart : StraightBranchChart endpoints assignment) (a : ℝ) (ha : 0<a) :
    StraightBranchChart (fun i=>(a:ℂ)*endpoints i) assignment where
  logs t i j := (Real.log a:ℂ)+chart.logs t i j
  pairLogs t ij := (Real.log a:ℂ)+chart.pairLogs t ij
  puncture_log t ht i j := by
    rw [Complex.exp_add,←Complex.ofReal_exp,Real.exp_log ha,chart.puncture_log t ht i j,straightDiff_scale]
  pair_log t ht ij hij := by
    rw [Complex.exp_add,←Complex.ofReal_exp,Real.exp_log ha,chart.pair_log t ht ij hij,straightPairDiff_scale]

/-- Literal averaged kernel and path tangent product on a straight
chamber. All branches are independent of the row, as in the paper. -/
def straightIntegrand {L k : ℕ} (c : ℝ) (endpoints : Fin L→ℂ) (assignment : Fin k→Fin L)
    (label : Fin k→Fin (L+1)) (logs : (Fin k→ℝ)→Fin k→Fin (L+1)→ℂ)
    (pairLogs : (Fin k→ℝ)→(Fin k×Fin k)→ℂ) (t : Fin k→ℝ) : ℂ :=
  ((k.factorial:ℂ)⁻¹) * ∑ π : Equiv.Perm (Fin k),
     periodKernel (fun _ : Fin (L+1)=>c) (label ∘ π)
       (straightDiff endpoints assignment t) (logs t) c (innerPairs k) (pairLogs t) *
       ∏ i,endpoints (assignment i)

def straightIntegral {L k : ℕ} (c : ℝ) (endpoints : Fin L→ℂ) (assignment : Fin k→Fin L)
    (label : Fin k→Fin (L+1)) (logs : (Fin k→ℝ)→Fin k→Fin (L+1)→ℂ)
    (pairLogs : (Fin k→ℝ)→(Fin k×Fin k)→ℂ) : ℂ :=
  ∫ t in orderedRayChamber assignment,
    straightIntegrand c endpoints assignment label logs pairLogs t ∂(cubeMeasure k)

theorem straightIntegrand_dilate {L k : ℕ} (c : ℝ) (endpoints : Fin L→ℂ) (assignment : Fin k→Fin L)
    (label : Fin k→Fin (L+1)) (logs : (Fin k→ℝ)→Fin k→Fin (L+1)→ℂ)
    (pairLogs : (Fin k→ℝ)→(Fin k×Fin k)→ℂ)
    (t : Fin k→ℝ) (a : ℝ) (ha : 0<a) :
    straightIntegrand c (fun i=>(a:ℂ)*endpoints i) assignment label
      (fun t i j=>(Real.log a:ℂ)+logs t i j) (fun t ij=>(Real.log a:ℂ)+pairLogs t ij) t =
       (a^periodDegree (L+1) k c:ℝ)*straightIntegrand c endpoints assignment label logs pairLogs t := by
  unfold straightIntegrand
  have hd : straightDiff (fun i=>(a:ℂ)*endpoints i) assignment t =
      fun i j=>(a:ℂ)*straightDiff endpoints assignment t i j :=
    funext fun i=>funext (straightDiff_scale (a:ℂ) endpoints assignment t i)
  rw [hd]
  simp_rw [periodKernel_with_tangent_scale a ha c]
  rw [←Finset.mul_sum]
  ring

/-- Positive dilation of the actual period integral. The same
parameter chamber and each actual tangent are scaled; no contour
deformation theorem is being used here. -/
theorem straightIntegral_dilate {L k : ℕ} (c : ℝ) (endpoints : Fin L→ℂ) (assignment : Fin k→Fin L)
    (label : Fin k→Fin (L+1)) (logs : (Fin k→ℝ)→Fin k→Fin (L+1)→ℂ)
    (pairLogs : (Fin k→ℝ)→(Fin k×Fin k)→ℂ) (a : ℝ) (ha : 0<a) :
    straightIntegral c (fun i=>(a:ℂ)*endpoints i) assignment label
      (fun t i j=>(Real.log a:ℂ)+logs t i j) (fun t ij=>(Real.log a:ℂ)+pairLogs t ij) =
       (a^periodDegree (L+1) k c:ℝ)*straightIntegral c endpoints assignment label logs pairLogs := by
  unfold straightIntegral
  simp_rw [straightIntegrand_dilate c endpoints assignment label logs pairLogs _ a ha]
  rw [integral_const_mul]

/-- Real derivative of the literal uniform-dilation period at one.
The value depends only on the actual homogeneity exponent. -/
theorem straightIntegral_dilation_derivative {L k : ℕ} (c : ℝ)
    (endpoints : Fin L→ℂ) (assignment : Fin k→Fin L)
    (label : Fin k→Fin (L+1)) (logs : (Fin k→ℝ)→Fin k→Fin (L+1)→ℂ)
    (pairLogs : (Fin k→ℝ)→(Fin k×Fin k)→ℂ) :
    HasDerivAt (fun a : ℝ=>straightIntegral c (fun i=>(a:ℂ)*endpoints i) assignment label
      (fun t i j=>(Real.log a:ℂ)+logs t i j) (fun t ij=>(Real.log a:ℂ)+pairLogs t ij))
      ((periodDegree (L+1) k c:ℝ)*straightIntegral c endpoints assignment label logs pairLogs) 1 := by
  have hreal : HasDerivAt (fun a : ℝ=>a^periodDegree (L+1) k c)
      (periodDegree (L+1) k c) 1 := by
    simpa using Real.hasDerivAt_rpow_const (x:=1) (p:=periodDegree (L+1) k c) (Or.inl one_ne_zero)
  have H := hreal.ofReal_comp.mul_const (straightIntegral c endpoints assignment label logs pairLogs)
  apply H.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with a ha
  exact straightIntegral_dilate c endpoints assignment label logs pairLogs a ha

end
end AVCheck.ActualPeriodDilation
