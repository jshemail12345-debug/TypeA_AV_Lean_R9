import AVCheck.ActualPeriodContraction

namespace AVCheck.ActualPeriodTop
noncomputable section
set_option maxHeartbeats 0
open AVCheck.ActualPeriodDilation AVCheck.ActualPeriodContraction
open AVCheck.ActualOccupancyCasimir AVCheck.ActualSymmetricWeights
open AVCheck.ActualPeriods AVCheck.ActualHorizontalTransport AVCheck.ActualContourTransport
open scoped BigOperators
open Set MeasureTheory Filter
open scoped Topology
open AVCheck.ActualPeriodIndependence

/-- The top projection follows from the radial Euler identity along the
actual positively dilated period, by uniqueness of the real derivative.
The branch changes in the path are the explicit additive log scalings. -/
theorem straightColumn_top_of_radial_dilation {L k : ℕ} (c : ℝ) (hc : c ≠ 0)
    (endpoints : Fin L → ℂ) (assignment : Fin (k+1) → Fin L)
    (chart : StraightBranchChart endpoints assignment)
    (hrad : ∀ a : Occ (L+1) (k+1),
      HasDerivAt (fun t : ℝ =>
        straightIntegral c (fun i => (t:ℂ)*endpoints i) assignment (representative a)
          (fun u i j => (Real.log t:ℂ)+chart.logs u i j)
          (fun u ij => (Real.log t:ℂ)+chart.pairLogs u ij))
        ((c:ℂ)/2 * (∑ i, ∑ j, rootPairValue (straightColumn c endpoints assignment chart) a i j)) 1) :
    contraction (straightColumn c endpoints assignment chart) = 0 := by
  apply top_from_euler 0 (c:ℂ) (by exact_mod_cast hc)
  intro a
  have H := (hrad a).unique (straightIntegral_dilation_derivative c endpoints assignment
    (representative a) chart.logs chart.pairLogs)
  rw [H]
  unfold straightColumn
  unfold periodDegree
  push_cast
  have hN : L+1+(k+1)-1 = L+1+k := by omega
  simp only [Nat.add_sub_cancel] at *
  ring

/-- A fixed-ray primitive omits precisely the rational pole and tangent
of the free variable, rather than assuming a closed-row condition. -/
def freePrimitive {L k : ℕ} (c : ℝ) (endpoints : Fin L → ℂ)
    (assignment : Fin (k+1) → Fin L) (chart : StraightBranchChart endpoints assignment)
    (b : Occ (L+1) k) (π : Equiv.Perm (Fin (k+1))) (t : Fin (k+1) → ℝ) : ℂ :=
  Complex.exp ((c:ℂ)*periodLogSum (chart.logs t) (innerPairs (k+1)) (chart.pairLogs t)) *
    freePoles (puncturePoint endpoints) (straightPoint endpoints assignment t) (representative b) π *
    (∏ i ∈ Finset.univ.erase (π 0), endpoints (assignment i))

theorem freePrimitive_derivative {L k : ℕ} (c : ℝ) (endpoints : Fin L → ℂ)
    (assignment : Fin (k+1) → Fin L) (chart : StraightBranchChart endpoints assignment)
    (b : Occ (L+1) k) (π : Equiv.Perm (Fin (k+1))) (t : Fin (k+1) → ℝ)
    (hpunct : ∀ i j,HasDerivAt (fun u=>chart.logs (Function.update t (π 0) u) i j)
      ((if i=π 0 then endpoints (assignment (π 0)) else 0) /
        (straightPoint endpoints assignment t i-puncturePoint endpoints j)) (t (π 0)))
    (hpair : ∀ p ∈ innerPairs (k+1),HasDerivAt (fun u=>chart.pairLogs (Function.update t (π 0) u) p)
      (((if p.2=π 0 then endpoints (assignment (π 0)) else 0)-
        (if p.1=π 0 then endpoints (assignment (π 0)) else 0)) /
        (straightPoint endpoints assignment t p.2-straightPoint endpoints assignment t p.1)) (t (π 0))) :
    HasDerivAt (fun u => freePrimitive c endpoints assignment chart b π (Function.update t (π 0) u))
      ((c:ℂ)*weightedFreeDivergence c endpoints assignment chart b π t) (t (π 0)) := by
  classical
  let x := puncturePoint endpoints
  let y := straightPoint endpoints assignment t
  let v := endpoints (assignment (π 0))
  let F := fun u => periodLogSum (chart.logs (Function.update t (π 0) u))
    (innerPairs (k+1)) (chart.pairLogs (Function.update t (π 0) u))
  have hf := periodLogSum_free_derivative
    (fun u=>chart.logs (Function.update t (π 0) u))
    (fun u=>chart.pairLogs (Function.update t (π 0) u)) x y π (t (π 0)) v hpunct hpair
  change HasDerivAt F _ _ at hf
  have he := (Complex.hasDerivAt_exp ((c:ℂ)*F (t (π 0)))).hasFDerivAt.restrictScalars ℝ
  have H := he.comp_hasDerivAt (t (π 0)) (hf.const_mul (c:ℂ))
  have hp (u : ℝ) :
      freePoles x (straightPoint endpoints assignment (Function.update t (π 0) u)) (representative b) π =
      freePoles x y (representative b) π := by
    unfold freePoles
    apply Finset.prod_congr rfl
    intro i hi
    have hn : π i.succ ≠ π 0 := fun hh => Fin.succ_ne_zero i (π.injective hh)
    simp [pole,straightPoint,Function.update_of_ne hn,y]
  have hP : (fun u => freePrimitive c endpoints assignment chart b π (Function.update t (π 0) u)) =
    (fun u => Complex.exp ((c:ℂ)*F u) * freePoles x y (representative b) π *
      (∏ i ∈ Finset.univ.erase (π 0), endpoints (assignment i))) := by
    funext u
    unfold freePrimitive
    rw [show freePoles (puncturePoint endpoints) (straightPoint endpoints assignment
      (Function.update t (π 0) u)) (representative b) π = _ from hp u]
  rw [hP]
  convert H.mul_const (freePoles x y (representative b) π) |>.mul_const
    (∏ i ∈ Finset.univ.erase (π 0), endpoints (assignment i)) using 1
  simp [F,Function.update_self,Function.update_eq_self,weightedFreeDivergence,straightWeight,freeDivergence,x,y,v,
      ←Finset.mul_prod_erase _ _ (Finset.mem_univ (π 0))]
  ring


/-- Direct fixed-ray boundary reduction. The only remaining analytic
input is the explicit primitive's trace and its fibre derivative;
the contraction and Fubini cancellation are genuine theorems. -/
theorem straightColumn_top_of_primitive_boundary {L k : ℕ} (c : ℝ) (hc : c ≠ 0)
    (endpoints : Fin L → ℂ) (assignment : Fin (k+1) → Fin L)
    (chart : StraightBranchChart endpoints assignment)
    (hInt : ∀ a : Occ (L+1) (k+1), IntegrableOn
      (straightIntegrand c endpoints assignment (representative a) chart.logs chart.pairLogs)
      (orderedRayChamber assignment) (cubeMeasure (k+1)))
    (hFluxInt : ∀ (b : Occ (L+1) k) π,
      IntegrableOn (weightedFreeDivergence c endpoints assignment chart b π)
        (orderedRayChamber assignment) (cubeMeasure (k+1)))
    (hboundary : ∀ (b : Occ (L+1) k) (π : Equiv.Perm (Fin (k+1))) (v : Fin k → ℝ),
      let ord := fun i j : Fin (k+1) => assignment i=assignment j ∧ i<j
      let i := π 0
      otherValid ord i (i.insertNth (α:=fun _ => ℝ) (0:ℝ) v) →
      let a := lowerEndpoint ord i (i.insertNth (α:=fun _ => ℝ) (0:ℝ) v)
      let z := upperEndpoint ord i (i.insertNth (α:=fun _ => ℝ) (0:ℝ) v)
      let P := fun u : ℝ => freePrimitive c endpoints assignment chart b π (i.insertNth (α:=fun _ => ℝ) u v)
      let D := fun u : ℝ => (c:ℂ)*weightedFreeDivergence c endpoints assignment chart b π
        (i.insertNth (α:=fun _ => ℝ) u v)
      ContinuousOn P (Icc a z) ∧
      (∀ u ∈ Ioo a z, HasDerivAt P (D u) u) ∧
      IntegrableOn D (Ioo a z) ∧ P a = P z) :
    contraction (straightColumn c endpoints assignment chart)=0 := by
  classical
  apply straightColumn_top_of_free_flux c endpoints assignment chart hInt hFluxInt
  intro b π
  let ord := fun i j : Fin (k+1) => assignment i=assignment j ∧ i<j
  have hi : ¬ord (π 0) (π 0) := by simp [ord]
  have HH := integrated_coordinate_flux_zero ord (π 0) hi
    (freePrimitive c endpoints assignment chart b π)
    (fun t => (c:ℂ)*weightedFreeDivergence c endpoints assignment chart b π t)
    ((hFluxInt b π).const_mul (c:ℂ)) (hboundary b π)
  rw [integral_const_mul] at HH
  rcases mul_eq_zero.mp HH with h|h
  · exact (hc (by exact_mod_cast h)).elim
  · exact h


/-- The logarithmic lift only needs to live in a neighbourhood of the
interior parameter; no global continuation of the branch outside the
chamber is required. -/
theorem continuous_branch_local_real_derivative (z L : ℝ → ℂ) (a : ℝ) (v : ℂ)
    (hL : ∀ᶠ t in 𝓝 a, Complex.exp (L t)=z t) (hc : ContinuousAt L a)
    (hz : HasDerivAt z v a) : HasDerivAt L (v/z a) a := by
  have ha : Complex.exp (L a)=z a := mem_of_mem_nhds (s := {t : ℝ | Complex.exp (L t)=z t}) hL
  have hza : z a ≠ 0 := ha ▸ Complex.exp_ne_zero (L a)
  have hi : ContinuousAt (fun t => (L t-L a).im) a :=
    Complex.continuous_im.continuousAt.comp (hc.sub continuousAt_const)
  have Hrange : ∀ᶠ t in 𝓝 a, -Real.pi < (L t-L a).im ∧ (L t-L a).im < Real.pi := by
    have Hopen : IsOpen (Ioo (-Real.pi) Real.pi) := isOpen_Ioo
    have Hmem : (L a-L a).im ∈ Ioo (-Real.pi) Real.pi := by simp [Real.pi_pos]
    exact hi (Hopen.mem_nhds Hmem)
  have Heq : L =ᶠ[𝓝 a] (fun t => nearLog (z a) (L a) (z t)) := by
    filter_upwards [Hrange,hL] with t ht hlt
    have H := Complex.log_exp ht.1 ht.2.le
    rw [Complex.exp_sub,hlt,ha] at H
    rw [nearLog,H]
    ring
  have hslit : z a/z a ∈ Complex.slitPlane := by simp [hza]
  have HD := (nearLog_hasDerivAt (L:=L a) hza hslit).hasFDerivAt.restrictScalars ℝ
  have H : HasDerivAt (fun t => nearLog (z a) (L a) (z t)) (v/z a) a := by
    simpa [Function.comp_def,div_eq_mul_inv,mul_comm] using HD.comp_hasDerivAt a hz
  exact H.congr_of_eventuallyEq Heq

/-- The velocity of a literal fixed-ray variable is its ray endpoint
for the selected slot and zero otherwise. -/
theorem straightPoint_update_derivative {L m : ℕ} (endpoints : Fin L → ℂ)
    (assignment : Fin m → Fin L) (t : Fin m → ℝ) (a i : Fin m) :
    HasDerivAt (fun u : ℝ => straightPoint endpoints assignment (Function.update t a u) i)
      (if i=a then endpoints (assignment a) else 0) (t a) := by
  by_cases h : i=a
  · subst i
    simp only [straightPoint,Function.update_self,ite_true]
    simpa using (hasDerivAt_id (t a)).ofReal_comp.mul_const (endpoints (assignment a))
  · simp [straightPoint,Function.update_of_ne h,h,hasDerivAt_const]

/-- Coordinate branch derivatives of a straight-ray chart follow from
continuity and the literal logarithm identities in its chamber. -/
theorem freePrimitive_derivative_of_continuous_chart {L k : ℕ} (c : ℝ)
    (endpoints : Fin L → ℂ) (assignment : Fin (k+1) → Fin L)
    (chart : StraightBranchChart endpoints assignment)
    (b : Occ (L+1) k) (π : Equiv.Perm (Fin (k+1))) (t : Fin (k+1) → ℝ)
    (hmem : ∀ᶠ u in 𝓝 (t (π 0)), Function.update t (π 0) u ∈ orderedRayChamber assignment)
    (hl : ∀ i j, ContinuousAt (fun u => chart.logs (Function.update t (π 0) u) i j) (t (π 0)))
    (hp : ∀ p ∈ innerPairs (k+1), ContinuousAt
      (fun u => chart.pairLogs (Function.update t (π 0) u) p) (t (π 0))) :
    HasDerivAt (fun u => freePrimitive c endpoints assignment chart b π (Function.update t (π 0) u))
      ((c:ℂ)*weightedFreeDivergence c endpoints assignment chart b π t) (t (π 0)) := by
  apply freePrimitive_derivative
  · intro i j
    have H : HasDerivAt (fun u => straightDiff endpoints assignment (Function.update t (π 0) u) i j)
        (if i=π 0 then endpoints (assignment (π 0)) else 0) (t (π 0)) :=
      (straightPoint_update_derivative endpoints assignment t (π 0) i).sub_const _
    have he : ∀ᶠ u in 𝓝 (t (π 0)), Complex.exp (chart.logs (Function.update t (π 0) u) i j) =
        straightDiff endpoints assignment (Function.update t (π 0) u) i j := by
      filter_upwards [hmem] with u hu
      exact chart.puncture_log _ hu i j
    simpa [straightDiff,Function.update_eq_self] using continuous_branch_local_real_derivative _ _ _ _ he (hl i j) H
  · intro p hp'
    have H : HasDerivAt (fun u => straightPairDiff endpoints assignment (Function.update t (π 0) u) p)
        ((if p.2=π 0 then endpoints (assignment (π 0)) else 0)-
         (if p.1=π 0 then endpoints (assignment (π 0)) else 0)) (t (π 0)) :=
      (straightPoint_update_derivative endpoints assignment t (π 0) p.2).sub
        (straightPoint_update_derivative endpoints assignment t (π 0) p.1)
    have he : ∀ᶠ u in 𝓝 (t (π 0)), Complex.exp (chart.pairLogs (Function.update t (π 0) u) p) =
        straightPairDiff endpoints assignment (Function.update t (π 0) u) p := by
      filter_upwards [hmem] with u hu
      exact chart.pair_log _ hu p hp'
    simpa [straightPairDiff,Function.update_eq_self] using continuous_branch_local_real_derivative _ _ _ _ he (hp p hp') H


end
end AVCheck.ActualPeriodTop
