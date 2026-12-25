import AVCheck.ActualCanonicalTop

/-! Fixed canonical ray flux: the primitive is explicitly zero outside
the chamber, so the convention Complex.log 0 = 0 cannot create spurious
endpoint values. Genuine factor bounds and the fibre FTC prove top
projection first for c>2. -/
namespace AVCheck.ActualCanonicalFlux
noncomputable section
open scoped BigOperators Topology
open Set Filter MeasureTheory
open AVCheck.ActualCanonicalTop AVCheck.ActualPeriodTop AVCheck.ActualPeriodBasisBridge
open AVCheck.ActualPeriodBasis AVCheck.ActualPeriodContraction AVCheck.ActualSymmetricWeights
open AVCheck.ActualPeriodIndependence AVCheck.ActualOccupancyCasimir
open AVCheck.ActualContourTransport AVCheck.ActualPeriodDilation AVCheck.ActualHorizontalTransport
open AVCheck.ActualPeriods
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false

variable {L k : ℕ}

abbrev FreeIndex (L k : ℕ) := PeriodFactorIndex (Fin (L+1)) (k+1) (innerPairs (k+1))

/-- The marked label on the nonfree slots; the dummy label on the free
slot is never used as a pole. -/
def freeLabel (b : Occ (L+1) k) (π : Equiv.Perm (Fin (k+1))) (i : Fin (k+1)) :
    Fin (L+1) :=
  Fin.cases 0 (representative b) (π.symm i)

def freeExponent (c : ℝ) (b : Occ (L+1) k) (π : Equiv.Perm (Fin (k+1))) :
    FreeIndex L k → ℝ
  | Sum.inl (i,j) => if i≠π 0 ∧ j=freeLabel b π i then c-1 else c
  | Sum.inr _ => 2*c

def freeDistance (endpoints : Fin L→ℂ) (assignment : Fin (k+1)→Fin L)
    (t : Fin (k+1)→ℝ) (f : FreeIndex L k) : ℂ :=
  ActualHorizontalTransport.factorDistance (straightDiff endpoints assignment t)
    (straightPairDiff endpoints assignment t) f

def freeLog (endpoints : Fin L→ℂ) (assignment : Fin (k+1)→Fin L)
    (chart : StraightBranchChart endpoints assignment)
    (t : Fin (k+1)→ℝ) (f : FreeIndex L k) : ℂ :=
  ActualHorizontalTransport.factorDistance (chart.logs t) (chart.pairLogs t) f

def freeFactor (c : ℝ) (endpoints : Fin L→ℂ) (assignment : Fin (k+1)→Fin L)
    (chart : StraightBranchChart endpoints assignment) (b : Occ (L+1) k)
    (π : Equiv.Perm (Fin (k+1))) (t : Fin (k+1)→ℝ) (f : FreeIndex L k) : ℂ :=
  Complex.exp ((freeExponent c b π f:ℂ) * freeLog endpoints assignment chart t f)

def freeTangent (endpoints : Fin L→ℂ) (assignment : Fin (k+1)→Fin L)
    (π : Equiv.Perm (Fin (k+1))) : ℂ :=
  ∏ i ∈ Finset.univ.erase (π 0), endpoints (assignment i)

theorem freeExponent_gt_one (c : ℝ) (hc : 2<c) (b : Occ (L+1) k)
    (π : Equiv.Perm (Fin (k+1))) (f : FreeIndex L k) :
    1 < freeExponent c b π f := by
  rcases f with ⟨i,j⟩|p
  · change 1 < (if i≠π 0 ∧ j=freeLabel b π i then c-1 else c)
    split <;> linarith
  · simp [freeExponent]; linarith

theorem freeLog_lift (endpoints : Fin L→ℂ) (assignment : Fin (k+1)→Fin L)
    (chart : StraightBranchChart endpoints assignment) (t : Fin (k+1)→ℝ)
    (ht : t∈orderedRayChamber assignment) (f : FreeIndex L k) :
    Complex.exp (freeLog endpoints assignment chart t f)=freeDistance endpoints assignment t f := by
  rcases f with ⟨i,j⟩|p
  · exact chart.puncture_log t ht i j
  · exact chart.pair_log t ht p.val p.property

theorem freeDistance_continuous (endpoints : Fin L→ℂ) (assignment : Fin (k+1)→Fin L)
    (f : FreeIndex L k) : Continuous (fun t=>freeDistance endpoints assignment t f) := by
  rcases f with ⟨i,j⟩|p
  · change Continuous (fun t : Fin (k+1)→ℝ=> (t i:ℂ)*endpoints (assignment i)-puncturePoint endpoints j)
    exact (Complex.continuous_ofReal.comp (continuous_apply i)).mul continuous_const |>.sub continuous_const
  · change Continuous (fun t : Fin (k+1)→ℝ=>(t p.val.2:ℂ)*endpoints (assignment p.val.2)-
      (t p.val.1:ℂ)*endpoints (assignment p.val.1))
    exact ((Complex.continuous_ofReal.comp (continuous_apply p.val.2)).mul continuous_const).sub
      ((Complex.continuous_ofReal.comp (continuous_apply p.val.1)).mul continuous_const)

theorem freeFactor_norm (c : ℝ) (endpoints : Fin L→ℂ) (assignment : Fin (k+1)→Fin L)
    (chart : StraightBranchChart endpoints assignment) (b : Occ (L+1) k)
    (π : Equiv.Perm (Fin (k+1))) (t : Fin (k+1)→ℝ)
    (ht : t∈orderedRayChamber assignment) (f : FreeIndex L k) :
    ‖freeFactor c endpoints assignment chart b π t f‖ =
      ‖freeDistance endpoints assignment t f‖^(freeExponent c b π f) :=
  branch_power_norm _ _ (freeLog_lift endpoints assignment chart t ht f) _

theorem freePoles_as_prod (endpoints : Fin L→ℂ) (assignment : Fin (k+1)→Fin L)
    (b : Occ (L+1) k) (π : Equiv.Perm (Fin (k+1))) (t : Fin (k+1)→ℝ) :
    freePoles (puncturePoint endpoints) (straightPoint endpoints assignment t) (representative b) π =
      ∏ i, if i=π 0 then 1 else (straightDiff endpoints assignment t i (freeLabel b π i))⁻¹ := by
  rw [←Equiv.prod_comp π (fun i=>if i=π 0 then (1:ℂ) else
    (straightDiff endpoints assignment t i (freeLabel b π i))⁻¹)]
  rw [Fin.prod_univ_succ]
  simp only [if_true,one_mul]
  unfold freePoles
  apply Finset.prod_congr rfl
  intro i hi
  have hn : π i.succ≠π 0 := fun h=>Fin.succ_ne_zero i (π.injective h)
  simp [hn,freeLabel,pole,straightDiff]

/-- Absorb the poles only on occupied slots, so the free primitive is
literally a product with exponents c,c-1,2c. This equality holds on
the chamber, not at the zero-distance boundary. -/
theorem freePrimitive_factor_product (c : ℝ) (endpoints : Fin L→ℂ)
    (assignment : Fin (k+1)→Fin L) (chart : StraightBranchChart endpoints assignment)
    (b : Occ (L+1) k) (π : Equiv.Perm (Fin (k+1))) (t : Fin (k+1)→ℝ)
    (ht : t∈orderedRayChamber assignment) :
    freePrimitive c endpoints assignment chart b π t =
      (∏ f : FreeIndex L k, freeFactor c endpoints assignment chart b π t f) *
        freeTangent endpoints assignment π := by
  classical
  unfold freePrimitive freeTangent
  rw [freePoles_as_prod]
  congr 1
  unfold FreeIndex PeriodFactorIndex
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
  have H (i : Fin (k+1)) :
      (∏ j : Fin (L+1), freeFactor c endpoints assignment chart b π t (Sum.inl (i,j))) =
      (∏ j : Fin (L+1), Complex.exp ((c:ℂ)*chart.logs t i j)) *
        (if i=π 0 then 1 else (straightDiff endpoints assignment t i (freeLabel b π i))⁻¹) := by
    by_cases hi : i=π 0
    · simp [freeFactor,freeExponent,hi,freeLog,ActualHorizontalTransport.factorDistance]
    · rw [if_neg hi,←Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (freeLabel b π i)),
        ←Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (freeLabel b π i))]
      have E : (∏ j ∈ Finset.univ.erase (freeLabel b π i),
          freeFactor c endpoints assignment chart b π t (Sum.inl (i,j))) =
          ∏ j ∈ Finset.univ.erase (freeLabel b π i), Complex.exp ((c:ℂ)*chart.logs t i j) := by
        apply Finset.prod_congr rfl
        intro j hj
        simp [freeFactor,freeExponent,freeLog,ActualHorizontalTransport.factorDistance,
          Finset.ne_of_mem_erase hj]
      rw [E]
      simp only [freeFactor,freeExponent,hi,not_false_eq_true,and_true,if_pos rfl,if_pos hi,if_true,freeLog,
        ActualHorizontalTransport.factorDistance]
      rw [exp_shift_pole _ _ _ (chart.puncture_log t ht i (freeLabel b π i))]
      ring
  simp_rw [H]
  rw [Finset.prod_mul_distrib]
  have E : (∏ p : {p : Fin (k+1)×Fin (k+1) // p∈innerPairs (k+1)},
        freeFactor c endpoints assignment chart b π t (Sum.inr p)) =
        ∏ p ∈ innerPairs (k+1), Complex.exp (((2*c:ℝ):ℂ)*chart.pairLogs t p) := by
    exact (Finset.prod_subtype (innerPairs (k+1)) (fun _=>Iff.rfl)
      (fun p=>Complex.exp (((2*c:ℝ):ℂ)*chart.pairLogs t p))).symm
  rw [E]
  unfold periodLogSum
  rw [mul_add,Complex.exp_add]
  simp_rw [Finset.mul_sum,Complex.exp_sum]
  push_cast
  ring

section Bounds

theorem freeDistance_bound (a : Fin L→ℂ) (ha : ∀ i,‖a i‖=1) (hinj : Function.Injective a)
    (assignment : Fin (k+1)→Fin L) (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (t : Fin (k+1)→ℝ) (ht : t∈orderedRayChamber assignment) (f : FreeIndex L k) :
    ‖freeDistance (rayEndpoints a r) assignment t f‖ ≤ 2*(1+∑ i,r i) := by
  rcases f with ⟨i,j⟩|p
  · change ‖straightDiff (rayEndpoints a r) assignment t i j‖≤_
    rw [←factorDifference_puncture_eq]
    exact ray_factor_upper a ha hinj assignment r hr ht _
  · change ‖straightPairDiff (rayEndpoints a r) assignment t p.val‖≤_
    rw [←factorDifference_pair_eq a assignment r t p]
    exact ray_factor_upper a ha hinj assignment r hr ht _

theorem rayBound_nonneg (r : Fin L→ℝ) (hr : r∈positiveRadii L) :
    0 ≤ 2*(1+∑ i,r i) := by
  have H : 0 ≤ ∑ i,r i := Finset.sum_nonneg (fun i _=>(hr i).le)
  linarith

def freeProductBound (B c : ℝ) (endpoints : Fin L→ℂ) (assignment : Fin (k+1)→Fin L)
    (b : Occ (L+1) k) (π : Equiv.Perm (Fin (k+1))) (f : FreeIndex L k) : ℝ :=
  (∏ j ∈ Finset.univ.erase f, B^(freeExponent c b π j)) *
    ‖freeTangent endpoints assignment π‖

def freeDivisionBound (B c : ℝ) (endpoints : Fin L→ℂ) (assignment : Fin (k+1)→Fin L)
    (b : Occ (L+1) k) (π : Equiv.Perm (Fin (k+1))) (f : FreeIndex L k) : ℝ :=
  B^(freeExponent c b π f-1)*freeProductBound B c endpoints assignment b π f

theorem freeProductBound_nonneg (B c : ℝ) (hB : 0≤B)
    (endpoints : Fin L→ℂ) (assignment : Fin (k+1)→Fin L)
    (b : Occ (L+1) k) (π : Equiv.Perm (Fin (k+1))) (f : FreeIndex L k) :
    0≤freeProductBound B c endpoints assignment b π f :=
  mul_nonneg (Finset.prod_nonneg (fun _ _=>Real.rpow_nonneg hB _)) (norm_nonneg _)

theorem freeDivisionBound_nonneg (B c : ℝ) (hB : 0≤B)
    (endpoints : Fin L→ℂ) (assignment : Fin (k+1)→Fin L)
    (b : Occ (L+1) k) (π : Equiv.Perm (Fin (k+1))) (f : FreeIndex L k) :
    0≤freeDivisionBound B c endpoints assignment b π f :=
  mul_nonneg (Real.rpow_nonneg hB _) (freeProductBound_nonneg B c hB endpoints assignment b π f)

theorem freeFactor_others_bound (B c : ℝ) (hc : 2<c)
    (endpoints : Fin L→ℂ) (assignment : Fin (k+1)→Fin L)
    (chart : StraightBranchChart endpoints assignment) (b : Occ (L+1) k)
    (π : Equiv.Perm (Fin (k+1))) (t : Fin (k+1)→ℝ) (ht : t∈orderedRayChamber assignment)
    (hB : ∀ f,‖freeDistance endpoints assignment t f‖≤B) (f : FreeIndex L k) :
    ‖(∏ j ∈ Finset.univ.erase f,freeFactor c endpoints assignment chart b π t j) *
      freeTangent endpoints assignment π‖ ≤ freeProductBound B c endpoints assignment b π f := by
  rw [norm_mul,norm_prod,freeProductBound]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Finset.prod_le_prod (fun _ _=>norm_nonneg _)
  intro j hj
  rw [freeFactor_norm c endpoints assignment chart b π t ht]
  exact Real.rpow_le_rpow (norm_nonneg _) (hB j) (by linarith [freeExponent_gt_one c hc b π j])

theorem freePrimitive_selected_bound (B c : ℝ) (hc : 2<c)
    (endpoints : Fin L→ℂ) (assignment : Fin (k+1)→Fin L)
    (chart : StraightBranchChart endpoints assignment) (b : Occ (L+1) k)
    (π : Equiv.Perm (Fin (k+1))) (t : Fin (k+1)→ℝ) (ht : t∈orderedRayChamber assignment)
    (hB : ∀ f,‖freeDistance endpoints assignment t f‖≤B) (f : FreeIndex L k) :
    ‖freePrimitive c endpoints assignment chart b π t‖ ≤
      ‖freeDistance endpoints assignment t f‖^(freeExponent c b π f) *
        freeProductBound B c endpoints assignment b π f := by
  rw [freePrimitive_factor_product c endpoints assignment chart b π t ht,
    ←Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f),mul_assoc,norm_mul,
    freeFactor_norm c endpoints assignment chart b π t ht]
  exact mul_le_mul_of_nonneg_left (freeFactor_others_bound B c hc endpoints assignment chart b π t ht hB f)
    (Real.rpow_nonneg (norm_nonneg _) _)

theorem freePrimitive_div_bound (B c : ℝ) (hc : 2<c)
    (endpoints : Fin L→ℂ) (assignment : Fin (k+1)→Fin L)
    (chart : StraightBranchChart endpoints assignment) (b : Occ (L+1) k)
    (π : Equiv.Perm (Fin (k+1))) (t : Fin (k+1)→ℝ) (ht : t∈orderedRayChamber assignment)
    (hB : ∀ f,‖freeDistance endpoints assignment t f‖≤B) (f : FreeIndex L k) :
    ‖freePrimitive c endpoints assignment chart b π t /
      freeDistance endpoints assignment t f‖ ≤ freeDivisionBound B c endpoints assignment b π f := by
  have hn : freeDistance endpoints assignment t f≠0 :=
    freeLog_lift endpoints assignment chart t ht f ▸ Complex.exp_ne_zero _
  rw [norm_div,freeDivisionBound]
  calc
    _ ≤ (‖freeDistance endpoints assignment t f‖^(freeExponent c b π f) *
        freeProductBound B c endpoints assignment b π f) /
          ‖freeDistance endpoints assignment t f‖ :=
      div_le_div_of_nonneg_right
        (freePrimitive_selected_bound B c hc endpoints assignment chart b π t ht hB f) (norm_nonneg _)
    _ = ‖freeDistance endpoints assignment t f‖^(freeExponent c b π f-1) *
        freeProductBound B c endpoints assignment b π f := by
      rw [Real.rpow_sub_one (norm_ne_zero_iff.mpr hn)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) (hB f) (by linarith [freeExponent_gt_one c hc b π f]))
      (freeProductBound_nonneg B c ((norm_nonneg _).trans (hB f)) endpoints assignment b π f)

def allDivisionBound (B c : ℝ) (endpoints : Fin L→ℂ) (assignment : Fin (k+1)→Fin L)
    (b : Occ (L+1) k) (π : Equiv.Perm (Fin (k+1))) : ℝ :=
  ∑ f : FreeIndex L k,freeDivisionBound B c endpoints assignment b π f

theorem freePrimitive_div_uniform (B c : ℝ) (hc : 2<c)
    (endpoints : Fin L→ℂ) (assignment : Fin (k+1)→Fin L)
    (chart : StraightBranchChart endpoints assignment) (b : Occ (L+1) k)
    (π : Equiv.Perm (Fin (k+1))) (t : Fin (k+1)→ℝ) (ht : t∈orderedRayChamber assignment)
    (hB : ∀ f,‖freeDistance endpoints assignment t f‖≤B) (f : FreeIndex L k) :
    ‖freePrimitive c endpoints assignment chart b π t /
      freeDistance endpoints assignment t f‖ ≤ allDivisionBound B c endpoints assignment b π := by
  apply (freePrimitive_div_bound B c hc endpoints assignment chart b π t ht hB f).trans
  exact Finset.single_le_sum (fun j _=>freeDivisionBound_nonneg B c
    ((norm_nonneg _).trans (hB f)) endpoints assignment b π j) (Finset.mem_univ f)

theorem weightedFreeDivergence_as_primitive (c : ℝ) (endpoints : Fin L→ℂ)
    (assignment : Fin (k+1)→Fin L) (chart : StraightBranchChart endpoints assignment)
    (b : Occ (L+1) k) (π : Equiv.Perm (Fin (k+1))) (t : Fin (k+1)→ℝ) :
    weightedFreeDivergence c endpoints assignment chart b π t =
      endpoints (assignment (π 0)) *
      (freePrimitive c endpoints assignment chart b π t *
        ((∑ j, (straightDiff endpoints assignment t (π 0) j)⁻¹) +
          2*∑ i : Fin k,
            (straightPoint endpoints assignment t (π 0)-straightPoint endpoints assignment t (π i.succ))⁻¹)) := by
  unfold weightedFreeDivergence straightWeight freeDivergence freePrimitive
  rw [←Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (π 0))]
  unfold pole straightDiff
  ring

theorem weightedFreeDivergence_bound (B c : ℝ) (hc : 2<c)
    (endpoints : Fin L→ℂ) (assignment : Fin (k+1)→Fin L)
    (chart : StraightBranchChart endpoints assignment) (b : Occ (L+1) k)
    (π : Equiv.Perm (Fin (k+1))) (t : Fin (k+1)→ℝ) (ht : t∈orderedRayChamber assignment)
    (hB : ∀ f,‖freeDistance endpoints assignment t f‖≤B) :
    ‖weightedFreeDivergence c endpoints assignment chart b π t‖ ≤
      ‖endpoints (assignment (π 0))‖ *
        (((L+1:ℕ):ℝ)+2*k)*allDivisionBound B c endpoints assignment b π := by
  let P := freePrimitive c endpoints assignment chart b π t
  let y := straightPoint endpoints assignment t
  let M := allDivisionBound B c endpoints assignment b π
  have Hpunct (j : Fin (L+1)) :
      ‖P * (straightDiff endpoints assignment t (π 0) j)⁻¹‖≤M :=
    freePrimitive_div_uniform B c hc endpoints assignment chart b π t ht hB (Sum.inl (π 0,j))
  have Hpair (i : Fin k) : ‖P*(y (π 0)-y (π i.succ))⁻¹‖≤M := by
    have hn : π 0≠π i.succ := fun h=>Fin.succ_ne_zero i (π.injective h.symm)
    rcases lt_or_gt_of_ne hn with h|h
    · let f : FreeIndex L k := Sum.inr ⟨(π 0,π i.succ),by simp [innerPairs,h]⟩
      have H := freePrimitive_div_uniform B c hc endpoints assignment chart b π t ht hB f
      change ‖P/(y (π i.succ)-y (π 0))‖≤M at H
      rw [←neg_sub (y (π i.succ)) (y (π 0)),inv_neg,mul_neg,norm_neg,←div_eq_mul_inv]
      exact H
    · let f : FreeIndex L k := Sum.inr ⟨(π i.succ,π 0),by simp [innerPairs,h]⟩
      exact freePrimitive_div_uniform B c hc endpoints assignment chart b π t ht hB f
  rw [weightedFreeDivergence_as_primitive,norm_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  change ‖P*((∑ j,(straightDiff endpoints assignment t (π 0) j)⁻¹)+
    2*∑ i : Fin k,(y (π 0)-y (π i.succ))⁻¹)‖≤_
  rw [mul_add,←mul_assoc, mul_comm P 2,mul_assoc,Finset.mul_sum,Finset.mul_sum]
  apply (norm_add_le _ _).trans
  have Ha := (norm_sum_le Finset.univ (fun j : Fin (L+1)=>P*(straightDiff endpoints assignment t (π 0) j)⁻¹)).trans
    (Finset.sum_le_sum (fun j _=>Hpunct j))
  have Hb := (norm_sum_le Finset.univ (fun i : Fin k=>P*(y (π 0)-y (π i.succ))⁻¹)).trans
    (Finset.sum_le_sum (fun i _=>Hpair i))
  rw [norm_mul,Complex.norm_ofNat]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at Ha Hb
  change ‖∑ j : Fin (L+1), P*(straightDiff endpoints assignment t (π 0) j)⁻¹‖ +
      2*‖∑ i : Fin k,P*(y (π 0)-y (π i.succ))⁻¹‖≤_
  exact (add_le_add Ha (mul_le_mul_of_nonneg_left Hb (by norm_num))).trans_eq (by ring)

end Bounds


section ContinuityIntegrability

theorem canonicalFreeLog_continuousOn (a : Fin L→ℂ) (ha : ∀ i,‖a i‖=1)
    (hinj : Function.Injective a) (assignment : Fin (k+1)→Fin L)
    (r : Fin L→ℝ) (hr : r∈positiveRadii L) (f : FreeIndex L k) :
    ContinuousOn (fun t => freeLog (rayEndpoints a r) assignment
      (canonicalStraightChart a ha hinj assignment r hr) t f) (orderedRayChamber assignment) := by
  rcases f with ⟨i,j⟩|p
  · exact (canonicalRaySheet a ha hinj assignment).variableContinuous r hr (Sum.inl (i,j))
  · change ContinuousOn (fun t =>
      (if h : p.val∈innerPairs (k+1) then
        (canonicalRaySheet a ha hinj assignment).logs r t (Sum.inr (Sum.inl ⟨p.val,h⟩)) else 0))
      (orderedRayChamber assignment)
    simp only [dif_pos p.property]
    exact (canonicalRaySheet a ha hinj assignment).variableContinuous r hr (Sum.inr (Sum.inl p))

theorem canonicalFreePrimitive_continuousOn (c : ℝ)
    (a : Fin L→ℂ) (ha : ∀ i,‖a i‖=1) (hinj : Function.Injective a)
    (assignment : Fin (k+1)→Fin L) (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (b : Occ (L+1) k) (π : Equiv.Perm (Fin (k+1))) :
    ContinuousOn (freePrimitive c (rayEndpoints a r) assignment
      (canonicalStraightChart a ha hinj assignment r hr) b π) (orderedRayChamber assignment) := by
  let chart := canonicalStraightChart a ha hinj assignment r hr
  have H : ContinuousOn (fun t=>(∏ f : FreeIndex L k,
      freeFactor c (rayEndpoints a r) assignment chart b π t f) *
      freeTangent (rayEndpoints a r) assignment π) (orderedRayChamber assignment) := by
    apply ContinuousOn.mul _ continuousOn_const
    apply continuousOn_finset_prod
    intro f hf
    unfold freeFactor
    exact Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (canonicalFreeLog_continuousOn a ha hinj assignment r hr f))
  exact H.congr (fun t ht=>freePrimitive_factor_product c _ _ chart b π t ht)

theorem canonicalFreeDivergence_continuousOn (c : ℝ)
    (a : Fin L→ℂ) (ha : ∀ i,‖a i‖=1) (hinj : Function.Injective a)
    (assignment : Fin (k+1)→Fin L) (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (b : Occ (L+1) k) (π : Equiv.Perm (Fin (k+1))) :
    ContinuousOn (weightedFreeDivergence c (rayEndpoints a r) assignment
      (canonicalStraightChart a ha hinj assignment r hr) b π) (orderedRayChamber assignment) := by
  let chart := canonicalStraightChart a ha hinj assignment r hr
  have H : ContinuousOn (fun t=>rayEndpoints a r (assignment (π 0)) *
      (freePrimitive c (rayEndpoints a r) assignment chart b π t *
        ((∑ j,(straightDiff (rayEndpoints a r) assignment t (π 0) j)⁻¹) +
        2*∑ i : Fin k,(straightPoint (rayEndpoints a r) assignment t (π 0)-
          straightPoint (rayEndpoints a r) assignment t (π i.succ))⁻¹)))
      (orderedRayChamber assignment) := by
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.mul (canonicalFreePrimitive_continuousOn c a ha hinj assignment r hr b π)
    apply ContinuousOn.add
    · apply continuousOn_finset_sum
      intro j hj
      have h := (freeDistance_continuous (rayEndpoints a r) assignment
        (Sum.inl (π 0,j))).continuousOn (s:=orderedRayChamber assignment)
      exact h.inv₀ (fun t ht=>freeLog_lift _ _ chart t ht (Sum.inl (π 0,j)) ▸ Complex.exp_ne_zero _)
    · apply ContinuousOn.mul continuousOn_const
      apply continuousOn_finset_sum
      intro i hi
      have hcont (j : Fin (k+1)) :
          Continuous (fun t=>straightPoint (rayEndpoints a r) assignment t j) :=
        (Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const
      exact ((hcont (π 0)).sub (hcont (π i.succ))).continuousOn.inv₀
        (fun t ht=>sub_ne_zero.mpr ((chart_distinct_points chart t ht).ne
          (fun h=>Fin.succ_ne_zero i (π.injective h.symm))))
  exact H.congr (fun t _=>weightedFreeDivergence_as_primitive c _ _ chart b π t)

def canonicalFluxBound (c : ℝ) (a : Fin L→ℂ) (assignment : Fin (k+1)→Fin L)
    (r : Fin L→ℝ) (b : Occ (L+1) k) (π : Equiv.Perm (Fin (k+1))) : ℝ :=
  ‖rayEndpoints a r (assignment (π 0))‖ *
    (((L+1:ℕ):ℝ)+2*k) * allDivisionBound (2*(1+∑ i,r i)) c
      (rayEndpoints a r) assignment b π

theorem canonicalFreeDivergence_bound (c : ℝ) (hc : 2<c)
    (a : Fin L→ℂ) (ha : ∀ i,‖a i‖=1) (hinj : Function.Injective a)
    (assignment : Fin (k+1)→Fin L) (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (b : Occ (L+1) k) (π : Equiv.Perm (Fin (k+1))) (t : Fin (k+1)→ℝ)
    (ht : t∈orderedRayChamber assignment) :
    ‖weightedFreeDivergence c (rayEndpoints a r) assignment
      (canonicalStraightChart a ha hinj assignment r hr) b π t‖ ≤
      canonicalFluxBound c a assignment r b π :=
  weightedFreeDivergence_bound _ c hc _ _ _ b π t ht (freeDistance_bound a ha hinj assignment r hr t ht)

theorem canonicalFreeDivergence_integrable (c : ℝ) (hc : 2<c)
    (a : Fin L→ℂ) (ha : ∀ i,‖a i‖=1) (hinj : Function.Injective a)
    (assignment : Fin (k+1)→Fin L) (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (b : Occ (L+1) k) (π : Equiv.Perm (Fin (k+1))) :
    IntegrableOn (weightedFreeDivergence c (rayEndpoints a r) assignment
      (canonicalStraightChart a ha hinj assignment r hr) b π)
      (orderedRayChamber assignment) (cubeMeasure (k+1)) := by
  haveI : IsFiniteMeasure (cubeMeasure (k+1)) := by unfold cubeMeasure; infer_instance
  apply (integrable_const (μ:=(cubeMeasure (k+1)).restrict (orderedRayChamber assignment))
    (canonicalFluxBound c a assignment r b π)).mono'
  · exact (canonicalFreeDivergence_continuousOn c a ha hinj assignment r hr b π).aestronglyMeasurable
      (orderedRayChamber_open assignment).measurableSet
  · filter_upwards [ae_restrict_mem (μ:=cubeMeasure (k+1))
      (orderedRayChamber_open assignment).measurableSet] with t ht
    exact canonicalFreeDivergence_bound c hc a ha hinj assignment r hr b π t ht

end ContinuityIntegrability


section ZeroExtension

/-- At collisions and punctures the primitive is extended by zero.
In particular, we never evaluate the interior logarithmic formula at
a zero distance (Complex.log 0 is a totalized function). -/
def freePrimitiveZero (c : ℝ) (endpoints : Fin L→ℂ)
    (assignment : Fin (k+1)→Fin L) (chart : StraightBranchChart endpoints assignment)
    (b : Occ (L+1) k) (π : Equiv.Perm (Fin (k+1))) (t : Fin (k+1)→ℝ) : ℂ := by
  classical
  exact if t∈orderedRayChamber assignment then freePrimitive c endpoints assignment chart b π t else 0

theorem freePrimitiveZero_eq_zero_of_distance_zero (c : ℝ) (endpoints : Fin L→ℂ)
    (assignment : Fin (k+1)→Fin L) (chart : StraightBranchChart endpoints assignment)
    (b : Occ (L+1) k) (π : Equiv.Perm (Fin (k+1))) (t : Fin (k+1)→ℝ)
    (f : FreeIndex L k) (hzero : freeDistance endpoints assignment t f=0) :
    freePrimitiveZero c endpoints assignment chart b π t=0 := by
  unfold freePrimitiveZero
  apply if_neg
  intro h
  exact Complex.exp_ne_zero _ ((freeLog_lift endpoints assignment chart t h f).trans hzero)

theorem canonicalPrimitiveZero_selected_bound (c : ℝ) (hc : 2<c)
    (a : Fin L→ℂ) (ha : ∀ i,‖a i‖=1) (hinj : Function.Injective a)
    (assignment : Fin (k+1)→Fin L) (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (b : Occ (L+1) k) (π : Equiv.Perm (Fin (k+1))) (t : Fin (k+1)→ℝ)
    (f : FreeIndex L k) :
    ‖freePrimitiveZero c (rayEndpoints a r) assignment
      (canonicalStraightChart a ha hinj assignment r hr) b π t‖ ≤
      ‖freeDistance (rayEndpoints a r) assignment t f‖^(freeExponent c b π f) *
        freeProductBound (2*(1+∑ i,r i)) c (rayEndpoints a r) assignment b π f := by
  by_cases ht : t∈orderedRayChamber assignment
  · rw [freePrimitiveZero,if_pos ht]
    exact freePrimitive_selected_bound _ c hc _ _ _ b π t ht
      (freeDistance_bound a ha hinj assignment r hr t ht) f
  · rw [freePrimitiveZero,if_neg ht,norm_zero]
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (freeProductBound_nonneg _ c (rayBound_nonneg r hr) _ _ b π f)

/-- A zero of any actual distance forces the explicitly extended
primitive to be continuous with value zero. The other factors may
approach simultaneous collisions or log cut jumps: only their uniform
norm bounds, not their pointwise limits, enter this argument. -/
theorem canonicalPrimitiveZero_continuousAt_of_distance_zero (c : ℝ) (hc : 2<c)
    (a : Fin L→ℂ) (ha : ∀ i,‖a i‖=1) (hinj : Function.Injective a)
    (assignment : Fin (k+1)→Fin L) (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (b : Occ (L+1) k) (π : Equiv.Perm (Fin (k+1))) (t : Fin (k+1)→ℝ)
    (f : FreeIndex L k) (hzero : freeDistance (rayEndpoints a r) assignment t f=0) :
    ContinuousAt (freePrimitiveZero c (rayEndpoints a r) assignment
      (canonicalStraightChart a ha hinj assignment r hr) b π) t := by
  change Tendsto _ (𝓝 t) (𝓝 _)
  rw [freePrimitiveZero_eq_zero_of_distance_zero c _ _ _ b π t f hzero]
  have H : Tendsto (fun u=>freeDistance (rayEndpoints a r) assignment u f) (𝓝 t) (𝓝 0) := by
    rw [←hzero]
    exact (freeDistance_continuous (rayEndpoints a r) assignment f).continuousAt
  have HE := norm_rpow_tendsto_zero H (a:=freeExponent c b π f)
    (by linarith [freeExponent_gt_one c hc b π f])
  have HT := HE.mul (tendsto_const_nhds
    (x:=freeProductBound (2*(1+∑ i,r i)) c (rayEndpoints a r) assignment b π f))
  apply squeeze_zero_norm (a:=fun u=>
    ‖freeDistance (rayEndpoints a r) assignment u f‖^(freeExponent c b π f) *
      freeProductBound (2*(1+∑ i,r i)) c (rayEndpoints a r) assignment b π f)
  · exact fun u=>canonicalPrimitiveZero_selected_bound c hc a ha hinj assignment r hr b π u f
  · simpa using HT

theorem updateLine_continuous (t : Fin (k+1)→ℝ) (i : Fin (k+1)) :
    Continuous (fun u : ℝ=>Function.update t i u) := by
  apply continuous_pi
  intro j
  by_cases h : j=i
  · subst j; simpa using continuous_id
  · simpa [Function.update_of_ne h] using (continuous_const (y:=t j))

theorem canonicalPrimitiveZero_derivative (c : ℝ)
    (a : Fin L→ℂ) (ha : ∀ i,‖a i‖=1) (hinj : Function.Injective a)
    (assignment : Fin (k+1)→Fin L) (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (b : Occ (L+1) k) (π : Equiv.Perm (Fin (k+1))) (t : Fin (k+1)→ℝ)
    (ht : t∈orderedRayChamber assignment) :
    HasDerivAt (fun u=>freePrimitiveZero c (rayEndpoints a r) assignment
      (canonicalStraightChart a ha hinj assignment r hr) b π (Function.update t (π 0) u))
      ((c:ℂ)*weightedFreeDivergence c (rayEndpoints a r) assignment
        (canonicalStraightChart a ha hinj assignment r hr) b π t) (t (π 0)) := by
  apply (canonical_freePrimitive_derivative c a ha hinj assignment r hr b π t ht).congr_of_eventuallyEq
  have H : ∀ᶠ u in 𝓝 (t (π 0)), Function.update t (π 0) u∈orderedRayChamber assignment := by
    apply (updateLine_continuous t (π 0)).continuousAt
    simpa only [Function.update_eq_self] using (orderedRayChamber_open assignment).mem_nhds ht
  filter_upwards [H] with u hu
  unfold freePrimitiveZero
  exact if_pos hu

end ZeroExtension

section FiberEndpoints

def rayOrder (assignment : Fin (k+1)→Fin L) (i j : Fin (k+1)) : Prop :=
  assignment i=assignment j ∧ i<j

instance rayOrderDecidable (assignment : Fin (k+1)→Fin L) (i j : Fin (k+1)) :
    Decidable (rayOrder assignment i j) := inferInstanceAs (Decidable (_ ∧ _))

theorem rayOrder_irrefl (assignment : Fin (k+1)→Fin L) (i : Fin (k+1)) :
    ¬rayOrder assignment i i := by simp [rayOrder]

theorem lowerFace_zeroDistance (endpoints : Fin L→ℂ) (assignment : Fin (k+1)→Fin L)
    (i : Fin (k+1)) (t : Fin (k+1)→ℝ) :
    ∃ f : FreeIndex L k, freeDistance endpoints assignment
      (Function.update t i (lowerEndpoint (rayOrder assignment) i t)) f=0 := by
  let lo := lowerEndpoint (rayOrder assignment) i t
  have H : lo∈lowerEndpoints (rayOrder assignment) i t :=
    Finset.max'_mem _ _
  change lo ∈ insert 0 ((Finset.univ.filter (fun j=>j≠i ∧ rayOrder assignment j i)).image t) at H
  rcases Finset.mem_insert.mp H with h|h
  · refine ⟨Sum.inl (i,0),?_⟩
    change straightDiff endpoints assignment (Function.update t i lo) i 0=0
    simp [straightDiff,straightPoint,puncturePoint,h]
  · obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp h
    obtain ⟨hne,heq,hlt⟩ := (Finset.mem_filter.mp hj).2
    refine ⟨Sum.inr ⟨(j,i),by simp [innerPairs,hlt]⟩,?_⟩
    change straightPairDiff endpoints assignment (Function.update t i lo) (j,i)=0
    simp [straightPairDiff,straightPoint,Function.update_of_ne hne,←hji,heq]

theorem upperFace_zeroDistance (endpoints : Fin L→ℂ) (assignment : Fin (k+1)→Fin L)
    (i : Fin (k+1)) (t : Fin (k+1)→ℝ) :
    ∃ f : FreeIndex L k, freeDistance endpoints assignment
      (Function.update t i (upperEndpoint (rayOrder assignment) i t)) f=0 := by
  let hi := upperEndpoint (rayOrder assignment) i t
  have H : hi∈upperEndpoints (rayOrder assignment) i t := Finset.min'_mem _ _
  change hi ∈ insert 1 ((Finset.univ.filter (fun j=>j≠i ∧ rayOrder assignment i j)).image t) at H
  rcases Finset.mem_insert.mp H with h|h
  · refine ⟨Sum.inl (i,(assignment i).succ),?_⟩
    change straightDiff endpoints assignment (Function.update t i hi) i (assignment i).succ=0
    simp [straightDiff,straightPoint,puncturePoint,h]
  · obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp h
    obtain ⟨hne,heq,hlt⟩ := (Finset.mem_filter.mp hj).2
    refine ⟨Sum.inr ⟨(i,j),by simp [innerPairs,hlt]⟩,?_⟩
    change straightPairDiff endpoints assignment (Function.update t i hi) (i,j)=0
    simp [straightPairDiff,straightPoint,Function.update_of_ne hne,←hji,heq]

end FiberEndpoints


section FiberFlux
set_option maxHeartbeats 500000

/-- The primitive has genuine zero endpoint traces on each ordered
ray fibre. The interval may be empty; the two endpoint statements
still hold, and the FTC then contributes zero. -/
theorem canonicalFiber_boundary (c : ℝ) (hc : 2<c)
    (a : Fin L→ℂ) (ha : ∀ i,‖a i‖=1) (hinj : Function.Injective a)
    (assignment : Fin (k+1)→Fin L) (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (b : Occ (L+1) k) (π : Equiv.Perm (Fin (k+1))) (t : Fin (k+1)→ℝ)
    (hv : otherValid (rayOrder assignment) (π 0) t) :
    let i := π 0
    let lo := lowerEndpoint (rayOrder assignment) i t
    let hi := upperEndpoint (rayOrder assignment) i t
    let P := fun u : ℝ => freePrimitiveZero c (rayEndpoints a r) assignment
      (canonicalStraightChart a ha hinj assignment r hr) b π (Function.update t i u)
    let D := fun u : ℝ => (c:ℂ)*weightedFreeDivergence c (rayEndpoints a r) assignment
      (canonicalStraightChart a ha hinj assignment r hr) b π (Function.update t i u)
    ContinuousOn P (Icc lo hi) ∧ (∀ u∈Ioo lo hi,HasDerivAt P (D u) u) ∧
      IntegrableOn D (Ioo lo hi) ∧ P lo=P hi := by
  intro i lo hi P D
  let chart := canonicalStraightChart a ha hinj assignment r hr
  have hmem (u : ℝ) (hu : u∈Ioo lo hi) :
      Function.update t i u∈orderedRayChamber assignment :=
    (chamber_fiber_iff (rayOrder assignment) i t (rayOrder_irrefl assignment i) u).mpr ⟨hv,hu⟩
  obtain ⟨fl,hfl⟩ := lowerFace_zeroDistance (rayEndpoints a r) assignment i t
  obtain ⟨fh,hfh⟩ := upperFace_zeroDistance (rayEndpoints a r) assignment i t
  have hlo : P lo=0 :=
    freePrimitiveZero_eq_zero_of_distance_zero c _ _ chart b π _ fl hfl
  have hhi : P hi=0 :=
    freePrimitiveZero_eq_zero_of_distance_zero c _ _ chart b π _ fh hfh
  have hloC : ContinuousAt P lo :=
    (canonicalPrimitiveZero_continuousAt_of_distance_zero c hc a ha hinj assignment r hr b π
      _ fl hfl).comp (updateLine_continuous t i).continuousAt
  have hhiC : ContinuousAt P hi :=
    (canonicalPrimitiveZero_continuousAt_of_distance_zero c hc a ha hinj assignment r hr b π
      _ fh hfh).comp (updateLine_continuous t i).continuousAt
  have hder (u : ℝ) (hu : u∈Ioo lo hi) : HasDerivAt P (D u) u := by
    have H := canonicalPrimitiveZero_derivative c a ha hinj assignment r hr b π
      (Function.update t i u) (hmem u hu)
    change HasDerivAt (fun v => freePrimitiveZero c _ assignment chart b π
      (Function.update (Function.update t i u) i v)) (D u) ((Function.update t i u) i) at H
    rw [Function.update_self] at H
    simpa only [Function.update_idem] using H
  have hDC : ContinuousOn D (Ioo lo hi) := by
    apply ContinuousOn.mul continuousOn_const
    exact (canonicalFreeDivergence_continuousOn c a ha hinj assignment r hr b π).comp
      (updateLine_continuous t i).continuousOn (fun u hu=>hmem u hu)
  have hDI : IntegrableOn D (Ioo lo hi) := by
    haveI : IsFiniteMeasure (volume.restrict (Ioo lo hi)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    apply (integrable_const (μ:=volume.restrict (Ioo lo hi))
      (‖(c:ℂ)‖ * canonicalFluxBound c a assignment r b π)).mono'
    · exact hDC.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=lo) (b:=hi))] with u hu
      change ‖(c:ℂ)*weightedFreeDivergence c _ assignment chart b π (Function.update t i u)‖≤_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (canonicalFreeDivergence_bound c hc a ha hinj assignment r hr b π _ (hmem u hu)) (norm_nonneg _)
  refine ⟨?_,hder,hDI,hlo.trans hhi.symm⟩
  intro u hu
  by_cases hl : u=lo
  · subst u; exact hloC.continuousWithinAt
  · by_cases hh : u=hi
    · subst u; exact hhiC.continuousWithinAt
    · exact (hder u ⟨lt_of_le_of_ne hu.1 (Ne.symm hl),lt_of_le_of_ne hu.2 hh⟩).continuousAt.continuousWithinAt

/-- Fubini applied to the actual zero-extended primitive yields the
vanishing integral of every individual free-slot divergence. -/
theorem canonical_integrated_free_flux_zero (c : ℝ) (hc : 2<c)
    (a : Fin L→ℂ) (ha : ∀ i,‖a i‖=1) (hinj : Function.Injective a)
    (assignment : Fin (k+1)→Fin L) (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (b : Occ (L+1) k) (π : Equiv.Perm (Fin (k+1))) :
    ∫ t in orderedRayChamber assignment, weightedFreeDivergence c (rayEndpoints a r)
      assignment (canonicalStraightChart a ha hinj assignment r hr) b π t
      ∂(cubeMeasure (k+1))=0 := by
  let chart := canonicalStraightChart a ha hinj assignment r hr
  have H := integrated_coordinate_flux_zero (rayOrder assignment) (π 0)
    (rayOrder_irrefl assignment (π 0))
    (freePrimitiveZero c (rayEndpoints a r) assignment chart b π)
    (fun t=>(c:ℂ)*weightedFreeDivergence c (rayEndpoints a r) assignment chart b π t)
    ((canonicalFreeDivergence_integrable c hc a ha hinj assignment r hr b π).const_mul (c:ℂ))
    (fun v hv=>by
      simpa only [←insertNth_update] using canonicalFiber_boundary c hc a ha hinj assignment r hr b π
        ((π 0).insertNth (α:=fun _=>ℝ) (0:ℝ) v) hv)
  change (∫ t in orderedRayChamber assignment, (c:ℂ)*weightedFreeDivergence c
    (rayEndpoints a r) assignment chart b π t ∂(cubeMeasure (k+1)))=0 at H
  rw [integral_const_mul] at H
  rcases mul_eq_zero.mp H with hz|hz
  · exact (show c≠0 by linarith) (by exact_mod_cast hz) |>.elim
  · exact hz

/-- Top-weight contraction for the genuine canonical straight period
column, for real c>2. Every analytic boundary and integrability premise
has now been derived for this actual chart. -/
theorem canonical_straightColumn_top_gt_two (c : ℝ) (hc : 2<c)
    (a : Fin L→ℂ) (ha : ∀ i,‖a i‖=1) (hinj : Function.Injective a)
    (assignment : Fin (k+1)→Fin L) (r : Fin L→ℝ) (hr : r∈positiveRadii L) :
    contraction (straightColumn c (rayEndpoints a r) assignment
      (canonicalStraightChart a ha hinj assignment r hr))=0 := by
  apply straightColumn_top_of_free_flux
  · intro b
    exact straightIntegrand_integrable_of_raySheet (canonicalRaySheet a ha hinj assignment)
      ha hinj (representative b) (by linarith) r hr
  · exact fun b π=>canonicalFreeDivergence_integrable c hc a ha hinj assignment r hr b π
  · exact fun b π=>canonical_integrated_free_flux_zero c hc a ha hinj assignment r hr b π

end FiberFlux


end
end AVCheck.ActualCanonicalFlux
