import AVCheck.ActualStraightTransport
import AVCheck.ActualExchangePhase
import AVCheck.ActualCurvedTarget
import AVCheck.ActualOrderedSlotReindex

/-! Literal reindexing of all straight period slots, including the
orientation of pair logarithms. Reversing an ordered pair contributes
precisely a shift of pi*i. The resulting total shift is independent of
the row label, and the actual averaged integral transforms by one
exponential factor for every complex exponent. -/
noncomputable section
namespace AVCheck.ActualSlotLogReindex
open Set Filter MeasureTheory Complex
open scoped Topology BigOperators
open AVCheck.ActualStraightTransport AVCheck.ActualStraightPhase
open AVCheck.ActualPeriodDilation AVCheck.ActualPeriodBasisBridge AVCheck.ActualPeriodBasis
open AVCheck.ActualPeriodIndependence AVCheck.ActualCanonicalEndpoint
open AVCheck.ActualContourTransport AVCheck.ActualExchangePhase AVCheck.ActualPeriods
open AVCheck.ActualHorizontalTransport AVCheck.ActualSymmetricWeights
open AVCheck.ActualCurvedTarget
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false

section Generic
variable {n K : ℕ}
variable (perm : Equiv.Perm (Fin n))

/-- Target coordinates in the actual inverse slot order. -/
def slotReindexParam (t : Fin n→ℝ) : Fin n→ℝ := t∘perm.symm

@[simp] theorem slotReindexParam_apply (t : Fin n→ℝ) (i : Fin n) :
    slotReindexParam perm t (perm i)=t i := by simp [slotReindexParam,Function.comp_def]

theorem slotReindexParam_continuous : Continuous (slotReindexParam perm) := by
  apply continuous_pi
  intro i
  exact continuous_apply (perm.symm i)

variable {b b' : Fin n→Fin K}
variable (hl : ∀ i,b' (perm i)=b i)
variable (ho : ∀ i j,b i=b j→(i<j↔perm i<perm j))

include hl ho in
/-- Fibre-order compatibility makes the literal reindexing preserve
every strict inequality in the ordered chamber. -/
theorem slotReindexParam_mapsTo : MapsTo (slotReindexParam perm)
    (orderedRayChamber b) (orderedRayChamber b') := by
  intro t ht
  refine ⟨fun i=>ht.1 _,?_⟩
  intro i j hij
  have H : b (perm.symm i)=b (perm.symm j) := by
    rw [← hl (perm.symm i),← hl (perm.symm j),perm.apply_symm_apply,perm.apply_symm_apply]
    exact hij.1
  have H' : perm.symm i<perm.symm j :=
    (ho _ _ H).mpr (by simpa using hij.2)
  exact ht.2 _ _ ⟨H,H'⟩

variable (E : Fin K→ℂ)

include hl in
theorem slotReindexPoint (t : Fin n→ℝ) (i : Fin n) :
    straightPoint E b' (slotReindexParam perm t) (perm i)=straightPoint E b t i := by
  simp [straightPoint,hl,slotReindexParam_apply]

include hl in
theorem slotReindexDiff (t : Fin n→ℝ) (i : Fin n) (j : Fin (K+1)) :
    straightDiff E b' (slotReindexParam perm t) (perm i) j=straightDiff E b t i j := by
  unfold straightDiff
  rw [slotReindexPoint perm hl]

/-- One ordered representative of the image unordered pair. -/
def slotReindexPair (q : Fin n×Fin n) : Fin n×Fin n :=
  if perm q.1<perm q.2 then (perm q.1,perm q.2) else (perm q.2,perm q.1)

theorem slotReindexPair_mem (q : Fin n×Fin n) (hq : q∈innerPairs n) :
    slotReindexPair perm q∈innerPairs n := by
  have H : q.1<q.2 := by simpa [innerPairs] using hq
  by_cases h : perm q.1<perm q.2
  · simp [slotReindexPair,h,innerPairs]
  · have h' : perm q.2<perm q.1 := lt_of_le_of_ne (le_of_not_gt h) (fun e=>H.ne (perm.injective e.symm))
    simp [slotReindexPair,h,innerPairs,h']

/-- Reindexing all unordered pairs is a genuine permutation, not a
cardinality comparison. -/
def slotReindexPairEquiv : Equiv.Perm {q : Fin n×Fin n // q∈innerPairs n} :=
  pairPerm (fun i : Fin n=>i.val) Fin.val_injective perm

theorem slotReindexPairEquiv_val (q : {q : Fin n×Fin n // q∈innerPairs n}) :
    (slotReindexPairEquiv perm q).val=slotReindexPair perm q.val := by
  by_cases h : perm q.val.1<perm q.val.2
  · exact (pairImage_pos (fun i : Fin n=>i.val) Fin.val_injective perm q h).trans
      (by simp [slotReindexPair,h])
  · exact (pairImage_neg (fun i : Fin n=>i.val) Fin.val_injective perm q h).trans
      (by simp [slotReindexPair,h])

/-- For reversed pair orientation the added logarithmic shift is
exactly pi*i, with positive sign. -/
def slotPairSignShift (q : Fin n×Fin n) : ℂ :=
  if perm q.1<perm q.2 then 0 else (Real.pi:ℂ)*Complex.I

theorem slotPairSignShift_exp (q : Fin n×Fin n) :
    Complex.exp (slotPairSignShift perm q)=if perm q.1<perm q.2 then 1 else -1 := by
  by_cases h : perm q.1<perm q.2 <;> simp [slotPairSignShift,h,Complex.exp_pi_mul_I]

include hl in
theorem slotPairDiff_signed (t : Fin n→ℝ) (q : Fin n×Fin n) :
    straightPairDiff E b' (slotReindexParam perm t) (slotReindexPair perm q) *
      Complex.exp (slotPairSignShift perm q)=straightPairDiff E b t q := by
  by_cases h : perm q.1<perm q.2
  · simp [slotReindexPair,slotPairSignShift,h,straightPairDiff,slotReindexPoint perm hl]
  · simp [slotReindexPair,slotPairSignShift,h,straightPairDiff,slotReindexPoint perm hl,
      Complex.exp_pi_mul_I]

variable (D : CoherentChart E b')

include hl ho in
/-- Pull the target coherent log sheet to the source slots, using
the actual signed pair orientation rather than assuming it invariant. -/
def slotReindexedChart : CoherentChart E b where
  logs t i j := D.logs (slotReindexParam perm t) (perm i) j
  pairLogs t q := D.pairLogs (slotReindexParam perm t) (slotReindexPair perm q)+slotPairSignShift perm q
  puncture_log t ht i j := by
    rw [D.puncture_log _ (slotReindexParam_mapsTo perm hl ho ht),slotReindexDiff perm hl]
  pair_log t ht q hq := by
    rw [Complex.exp_add,D.pair_log _ (slotReindexParam_mapsTo perm hl ho ht) _
      (slotReindexPair_mem perm q hq),slotPairDiff_signed perm hl]
  punctContinuous i j := (D.punctContinuous (perm i) j).comp
    (slotReindexParam_continuous perm).continuousOn (slotReindexParam_mapsTo perm hl ho)
  pairContinuous q hq := ((D.pairContinuous _ (slotReindexPair_mem perm q hq)).comp
    (slotReindexParam_continuous perm).continuousOn (slotReindexParam_mapsTo perm hl ho)).add continuousOn_const

/-- Total contribution of all reversed pair arguments, counting each
genuine pair with exponent 2c. -/
def slotTotalSignShift : ℂ := 2*∑ q∈innerPairs n,slotPairSignShift perm q

theorem slotPairLog_sum (P : (Fin n×Fin n)→ℂ) :
    ∑ q∈innerPairs n,P (slotReindexPair perm q)=∑ q∈innerPairs n,P q := by
  rw [←Finset.sum_attach (innerPairs n) (fun q=>P (slotReindexPair perm q)),
    ←Finset.sum_attach (innerPairs n) P]
  simp only [←Finset.univ_eq_attach]
  apply Fintype.sum_equiv (slotReindexPairEquiv perm)
  intro q
  rw [slotReindexPairEquiv_val]

theorem slotReindexedChart_logSum (t : Fin n→ℝ) :
    periodLogSum ((slotReindexedChart perm hl ho E D).logs t) (innerPairs n)
      ((slotReindexedChart perm hl ho E D).pairLogs t) =
    periodLogSum (D.logs (slotReindexParam perm t)) (innerPairs n)
      (D.pairLogs (slotReindexParam perm t))+slotTotalSignShift perm := by
  have Hp : (∑ i,∑ j,D.logs (slotReindexParam perm t) (perm i) j)=
      ∑ i,∑ j,D.logs (slotReindexParam perm t) i j :=
    Equiv.sum_comp perm (fun i=>∑ j,D.logs (slotReindexParam perm t) i j)
  unfold periodLogSum slotTotalSignShift
  change (∑ i,∑ j,D.logs _ (perm i) j)+
    2*(∑ q∈innerPairs n,(D.pairLogs _ (slotReindexPair perm q)+slotPairSignShift perm q))=_
  rw [Hp,Finset.sum_add_distrib,slotPairLog_sum]
  ring

/-- The finite row symmetrisation is invariant under changing
integration-slot numbering: translate every row permutation by the
actual inverse slot permutation. -/
def slotRowPermEquiv : Equiv.Perm (Equiv.Perm (Fin n)) where
  toFun σ := perm.symm.trans σ
  invFun σ := perm.trans σ
  left_inv σ := by ext i; simp
  right_inv σ := by ext i; simp

@[simp] theorem slotRowPermEquiv_apply (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    slotRowPermEquiv perm σ (perm i)=σ i := by simp [slotRowPermEquiv]

include hl in
theorem slotRationalPoleProduct (l : Fin n→Fin (K+1)) (σ : Equiv.Perm (Fin n))
    (t : Fin n→ℝ) :
    rationalPoleProduct (l∘σ) (straightDiff E b t)=
    rationalPoleProduct (l∘slotRowPermEquiv perm σ) (straightDiff E b' (slotReindexParam perm t)) := by
  unfold rationalPoleProduct
  apply Fintype.prod_equiv perm
  intro i
  rw [Function.comp_apply,Function.comp_apply,slotRowPermEquiv_apply,slotReindexDiff perm hl]

include hl in
theorem slotTangentProduct :
    (∏ i,E (b i))=∏ i,E (b' i) := by
  apply Fintype.prod_equiv perm
  intro i
  rw [hl]

/-- Actual factorial-averaged straight integrands, at every complex
exponent, differ by one row-independent exponential factor. -/
theorem complexStraightIntegrand_slot_reindex
    (l : Fin n→Fin (K+1)) (c : ℂ) (t : Fin n→ℝ) :
    complexStraightIntegrand (slotReindexedChart perm hl ho E D).toStraightBranchChart l c t =
      Complex.exp (c*slotTotalSignShift perm)*
      complexStraightIntegrand D.toStraightBranchChart l c (slotReindexParam perm t) := by
  unfold complexStraightIntegrand
  rw [slotReindexedChart_logSum]
  have H (σ : Equiv.Perm (Fin n)) :
      weightedExp (rationalPoleProduct (l∘σ) (straightDiff E b t))
        (periodLogSum (D.logs (slotReindexParam perm t)) (innerPairs n)
          (D.pairLogs (slotReindexParam perm t))+slotTotalSignShift perm) c * (∏ i,E (b i)) =
      Complex.exp (c*slotTotalSignShift perm)*
      (weightedExp (rationalPoleProduct (l∘slotRowPermEquiv perm σ)
        (straightDiff E b' (slotReindexParam perm t)))
        (periodLogSum (D.logs (slotReindexParam perm t)) (innerPairs n)
          (D.pairLogs (slotReindexParam perm t))) c * (∏ i,E (b' i))) := by
    rw [slotRationalPoleProduct perm hl,slotTangentProduct perm hl]
    unfold weightedExp
    rw [mul_add,Complex.exp_add]
    ring
  simp_rw [H]
  rw [←Finset.mul_sum]
  have HS := Equiv.sum_comp (slotRowPermEquiv perm)
    (fun σ : Equiv.Perm (Fin n)=>weightedExp (rationalPoleProduct (l∘σ)
      (straightDiff E b' (slotReindexParam perm t)))
      (periodLogSum (D.logs (slotReindexParam perm t)) (innerPairs n)
        (D.pairLogs (slotReindexParam perm t))) c * (∏ i,E (b' i)))
  rw [HS]
  ring


/-- Number of actual ordered source pairs whose labels reverse under
the slot permutation. -/
def slotInversions : Finset (Fin n×Fin n) :=
  (innerPairs n).filter (fun q=>¬perm q.1<perm q.2)

theorem slotTotalSignShift_formula :
    slotTotalSignShift perm=2*((slotInversions perm).card:ℂ)*(Real.pi:ℂ)*Complex.I := by
  classical
  unfold slotTotalSignShift slotInversions slotPairSignShift
  have H : (∑ q∈innerPairs n,if perm q.1<perm q.2 then 0 else (Real.pi:ℂ)*Complex.I)=
      ∑ q∈(innerPairs n).filter (fun q=>¬perm q.1<perm q.2),((Real.pi:ℂ)*Complex.I) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q hq
    by_cases h : perm q.1<perm q.2 <;> simp [h]
  rw [H,Finset.sum_const,nsmul_eq_mul]
  ring

/-- The canonical, strictly increasing full sample lies in every
straight-ray ordered chamber. -/
def slotSample (n : ℕ) : Fin n→ℝ := AVCheck.ActualExchangeChambers.orderedPoint

theorem slotSample_mem (b : Fin n→Fin K) : slotSample n∈orderedRayChamber b :=
  ⟨AVCheck.ActualExchangeChambers.orderedPoint_mem,
    fun i j hij=>AVCheck.ActualExchangeChambers.orderedPoint_strict hij.2⟩

variable (C : CoherentChart E b)

/-- A concrete common phase exponent measured once, on the actual
ordered sample of source and target charts, before choosing a row or
a complex exponent. -/
def slotCompareShift : ℂ :=
  periodLogSum (C.logs (slotSample n)) (innerPairs n) (C.pairLogs (slotSample n)) -
  periodLogSum (D.logs (slotReindexParam perm (slotSample n))) (innerPairs n)
    (D.pairLogs (slotReindexParam perm (slotSample n)))

include hl ho in
theorem slotCompare_logSum (t : Fin n→ℝ) (ht : t∈orderedRayChamber b) :
    periodLogSum (C.logs t) (innerPairs n) (C.pairLogs t)=
    periodLogSum (D.logs (slotReindexParam perm t)) (innerPairs n)
      (D.pairLogs (slotReindexParam perm t))+slotCompareShift perm E D C := by
  let D' := slotReindexedChart perm hl ho E D
  obtain ⟨shift,H⟩ := straightChart_total_shift E b C.toStraightBranchChart D'.toStraightBranchChart
    C.punctContinuous D'.punctContinuous C.pairContinuous D'.pairContinuous
  have Ht := H t ht
  have Hs := H (slotSample n) (slotSample_mem b)
  change periodLogSum (C.logs t) (innerPairs n) (C.pairLogs t) =
    periodLogSum (D'.logs t) (innerPairs n) (D'.pairLogs t)+shift at Ht
  change periodLogSum (C.logs (slotSample n)) (innerPairs n) (C.pairLogs (slotSample n)) =
    periodLogSum (D'.logs (slotSample n)) (innerPairs n) (D'.pairLogs (slotSample n))+shift at Hs
  rw [show periodLogSum (D'.logs t) (innerPairs n) (D'.pairLogs t)=_ from
      slotReindexedChart_logSum perm hl ho E D t] at Ht
  rw [show periodLogSum (D'.logs (slotSample n)) (innerPairs n) (D'.pairLogs (slotSample n))=_ from
      slotReindexedChart_logSum perm hl ho E D (slotSample n)] at Hs
  unfold slotCompareShift
  rw [Ht,Hs]
  ring

include hl ho in
theorem complexStraightIntegrand_slot_compare
    (l : Fin n→Fin (K+1)) (c : ℂ) (t : Fin n→ℝ) (ht : t∈orderedRayChamber b) :
    complexStraightIntegrand C.toStraightBranchChart l c t =
      Complex.exp (c*slotCompareShift perm E D C)*
        complexStraightIntegrand D.toStraightBranchChart l c (slotReindexParam perm t) := by
  unfold complexStraightIntegrand
  rw [slotCompare_logSum perm hl ho E D C t ht]
  have H (σ : Equiv.Perm (Fin n)) :
      weightedExp (rationalPoleProduct (l∘σ) (straightDiff E b t))
        (periodLogSum (D.logs (slotReindexParam perm t)) (innerPairs n)
          (D.pairLogs (slotReindexParam perm t))+slotCompareShift perm E D C) c * (∏ i,E (b i)) =
      Complex.exp (c*slotCompareShift perm E D C)*
      (weightedExp (rationalPoleProduct (l∘slotRowPermEquiv perm σ)
        (straightDiff E b' (slotReindexParam perm t)))
        (periodLogSum (D.logs (slotReindexParam perm t)) (innerPairs n)
          (D.pairLogs (slotReindexParam perm t))) c * (∏ i,E (b' i))) := by
    rw [slotRationalPoleProduct perm hl,slotTangentProduct perm hl]
    unfold weightedExp
    rw [mul_add,Complex.exp_add]
    ring
  simp_rw [H]
  rw [←Finset.mul_sum]
  have HS := Equiv.sum_comp (slotRowPermEquiv perm)
    (fun σ : Equiv.Perm (Fin n)=>weightedExp (rationalPoleProduct (l∘σ)
      (straightDiff E b' (slotReindexParam perm t)))
      (periodLogSum (D.logs (slotReindexParam perm t)) (innerPairs n)
        (D.pairLogs (slotReindexParam perm t))) c * (∏ i,E (b' i)))
  rw [HS]
  ring


open AVCheck.ActualOrderedSlotReindex

theorem slotReindexParam_eq (t : Fin n→ℝ) : slotReindexParam perm t=slotReindex perm t :=
  (slotReindex_eq perm t).symm

/-- The exact integral change of variables has no further orientation
factor in the real product measure. Only the genuine logarithmic
pair orientation shifts enter the exponential. -/
theorem complexStraightRow_slot_reindexedChart (l : Fin n→Fin (K+1)) (c : ℂ) :
    complexStraightRow (slotReindexedChart perm hl ho E D).toStraightBranchChart l c =
      Complex.exp (c*slotTotalSignShift perm)*complexStraightRow D.toStraightBranchChart l c := by
  unfold complexStraightRow
  rw [←slotReindex_integral perm b b' hl ho (complexStraightIntegrand D.toStraightBranchChart l c)]
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun t=>by
    change _=Complex.exp (c*slotTotalSignShift perm)*complexStraightIntegrand D.toStraightBranchChart l c (slotReindex perm t)
    rw [←slotReindexParam_eq]
    exact complexStraightIntegrand_slot_reindex perm hl ho E D l c t

include hl ho in
/-- Two actual coherent charts on the same physical straight star,
with order-compatible slot permutation, yield exactly one common
phase exponential for their entire row vectors. -/
theorem complexStraightRow_slot_reindex_phase_explicit (l : Fin n→Fin (K+1)) (c : ℂ) :
    complexStraightRow C.toStraightBranchChart l c =
      Complex.exp (c*slotCompareShift perm E D C)*complexStraightRow D.toStraightBranchChart l c := by
  unfold complexStraightRow
  rw [←slotReindex_integral perm b b' hl ho (complexStraightIntegrand D.toStraightBranchChart l c)]
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=cubeMeasure n) (orderedRayChamber_open b).measurableSet] with t ht
  change _=Complex.exp (c*slotCompareShift perm E D C)*complexStraightIntegrand D.toStraightBranchChart l c (slotReindex perm t)
  rw [←slotReindexParam_eq]
  exact complexStraightIntegrand_slot_compare perm hl ho E D C l c t ht

include hl ho in
theorem complexStraightRow_slot_reindex_phase :
    ∃ s : ℂ,∀ c : ℂ,∀ l : Fin n→Fin (K+1),
      complexStraightRow C.toStraightBranchChart l c=Complex.exp (c*s)*
        complexStraightRow D.toStraightBranchChart l c :=
  ⟨slotCompareShift perm E D C,fun c l=>complexStraightRow_slot_reindex_phase_explicit perm hl ho E D C l c⟩


/-- For two legitimate charts on the same chamber, the total
logarithmic difference has exponential one. This uses the actual
individual lifted arguments, not a numerical phase test. -/
theorem sameChart_totalLog_difference_exp_one {B : Fin n→Fin K}
    (C D : CoherentChart E B) (t : Fin n→ℝ) (ht : t∈orderedRayChamber B) :
    Complex.exp (periodLogSum (C.logs t) (innerPairs n) (C.pairLogs t)-
      periodLogSum (D.logs t) (innerPairs n) (D.pairLogs t))=1 := by
  have HP (i : Fin n) (j : Fin (K+1)) : Complex.exp (C.logs t i j-D.logs t i j)=1 := by
    rw [Complex.exp_sub,C.puncture_log t ht,D.puncture_log t ht,div_self]
    rw [← D.puncture_log t ht i j]
    exact Complex.exp_ne_zero _
  have HQ (q : Fin n×Fin n) (hq : q∈innerPairs n) :
      Complex.exp (C.pairLogs t q-D.pairLogs t q)=1 := by
    rw [Complex.exp_sub,C.pair_log t ht q hq,D.pair_log t ht q hq,div_self]
    rw [← D.pair_log t ht q hq]
    exact Complex.exp_ne_zero _
  have HE : periodLogSum (C.logs t) (innerPairs n) (C.pairLogs t)-
      periodLogSum (D.logs t) (innerPairs n) (D.pairLogs t) =
      (∑ i,∑ j,(C.logs t i j-D.logs t i j))+2*(∑ q∈innerPairs n,(C.pairLogs t q-D.pairLogs t q)) := by
    unfold periodLogSum
    simp only [Finset.sum_sub_distrib]
    ring
  have HA : Complex.exp (∑ i,∑ j,(C.logs t i j-D.logs t i j))=1 := by
    simp only [Complex.exp_sum,HP,Finset.prod_const_one]
  have HB : Complex.exp (∑ q∈innerPairs n,(C.pairLogs t q-D.pairLogs t q))=1 := by
    rw [Complex.exp_sum]
    exact Finset.prod_eq_one (fun q hq=>HQ q hq)
  rw [HE,Complex.exp_add,HA,two_mul,Complex.exp_add,HB,mul_one,one_mul]

theorem slotTotalSignShift_exp_one : Complex.exp (slotTotalSignShift perm)=1 := by
  rw [Complex.exp_eq_one_iff]
  refine ⟨((slotInversions perm).card:ℤ),?_⟩
  rw [slotTotalSignShift_formula]
  push_cast
  ring

include hl ho in
/-- Even when a pair orientation reverses, its exponent 2c means
the full phase exponent is an integer multiple of 2*pi*i.
This remains true for arbitrary coherent source/target choices. -/
theorem slotCompareShift_exp_one : Complex.exp (slotCompareShift perm E D C)=1 := by
  let D' := slotReindexedChart perm hl ho E D
  have H := sameChart_totalLog_difference_exp_one E C D' (slotSample n) (slotSample_mem b)
  change Complex.exp (periodLogSum (C.logs (slotSample n)) (innerPairs n) (C.pairLogs (slotSample n))-
    periodLogSum (D'.logs (slotSample n)) (innerPairs n) (D'.pairLogs (slotSample n)))=1 at H
  rw [show periodLogSum (D'.logs (slotSample n)) (innerPairs n) (D'.pairLogs (slotSample n))=_ from
    slotReindexedChart_logSum perm hl ho E D (slotSample n)] at H
  unfold slotCompareShift
  have He : periodLogSum (C.logs (slotSample n)) (innerPairs n) (C.pairLogs (slotSample n))-
      periodLogSum (D.logs (slotReindexParam perm (slotSample n))) (innerPairs n)
        (D.pairLogs (slotReindexParam perm (slotSample n))) =
    (periodLogSum (C.logs (slotSample n)) (innerPairs n) (C.pairLogs (slotSample n))-
      (periodLogSum (D.logs (slotReindexParam perm (slotSample n))) (innerPairs n)
        (D.pairLogs (slotReindexParam perm (slotSample n)))+slotTotalSignShift perm))+
      slotTotalSignShift perm := by ring
  rw [He,Complex.exp_add,H,slotTotalSignShift_exp_one,mul_one]

include hl ho in
theorem slotCompareShift_integralWinding :
    ∃ m : ℤ,slotCompareShift perm E D C=(m:ℂ)*(2*(Real.pi:ℂ)*Complex.I) :=
  Complex.exp_eq_one_iff.mp (slotCompareShift_exp_one perm hl ho E D C)

include hl ho in
theorem slotCompareShift_phase_norm (c : ℝ) :
    ‖Complex.exp ((c:ℂ)*slotCompareShift perm E D C)‖=1 := by
  obtain ⟨m,hm⟩ := slotCompareShift_integralWinding perm hl ho E D C
  rw [hm,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

end Generic

section CanonicalValues
variable {s K : ℕ}
variable (perm : Equiv.Perm (Fin (s+1))) {b b' : Fin (s+1)→Fin K}
variable (hl : ∀ i,b' (perm i)=b i)
variable (ho : ∀ i j,b i=b j→(i<j↔perm i<perm j))
variable (dir : Fin K→ℂ) (hdir : ∀ i,‖dir i‖=1)
variable (hinj : Function.Injective dir)
variable (r : Fin K→ℝ) (hr : r∈positiveRadii K)

def canonicalSlotShift : ℂ :=
  slotCompareShift perm (rayEndpoints dir r)
    (canonicalCoherent dir hdir hinj b' r hr) (canonicalCoherent dir hdir hinj b r hr)

include hl ho in
/-- Direct comparison of the literal canonical weighted endpoint
values with different order-compatible assignments. All rows use
the same geometric phase exponent. -/
theorem canonicalWeightedEndpoint_slot_reindex_phase (c : ℂ)
    (x : Occ (K+1) (s+1)) :
    (canonicalWeightedEndpoint dir hdir hinj b r hr).value c x =
      Complex.exp (c*canonicalSlotShift perm dir hdir hinj r hr (b:=b) (b':=b')) *
        (canonicalWeightedEndpoint dir hdir hinj b' r hr).value c x := by
  rw [←canonical_complexStraightColumn_weighted dir hdir hinj b r hr c,
      ←canonical_complexStraightColumn_weighted dir hdir hinj b' r hr c]
  have H := complexStraightRow_slot_reindex_phase_explicit perm hl ho (rayEndpoints dir r)
    (canonicalCoherent dir hdir hinj b' r hr) (canonicalCoherent dir hdir hinj b r hr)
    (representative x) c
  change complexStraightRow (canonicalStraightChart dir hdir hinj b r hr) (representative x) c =
    Complex.exp (c*canonicalSlotShift perm dir hdir hinj r hr (b:=b) (b':=b')) *
      complexStraightRow (canonicalStraightChart dir hdir hinj b' r hr) (representative x) c
  exact H

include hl ho in
theorem canonicalSlotShift_integralWinding :
    ∃ m : ℤ,canonicalSlotShift perm dir hdir hinj r hr (b:=b) (b':=b')=
      (m:ℂ)*(2*(Real.pi:ℂ)*Complex.I) :=
  slotCompareShift_integralWinding perm hl ho _ _ _

end CanonicalValues
end AVCheck.ActualSlotLogReindex
