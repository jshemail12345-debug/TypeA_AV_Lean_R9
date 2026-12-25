import AVCheck.ActualPeriodBasis
import AVCheck.ActualPeriodDilation
import AVCheck.ActualPeriodContraction
import Mathlib.Data.List.FinRange

/-! Bridge the canonical ray branch sheets and analytic period
construction to the literal straight-ray period and contraction
framework of the other Appendix modules. -/

noncomputable section
open Complex Filter Set MeasureTheory Metric
open scoped Topology BigOperators Real
namespace AVCheck.ActualPeriodBasisBridge
open AVCheck.ActualPeriodBasis AVCheck.ActualPeriods AVCheck.ActualContourTransport
open AVCheck.ActualPeriodIndependence AVCheck.ActualPeriodDilation AVCheck.ActualPeriodContraction
open AVCheck.ActualSymmetricWeights
set_option maxHeartbeats 1000000

def rayEndpoints {L : ℕ} (a : Fin L → ℂ) (r : Fin L → ℝ) : Fin L → ℂ :=
  fun i => (r i:ℂ)*a i

theorem factorDifference_puncture_eq {n L : ℕ} (a : Fin L → ℂ) (b : Fin n → Fin L)
    (r : Fin L → ℝ) (t : Fin n → ℝ) (i : Fin n) (j : Fin (L+1)) :
    factorDifference a b r t (Sum.inl (i,j)) = straightDiff (rayEndpoints a r) b t i j := by
  refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [factorDifference,rayDifference,factorLeftRay,factorRightRay,
      factorLeftAmount,factorRightAmount,straightDiff,straightPoint,puncturePoint,rayEndpoints]
  <;> ring

theorem factorDifference_pair_eq {n L : ℕ} (a : Fin L → ℂ) (b : Fin n → Fin L)
    (r : Fin L → ℝ) (t : Fin n → ℝ) (p : {p : Fin n × Fin n // p ∈ innerPairs n}) :
    factorDifference a b r t (Sum.inr (Sum.inl p)) =
      straightPairDiff (rayEndpoints a r) b t p.val := by
  simp [factorDifference,rayDifference,factorLeftRay,factorRightRay,
    factorLeftAmount,factorRightAmount,straightPairDiff,straightPoint,rayEndpoints]
  ring

def straightChartOfRaySheet {n L : ℕ} {a : Fin L → ℂ} {b : Fin n → Fin L}
    (S : ActualRaySheet a b) (r : Fin L → ℝ) (hr : r ∈ positiveRadii L) :
    StraightBranchChart (rayEndpoints a r) b where
  logs t i j := S.logs r t (Sum.inl (i,j))
  pairLogs t p := if h : p ∈ innerPairs n then S.logs r t (Sum.inr (Sum.inl ⟨p,h⟩)) else 0
  puncture_log t ht i j := by
    rw [S.lift r hr t ht, factorDifference_puncture_eq]
  pair_log t ht p hp := by
    rw [dif_pos hp,S.lift r hr t ht,factorDifference_pair_eq]

/-- The canonical branch sheet directly instantiates the straight-ray
chart used for the literal contraction and dilation theorems. -/
def canonicalStraightChart {n L : ℕ} (a : Fin L → ℂ) (ha : ∀ i, ‖a i‖ = 1)
    (hinj : Function.Injective a) (b : Fin n → Fin L)
    (r : Fin L → ℝ) (hr : r ∈ positiveRadii L) :
    StraightBranchChart (rayEndpoints a r) b :=
  straightChartOfRaySheet (canonicalRaySheet a ha hinj b) r hr

/-- Pointwise identification of the actual indexed-product average
with the straight-ray kernel used in the transport and contraction
modules. All branch data and tangent factors are identical. -/
theorem averagedKernel_eq_straightIntegrand
    {n L : ℕ} {a : Fin L → ℂ} {b : Fin n → Fin L}
    (S : ActualRaySheet a b) (label : Fin n → Fin (L+1)) (c : ℝ)
    {r : Fin L → ℝ} (hr : r ∈ positiveRadii L)
    {t : Fin n → ℝ} (ht : t ∈ orderedRayChamber b) :
    ((n.factorial:ℂ)⁻¹) * (∑ perm : Equiv.Perm (Fin n),
      actualRayKernel S (fun _=>c) (label ∘ perm) c r t) =
    straightIntegrand c (rayEndpoints a r) b label
      (straightChartOfRaySheet S r hr).logs (straightChartOfRaySheet S r hr).pairLogs t := by
  unfold straightIntegrand
  congr 1
  apply Finset.sum_congr rfl
  intro perm _
  rw [actualRayKernel_eq_periodKernel S _ _ c hr ht]
  unfold straightChartOfRaySheet rayEndpoints
  simp_rw [factorDifference_puncture_eq]
  rfl

theorem averagedIntegral_eq_straightIntegral
    {n L : ℕ} {a : Fin L → ℂ} {b : Fin n → Fin L}
    (S : ActualRaySheet a b) (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a)
    (label : Fin n → Fin (L+1)) {c : ℝ} (hc : 0 < c)
    (r : Fin L → ℝ) (hr : r ∈ positiveRadii L) :
    averagedRayIntegral S (fun _=>c) label c r =
      straightIntegral c (rayEndpoints a r) b label
        (straightChartOfRaySheet S r hr).logs (straightChartOfRaySheet S r hr).pairLogs := by
  rw [averagedRayIntegral_eq_integral_average S ha hinj _ (fun _ => hc) label hc r hr]
  unfold straightIntegral
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=cubeMeasure n) (orderedRayChamber_open b).measurableSet] with t ht
  exact averagedKernel_eq_straightIntegrand S label c hr ht

/-- This discharges the row-integrability premise of the straight
column contraction theorem for the actual canonical chart. -/
theorem straightIntegrand_integrable_of_raySheet
    {n L : ℕ} {a : Fin L → ℂ} {b : Fin n → Fin L}
    (S : ActualRaySheet a b) (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a)
    (label : Fin n → Fin (L+1)) {c : ℝ} (hc : 0 < c)
    (r : Fin L → ℝ) (hr : r ∈ positiveRadii L) :
    IntegrableOn (straightIntegrand c (rayEndpoints a r) b label
      (straightChartOfRaySheet S r hr).logs (straightChartOfRaySheet S r hr).pairLogs)
      (orderedRayChamber b) (cubeMeasure n) := by
  let μ := (cubeMeasure n).restrict (orderedRayChamber b)
  have H : Integrable (fun t => (∑ perm : Equiv.Perm (Fin n),
      actualRayKernel S (fun _=>c) (label ∘ perm) c r t)) μ :=
    integrable_finset_sum _ (fun perm _ =>
      actualRayKernel_integrable S ha hinj _ (fun _ => hc) (label ∘ perm) hc hr)
  apply (H.const_mul ((n.factorial:ℂ)⁻¹)).congr
  filter_upwards [ae_restrict_mem (μ:=cubeMeasure n) (orderedRayChamber_open b).measurableSet] with t ht
  exact averagedKernel_eq_straightIntegrand S label c hr ht

theorem actualColumn_eq_straightColumn
    {k L : ℕ} {a : Fin L → ℂ} {b : Fin (k+1) → Fin L}
    (S : ActualRaySheet a b) (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a)
    {c : ℝ} (hc : 0 < c) (r : Fin L → ℝ) (hr : r ∈ positiveRadii L) :
    (fun x : Occ (L+1) (k+1) => averagedRayIntegral S (fun _=>c) (representative x) c r) =
      straightColumn c (rayEndpoints a r) b (straightChartOfRaySheet S r hr) := by
  funext x
  exact averagedIntegral_eq_straightIntegral S ha hinj (representative x) hc r hr


section CompositionPeriods
open AVCheck.Uniqueness AVCheck.ActualPeriodCoordinates
local instance compositionEq (L n : ℕ) : DecidableEq (Composition L n) := Classical.decEq _

/-- Literal arc-by-arc numbering in weak-composition order, rather than
a generic choice of equally numerous ray assignments. -/
def sortedRayList {L n : ℕ} (x : Composition L n) : List (Fin L) :=
  (List.finRange L).flatMap (fun i => List.replicate (((occCompositionEquiv L n).symm x).val i) i)

theorem sortedRayList_length {L n : ℕ} (x : Composition L n) :
    (sortedRayList x).length = n := by
  unfold sortedRayList
  rw [List.length_flatMap]
  simp only [List.length_replicate]
  rw [←List.ofFn_eq_map,List.sum_ofFn]
  exact ((occCompositionEquiv L n).symm x).property

theorem sortedRayList_sorted {L n : ℕ} (x : Composition L n) :
    (sortedRayList x).Pairwise (· ≤ ·) := by
  rw [sortedRayList,List.pairwise_flatMap]
  refine ⟨fun i _ => List.sorted_le_replicate _ _,?_⟩
  apply (List.pairwise_le_finRange L).imp_of_mem
  intro i j hi hj hij v hv w hw
  rw [(List.mem_replicate.mp hv).2,(List.mem_replicate.mp hw).2]
  exact hij

theorem sortedRayList_count {L n : ℕ} (x : Composition L n) (j : Fin L) :
    (sortedRayList x).count j = ((occCompositionEquiv L n).symm x).val j := by
  unfold sortedRayList
  rw [List.count_flatMap,←List.ofFn_eq_map,List.sum_ofFn]
  simp [Function.comp_def,List.count_replicate]

def sortedRayAssignment {L n : ℕ} (x : Composition L n) : Fin n → Fin L :=
  fun i => (sortedRayList x).get (Fin.cast (sortedRayList_length x).symm i)

theorem sortedRayAssignment_monotone {L n : ℕ} (x : Composition L n) :
    Monotone (sortedRayAssignment x) := by
  intro i j hij
  rcases lt_or_eq_of_le hij with h|rfl
  · exact (List.pairwise_iff_get.mp (sortedRayList_sorted x)) _ _ h
  · exact le_rfl

theorem ofFn_sortedRayAssignment {L n : ℕ} (x : Composition L n) :
    List.ofFn (sortedRayAssignment x) = sortedRayList x := by
  apply List.ext_get
  · rw [List.length_ofFn,sortedRayList_length]
  · intro i h1 h2
    rw [List.get_ofFn]
    rfl

theorem count_ofFn_eq_actualCount {L n : ℕ} (f : Fin n → Fin L) (j : Fin L) :
    (List.ofFn f).count j = count f j := by
  rw [count,Fintype.card_subtype,List.ofFn_eq_map,List.count_eq_countP,List.countP_map,
    List.countP_eq_length_filter,← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _),
    List.toFinset_filter,List.toFinset_finRange]
  simp [Function.comp_def]

theorem sortedRayAssignment_count {L n : ℕ} (x : Composition L n) (i : Fin L) :
    count (sortedRayAssignment x) i = ((occCompositionEquiv L n).symm x).val i := by
  rw [←count_ofFn_eq_actualCount,ofFn_sortedRayAssignment,sortedRayList_count]

theorem sortedRayAssignment_head_count {L n : ℕ} (x : Composition (L+1) n) :
    count (sortedRayAssignment x) 0 = headGrade x := by
  rw [sortedRayAssignment_count]
  change x.val.get _ = x.val.headD 0
  have H := composition_head_tail x
  have hne : x.val ≠ [] := by
    intro h; have hh := x.property.1; simp [h] at hh
  have G : ∀ (l : List ℕ) (h : 0 < l.length), l.get ⟨0,h⟩ = l.headD 0 := by
    intro l h
    cases l with
    | nil => simp at h
    | cons v vs => rfl
  exact G _ _

/-- The actual weak-composition period matrix with the manuscript's
row omission and a canonical branch sheet over the entire domain. -/
def canonicalPeriodMatrix (L n : ℕ) (a : Fin L → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a)
    (γ : Fin (L+1) → ℝ) (c : ℝ) (r : Fin L → ℝ) :
    Matrix (Composition L n) (Composition L n) ℂ :=
  fun x y => averagedRayIntegral (canonicalRaySheet a ha hinj (sortedRayAssignment y))
       γ (representative (omitRow L n x)) c r

theorem canonicalPeriodMatrix_det_lineAnalytic (L n : ℕ) (a : Fin L → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a)
    (γ : Fin (L+1) → ℝ) (hγ : ∀ i, 0 < γ i) {c : ℝ} (hc : 0 < c) :
    RadiusLineAnalytic (fun r => (canonicalPeriodMatrix L n a ha hinj γ c r).det) :=
  actual_period_determinant_lineAnalytic a ha hinj sortedRayAssignment
    (fun x => representative (omitRow L n x))
    (fun y => canonicalRaySheet a ha hinj (sortedRayAssignment y)) γ hγ hc

/-- The exact actual matrix recovered from straightColumn via the
row-omitting periodMinor used in the top-weight basis construction. -/
theorem canonicalPeriodMatrix_eq_straightMinor (L k : ℕ) (a : Fin L → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a)
    {c : ℝ} (hc : 0 < c) (r : Fin L → ℝ) (hr : r ∈ positiveRadii L) :
    canonicalPeriodMatrix L (k+1) a ha hinj (fun _=>c) c r =
      periodMinor L k (fun y => straightColumn c (rayEndpoints a r) (sortedRayAssignment y)
        (canonicalStraightChart a ha hinj (sortedRayAssignment y) r hr)) := by
  ext x y
  exact averagedIntegral_eq_straightIntegral (canonicalRaySheet a ha hinj (sortedRayAssignment y))
    ha hinj (representative (omitRow L (k+1) x)) hc r hr


theorem oneRay_chamber {n : ℕ} (b : Fin n → Fin 1) :
    orderedRayChamber b = rayChamber n := by
  ext t
  simp only [orderedRayChamber,rayChamber,unitChamber,mem_setOf_eq]
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨h,fun i j hij => h' i j ⟨Subsingleton.elim _ _,hij⟩⟩
  · rintro ⟨h,h'⟩
    exact ⟨h,fun i j hij => h' i j hij.2⟩

theorem rayDirection_arg_eq {z : ℂ} (hz : ‖z‖ = 1) :
    rayDirection z.arg = z := by
  have H := Complex.norm_mul_exp_arg_mul_I z
  simpa [rayDirection,hz] using H

/-- Restrict the actual multivariate branch sheet to the unit length
of one ray. This is the same RayBranchSheet on which R4 proved strict
nonvanishing of the inner integral. -/
def oneRaySheet {n : ℕ} {a : Fin 1 → ℂ} {b : Fin n → Fin 1}
    (S : ActualRaySheet a b) (ha : ‖a 0‖ = 1) :
    RayBranchSheet n (a 0).arg where
  log0 t i := S.logs (fun _=>1) t (Sum.inl (i,0))
  log1 t i := S.logs (fun _=>1) t (Sum.inl (i,1))
  logPair t p := if h : p ∈ innerPairs n then S.logs (fun _=>1) t (Sum.inr (Sum.inl ⟨p,h⟩)) else 0
  cont0 i := by
    rw [←oneRay_chamber b]
    exact S.variableContinuous _ (fun _ => by norm_num) _
  cont1 i := by
    rw [←oneRay_chamber b]
    exact S.variableContinuous _ (fun _ => by norm_num) _
  contPair p hp := by
    simp_rw [dif_pos hp]
    rw [←oneRay_chamber b]
    exact S.variableContinuous _ (fun _ => by norm_num) _
  exp0 i t ht := by
    rw [←oneRay_chamber b] at ht
    rw [S.lift _ (fun _=>by norm_num) t ht,rayDirection_arg_eq ha]
    simp [factorDifference,rayDifference,factorLeftRay,factorRightRay,factorLeftAmount,
      factorRightAmount,show b i=0 from Subsingleton.elim _ _]
  exp1 i t ht := by
    rw [←oneRay_chamber b] at ht
    rw [S.lift _ (fun _=>by norm_num) t ht,rayDirection_arg_eq ha]
    simp [factorDifference,rayDifference,factorLeftRay,factorRightRay,factorLeftAmount,
      factorRightAmount,show b i=0 from Subsingleton.elim _ _,Fin.cases_succ]
    change (t i:ℂ)*a 0-(1:ℂ)*a 0 = _
    ring
  expPair p hp t ht := by
    rw [←oneRay_chamber b] at ht
    rw [dif_pos hp,S.lift _ (fun _=>by norm_num) t ht,rayDirection_arg_eq ha]
    simp [factorDifference,rayDifference,factorLeftRay,factorRightRay,factorLeftAmount,
      factorRightAmount,show b p.1=0 from Subsingleton.elim _ _,show b p.2=0 from Subsingleton.elim _ _]
    ring

theorem oneRay_actualKernel_eq_inner {n : ℕ} {a : Fin 1 → ℂ} {b : Fin n → Fin 1}
    (S : ActualRaySheet a b) (ha : ‖a 0‖ = 1)
    (γ : Fin 2 → ℝ) (c : ℝ) {t : Fin n → ℝ} (ht : t ∈ rayChamber n) :
    actualRayKernel S γ (fun _=>1) c (fun _=>1) t =
      branchInnerIntegrand n (a 0).arg (γ 0) (γ 1) c (oneRaySheet S ha) t := by
  have ht' : t ∈ orderedRayChamber b := by rwa [oneRay_chamber]
  rw [actualRayKernel_eq_periodKernel S γ _ c (fun _ => by norm_num) ht']
  unfold branchInnerIntegrand normalizedInnerBlock periodKernel punctureKernel oneRaySheet
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  try simp only [show (Fin.succ 0:Fin 2) = 1 from rfl]
  have H (i : Fin n) : factorDifference a b (fun _=>1) t (Sum.inl (i,1)) =
      ((t i-1:ℝ):ℂ)*rayDirection (a 0).arg := by
    rw [rayDirection_arg_eq ha]
    simp [factorDifference,rayDifference,factorLeftRay,factorRightRay,factorLeftAmount,
      factorRightAmount,show b i=0 from Subsingleton.elim _ _,Fin.cases_succ]
    change (t i:ℂ)*a 0-(1:ℂ)*a 0 = _
    ring
  simp_rw [H,div_eq_mul_inv,Finset.prod_mul_distrib]
  rw [rayDirection_arg_eq ha]
  simp only [show ∀ i, b i=0 from fun i=>Subsingleton.elim _ _,Complex.ofReal_one,one_mul,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_one]
  ring

theorem oneRay_actualIntegral_nonzero {n : ℕ} {a : Fin 1 → ℂ} {b : Fin n → Fin 1}
    (S : ActualRaySheet a b) (ha : ‖a 0‖ = 1)
    (γ : Fin 2 → ℝ) (hγ : ∀ i, 0 < γ i) {c : ℝ} (hc : 0 < c) :
    actualRayIntegral S γ (fun _=>1) c (fun _=>1) ≠ 0 := by
  unfold actualRayIntegral
  rw [oneRay_chamber b]
  have E : (∫ t in rayChamber n, actualRayKernel S γ (fun _=>1) c (fun _=>1) t ∂(cubeMeasure n)) =
      ∫ t in rayChamber n, branchInnerIntegrand n (a 0).arg (γ 0) (γ 1) c
        (oneRaySheet S ha) t ∂(cubeMeasure n) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=cubeMeasure n) (rayChamber_open n).measurableSet] with t ht
    exact oneRay_actualKernel_eq_inner S ha γ c ht
  rw [E]
  exact branchInnerIntegral_nonzero n _ (hγ 0).le (hγ 1) hc.le _

theorem oneRay_row_label {n : ℕ} (x : Composition 1 n) :
    representative (omitRow 1 n x) = fun _=>1 := by
  funext i
  have H := representative_count (omitRow 1 n x) 0
  rw [omitRow_zero] at H
  by_contra hn
  have hi : representative (omitRow 1 n x) i = 0 := by
    apply Fin.ext
    have hh := (representative (omitRow 1 n x) i).isLt
    change (representative (omitRow 1 n x) i).val = 0
    by_contra hz
    apply hn
    apply Fin.ext
    change (representative (omitRow 1 n x) i).val = 1
    omega
  have hp : 0 < count (representative (omitRow 1 n x)) 0 := by
    unfold count
    exact Fintype.card_pos_iff.mpr ⟨⟨i,hi⟩⟩
  omega

theorem oneRay_canonicalPeriodMatrix_nonzero (n : ℕ) (a : Fin 1 → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a)
    (γ : Fin 2 → ℝ) (hγ : ∀ i, 0 < γ i) {c : ℝ} (hc : 0 < c) :
    (canonicalPeriodMatrix 1 n a ha hinj γ c (fun _=>1)).det ≠ 0 := by
  classical
  have hcard : Fintype.card (Composition 1 n) = 1 := by
    rw [card_composition]
    simp
  letI : Unique (Composition 1 n) := Classical.choice (Fintype.card_eq_one_iff_nonempty_unique.mp hcard)
  rw [Matrix.det_unique]
  unfold canonicalPeriodMatrix averagedRayIntegral
  rw [oneRay_row_label]
  simp only [Function.comp_def,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  exact mul_ne_zero (inv_ne_zero hn)
    (mul_ne_zero hn (oneRay_actualIntegral_nonzero _ (ha 0) γ hγ hc))


theorem noPoints_actualRayIntegral_eq_one {L : ℕ} {a : Fin L → ℂ} {b : Fin 0 → Fin L}
    (S : ActualRaySheet a b) (γ : Fin (L+1) → ℝ)
    (label : Fin 0 → Fin (L+1)) (c : ℝ) (r : Fin L → ℝ) :
    actualRayIntegral S γ label c r = 1 := by
  haveI : IsEmpty (RayFactor 0 L) := ⟨fun f => by
    rcases f with ⟨i,j⟩ | ⟨p|i⟩
    · exact i.elim0
    · exact p.val.1.elim0
    · exact i.elim0⟩
  have E : actualRayKernel S γ label c r = fun _=>1 := by
    funext t
    simp [actualRayKernel,rayProductKernel]
  have U : orderedRayChamber b = univ := by
    ext t
    simp [orderedRayChamber,unitChamber,Fin.isEmpty]
  unfold actualRayIntegral
  rw [E,U,Measure.restrict_univ]
  simp [cubeMeasure,Measure.real,Measure.pi_empty_univ]

theorem noPoints_canonicalPeriodMatrix_eq_one (L : ℕ) (a : Fin L → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a)
    (γ : Fin (L+1) → ℝ) (c : ℝ) (r : Fin L → ℝ) :
    (canonicalPeriodMatrix L 0 a ha hinj γ c r).det = 1 := by
  classical
  have hcard : Fintype.card (Composition L 0) = 1 := by rw [card_composition]; simp
  letI : Unique (Composition L 0) := Classical.choice (Fintype.card_eq_one_iff_nonempty_unique.mp hcard)
  rw [Matrix.det_unique]
  unfold canonicalPeriodMatrix averagedRayIntegral
  simp [noPoints_actualRayIntegral_eq_one,Fintype.card_perm]

/-- Exponents after merging the first moving puncture into the origin. -/
def mergedPunctureExponent {L : ℕ} (γ : Fin (L+2) → ℝ) (k : ℕ) (c : ℝ) : Fin (L+1) → ℝ :=
  Fin.cases (γ 0+γ 1+2*c*k) (fun j=>γ j.succ.succ)

theorem mergedPunctureExponent_pos {L : ℕ} (γ : Fin (L+2) → ℝ)
    (hγ : ∀ i, 0 < γ i) (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ j, 0 < mergedPunctureExponent γ k c j := by
  intro j
  refine Fin.cases ?_ (fun j=>?_) j
  · change 0 < γ 0+γ 1+2*c*k
    have H : 0 ≤ 2*c*k := by positivity
    linarith [hγ 0,hγ 1]
  · exact hγ _

def remainingCanonicalMatrix (L n : ℕ) (a : Fin (L+1) → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a)
    (γ : Fin (L+2) → ℝ) (c : ℝ) (k : Fin (n+1)) (r : Fin L → ℝ) :
    Matrix (Composition L (n-k.val)) (Composition L (n-k.val)) ℂ :=
  canonicalPeriodMatrix L (n-k.val) (a ∘ Fin.succ) (fun i=>ha i.succ)
    (hinj.comp (Fin.succ_injective L)) (mergedPunctureExponent γ k.val c) c r

/-- At the common positive radii all smaller *actual* canonical
matrices are simultaneously nonsingular, assuming the inductive
nonidentical-zero statements individually. -/
theorem canonical_smaller_dets_simultaneously_nonzero (L n : ℕ) (a : Fin (L+1) → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a)
    (γ : Fin (L+2) → ℝ) (hγ : ∀ i, 0 < γ i) {c : ℝ} (hc : 0 < c)
    (hnz : ∀ k : Fin (n+1), ∃ r ∈ positiveRadii L,
      (remainingCanonicalMatrix L n a ha hinj γ c k r).det ≠ 0) :
    ∃ r ∈ positiveRadii L, ∀ k : Fin (n+1),
       (remainingCanonicalMatrix L n a ha hinj γ c k r).det ≠ 0 := by
  apply lineAnalytic_simultaneous_nonzero _ _ hnz
  intro k
  unfold remainingCanonicalMatrix
  exact canonicalPeriodMatrix_det_lineAnalytic L (n-k.val) (a ∘ Fin.succ)
    (fun i=>ha i.succ) (hinj.comp (Fin.succ_injective L))
    (mergedPunctureExponent γ k.val c) (mergedPunctureExponent_pos γ hγ k.val hc) hc

end CompositionPeriods


section CanonicalDerivatives

theorem straightPoint_coordinate_derivative {n L : ℕ}
    (endpoints : Fin L → ℂ) (b : Fin n → Fin L) (t : Fin n → ℝ) (f i : Fin n) :
    HasDerivAt (fun u : ℝ => straightPoint endpoints b (Function.update t f u) i)
      (if i=f then endpoints (b f) else 0) (t f) := by
  classical
  by_cases h : i=f
  · subst i
    simpa [straightPoint] using
      ((hasDerivAt_id (t f)).ofReal_comp.mul_const (endpoints (b f)))
  · simpa [straightPoint,Function.update_of_ne h,h] using
      hasDerivAt_const (t f) ((t i:ℂ)*endpoints (b i))

theorem rotated_log_coordinate_derivative
    {F : ℝ → ℂ} {v : ℂ} {x : ℝ} {rot : ℂ} (hF : HasDerivAt F v x)
    (hr : rot ≠ 0) (hslit : F x/rot ∈ Complex.slitPlane) :
    HasDerivAt (fun u => Complex.log rot+Complex.log (F u/rot)) (v/F x) x := by
  have hn : F x ≠ 0 := by intro h; exact Complex.slitPlane_ne_zero hslit (by simp [h])
  have H := (Complex.hasDerivAt_log hslit).comp x (hF.div_const rot)
  have H' := H.const_add (Complex.log rot)
  convert H' using 1
  field_simp
  <;> ring

/-- Derivative of the actual canonical puncture logarithm in a single
real ray parameter, in precisely the form used by freePrimitive_derivative. -/
theorem canonicalStraightChart_puncture_derivative {n L : ℕ}
    (a : Fin L → ℂ) (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a)
    (b : Fin n → Fin L) (r : Fin L → ℝ) (hr : r ∈ positiveRadii L)
    (t : Fin n → ℝ) (ht : t ∈ orderedRayChamber b) (f i : Fin n) (j : Fin (L+1)) :
    HasDerivAt (fun u => (canonicalStraightChart a ha hinj b r hr).logs
      (Function.update t f u) i j)
      ((if i=f then rayEndpoints a r (b f) else 0) /
        (straightPoint (rayEndpoints a r) b t i-puncturePoint (rayEndpoints a r) j)) (t f) := by
  let rot := factorRotation a b (Sum.inl (i,j))
  let F := fun u : ℝ => straightDiff (rayEndpoints a r) b (Function.update t f u) i j
  have hF : HasDerivAt F (if i=f then rayEndpoints a r (b f) else 0) (t f) :=
    (straightPoint_coordinate_derivative (rayEndpoints a r) b t f i).sub_const _
  have hrot := factorRotation_ne_zero a ha hinj b (Sum.inl (i,j))
  have hslit : F (t f)/rot ∈ Complex.slitPlane := by
    simpa only [F,rot,Function.update_eq_self,←factorDifference_puncture_eq] using
      actual_factor_rotated_slit a ha hinj b hr ht (Sum.inl (i,j))
  have H := rotated_log_coordinate_derivative hF hrot hslit
  convert H using 1
  · funext u
    exact congrArg (fun z => Complex.log rot+Complex.log (z/rot))
      (factorDifference_puncture_eq a b r (Function.update t f u) i j)
  · simp [F,straightDiff,Function.update_eq_self]

/-- Derivative of the canonical ordered-pair logarithm, with the
correct sign for either choice of the free coordinate. -/
theorem canonicalStraightChart_pair_derivative {n L : ℕ}
    (a : Fin L → ℂ) (ha : ∀ i, ‖a i‖ = 1) (hinj : Function.Injective a)
    (b : Fin n → Fin L) (r : Fin L → ℝ) (hr : r ∈ positiveRadii L)
    (t : Fin n → ℝ) (ht : t ∈ orderedRayChamber b) (f : Fin n)
    (p : Fin n × Fin n) (hp : p ∈ innerPairs n) :
    HasDerivAt (fun u => (canonicalStraightChart a ha hinj b r hr).pairLogs
      (Function.update t f u) p)
      (((if p.2=f then rayEndpoints a r (b f) else 0) -
        (if p.1=f then rayEndpoints a r (b f) else 0)) /
        (straightPoint (rayEndpoints a r) b t p.2-straightPoint (rayEndpoints a r) b t p.1))
      (t f) := by
  let rot := factorRotation a b (Sum.inr (Sum.inl ⟨p,hp⟩))
  let F := fun u : ℝ => straightPairDiff (rayEndpoints a r) b (Function.update t f u) p
  have hF : HasDerivAt F (((if p.2=f then rayEndpoints a r (b f) else 0) -
      (if p.1=f then rayEndpoints a r (b f) else 0))) (t f) :=
    (straightPoint_coordinate_derivative (rayEndpoints a r) b t f p.2).sub
      (straightPoint_coordinate_derivative (rayEndpoints a r) b t f p.1)
  have hrot := factorRotation_ne_zero a ha hinj b (Sum.inr (Sum.inl ⟨p,hp⟩))
  have hslit : F (t f)/rot ∈ Complex.slitPlane := by
    have E := actual_factor_rotated_slit a ha hinj b hr ht (Sum.inr (Sum.inl ⟨p,hp⟩))
    rw [factorDifference_pair_eq] at E
    simpa only [F,rot,Function.update_eq_self] using E
  have H := rotated_log_coordinate_derivative hF hrot hslit
  convert H using 1
  · funext u
    simp only [canonicalStraightChart,straightChartOfRaySheet,dif_pos hp,canonicalRaySheet]
    exact congrArg (fun z => Complex.log rot+Complex.log (z/rot))
      (factorDifference_pair_eq a b r (Function.update t f u) ⟨p,hp⟩)
  · simp [F,straightPairDiff,Function.update_eq_self]

end CanonicalDerivatives

end AVCheck.ActualPeriodBasisBridge
