import Mathlib.Data.List.Sort
import AVCheck.ActualShrinkEstimates
import AVCheck.ActualShrinkPermutation
import AVCheck.ActualPeriodBasisBridge
import AVCheck.ActualTopSymbol

/-! The diagonal block in the genuine shrinking-ray period matrix:
canonical slots split into the entire inner ray and the remaining
rays, and the compatible label assignments factor accordingly. -/

namespace AVCheck.ActualShrinkDiagonal
noncomputable section
open scoped BigOperators
open Set Finset MeasureTheory Complex
open AVCheck.ActualShrinkEstimates
open AVCheck.ActualSymmetricWeights AVCheck.ActualPeriodBasis
open AVCheck.ActualPeriodBasisBridge AVCheck.ActualPeriodIndependence
open AVCheck.ActualPeriodCoordinates AVCheck.ActualPeriods AVCheck.ActualContourTransport
open AVCheck.Uniqueness
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
local instance compositionEq (L n : ℕ) : DecidableEq (Composition L n) := Classical.decEq _

section SplitSlots
variable {L k m : ℕ}

/-- The exact prefix number of slots followed by the canonical tail. -/
def consComposition (k : ℕ) (x : Composition L m) : Composition (L+1) (k+m) :=
  ⟨k::x.val,by
    constructor
    · simp [x.property.1]
    · simp [x.property.2]⟩

@[simp] theorem consComposition_head (k : ℕ) (x : Composition L m) :
    headGrade (consComposition k x)=k := rfl

/-- Consecutive prefix slots are on ray zero, and the other slots are
on the shifted remaining rays in their original order. -/
def splitRay (k : ℕ) (b : Fin m→Fin L) : Fin (k+m)→Fin (L+1) :=
  Fin.addCases (fun _ : Fin k=>0) (fun i : Fin m=>(b i).succ)

@[simp] theorem splitRay_inner (b : Fin m→Fin L) (i : Fin k) :
    splitRay k b (Fin.castAdd m i)=0 := by simp [splitRay]

@[simp] theorem splitRay_outer (b : Fin m→Fin L) (i : Fin m) :
    splitRay k b (Fin.natAdd k i)=(b i).succ := by simp [splitRay]

/-- All prefix row labels are the first nonzero puncture, while
the outer labels are those of the smaller row shifted by one. -/
def splitLabel (k : ℕ) (l : Fin m→Fin (L+1)) : Fin (k+m)→Fin (L+2) :=
  Fin.addCases (fun _ : Fin k=>1) (fun i : Fin m=>(l i).succ)

@[simp] theorem splitLabel_inner (l : Fin m→Fin (L+1)) (i : Fin k) :
    splitLabel k l (Fin.castAdd m i)=1 := by simp [splitLabel]

@[simp] theorem splitLabel_outer (l : Fin m→Fin (L+1)) (i : Fin m) :
    splitLabel k l (Fin.natAdd k i)=(l i).succ := by simp [splitLabel]

def splitVars (u : Fin k→ℝ) (v : Fin m→ℝ) : Fin (k+m)→ℝ := Fin.addCases u v

@[simp] theorem splitVars_inner (u : Fin k→ℝ) (v : Fin m→ℝ) (i : Fin k) :
    splitVars u v (Fin.castAdd m i)=u i := by simp [splitVars]

@[simp] theorem splitVars_outer (u : Fin k→ℝ) (v : Fin m→ℝ) (i : Fin m) :
    splitVars u v (Fin.natAdd k i)=v i := by simp [splitVars]

theorem splitRay_monotone (b : Fin m→Fin L) (hb : Monotone b) :
    Monotone (splitRay k b) := by
  intro i j
  refine Fin.addCases (fun i=>?_) (fun i=>?_) i <;>
    refine Fin.addCases (fun j=>?_) (fun j=>?_) j
  · intro hij; simp
  · intro hij; simp
  · intro hij
    change k+i.val≤j.val at hij
    omega
  · intro hij
    simp only [splitRay_outer,Fin.succ_le_succ_iff]
    apply hb
    change k+i.val≤k+j.val at hij
    omega

theorem splitRay_count_zero (k : ℕ) (b : Fin m→Fin L) :
    count (splitRay k b) 0=k := by
  rw [AVCheck.ActualTopSymbol.count_as_sum,Fin.sum_univ_add]
  simp

theorem splitRay_count_succ (k : ℕ) (b : Fin m→Fin L) (j : Fin L) :
    count (splitRay k b) j.succ=count b j := by
  rw [AVCheck.ActualTopSymbol.count_as_sum,AVCheck.ActualTopSymbol.count_as_sum,Fin.sum_univ_add]
  simp [Ne.symm (Fin.succ_ne_zero j)]

theorem splitLabel_count_zero (k : ℕ) (l : Fin m→Fin (L+1)) :
    count (splitLabel k l) 0=0 := by
  rw [AVCheck.ActualTopSymbol.count_as_sum,Fin.sum_univ_add]
  simp

theorem splitLabel_count_one (k : ℕ) (l : Fin m→Fin (L+1)) (hz : ∀ i,l i≠0) :
    count (splitLabel k l) 1=k := by
  rw [AVCheck.ActualTopSymbol.count_as_sum,Fin.sum_univ_add]
  simp [show ∀ i, (l i).succ≠(1:Fin (L+2)) from fun i h=>hz i (Fin.succ_injective _ h)]

theorem splitLabel_count_succ_succ (k : ℕ) (l : Fin m→Fin (L+1)) (j : Fin L) :
    count (splitLabel k l) j.succ.succ=count l j.succ := by
  rw [AVCheck.ActualTopSymbol.count_as_sum,AVCheck.ActualTopSymbol.count_as_sum,Fin.sum_univ_add]
  simp [show (1:Fin (L+2))≠j.succ.succ from by
    intro h
    have := congrArg Fin.val h
    simp at this]

theorem representative_omitRow_ne_origin (x : Composition L m) (i : Fin m) :
    representative (omitRow L m x) i≠0 := by
  intro h
  have hcount := representative_count (omitRow L m x) 0
  rw [omitRow_zero] at hcount
  have hpos : 0<count (representative (omitRow L m x)) 0 := by
    unfold count
    exact Fintype.card_pos_iff.mpr ⟨⟨i,h⟩⟩
  omega

/-- The actual canonical composition needs no arbitrary reordering:
its monotone slot assignment is exactly a contiguous first block
followed by the smaller canonical assignment. -/
theorem sortedRayAssignment_cons (x : Composition L m) (k : ℕ) :
    sortedRayAssignment (consComposition k x)=splitRay k (sortedRayAssignment x) := by
  have Hcount (j : Fin (L+1)) :
      count (sortedRayAssignment (consComposition k x)) j =
        count (splitRay k (sortedRayAssignment x)) j := by
    refine Fin.cases ?_ (fun j=>?_) j
    · rw [sortedRayAssignment_head_count,consComposition_head,splitRay_count_zero]
    · rw [splitRay_count_succ,sortedRayAssignment_count,sortedRayAssignment_count]
      rfl
  have Hperm : List.Perm (List.ofFn (sortedRayAssignment (consComposition k x)))
      (List.ofFn (splitRay k (sortedRayAssignment x))) := by
    apply List.perm_iff_count.mpr
    intro j
    rw [count_ofFn_eq_actualCount,count_ofFn_eq_actualCount,Hcount]
  have Hsort₁ : (List.ofFn (sortedRayAssignment (consComposition k x))).Pairwise (·≤·) := by
    rw [List.pairwise_iff_get]
    intro i j hij
    simpa using sortedRayAssignment_monotone (consComposition k x) (Fin.le_of_lt hij)
  have Hsort₂ : (List.ofFn (splitRay k (sortedRayAssignment x))).Pairwise (·≤·) := by
    rw [List.pairwise_iff_get]
    intro i j hij
    simpa using splitRay_monotone (sortedRayAssignment x) (sortedRayAssignment_monotone x) (Fin.le_of_lt hij)
  exact List.ofFn_injective (List.eq_of_perm_of_sorted Hperm Hsort₁ Hsort₂)

/-- The representative of the full row is a permutation of the
chosen split row, so the true permutation-average is unchanged. -/
theorem fullRow_perm_split (x : Composition L m) (k : ℕ) :
    ∃ π : Equiv.Perm (Fin (k+m)), representative (omitRow (L+1) (k+m) (consComposition k x)) =
      splitLabel k (representative (omitRow L m x)) ∘ π := by
  have H : count (representative (omitRow (L+1) (k+m) (consComposition k x))) =
      count (splitLabel k (representative (omitRow L m x))) := by
    funext j
    refine Fin.cases ?_ (fun j=>?_) j
    · rw [representative_count,omitRow_zero,splitLabel_count_zero]
    · refine Fin.cases ?_ (fun j=>?_) j
      · change count (representative (omitRow (L+1) (k+m) (consComposition k x))) 1 =
          count (splitLabel k (representative (omitRow L m x))) 1
        rw [representative_count,splitLabel_count_one _ _ (representative_omitRow_ne_origin x)]
        rfl
      · rw [representative_count,splitLabel_count_succ_succ,representative_count]
        rfl
  obtain ⟨π,hπ⟩ := (count_eq_iff_perm _ _).mp H
  exact ⟨π,funext fun i=>(hπ i).symm⟩

/-- Literal product of the ordered chambers: no cross ordering
conditions remain between points on different rays. -/
theorem split_chamber (b : Fin m→Fin L) (u : Fin k→ℝ) (v : Fin m→ℝ) :
    splitVars u v ∈ orderedRayChamber (splitRay k b) ↔
      u ∈ orderedRayChamber (fun _ : Fin k => (0:Fin 1)) ∧ v ∈ orderedRayChamber b := by
  constructor
  · intro h
    constructor
    · constructor
      · intro i
        simpa using h.1 (Fin.castAdd m i)
      · intro i j hij
        have H := h.2 (Fin.castAdd m i) (Fin.castAdd m j) ⟨by simp,by simpa using hij.2⟩
        simpa using H
    · constructor
      · intro i
        simpa using h.1 (Fin.natAdd k i)
      · intro i j hij
        have H := h.2 (Fin.natAdd k i) (Fin.natAdd k j) ⟨by simp [hij.1],by simpa using hij.2⟩
        simpa using H
  · rintro ⟨hu,hv⟩
    constructor
    · intro i
      refine Fin.addCases (fun i=>?_) (fun i=>?_) i
      · simpa using hu.1 i
      · simpa using hv.1 i
    · intro i j
      refine Fin.addCases (fun i=>?_) (fun i=>?_) i <;>
        refine Fin.addCases (fun j=>?_) (fun j=>?_) j
      · intro h
        simpa using hu.2 i j ⟨rfl,by simpa using h.2⟩
      · intro h
        exfalso
        have hz : (0 : Fin (L+1))=(b j).succ := by simpa only [splitRay_inner,splitRay_outer] using h.1
        exact (Fin.succ_ne_zero (b j)) hz.symm
      · intro h
        exfalso
        simpa using h.1
      · intro h
        simpa using hv.2 i j ⟨by simpa using h.1,by simpa using h.2⟩

end SplitSlots

section LimitFactors
variable {L k m : ℕ}

/-- The rotated logarithm is the actual branch used in the canonical
sheet. Its dependence on positive radial scale is exactly real log. -/
def rotatedLog (rot z : ℂ) : ℂ := Complex.log rot + Complex.log (z/rot)

theorem rotatedLog_scale (rot z : ℂ) (hrot : rot≠0) (hz : z≠0)
    (r : ℝ) (hr : 0<r) :
    rotatedLog rot ((r:ℂ)*z)=rotatedLog rot z+(Real.log r:ℂ) := by
  unfold rotatedLog
  rw [mul_div_assoc,Complex.log_ofReal_mul hr (div_ne_zero hz hrot)]
  abel

def innerDirections (a : Fin (L+1)→ℂ) : Fin 1→ℂ := fun _=>a 0
def innerRays (k : ℕ) : Fin k→Fin 1 := fun _=>0
def innerGamma (γ : Fin (L+2)→ℝ) : Fin 2→ℝ := Fin.cases (γ 0) (fun _=>γ 1)
def innerLabel (k : ℕ) : Fin k→Fin 2 := fun _=>1

def canonicalLog {n R : ℕ} (a : Fin R→ℂ) (b : Fin n→Fin R)
    (r : Fin R→ℝ) (t : Fin n→ℝ) (f : RayFactor n R) : ℂ :=
  rotatedLog (factorRotation a b f) (factorDifference a b r t f)

/-- Constant in a limiting inner/far puncture factor. -/
def farInnerLog (a : Fin (L+1)→ℂ) (r : Fin L→ℝ) (j : Fin L) : ℂ :=
  rotatedLog (a 0-a j.succ) (-(r j:ℂ)*a j.succ)

/-- The change of rotation in the merged puncture and crossing pair
logs. Independent of radius, integration variables and row labels. -/
def mergedLogCorrection (a : Fin (L+1)→ℂ) (j : Fin L) : ℂ :=
  rotatedLog (a j.succ-a 0) (a j.succ) - rotatedLog (a j.succ) (a j.succ)

/-- The actual branch identity for a collapsed puncture: both
canonical rotations lift the same difference and differ only by the
constant correction. Positive radial scaling proves this exactly. -/
theorem merged_log_identity (a : Fin (L+1)→ℂ) (ha : ∀ i, ‖a i‖=1)
    (hinj : Function.Injective a) (j : Fin L) (r : ℝ) (hr : 0<r) :
    rotatedLog (a j.succ-a 0) ((r:ℂ)*a j.succ) =
      rotatedLog (a j.succ) ((r:ℂ)*a j.succ) + mergedLogCorrection a j := by
  have hne : a j.succ≠0 := by
    intro h; have H:=ha j.succ; rw [h,norm_zero] at H; norm_num at H
  have hd : a j.succ-a 0≠0 := sub_ne_zero.mpr (hinj.ne (Fin.succ_ne_zero j))
  rw [rotatedLog_scale _ _ hd hne r hr,rotatedLog_scale _ _ hne hne r hr]
  unfold mergedLogCorrection
  abel

theorem reduced_inner_origin_log (a : Fin (L+1)→ℂ) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (u : Fin k→ℝ) (v : Fin m→ℝ) (i : Fin k) :
    reducedFactorLog a (splitRay k b) r 0 (splitVars u v) (Sum.inl (Fin.castAdd m i,0)) =
      canonicalLog (innerDirections a) (innerRays k) (fun _=>1) u (Sum.inl (i,0)) := by
  simp [reducedFactorLog,reducedFactorDifference,shrinksFactor,canonicalLog,rotatedLog,
    factorRotation,factorDifference,rayDifference,factorLeftRay,factorRightRay,
    factorLeftAmount,factorRightAmount,factorSign,innerDirections,innerRays,shrinkRadii]

theorem reduced_inner_first_log (a : Fin (L+1)→ℂ) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (u : Fin k→ℝ) (v : Fin m→ℝ) (i : Fin k) :
    reducedFactorLog a (splitRay k b) r 0 (splitVars u v) (Sum.inl (Fin.castAdd m i,1)) =
      canonicalLog (innerDirections a) (innerRays k) (fun _=>1) u (Sum.inl (i,1)) := by
  simp only [reducedFactorLog,reducedFactorDifference,shrinksFactor,canonicalLog,rotatedLog,
    factorRotation,factorDifference,rayDifference,factorLeftRay,factorRightRay,
    factorLeftAmount,factorRightAmount,factorSign,innerDirections,innerRays,shrinkRadii,
    splitRay_inner,splitVars_inner,
    show (1:Fin (L+2)) = (0:Fin (L+1)).succ from rfl,
    show (1:Fin 2) = (0:Fin 1).succ from rfl,Fin.cases_succ,Fin.cases_zero]
  simp

theorem reduced_inner_far_log (a : Fin (L+1)→ℂ) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (u : Fin k→ℝ) (v : Fin m→ℝ) (i : Fin k) (j : Fin L) :
    reducedFactorLog a (splitRay k b) r 0 (splitVars u v) (Sum.inl (Fin.castAdd m i,j.succ.succ)) =
      farInnerLog a r j := by
  simp [reducedFactorLog,reducedFactorDifference,shrinksFactor,farInnerLog,rotatedLog,
    factorRotation,factorDifference,rayDifference,factorLeftRay,factorRightRay,
    factorLeftAmount,factorRightAmount,factorSign,shrinkRadii,Ne.symm (Fin.succ_ne_zero j)]
  <;> ring

theorem reduced_outer_origin_log (a : Fin (L+1)→ℂ) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (u : Fin k→ℝ) (v : Fin m→ℝ) (i : Fin m) :
    reducedFactorLog a (splitRay k b) r 0 (splitVars u v) (Sum.inl (Fin.natAdd k i,0)) =
      canonicalLog (a∘Fin.succ) b r v (Sum.inl (i,0)) := by
  simp [reducedFactorLog,reducedFactorDifference,shrinksFactor,canonicalLog,rotatedLog,
    factorRotation,factorDifference,rayDifference,factorLeftRay,factorRightRay,
    factorLeftAmount,factorRightAmount,factorSign,shrinkRadii]

theorem reduced_outer_first_log (a : Fin (L+1)→ℂ) (ha : ∀ i, ‖a i‖=1)
    (hinj : Function.Injective a) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (hr : r ∈ positiveRadii L)
    (u : Fin k→ℝ) (v : Fin m→ℝ) (hv : ∀ i,0<v i) (i : Fin m) :
    reducedFactorLog a (splitRay k b) r 0 (splitVars u v) (Sum.inl (Fin.natAdd k i,1)) =
      canonicalLog (a∘Fin.succ) b r v (Sum.inl (i,0)) + mergedLogCorrection a (b i) := by
  simp only [reducedFactorLog,reducedFactorDifference,shrinksFactor,canonicalLog,rotatedLog,
    factorRotation,factorDifference,rayDifference,factorLeftRay,factorRightRay,
    factorLeftAmount,factorRightAmount,factorSign,shrinkRadii,
    splitRay_outer,splitVars_outer,Function.comp_apply,
    show (1:Fin (L+2))=(0:Fin (L+1)).succ from rfl,
    Fin.cases_succ,Fin.cases_zero,Fin.succ_ne_zero,if_false,if_pos rfl,
    false_and,zero_mul,Complex.ofReal_zero,sub_zero,Complex.ofReal_one,one_mul,mul_one]
  simp
  simpa only [rotatedLog,Complex.ofReal_mul] using merged_log_identity a ha hinj (b i) _ (mul_pos (hr _) (hv i))

theorem reduced_outer_far_log (a : Fin (L+1)→ℂ) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (u : Fin k→ℝ) (v : Fin m→ℝ) (i : Fin m) (j : Fin L) :
    reducedFactorLog a (splitRay k b) r 0 (splitVars u v) (Sum.inl (Fin.natAdd k i,j.succ.succ)) =
      canonicalLog (a∘Fin.succ) b r v (Sum.inl (i,j.succ)) := by
  simp [reducedFactorLog,reducedFactorDifference,shrinksFactor,canonicalLog,rotatedLog,
    factorRotation,factorDifference,rayDifference,factorLeftRay,factorRightRay,
    factorLeftAmount,factorRightAmount,factorSign,shrinkRadii]

theorem reduced_inner_tangent_log (a : Fin (L+1)→ℂ) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (u : Fin k→ℝ) (v : Fin m→ℝ) (i : Fin k) :
    reducedFactorLog a (splitRay k b) r 0 (splitVars u v)
      (Sum.inr (Sum.inr (Fin.castAdd m i))) =
      canonicalLog (innerDirections a) (innerRays k) (fun _=>1) u (Sum.inr (Sum.inr i)) := by
  simp [reducedFactorLog,reducedFactorDifference,shrinksFactor,canonicalLog,rotatedLog,
    factorRotation,factorDifference,rayDifference,factorLeftRay,factorRightRay,
    factorLeftAmount,factorRightAmount,factorSign,innerDirections,innerRays,shrinkRadii]

theorem reduced_outer_tangent_log (a : Fin (L+1)→ℂ) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (u : Fin k→ℝ) (v : Fin m→ℝ) (i : Fin m) :
    reducedFactorLog a (splitRay k b) r 0 (splitVars u v)
      (Sum.inr (Sum.inr (Fin.natAdd k i))) =
      canonicalLog (a∘Fin.succ) b r v (Sum.inr (Sum.inr i)) := by
  simp [reducedFactorLog,reducedFactorDifference,shrinksFactor,canonicalLog,rotatedLog,
    factorRotation,factorDifference,rayDifference,factorLeftRay,factorRightRay,
    factorLeftAmount,factorRightAmount,factorSign,shrinkRadii]

def pairFactor {n R : ℕ} (i j : Fin n) (h : i<j) : RayFactor n R :=
  Sum.inr (Sum.inl ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)

theorem reduced_inner_pair_log (a : Fin (L+1)→ℂ) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (u : Fin k→ℝ) (v : Fin m→ℝ) (i j : Fin k) (h : i<j) :
    reducedFactorLog a (splitRay k b) r 0 (splitVars u v)
      (pairFactor (R:=L+1) (Fin.castAdd m i) (Fin.castAdd m j) (by simpa using h)) =
      canonicalLog (innerDirections a) (innerRays k) (fun _=>1) u (pairFactor i j h) := by
  simp [pairFactor,reducedFactorLog,reducedFactorDifference,shrinksFactor,canonicalLog,rotatedLog,
    factorRotation,factorDifference,rayDifference,factorLeftRay,factorRightRay,
    factorLeftAmount,factorRightAmount,factorSign,innerDirections,innerRays,shrinkRadii]

theorem reduced_outer_pair_log (a : Fin (L+1)→ℂ) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (u : Fin k→ℝ) (v : Fin m→ℝ) (i j : Fin m) (h : i<j) :
    reducedFactorLog a (splitRay k b) r 0 (splitVars u v)
      (pairFactor (R:=L+1) (Fin.natAdd k i) (Fin.natAdd k j) (by simpa using h)) =
      canonicalLog (a∘Fin.succ) b r v (pairFactor i j h) := by
  simp [pairFactor,reducedFactorLog,reducedFactorDifference,shrinksFactor,canonicalLog,rotatedLog,
    factorRotation,factorDifference,rayDifference,factorLeftRay,factorRightRay,
    factorLeftAmount,factorRightAmount,factorSign,shrinkRadii]

theorem reduced_cross_pair_log (a : Fin (L+1)→ℂ) (ha : ∀ i, ‖a i‖=1)
    (hinj : Function.Injective a) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (hr : r ∈ positiveRadii L)
    (u : Fin k→ℝ) (v : Fin m→ℝ) (hv : ∀ i,0<v i) (i : Fin k) (j : Fin m) :
    reducedFactorLog a (splitRay k b) r 0 (splitVars u v)
      (pairFactor (R:=L+1) (Fin.castAdd m i) (Fin.natAdd k j) (by
        change i.val<k+j.val
        omega)) =
      canonicalLog (a∘Fin.succ) b r v (Sum.inl (j,0)) + mergedLogCorrection a (b j) := by
  simp only [pairFactor,reducedFactorLog,reducedFactorDifference,shrinksFactor,canonicalLog,rotatedLog,
    factorRotation,factorDifference,rayDifference,factorLeftRay,factorRightRay,
    factorLeftAmount,factorRightAmount,factorSign,shrinkRadii,
    splitRay_outer,splitRay_inner,splitVars_outer,splitVars_inner,Function.comp_apply,
    Fin.cases_succ,Fin.cases_zero,Fin.succ_ne_zero,if_false,if_pos rfl,
    false_and,zero_mul,Complex.ofReal_zero,sub_zero,Complex.ofReal_one,one_mul,mul_one]
  simp
  simpa only [rotatedLog,Complex.ofReal_mul] using merged_log_identity a ha hinj (b j) _ (mul_pos (hr _) (hv j))

end LimitFactors

section FactorSums

def pairTerm {n R : ℕ} (F : RayFactor n R→ℂ) (i j : Fin n) : ℂ :=
  if h : i<j then F (pairFactor i j h) else 0

theorem sum_rayFactor {n R : ℕ} (F : RayFactor n R→ℂ) :
    (∑ f,F f)=
      (∑ i : Fin n,∑ j : Fin (R+1),F (Sum.inl (i,j))) +
      (∑ i : Fin n,∑ j : Fin n,pairTerm F i j) +
      ∑ i : Fin n,F (Sum.inr (Sum.inr i)) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  have H :
      (∑ p : {p : Fin n×Fin n // p∈innerPairs n},F (Sum.inr (Sum.inl p))) =
        ∑ i : Fin n,∑ j : Fin n,pairTerm F i j := by
    calc
      _ = ∑ p : {p : Fin n×Fin n // p∈innerPairs n},pairTerm F p.val.1 p.val.2 := by
        apply Finset.sum_congr rfl
        intro p hp
        have h := (Finset.mem_filter.mp p.property).2
        rw [pairTerm,dif_pos h]
        rfl
      _ = ∑ p ∈ innerPairs n,pairTerm F p.1 p.2 :=
        (Finset.sum_subtype (p:=fun p : Fin n×Fin n=>p∈innerPairs n) (innerPairs n) (fun p=>Iff.rfl) (fun p=>pairTerm F p.1 p.2)).symm
      _ = _ := by
        rw [innerPairs,Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p hp
        by_cases h : p.1<p.2 <;> simp [h,pairTerm]
      _ = _ := Fintype.sum_prod_type (fun p : Fin n×Fin n=>pairTerm F p.1 p.2)
  rw [H]
  ring

theorem castAdd_lt_natAdd {k m : ℕ} (i : Fin k) (j : Fin m) :
    Fin.castAdd m i<Fin.natAdd k j := by
  change i.val<k+j.val
  omega

theorem pairTerm_sum_split {k m R : ℕ} (F : RayFactor (k+m) R→ℂ) :
    (∑ i : Fin (k+m),∑ j : Fin (k+m),pairTerm F i j) =
      (∑ i : Fin k,∑ j : Fin k,pairTerm F (Fin.castAdd m i) (Fin.castAdd m j))+
      (∑ i : Fin m,∑ j : Fin m,pairTerm F (Fin.natAdd k i) (Fin.natAdd k j))+
      ∑ j : Fin m,∑ i : Fin k,F (pairFactor (Fin.castAdd m i) (Fin.natAdd k j) (castAdd_lt_natAdd i j)) := by
  rw [Fin.sum_univ_add]
  simp_rw [Fin.sum_univ_add]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  have hi (i : Fin k) (j : Fin m) :
      pairTerm F (Fin.castAdd m i) (Fin.natAdd k j) =
        F (pairFactor (Fin.castAdd m i) (Fin.natAdd k j) (castAdd_lt_natAdd i j)) := by
    simp only [pairTerm,dif_pos (castAdd_lt_natAdd i j)]
  have hj (i : Fin m) (j : Fin k) : pairTerm F (Fin.natAdd k i) (Fin.castAdd m j)=0 := by
    rw [pairTerm,dif_neg (not_lt.mpr (le_of_lt (castAdd_lt_natAdd j i)))]
  simp_rw [hi,hj]
  rw [Finset.sum_comm (f:=fun i j=>F (pairFactor (Fin.castAdd m i) (Fin.natAdd k j) (castAdd_lt_natAdd i j)))]
  simp
  ring

end FactorSums

section LimitProduct
variable {L k m : ℕ}

def reducedTerm (a : Fin (L+1)→ℂ) (b : Fin (k+m)→Fin (L+1))
    (r : Fin L→ℝ) (γ : Fin (L+2)→ℝ) (l : Fin (k+m)→Fin (L+2))
    (c : ℝ) (t : Fin (k+m)→ℝ) (f : RayFactor (k+m) (L+1)) : ℂ :=
  (factorExponent γ l c f:ℂ)*reducedFactorLog a b r 0 t f

def ordinaryTerm {n R : ℕ} (a : Fin R→ℂ) (b : Fin n→Fin R)
    (r : Fin R→ℝ) (γ : Fin (R+1)→ℝ) (l : Fin n→Fin (R+1))
    (c : ℝ) (t : Fin n→ℝ) (f : RayFactor n R) : ℂ :=
  (factorExponent γ l c f:ℂ)*canonicalLog a b r t f

def innerTerm (a : Fin (L+1)→ℂ) (γ : Fin (L+2)→ℝ)
    (c : ℝ) (u : Fin k→ℝ) : RayFactor k 1→ℂ :=
  ordinaryTerm (innerDirections a) (innerRays k) (fun _=>1) (innerGamma γ) (innerLabel k) c u

def outerTerm (a : Fin (L+1)→ℂ) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (γ : Fin (L+2)→ℝ) (l : Fin m→Fin (L+1))
    (c : ℝ) (k : ℕ) (v : Fin m→ℝ) : RayFactor m L→ℂ :=
  ordinaryTerm (a∘Fin.succ) b r (mergedPunctureExponent γ k c) l c v

def limitTerm (a : Fin (L+1)→ℂ) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (γ : Fin (L+2)→ℝ) (l : Fin m→Fin (L+1))
    (c : ℝ) (u : Fin k→ℝ) (v : Fin m→ℝ) : RayFactor (k+m) (L+1)→ℂ :=
  reducedTerm a (splitRay k b) r γ (splitLabel k l) c (splitVars u v)

def farConstant (a : Fin (L+1)→ℂ) (r : Fin L→ℝ) (γ : Fin (L+2)→ℝ) : ℂ :=
  ∑ j : Fin L,(γ j.succ.succ:ℂ)*farInnerLog a r j

def outerConstant (a : Fin (L+1)→ℂ) (b : Fin m→Fin L)
    (γ : Fin (L+2)→ℝ) (k : ℕ) (c : ℝ) : ℂ :=
  ∑ i : Fin m,((γ 1+2*c*k:ℝ):ℂ)*mergedLogCorrection a (b i)

def diagonalScaleLog (a : Fin (L+1)→ℂ) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (γ : Fin (L+2)→ℝ) (k : ℕ) (c : ℝ) : ℂ :=
  (k:ℂ)*farConstant a r γ+outerConstant a b γ k c

theorem limitTerm_inner_origin (a : Fin (L+1)→ℂ) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (γ : Fin (L+2)→ℝ) (l : Fin m→Fin (L+1))
    (c : ℝ) (u : Fin k→ℝ) (v : Fin m→ℝ) (i : Fin k) :
    limitTerm a b r γ l c u v (Sum.inl (Fin.castAdd m i,0)) =
      innerTerm a γ c u (Sum.inl (i,0)) := by
  simp [limitTerm,reducedTerm,innerTerm,ordinaryTerm,factorExponent,innerGamma,innerLabel,
    reduced_inner_origin_log]

theorem limitTerm_inner_first (a : Fin (L+1)→ℂ) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (γ : Fin (L+2)→ℝ) (l : Fin m→Fin (L+1))
    (c : ℝ) (u : Fin k→ℝ) (v : Fin m→ℝ) (i : Fin k) :
    limitTerm a b r γ l c u v (Sum.inl (Fin.castAdd m i,1)) =
      innerTerm a γ c u (Sum.inl (i,1)) := by
  simp only [limitTerm,reducedTerm,innerTerm,ordinaryTerm,factorExponent,splitLabel_inner,
    innerLabel,if_pos rfl,reduced_inner_first_log]
  rfl

theorem limitTerm_inner_far (a : Fin (L+1)→ℂ) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (γ : Fin (L+2)→ℝ) (l : Fin m→Fin (L+1))
    (c : ℝ) (u : Fin k→ℝ) (v : Fin m→ℝ) (i : Fin k) (j : Fin L) :
    limitTerm a b r γ l c u v (Sum.inl (Fin.castAdd m i,j.succ.succ)) =
      (γ j.succ.succ:ℂ)*farInnerLog a r j := by
  have h : j.succ.succ≠(1:Fin (L+2)) := by
    intro h
    have := congrArg Fin.val h
    simp at this
  simp [limitTerm,reducedTerm,factorExponent,h,reduced_inner_far_log]

theorem limitTerm_inner_tangent (a : Fin (L+1)→ℂ) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (γ : Fin (L+2)→ℝ) (l : Fin m→Fin (L+1))
    (c : ℝ) (u : Fin k→ℝ) (v : Fin m→ℝ) (i : Fin k) :
    limitTerm a b r γ l c u v (Sum.inr (Sum.inr (Fin.castAdd m i))) =
      innerTerm a γ c u (Sum.inr (Sum.inr i)) := by
  simp [limitTerm,reducedTerm,innerTerm,ordinaryTerm,factorExponent,reduced_inner_tangent_log]

theorem limitTerm_outer_tangent (a : Fin (L+1)→ℂ) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (γ : Fin (L+2)→ℝ) (l : Fin m→Fin (L+1))
    (c : ℝ) (u : Fin k→ℝ) (v : Fin m→ℝ) (i : Fin m) :
    limitTerm a b r γ l c u v (Sum.inr (Sum.inr (Fin.natAdd k i))) =
      outerTerm a b r γ l c k v (Sum.inr (Sum.inr i)) := by
  simp [limitTerm,reducedTerm,outerTerm,ordinaryTerm,factorExponent,reduced_outer_tangent_log]

theorem limitTerm_inner_pair (a : Fin (L+1)→ℂ) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (γ : Fin (L+2)→ℝ) (l : Fin m→Fin (L+1))
    (c : ℝ) (u : Fin k→ℝ) (v : Fin m→ℝ) (i j : Fin k) :
    pairTerm (limitTerm a b r γ l c u v) (Fin.castAdd m i) (Fin.castAdd m j) =
      pairTerm (innerTerm a γ c u) i j := by
  by_cases h : i<j
  · rw [pairTerm,dif_pos (by simpa using h),pairTerm,dif_pos h]
    change ((2*c:ℝ):ℂ)*reducedFactorLog a (splitRay k b) r 0 (splitVars u v)
      (pairFactor (Fin.castAdd m i) (Fin.castAdd m j) (by simpa using h)) =
      ((2*c:ℝ):ℂ)*canonicalLog (innerDirections a) (innerRays k) (fun _=>1) u (pairFactor i j h)
    rw [reduced_inner_pair_log]
  · rw [pairTerm,dif_neg (by simpa using h),pairTerm,dif_neg h]

theorem limitTerm_outer_pair (a : Fin (L+1)→ℂ) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (γ : Fin (L+2)→ℝ) (l : Fin m→Fin (L+1))
    (c : ℝ) (u : Fin k→ℝ) (v : Fin m→ℝ) (i j : Fin m) :
    pairTerm (limitTerm a b r γ l c u v) (Fin.natAdd k i) (Fin.natAdd k j) =
      pairTerm (outerTerm a b r γ l c k v) i j := by
  by_cases h : i<j
  · rw [pairTerm,dif_pos (by simpa using h),pairTerm,dif_pos h]
    change ((2*c:ℝ):ℂ)*reducedFactorLog a (splitRay k b) r 0 (splitVars u v)
      (pairFactor (Fin.natAdd k i) (Fin.natAdd k j) (by simpa using h)) =
      ((2*c:ℝ):ℂ)*canonicalLog (a∘Fin.succ) b r v (pairFactor i j h)
    rw [reduced_outer_pair_log]
  · rw [pairTerm,dif_neg (by simpa using h),pairTerm,dif_neg h]

theorem limitTerm_cross_pair (a : Fin (L+1)→ℂ) (ha : ∀ i,‖a i‖=1)
    (hinj : Function.Injective a) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (γ : Fin (L+2)→ℝ) (l : Fin m→Fin (L+1))
    (c : ℝ) (u : Fin k→ℝ) (v : Fin m→ℝ) (hv : ∀ j,0<v j)
    (i : Fin k) (j : Fin m) :
    limitTerm a b r γ l c u v
      (pairFactor (Fin.castAdd m i) (Fin.natAdd k j) (castAdd_lt_natAdd i j)) =
      ((2*c:ℝ):ℂ)*(canonicalLog (a∘Fin.succ) b r v (Sum.inl (j,0))+
        mergedLogCorrection a (b j)) := by
  change ((2*c:ℝ):ℂ)*reducedFactorLog a (splitRay k b) r 0 (splitVars u v)
    (pairFactor (Fin.castAdd m i) (Fin.natAdd k j) (castAdd_lt_natAdd i j))=_
  rw [reduced_cross_pair_log a ha hinj b r hr u v hv i j]

theorem limitTerm_outer_far (a : Fin (L+1)→ℂ) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (γ : Fin (L+2)→ℝ) (l : Fin m→Fin (L+1))
    (c : ℝ) (u : Fin k→ℝ) (v : Fin m→ℝ) (i : Fin m) (j : Fin L) :
    limitTerm a b r γ l c u v (Sum.inl (Fin.natAdd k i,j.succ.succ)) =
      outerTerm a b r γ l c k v (Sum.inl (i,j.succ)) := by
  simp [limitTerm,reducedTerm,outerTerm,ordinaryTerm,factorExponent,mergedPunctureExponent,
    reduced_outer_far_log]

theorem limitTerm_outer_origin (a : Fin (L+1)→ℂ) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (γ : Fin (L+2)→ℝ) (l : Fin m→Fin (L+1))
    (c : ℝ) (u : Fin k→ℝ) (v : Fin m→ℝ) (i : Fin m) :
    limitTerm a b r γ l c u v (Sum.inl (Fin.natAdd k i,0)) =
      (γ 0:ℂ)*canonicalLog (a∘Fin.succ) b r v (Sum.inl (i,0)) := by
  simp [limitTerm,reducedTerm,factorExponent,Ne.symm (Fin.succ_ne_zero (l i)),reduced_outer_origin_log]

theorem limitTerm_outer_first (a : Fin (L+1)→ℂ) (ha : ∀ i,‖a i‖=1)
    (hinj : Function.Injective a) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (γ : Fin (L+2)→ℝ) (l : Fin m→Fin (L+1)) (hl : ∀ i,l i≠0)
    (c : ℝ) (u : Fin k→ℝ) (v : Fin m→ℝ) (hv : ∀ i,0<v i) (i : Fin m) :
    limitTerm a b r γ l c u v (Sum.inl (Fin.natAdd k i,1)) =
      (γ 1:ℂ)*(canonicalLog (a∘Fin.succ) b r v (Sum.inl (i,0))+mergedLogCorrection a (b i)) := by
  have he : (1:Fin (L+2))≠(l i).succ := by
    intro h
    change (0:Fin (L+1)).succ=(l i).succ at h
    exact hl i ((Fin.succ_injective _ h).symm)
  simp [limitTerm,reducedTerm,factorExponent,he,reduced_outer_first_log a ha hinj b r hr u v hv]

theorem limitTerm_inner_punctures (a : Fin (L+1)→ℂ) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (γ : Fin (L+2)→ℝ) (l : Fin m→Fin (L+1))
    (c : ℝ) (u : Fin k→ℝ) (v : Fin m→ℝ) (i : Fin k) :
    (∑ j : Fin (L+2),limitTerm a b r γ l c u v (Sum.inl (Fin.castAdd m i,j))) =
      (∑ j : Fin 2,innerTerm a γ c u (Sum.inl (i,j))) + farConstant a r γ := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  change limitTerm a b r γ l c u v (Sum.inl (Fin.castAdd m i,0)) +
    (limitTerm a b r γ l c u v (Sum.inl (Fin.castAdd m i,1)) +
      ∑ j : Fin L,limitTerm a b r γ l c u v (Sum.inl (Fin.castAdd m i,j.succ.succ)))=_
  rw [limitTerm_inner_origin,limitTerm_inner_first]
  simp_rw [limitTerm_inner_far]
  simp [Fin.sum_univ_one,farConstant]
  ring

theorem limitTerm_outer_punctures_cross (a : Fin (L+1)→ℂ) (ha : ∀ i,‖a i‖=1)
    (hinj : Function.Injective a) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (γ : Fin (L+2)→ℝ) (l : Fin m→Fin (L+1)) (hl : ∀ i,l i≠0)
    (c : ℝ) (u : Fin k→ℝ) (v : Fin m→ℝ) (hv : ∀ i,0<v i) (i : Fin m) :
    (∑ j : Fin (L+2),limitTerm a b r γ l c u v (Sum.inl (Fin.natAdd k i,j))) +
      (∑ j : Fin k,limitTerm a b r γ l c u v
        (pairFactor (Fin.castAdd m j) (Fin.natAdd k i) (castAdd_lt_natAdd j i))) =
      (∑ j : Fin (L+1),outerTerm a b r γ l c k v (Sum.inl (i,j))) +
      ((γ 1+2*c*k:ℝ):ℂ)*mergedLogCorrection a (b i) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  change limitTerm a b r γ l c u v (Sum.inl (Fin.natAdd k i,0)) +
    (limitTerm a b r γ l c u v (Sum.inl (Fin.natAdd k i,1)) +
      ∑ j : Fin L,limitTerm a b r γ l c u v (Sum.inl (Fin.natAdd k i,j.succ.succ))) + _=_
  rw [limitTerm_outer_origin,limitTerm_outer_first a ha hinj b r hr γ l hl c u v hv]
  rw [Fin.sum_univ_succ (f:=fun j=>outerTerm a b r γ l c k v (Sum.inl (i,j)))]
  simp_rw [limitTerm_outer_far,limitTerm_cross_pair a ha hinj b r hr γ l c u v hv]
  rw [show outerTerm a b r γ l c k v (Sum.inl (i,0)) =
      ((γ 0+γ 1+2*c*k:ℝ):ℂ)*canonicalLog (a∘Fin.succ) b r v (Sum.inl (i,0)) by
    simp [outerTerm,ordinaryTerm,factorExponent,mergedPunctureExponent,Ne.symm (hl i)]]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

/-- Complete factorization of the limiting single compatible assignment,
with all branch corrections retained as explicit row-independent
constants. The merged puncture exponent is the actual inductive one. -/
theorem limitTerm_sum (a : Fin (L+1)→ℂ) (ha : ∀ i,‖a i‖=1)
    (hinj : Function.Injective a) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (γ : Fin (L+2)→ℝ) (l : Fin m→Fin (L+1)) (hl : ∀ i,l i≠0)
    (c : ℝ) (u : Fin k→ℝ) (v : Fin m→ℝ) (hv : ∀ i,0<v i) :
    (∑ f,limitTerm a b r γ l c u v f) =
      (∑ f,innerTerm a γ c u f)+(∑ f,outerTerm a b r γ l c k v f)+
        diagonalScaleLog a b r γ k c := by
  rw [sum_rayFactor,sum_rayFactor,sum_rayFactor,pairTerm_sum_split]
  rw [Fin.sum_univ_add (f:=fun i : Fin (k+m)=>∑ j : Fin (L+2),
    limitTerm a b r γ l c u v (Sum.inl (i,j)))]
  rw [Fin.sum_univ_add (f:=fun i : Fin (k+m)=>limitTerm a b r γ l c u v (Sum.inr (Sum.inr i)))]
  simp_rw [limitTerm_inner_pair,limitTerm_outer_pair,limitTerm_inner_tangent,limitTerm_outer_tangent,
    limitTerm_inner_punctures]
  have hO :
      (∑ i : Fin m,∑ j : Fin (L+2),limitTerm a b r γ l c u v (Sum.inl (Fin.natAdd k i,j)))+
      (∑ i : Fin m,∑ j : Fin k,limitTerm a b r γ l c u v
        (pairFactor (Fin.castAdd m j) (Fin.natAdd k i) (castAdd_lt_natAdd j i))) =
      (∑ i : Fin m,∑ j : Fin (L+1),outerTerm a b r γ l c k v (Sum.inl (i,j)))+
      outerConstant a b γ k c := by
    rw [←Finset.sum_add_distrib]
    simp_rw [limitTerm_outer_punctures_cross a ha hinj b r hr γ l hl c u v hv]
    rw [Finset.sum_add_distrib]
    rfl
  rw [Finset.sum_add_distrib,Finset.sum_const]
  unfold diagonalScaleLog
  rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linear_combination hO

def diagonalBranchScale (a : Fin (L+1)→ℂ) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (γ : Fin (L+2)→ℝ) (k : ℕ) (c : ℝ) : ℂ :=
  Complex.exp (diagonalScaleLog a b r γ k c)

theorem diagonalBranchScale_ne_zero (a : Fin (L+1)→ℂ) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (γ : Fin (L+2)→ℝ) (k : ℕ) (c : ℝ) :
    diagonalBranchScale a b r γ k c≠0 := Complex.exp_ne_zero _

theorem reducedKernel_diagonal_factorization (a : Fin (L+1)→ℂ) (ha : ∀ i,‖a i‖=1)
    (hinj : Function.Injective a) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (γ : Fin (L+2)→ℝ) (l : Fin m→Fin (L+1)) (hl : ∀ i,l i≠0)
    (c : ℝ) (u : Fin k→ℝ) (v : Fin m→ℝ) (hv : ∀ i,0<v i) :
    reducedKernel a (splitRay k b) r 0 γ (splitLabel k l) c (splitVars u v) =
      diagonalBranchScale a b r γ k c *
        (actualRayKernel (canonicalRaySheet (innerDirections a) (fun i=>ha 0) (fun i j _=>Subsingleton.elim _ _)
          (innerRays k)) (innerGamma γ) (innerLabel k) c (fun _=>1) u *
        actualRayKernel (canonicalRaySheet (a∘Fin.succ) (fun i=>ha i.succ)
          (hinj.comp (Fin.succ_injective L)) b) (mergedPunctureExponent γ k c) l c r v) := by
  rw [reducedKernel,←Complex.exp_sum]
  change Complex.exp (∑ f,limitTerm a b r γ l c u v f)=_
  rw [limitTerm_sum a ha hinj b r hr γ l hl c u v hv,Complex.exp_add,Complex.exp_add]
  change _ = Complex.exp (diagonalScaleLog a b r γ k c) *
    (Complex.exp (∑ f,innerTerm a γ c u f) * Complex.exp (∑ f,outerTerm a b r γ l c k v f))
  ring

end LimitProduct

section CompatibleAssignments
open AVCheck.ActualShrinkPermutation
variable {L k m : ℕ}

/-- Equality of marked and inner counts means precisely that every
inner variable bears the first puncture label. -/
theorem innerMarked_full_iff (b : Fin (k+m)→Fin (L+1))
    (label : Fin (k+m)→Fin (L+2)) :
    innerCount b=innerMarkedCount b label ↔ ∀ i,b i=0→label i=1 := by
  rw [eq_comm]
  unfold innerCount innerMarkedCount innerMarkedSet
  rw [Finset.card_filter_eq_iff]
  simp [innerSet]

theorem innerMarked_split_iff_prefix (b : Fin m→Fin L)
    (l : Fin m→Fin (L+1)) (hl : ∀ i,l i≠0)
    (π : Equiv.Perm (Fin (k+m))) :
    innerCount (splitRay k b)=innerMarkedCount (splitRay k b) (splitLabel k l ∘ π) ↔
      preservesPrefix π := by
  rw [innerMarked_full_iff,preservesPrefix_iff_all_inner_label (1:Fin (L+2)) (Fin.succ ∘ l)
    (fun i h => hl i (by
      change (l i).succ = (0:Fin (L+1)).succ at h
      exact Fin.succ_injective _ h)) π]
  change (∀ i,splitRay k b i=0→splitLabel k l (π i)=1) ↔
    ∀ i : Fin k,splitLabel k l (π (Fin.castAdd m i))=1
  constructor
  · intro h i
    exact h _ (splitRay_inner b i)
  · intro h i
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · intro _
      exact h j
    · intro hz
      have hn : (b j).succ ≠ 0 := Fin.succ_ne_zero _
      exact False.elim (hn (by simpa only [splitRay_outer] using hz))

theorem splitLabel_comp_splitPermutation (l : Fin m→Fin (L+1))
    (p : Equiv.Perm (Fin k) × Equiv.Perm (Fin m)) :
    splitLabel k l ∘ splitPermutation p=splitLabel k (l∘p.2) := by
  funext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · simp
  · simp

theorem shrinkingLimitIntegral_compatible (a : Fin (L+1)→ℂ) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (γ : Fin (L+2)→ℝ) (l : Fin m→Fin (L+1))
    (hl : ∀ i,l i≠0) (c : ℝ) (π : Equiv.Perm (Fin (k+m))) :
    shrinkingLimitIntegral a (splitRay k b) r γ (splitLabel k l∘π) c =
      if preservesPrefix π then
        ∫ t in orderedRayChamber (splitRay k b),
          reducedKernel a (splitRay k b) r 0 γ (splitLabel k l∘π) c t ∂(cubeMeasure (k+m))
      else 0 := by
  unfold shrinkingLimitIntegral shrinkingLimitKernel
  by_cases h : preservesPrefix π
  · simp [h,(innerMarked_split_iff_prefix b l hl π).mpr h]
  · have hn := mt (innerMarked_split_iff_prefix b l hl π).mp h
    simp [h,hn]

/-- The actual inner integral on the first ray with both puncture
exponents and every label at its endpoint. -/
def diagonalInnerIntegral (a : Fin (L+1)→ℂ) (ha : ∀ i,‖a i‖=1)
    (γ : Fin (L+2)→ℝ) (c : ℝ) (k : ℕ) : ℂ :=
  actualRayIntegral (canonicalRaySheet (innerDirections a) (fun i=>ha 0)
    (fun i j _=>Subsingleton.elim _ _) (innerRays k)) (innerGamma γ) (innerLabel k) c (fun _=>1)

theorem diagonalInnerIntegral_ne_zero (a : Fin (L+1)→ℂ) (ha : ∀ i,‖a i‖=1)
    (γ : Fin (L+2)→ℝ) (hγ : ∀ i,0<γ i) (c : ℝ) (hc : 0<c) (k : ℕ) :
    diagonalInnerIntegral a ha γ c k≠0 := by
  unfold diagonalInnerIntegral
  apply oneRay_actualIntegral_nonzero _ (ha 0) _ _ hc
  intro j
  refine Fin.cases (hγ 0) (fun j=>hγ 1) j

/-- The actual nonzero scale of each diagonal column, before reindexing
to the head-grade subtype. Every quantity is independent of the row. -/
def diagonalColumnScale (a : Fin (L+1)→ℂ) (ha : ∀ i,‖a i‖=1) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (γ : Fin (L+2)→ℝ) (k : ℕ) (c : ℝ) : ℂ :=
  ((Nat.choose (k+m) k:ℂ)⁻¹)*diagonalBranchScale a b r γ k c*diagonalInnerIntegral a ha γ c k

theorem diagonalColumnScale_ne_zero (a : Fin (L+1)→ℂ) (ha : ∀ i,‖a i‖=1)
    (b : Fin m→Fin L) (r : Fin L→ℝ) (γ : Fin (L+2)→ℝ) (hγ : ∀ i,0<γ i)
    (k : ℕ) (c : ℝ) (hc : 0<c) :
    diagonalColumnScale a ha b r γ k c≠0 := by
  unfold diagonalColumnScale
  exact mul_ne_zero (mul_ne_zero (inv_ne_zero (by exact_mod_cast (Nat.choose_pos (by omega : k≤k+m)).ne'))
    (diagonalBranchScale_ne_zero a b r γ k c)) (diagonalInnerIntegral_ne_zero a ha γ hγ c hc k)

theorem splitLimitAverage_of_factorizedIntegrals (a : Fin (L+1)→ℂ) (ha : ∀ i,‖a i‖=1)
    (hinj : Function.Injective a) (b : Fin m→Fin L) (r : Fin L→ℝ)
    (γ : Fin (L+2)→ℝ) (l : Fin m→Fin (L+1)) (hl : ∀ i,l i≠0)
    (c : ℝ)
    (hfactor : ∀ q : Equiv.Perm (Fin m),
      (∫ t in orderedRayChamber (splitRay k b),
        reducedKernel a (splitRay k b) r 0 γ (splitLabel k (l∘q)) c t ∂(cubeMeasure (k+m))) =
      diagonalBranchScale a b r γ k c*diagonalInnerIntegral a ha γ c k*
        actualRayIntegral (canonicalRaySheet (a∘Fin.succ) (fun i=>ha i.succ)
          (hinj.comp (Fin.succ_injective L)) b) (mergedPunctureExponent γ k c) (l∘q) c r) :
    shrinkingLimitAveragedIntegral a (splitRay k b) r γ (splitLabel k l) c =
      averagedRayIntegral (canonicalRaySheet (a∘Fin.succ) (fun i=>ha i.succ)
        (hinj.comp (Fin.succ_injective L)) b) (mergedPunctureExponent γ k c) l c r *
        diagonalColumnScale a ha b r γ k c := by
  unfold shrinkingLimitAveragedIntegral
  simp_rw [shrinkingLimitIntegral_compatible (k:=k) a b r γ l hl c]
  rw [compatible_average_binomial _ (fun q =>
    diagonalBranchScale a b r γ k c*diagonalInnerIntegral a ha γ c k*
      actualRayIntegral (canonicalRaySheet (a∘Fin.succ) (fun i=>ha i.succ)
        (hinj.comp (Fin.succ_injective L)) b) (mergedPunctureExponent γ k c) (l∘q) c r)
    (fun p=>by rw [splitLabel_comp_splitPermutation,hfactor p.2])]
  unfold averagedRayIntegral diagonalColumnScale
  rw [←Finset.mul_sum]
  ring

/-- The permutation average is independent of which actual row
representative is used. -/
theorem shrinkingLimitAveragedIntegral_relabel {n : ℕ}
    (a : Fin (L+1)→ℂ) (b : Fin n→Fin (L+1)) (r : Fin L→ℝ)
    (γ : Fin (L+2)→ℝ) (l : Fin n→Fin (L+2))
    (π : Equiv.Perm (Fin n)) (c : ℝ) :
    shrinkingLimitAveragedIntegral a b r γ (l∘π) c =
      shrinkingLimitAveragedIntegral a b r γ l c := by
  unfold shrinkingLimitAveragedIntegral
  rw [permutation_sum_relabel l π (fun label=>shrinkingLimitIntegral a b r γ label c)]

end CompatibleAssignments



end
end AVCheck.ActualShrinkDiagonal
