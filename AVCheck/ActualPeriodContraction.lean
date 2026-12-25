import AVCheck.ActualPeriodDilation

/-! Fixed-ray top-weight proof by an actual divergence identity:
contract the period row by removing one rational pole, then integrate
the derivative in that free variable. The finite permutation identity
is verified directly instead of using an assumed Casimir projection. -/

namespace AVCheck.ActualPeriodContraction
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 10000
open scoped BigOperators
open Set MeasureTheory
open AVCheck.ActualSymmetricWeights AVCheck.ActualOccupancyCasimir
open AVCheck.ActualPeriodCoordinates AVCheck.ActualPeriodDilation
open AVCheck.ActualPeriods AVCheck.ActualContourTransport AVCheck.ActualHorizontalTransport
open AVCheck.ActualPeriodIndependence
variable {n k : ℕ}

def pole (x : Fin n→ℂ) (y : Fin (k+1)→ℂ) (i : Fin n) (a : Fin (k+1)) : ℂ :=
  (y a-x i)⁻¹

def freePoles (x : Fin n→ℂ) (y : Fin (k+1)→ℂ) (l : Fin k→Fin n)
    (π : Equiv.Perm (Fin (k+1))) : ℂ :=
  ∏ i, pole x y (l i) (π i.succ)

def markedPoles (x : Fin n→ℂ) (y : Fin (k+1)→ℂ) (l : Fin k→Fin n)
    (j : Fin n) (π : Equiv.Perm (Fin (k+1))) : ℂ :=
  pole x y j (π 0) * freePoles x y l π

def flip (i : Fin k) (π : Equiv.Perm (Fin (k+1))) : Equiv.Perm (Fin (k+1)) :=
  (Equiv.swap 0 i.succ).trans π

theorem flip_free (i : Fin k) (π : Equiv.Perm (Fin (k+1))) :
    flip i π 0=π i.succ := by simp [flip]

theorem flip_marked (i : Fin k) (π : Equiv.Perm (Fin (k+1))) :
    flip i π i.succ=π 0 := by simp [flip]

theorem flip_other (i j : Fin k) (h : j≠i) (π : Equiv.Perm (Fin (k+1))) :
    flip i π j.succ=π j.succ := by
  unfold flip
  rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j)
    (fun h' => h (Fin.succ_injective _ h'))]

theorem flip_involutive (i : Fin k) : Function.Involutive (flip i) := by
  intro π
  unfold flip
  ext a
  simp [flip]

def flipEquiv (i : Fin k) : Equiv.Perm (Equiv.Perm (Fin (k+1))) :=
  Function.Involutive.toPerm (flip i) (flip_involutive i)

/-- Scalar partial fraction needed for the paired free-slot exchange. -/
theorem pole_difference (x : Fin n→ℂ) (y : Fin (k+1)→ℂ)
    (i : Fin n) (a b : Fin (k+1))
    (ha : y a≠x i) (hb : y b≠x i) (hab : y a≠y b) :
    (pole x y i b-pole x y i a)/(y a-y b) =
      pole x y i a * pole x y i b := by
  unfold pole
  field_simp [sub_ne_zero.mpr ha,sub_ne_zero.mpr hb,sub_ne_zero.mpr hab]
  <;> ring

/-- Pairing each free-slot permutation with its swap changes exactly
one rational pole; their difference gives the extra marked pole. -/
theorem freePoles_pair (x : Fin n→ℂ) (y : Fin (k+1)→ℂ) (l : Fin k→Fin n)
    (hxy : ∀ a j,y a≠x j) (hy : Function.Injective y)
    (i : Fin k) (π : Equiv.Perm (Fin (k+1))) :
    (freePoles x y l π-freePoles x y l (flip i π))/
      (y (π 0)-y (π i.succ))=markedPoles x y l (l i) π := by
  classical
  let Q := ∏ j ∈ Finset.univ.erase i, pole x y (l j) (π j.succ)
  have h1 : freePoles x y l π=pole x y (l i) (π i.succ)*Q := by
    unfold freePoles Q
    exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have h2 : freePoles x y l (flip i π)=pole x y (l i) (π 0)*Q := by
    unfold freePoles Q
    rw [←Finset.mul_prod_erase Finset.univ (fun j=>pole x y (l j) (flip i π j.succ)) (Finset.mem_univ i),
      flip_marked]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [flip_other i j (Finset.ne_of_mem_erase hj)]
  rw [h1,h2,markedPoles,h1,←sub_mul]
  calc
    _ = ((pole x y (l i) (π i.succ)-pole x y (l i) (π 0))/
        (y (π 0)-y (π i.succ)))*Q := by ring
    _ = _ := by
      rw [pole_difference x y (l i) _ _ (hxy _ _) (hxy _ _)
        (hy.ne (π.injective.ne (Fin.succ_ne_zero i).symm))]
      ring

/-- The doubled pair term in the logarithmic derivative, averaged
over actual permutations, contributes one extra copy of the
ordinary marked row. -/
theorem freePair_sum (x : Fin n→ℂ) (y : Fin (k+1)→ℂ) (l : Fin k→Fin n)
    (hxy : ∀ a j,y a≠x j) (hy : Function.Injective y) (i : Fin k) :
    2*(∑ π : Equiv.Perm (Fin (k+1)),freePoles x y l π/(y (π 0)-y (π i.succ))) =
      ∑ π : Equiv.Perm (Fin (k+1)),markedPoles x y l (l i) π := by
  have he : (∑ π : Equiv.Perm (Fin (k+1)),freePoles x y l (flip i π)/(y (π 0)-y (π i.succ))) =
      -(∑ π : Equiv.Perm (Fin (k+1)),freePoles x y l π/(y (π 0)-y (π i.succ))) := by
    have h := Equiv.sum_comp (flipEquiv i)
      (fun π => freePoles x y l (flip i π)/(y (π 0)-y (π i.succ)))
    rw [←h]
    change (∑ π : Equiv.Perm (Fin (k+1)),freePoles x y l (flip i (flip i π))/
      (y (flip i π 0)-y (flip i π i.succ))) = _
    have hf (π : Equiv.Perm (Fin (k+1))) : flip i (flip i π)=π := flip_involutive i π
    simp only [hf,flip_free,flip_marked]
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro π hπ
    rw [←neg_sub,div_neg]
  simp_rw [←freePoles_pair x y l hxy hy i,sub_div]
  rw [Finset.sum_sub_distrib,he]
  ring

/-- Logarithmic divergence of the free-pole product. Its first
summand comes from punctures, and its second from all other points. -/
def freeDivergence (x : Fin n→ℂ) (y : Fin (k+1)→ℂ) (l : Fin k→Fin n)
    (π : Equiv.Perm (Fin (k+1))) : ℂ :=
  freePoles x y l π*((∑ j,pole x y j (π 0))+
    2*∑ i : Fin k,(y (π 0)-y (π i.succ))⁻¹)

def averageMarked (x : Fin n→ℂ) (y : Fin (k+1)→ℂ) (l : Fin k→Fin n)
    (j : Fin n) : ℂ := ((k+1).factorial:ℂ)⁻¹ *
      ∑ π : Equiv.Perm (Fin (k+1)),markedPoles x y l j π

theorem freeDivergence_average (x : Fin n→ℂ) (y : Fin (k+1)→ℂ) (l : Fin k→Fin n)
    (hxy : ∀ a j,y a≠x j) (hy : Function.Injective y) :
    ((k+1).factorial:ℂ)⁻¹ * (∑ π : Equiv.Perm (Fin (k+1)),freeDivergence x y l π) =
      (∑ j : Fin n,averageMarked x y l j)+(∑ i : Fin k,averageMarked x y l (l i)) := by
  have h1 : (∑ π : Equiv.Perm (Fin (k+1)),∑ j : Fin n,
      freePoles x y l π*pole x y j (π 0)) =
      ∑ j : Fin n, ∑ π : Equiv.Perm (Fin (k+1)),markedPoles x y l j π := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro π hπ
    simp [markedPoles,mul_comm]
  have h2 : (∑ π : Equiv.Perm (Fin (k+1)),∑ i : Fin k,
      freePoles x y l π*(2*(y (π 0)-y (π i.succ))⁻¹)) =
      ∑ i : Fin k, ∑ π : Equiv.Perm (Fin (k+1)),markedPoles x y l (l i) π := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [←freePair_sum x y l hxy hy i,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π hπ
    ring
  have hs : (∑ π : Equiv.Perm (Fin (k+1)),freeDivergence x y l π) =
    (∑ π : Equiv.Perm (Fin (k+1)),∑ j : Fin n,freePoles x y l π*pole x y j (π 0))+
    (∑ π : Equiv.Perm (Fin (k+1)),∑ i : Fin k,freePoles x y l π*(2*(y (π 0)-y (π i.succ))⁻¹)) := by
    unfold freeDivergence
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  rw [hs,h1,h2,mul_add]
  unfold averageMarked
  rw [Finset.mul_sum,Finset.mul_sum]


section AveragedRows

def averagePoleProduct (x : Fin n→ℂ) (y : Fin (k+1)→ℂ)
    (label : Fin (k+1)→Fin n) : ℂ :=
  ((k+1).factorial:ℂ)⁻¹*∑ π : Equiv.Perm (Fin (k+1)),∏ a,pole x y (label (π a)) a

theorem averagePoleProduct_permute (x : Fin n→ℂ) (y : Fin (k+1)→ℂ)
    (label : Fin (k+1)→Fin n) (σ : Equiv.Perm (Fin (k+1))) :
    averagePoleProduct x y (label ∘ σ)=averagePoleProduct x y label := by
  unfold averagePoleProduct
  congr 1
  let E : Equiv.Perm (Equiv.Perm (Fin (k+1))) := {
    toFun π:=π.trans σ
    invFun π:=π.trans σ.symm
    left_inv π:=by ext i; simp
    right_inv π:=by ext i; simp }
  exact Equiv.sum_comp E (fun π=>∏ a,pole x y (label (π a)) a)

theorem averagePoleProduct_occ (x : Fin n→ℂ) (y : Fin (k+1)→ℂ)
    (l l' : Fin (k+1)→Fin n) (h : occurrence l=occurrence l') :
    averagePoleProduct x y l=averagePoleProduct x y l' := by
  obtain ⟨π,hπ⟩ := (count_eq_iff_perm l' l).mp (congrArg Subtype.val h.symm)
  have he : l'=l ∘ π := funext fun i=>(hπ i).symm
  rw [he,averagePoleProduct_permute]

theorem averagePoleProduct_marked (x : Fin n→ℂ) (y : Fin (k+1)→ℂ) (l : Fin k→Fin n) (j : Fin n) :
    averagePoleProduct x y (Fin.cases j l)=averageMarked x y l j := by
  unfold averagePoleProduct averageMarked
  congr 1
  let E : Equiv.Perm (Equiv.Perm (Fin (k+1))) := {
    toFun π:=π.symm
    invFun π:=π.symm
    left_inv π:=Equiv.symm_symm π
    right_inv π:=Equiv.symm_symm π }
  rw [←Equiv.sum_comp E]
  apply Finset.sum_congr rfl
  intro π hπ
  change (∏ a,pole x y ((Fin.cases (motive:=fun _ : Fin (k+1) => Fin n) j l) (π.symm a)) a)=_
  rw [←Equiv.prod_comp π (fun a=>pole x y ((Fin.cases (motive:=fun _ : Fin (k+1) => Fin n) j l) (π.symm a)) a)]
  simp only [Equiv.symm_apply_apply,markedPoles,freePoles,Fin.prod_univ_succ,Fin.cases_zero,Fin.cases_succ]

theorem occurrence_cons (l : Fin k→Fin n) (j : Fin n) :
    occurrence (Fin.cases j l)=raiseOcc (occurrence l) j := by
  apply Subtype.ext
  funext i
  change count (Fin.cases j l) i=(raiseOcc (occurrence l) j).val i
  rw [AVCheck.ActualTopSymbol.count_as_sum,Fin.sum_univ_succ,raiseOcc_apply]
  change (if j=i then 1 else 0)+(∑ a, if l a=i then 1 else 0)=
    count l i + (if i=j then 1 else 0)
  rw [←AVCheck.ActualTopSymbol.count_as_sum]
  by_cases h : j=i
  · subst j; simp [add_comm]
  · simp [h,Ne.symm h]

def averagePoleOcc (x : Fin n→ℂ) (y : Fin (k+1)→ℂ) (a : Occ n (k+1)) : ℂ :=
  averagePoleProduct x y (representative a)

theorem averageMarked_occ (x : Fin n→ℂ) (y : Fin (k+1)→ℂ) (l : Fin k→Fin n) (j : Fin n) :
    averageMarked x y l j=averagePoleOcc x y (raiseOcc (occurrence l) j) := by
  rw [←averagePoleProduct_marked]
  apply averagePoleProduct_occ
  rw [occurrence_cons,representative_occurrence]

theorem sum_by_occurrence (l : Fin k→Fin n) (f : Fin n→ℂ) :
    (∑ i,f (l i))=∑ j,(count l j:ℂ)*f j := by
  rw [←Equiv.sum_comp (Equiv.sigmaFiberEquiv l) (fun i=>f (l i)),Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j hj
  change (∑ i : {a : Fin k // l a=j},f (l i.val))=_
  simp [fun i : {a : Fin k // l a=j}=>i.property,count,nsmul_eq_mul]

/-- The exact rational contraction identity on occupancy rows:
sum of the divergences of all free-slot primitives equals the
contraction of the averaged full-pole kernels. -/
theorem freeDivergence_contraction (x : Fin n→ℂ) (y : Fin (k+1)→ℂ) (b : Occ n k)
    (hxy : ∀ a j,y a≠x j) (hy : Function.Injective y) :
    ((k+1).factorial:ℂ)⁻¹ *
        (∑ π : Equiv.Perm (Fin (k+1)),freeDivergence x y (representative b) π) =
      contraction (averagePoleOcc x y) b := by
  let l := representative b
  change ((k+1).factorial:ℂ)⁻¹ * (∑ π : Equiv.Perm (Fin (k+1)),freeDivergence x y l π)=_
  rw [freeDivergence_average x y l hxy hy]
  simp_rw [averageMarked_occ]
  rw [sum_by_occurrence l (fun j=>averagePoleOcc x y (raiseOcc (occurrence l) j))]
  have he : occurrence l=b := representative_occurrence b
  simp_rw [he]
  have hc : count l=b.val := congrArg Subtype.val he
  rw [hc]
  change _ = ∑ j,((b.val j:ℂ)+1)*averagePoleOcc x y (raiseOcc b j)
  simp only [add_mul,one_mul,Finset.sum_add_distrib]
  ring

end AveragedRows

section ActualColumn

def straightWeight {L k : ℕ} (c : ℝ) (endpoints : Fin L→ℂ) (assignment : Fin k→Fin L)
    (logs : (Fin k→ℝ)→Fin k→Fin (L+1)→ℂ)
    (pairLogs : (Fin k→ℝ)→(Fin k×Fin k)→ℂ) (t : Fin k→ℝ) : ℂ :=
  Complex.exp ((c:ℂ)*periodLogSum (logs t) (innerPairs k) (pairLogs t)) *
    ∏ i,endpoints (assignment i)

theorem straightIntegrand_as_weighted_row {L k : ℕ} (c : ℝ)
    (endpoints : Fin L→ℂ) (assignment : Fin (k+1)→Fin L)
    (label : Fin (k+1)→Fin (L+1))
    (logs : (Fin (k+1)→ℝ)→Fin (k+1)→Fin (L+1)→ℂ)
    (pairLogs : (Fin (k+1)→ℝ)→(Fin (k+1)×Fin (k+1))→ℂ) (t : Fin (k+1)→ℝ) :
    straightIntegrand c endpoints assignment label logs pairLogs t =
      straightWeight c endpoints assignment logs pairLogs t *
      averagePoleProduct (puncturePoint endpoints) (straightPoint endpoints assignment t) label := by
  unfold straightIntegrand straightWeight averagePoleProduct
  simp_rw [periodKernel_as_weightedExp,weightedExp,rationalPoleProduct]
  let v := Complex.exp ((c:ℂ)*periodLogSum (logs t) (innerPairs (k+1)) (pairLogs t))
  let Q := ∏ i,endpoints (assignment i)
  have h : (∑ π : Equiv.Perm (Fin (k+1)),
      (∏ i, (straightDiff endpoints assignment t i ((label ∘ π) i))⁻¹)*v*Q) =
      (∑ π : Equiv.Perm (Fin (k+1)),
        ∏ i,pole (puncturePoint endpoints) (straightPoint endpoints assignment t) (label (π i)) i)*v*Q := by
    rw [Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro π hπ
    rfl
  change _ = v*Q*_
  rw [h]
  ring

def straightColumn {L k : ℕ} (c : ℝ) (endpoints : Fin L→ℂ) (assignment : Fin (k+1)→Fin L)
    (chart : StraightBranchChart endpoints assignment) :
    Occ (L+1) (k+1)→ℂ :=
  fun a=>straightIntegral c endpoints assignment (representative a) chart.logs chart.pairLogs

def weightedFreeDivergence {L k : ℕ} (c : ℝ) (endpoints : Fin L→ℂ)
    (assignment : Fin (k+1)→Fin L) (chart : StraightBranchChart endpoints assignment)
    (b : Occ (L+1) k) (π : Equiv.Perm (Fin (k+1))) (t : Fin (k+1)→ℝ) : ℂ :=
  straightWeight c endpoints assignment chart.logs chart.pairLogs t *
    freeDivergence (puncturePoint endpoints) (straightPoint endpoints assignment t) (representative b) π

theorem chart_nonzero_puncture {L k : ℕ} {endpoints : Fin L→ℂ} {assignment : Fin (k+1)→Fin L}
    (chart : StraightBranchChart endpoints assignment) (t : Fin (k+1)→ℝ)
    (ht : t∈orderedRayChamber assignment) :
    ∀ a j, straightPoint endpoints assignment t a≠puncturePoint endpoints j := by
  intro a j h
  have he := chart.puncture_log t ht a j
  rw [straightDiff,h,sub_self] at he
  exact Complex.exp_ne_zero _ he

theorem chart_distinct_points {L k : ℕ} {endpoints : Fin L→ℂ} {assignment : Fin (k+1)→Fin L}
    (chart : StraightBranchChart endpoints assignment) (t : Fin (k+1)→ℝ)
    (ht : t∈orderedRayChamber assignment) :
    Function.Injective (straightPoint endpoints assignment t) := by
  intro a b hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with h|h
  · have he := chart.pair_log t ht (a,b) (by simp [innerPairs,h])
    rw [straightPairDiff,hab,sub_self] at he
    exact Complex.exp_ne_zero _ he
  · have he := chart.pair_log t ht (b,a) (by simp [innerPairs,h])
    rw [straightPairDiff,←hab,sub_self] at he
    exact Complex.exp_ne_zero _ he

/-- The exact contraction of the full averaged period integrand is
the sum of the actual weighted free divergences, on every interior
point of the genuine ordered ray chamber. -/
theorem straightIntegrand_contraction {L k : ℕ} (c : ℝ) (endpoints : Fin L→ℂ)
    (assignment : Fin (k+1)→Fin L) (chart : StraightBranchChart endpoints assignment)
    (b : Occ (L+1) k) (t : Fin (k+1)→ℝ) (ht : t∈orderedRayChamber assignment) :
    contraction (fun a : Occ (L+1) (k+1)=>straightIntegrand c endpoints assignment
      (representative a) chart.logs chart.pairLogs t) b =
       ((k+1).factorial:ℂ)⁻¹ * ∑ π,weightedFreeDivergence c endpoints assignment chart b π t := by
  simp_rw [straightIntegrand_as_weighted_row]
  let W := straightWeight c endpoints assignment chart.logs chart.pairLogs t
  let x := puncturePoint endpoints
  let y := straightPoint endpoints assignment t
  change contraction (fun a=>W*averagePoleOcc x y a) b=_
  have he : (fun a : Occ (L+1) (k+1)=>W*averagePoleOcc x y a)=W•averagePoleOcc x y := rfl
  rw [he,map_smul]
  change W*contraction (averagePoleOcc x y) b=_
  rw [←freeDivergence_contraction x y b (chart_nonzero_puncture chart t ht)
    (chart_distinct_points chart t ht)]
  simp only [weightedFreeDivergence,←Finset.mul_sum]
  ring

/-- A concrete contraction-zero theorem once the literal coordinate
free-flux integrals have been verified. The hypothesis is an integral
of the explicitly defined free-slot divergence, not top weight. -/
theorem straightColumn_top_of_free_flux {L k : ℕ} (c : ℝ) (endpoints : Fin L→ℂ)
    (assignment : Fin (k+1)→Fin L) (chart : StraightBranchChart endpoints assignment)
    (hInt : ∀ a : Occ (L+1) (k+1), IntegrableOn
      (straightIntegrand c endpoints assignment (representative a) chart.logs chart.pairLogs)
      (orderedRayChamber assignment) (cubeMeasure (k+1)))
    (hFluxInt : ∀ (b : Occ (L+1) k) π,
      IntegrableOn (weightedFreeDivergence c endpoints assignment chart b π)
        (orderedRayChamber assignment) (cubeMeasure (k+1)))
    (hFlux : ∀ (b : Occ (L+1) k) π,
      ∫ t in orderedRayChamber assignment,
        weightedFreeDivergence c endpoints assignment chart b π t ∂(cubeMeasure (k+1))=0) :
    contraction (straightColumn c endpoints assignment chart)=0 := by
  classical
  let C := orderedRayChamber assignment
  let μ := (cubeMeasure (k+1)).restrict C
  funext b
  change (∑ i : Fin (L+1), ((b.val i:ℂ)+1)*
    ∫ t,straightIntegrand c endpoints assignment (representative (raiseOcc b i)) chart.logs chart.pairLogs t ∂μ)=0
  simp_rw [←integral_const_mul]
  rw [←integral_finset_sum _ (fun i hi=>(hInt (raiseOcc b i)).const_mul _)]
  have he : (fun t=>∑ i : Fin (L+1), ((b.val i:ℂ)+1)*
         straightIntegrand c endpoints assignment (representative (raiseOcc b i)) chart.logs chart.pairLogs t)
     =ᵐ[μ] (fun t=>((k+1).factorial:ℂ)⁻¹*∑ π,weightedFreeDivergence c endpoints assignment chart b π t) := by
    have hmem : ∀ᵐ t ∂μ, t∈C :=
      ae_restrict_mem (unitChamber_measurable _)
    filter_upwards [hmem] with t ht
    exact straightIntegrand_contraction c endpoints assignment chart b t ht
  rw [integral_congr_ae he,integral_const_mul,integral_finset_sum _ (fun π hπ=>hFluxInt b π)]
  simp_rw [hFlux]
  simp

end ActualColumn

section FreeDerivative
variable {m : ℕ}

/-- If only variable a moves, the signed pair logarithmic velocity
is exactly the sum over all the other variables. The chosen
orientation of the pair has no effect. -/
theorem pairLogVelocity_sum (y : Fin m→ℂ) (a : Fin m) (v : ℂ) :
    (∑ p ∈ innerPairs m,
      ((if p.2=a then v else 0)-(if p.1=a then v else 0))/(y p.2-y p.1)) =
      ∑ b ∈ Finset.univ.erase a,v/(y a-y b) := by
  classical
  unfold innerPairs
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  have hsplit (i j : Fin m) :
      (if i<j then ((if j=a then v else 0)-(if i=a then v else 0))/(y j-y i) else 0)=
        (if i<j ∧ j=a then v/(y j-y i) else 0)-
        (if i<j ∧ i=a then v/(y j-y i) else 0) := by
    by_cases h : i<j <;> by_cases hi : i=a <;> by_cases hj : j=a <;>
      simp [h,hi,hj,neg_div] <;> split_ifs <;> simp_all
  simp_rw [hsplit,Finset.sum_sub_distrib]
  have hleft : (∑ i : Fin m,∑ j : Fin m,if i<j ∧ j=a then v/(y j-y i) else 0)=
      ∑ i : Fin m,if i<a then v/(y a-y i) else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single a]
    · simp
    · intro j hj hne
      simp [hne]
    · simp
  have hright : (∑ i : Fin m,∑ j : Fin m,if i<j ∧ i=a then v/(y j-y i) else 0)=
      ∑ j : Fin m,if a<j then v/(y j-y a) else 0 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro i hi hne
      simp [hne]
    · simp
  rw [hleft,hright,←Finset.sum_sub_distrib]
  have hfilter : Finset.univ.filter (fun b : Fin m=>b≠a)=Finset.univ.erase a := by ext i; simp
  rw [←hfilter,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b hb
  rcases lt_trichotomy b a with h|h|h
  · simp [h,not_lt_of_ge h.le,h.ne]
  · subst b; simp
  · rw [if_neg (not_lt_of_ge h.le),if_pos h,if_pos h.ne.symm,zero_sub,←neg_sub (y a) (y b),div_neg,neg_neg]

theorem sum_other_slots {k : ℕ} (π : Equiv.Perm (Fin (k+1))) (f : Fin (k+1)→ℂ) :
    (∑ b ∈ Finset.univ.erase (π 0), f b)=∑ i : Fin k,f (π i.succ) := by
  have H := Equiv.sum_comp π f
  rw [Fin.sum_univ_succ] at H
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ (π 0))] at H
  linear_combination -H

/-- Exact fixed-chart derivative of the log sum as one variable moves,
from the literal derivatives of puncture and pair logarithms. -/
theorem periodLogSum_free_derivative {L k : ℕ}
    (chartLogs : ℝ→Fin (k+1)→Fin (L+1)→ℂ)
    (chartPairs : ℝ→(Fin (k+1)×Fin (k+1))→ℂ)
    (x : Fin (L+1)→ℂ) (y : Fin (k+1)→ℂ)
    (π : Equiv.Perm (Fin (k+1))) (a : ℝ) (v : ℂ)
    (hpunct : ∀ i j,HasDerivAt (fun t=>chartLogs t i j)
      ((if i=π 0 then v else 0)/(y i-x j)) a)
    (hpair : ∀ p ∈ innerPairs (k+1),HasDerivAt (fun t=>chartPairs t p)
      (((if p.2=π 0 then v else 0)-(if p.1=π 0 then v else 0))/(y p.2-y p.1)) a) :
    HasDerivAt (fun t=>periodLogSum (chartLogs t) (innerPairs (k+1)) (chartPairs t))
      (v*((∑ j,pole x y j (π 0))+2*∑ i : Fin k,(y (π 0)-y (π i.succ))⁻¹)) a := by
  unfold periodLogSum
  have Hd₁ := HasDerivAt.sum (u:=Finset.univ) (fun i hi=>
    HasDerivAt.sum (u:=Finset.univ) (fun j hj=>hpunct i j))
  have Hd₂ := HasDerivAt.sum (u:=innerPairs (k+1)) hpair
  have H := Hd₁.add (Hd₂.const_mul 2)
  have h1 : (∑ i : Fin (k+1),∑ j : Fin (L+1),(if i=π 0 then v else 0)/(y i-x j))=
      v*∑ j,pole x y j (π 0) := by
    rw [Finset.sum_eq_single (π 0)]
    · simp [Finset.mul_sum,pole,div_eq_mul_inv]
    · intro i hi hne
      simp [hne]
    · simp
  rw [h1,pairLogVelocity_sum,sum_other_slots π] at H
  simp only [div_eq_mul_inv,←Finset.mul_sum] at H
  convert H using 1
  ring

end FreeDerivative

end
end AVCheck.ActualPeriodContraction
