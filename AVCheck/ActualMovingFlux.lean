import AVCheck.ActualMovingChartBounds
import AVCheck.ActualMovingChart
import AVCheck.ActualBoundaryAssembly
import AVCheck.ActualCanonicalFlux

/-! The actual moving-coordinate primitive on closed cells. Admissible
internal corners retain their coherent chart value; true puncture and
collision faces have explicit zero extension. -/
namespace AVCheck.ActualMovingFlux
noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology BigOperators
open AVCheck.ActualMovingHorizontal AVCheck.ActualMovingCells AVCheck.ActualMovingContour
open AVCheck.ActualMovingChart AVCheck.ActualMovingCells.GrowthStage
open AVCheck.ActualMovingContour.ExchangeParams
open AVCheck.ActualMovingContour.ExchangeParams.GrowthStage
open AVCheck.ActualContourTransport AVCheck.ActualHorizontalTransport AVCheck.ActualPeriods
open AVCheck.ActualBoundaryAssembly AVCheck.ActualExchangeChambers
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false

section Geometry

/-- The closure of the actual unit order chamber is the closed cube
with weak versions of its order constraints. The proof uses literal
convex interpolation with one strictly ordered point. -/
theorem weak_unitChamber_mem_closure {n : ℕ} (ord : Fin n→Fin n→Prop)
    (hord : ∀ i j, ord i j→i<j) (t : Fin n→ℝ)
    (hbox : ∀ i,t i∈Icc (0:ℝ) 1) (hweak : ∀ i j,ord i j→t i≤t j) :
    t∈closure (unitChamber ord) := by
  let d (m : ℕ) : ℝ := 1/((m:ℝ)+1)
  let f (m : ℕ) (i : Fin n) : ℝ := (1-d m)*t i+d m*orderedPoint i
  have hd0 (m : ℕ) : 0<d m := by dsimp [d]; positivity
  have hd1 (m : ℕ) : d m≤1 := by
    dsimp [d]
    apply (div_le_iff₀ (by positivity : 0<(m:ℝ)+1)).mpr
    linarith
  have hd : Tendsto d atTop (𝓝 (0:ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hf : Tendsto f atTop (𝓝 t) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have H := ((tendsto_const_nhds (x:=(1:ℝ))).sub hd).mul (tendsto_const_nhds (x:=t i))
    have H' := hd.mul (tendsto_const_nhds (x:=orderedPoint i))
    simpa [f] using H.add H'
  apply mem_closure_of_tendsto hf
  apply Eventually.of_forall
  intro m
  have hdm : 0≤1-d m := by linarith [hd1 m]
  constructor
  · intro i
    change 0<(1-d m)*t i+d m*orderedPoint i ∧
      (1-d m)*t i+d m*orderedPoint i<1
    have H := orderedPoint_mem (n:=n) i
    constructor
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hdm (hbox i).1)
        (mul_pos (hd0 m) H.1)
    · calc
        _ ≤ (1-d m)*1 + d m*orderedPoint i :=
          add_le_add_right (mul_le_mul_of_nonneg_left (hbox i).2 hdm) _
        _ < (1-d m)*1 + d m*1 :=
          add_lt_add_left (mul_lt_mul_of_pos_left H.2 (hd0 m)) _
        _ = 1 := by ring
  · intro i j hij
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hweak i j hij) hdm)
      (mul_lt_mul_of_pos_left (orderedPoint_strict (hord i j hij)) (hd0 m))

variable {p : ExchangeParams} {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
variable (S : p.GrowthStage E)

def movingFaceDomain (a : Fin n→ArcLabel E) (k : cellOf S a) : Set (Fin n→ℝ) :=
  {t | (∀ i,t i∈Icc (0:ℝ) 1) ∧
    cellTranslate k t∈globalChamber (fun i=>arcPieces S (a i)) (arcOrder a)}

theorem movingFaceDomain_iff_boundaryDomain (a : Fin n→ArcLabel E) (k : cellOf S a)
    (t : Fin n→ℝ) : t∈movingFaceDomain S a k ↔ t∈cellBoundaryDomain S a k := by
  constructor
  · intro ht
    refine ⟨?_,ht.2⟩
    apply weak_unitChamber_mem_closure _ (fun i j h=>h.1) t ht.1
    intro i j h
    have H := (localOrder_eq_mixed S a k ▸ h : localOrder (arcOrder a) k i j)
    have E := ht.2.2 i j H.1
    rw [cellTranslate_apply,cellTranslate_apply,H.2] at E
    linarith
  · intro ht
    exact ⟨closure_unitChamber_unitBox _ ht.1,ht.2⟩

theorem movingFaceDomain_admissible (a : Fin n→ArcLabel E) (k : cellOf S a)
    (t : Fin n→ℝ) (h : t∈movingFaceDomain S a k) :
    admissibleCell (arcOrder a) k := by
  intro i j hij
  by_contra hh
  have H : ((k j).val:ℝ)+1≤(k i).val := by exact_mod_cast (show (k j).val+1≤(k i).val by omega)
  have ho := h.2.2 i j hij
  rw [cellTranslate_apply,cellTranslate_apply] at ho
  linarith [(h.1 i).1,(h.1 j).2]

theorem movingFaceDomain_corner_iff (a : Fin n→ArcLabel E) (k l : cellOf S a)
    (u v : Fin n→ℝ) (hu : ∀ j,u j∈Icc (0:ℝ) 1) (hv : ∀ j,v j∈Icc (0:ℝ) 1)
    (h : cellTranslate k u=cellTranslate l v) :
    u∈movingFaceDomain S a k ↔ v∈movingFaceDomain S a l := by
  constructor
  · intro H; exact ⟨hv,h ▸ H.2⟩
  · intro H; exact ⟨hu,h.symm ▸ H.2⟩

theorem movingFaceDomain_openCell (a : Fin n→ArcLabel E) (k : cellOf S a)
    (hk : admissibleCell (arcOrder a) k) (t : Fin n→ℝ)
    (ht : t∈unitChamber (mixedCellOrder (slotOf S a k))) :
    t∈movingFaceDomain S a k :=
  (movingFaceDomain_iff_boundaryDomain S a k t).mpr
    (openCell_subset_boundaryDomain S a k hk ht)

theorem moving_chart_closed_position (a : Fin n→ArcLabel E) (k : cellOf S a)
    (tau : ℝ) (t : Fin n→ℝ) (i : Fin n) (hi : t i∈Icc (0:ℝ) 1) :
    movingArcPath S (a i) tau (cellTranslate k t i)=
      S.movingPath (slotOf S a k i) tau (t i) := by
  have H : cellTranslate k t i∈Icc ((k i).val:ℝ) ((k i).val+1:ℝ) := by
    rw [cellTranslate_apply]
    exact ⟨by linarith [hi.1],by linarith [hi.2]⟩
  rw [movingArcPath_on_closed_cell S _ (k i).isLt tau H,cellTranslate_apply,add_sub_cancel_right]
  rfl

/-- A common global translated coordinate has identical physical
position for every growth parameter, hence identical time derivative
at any fixed parameter. No equality of the free tangent is required. -/
theorem moving_corner_velocity (a : Fin n→ArcLabel E) (k l : cellOf S a)
    (tau : ℝ) (u v : Fin n→ℝ) (i : Fin n)
    (hu : u i∈Icc (0:ℝ) 1) (hv : v i∈Icc (0:ℝ) 1)
    (he : cellTranslate k u i=cellTranslate l v i) :
    S.movingVelocity (slotOf S a k i) tau (u i)=S.movingVelocity (slotOf S a l i) tau (v i) := by
  have H : (fun s=>S.movingPath (slotOf S a k i) s (u i)) =
      (fun s=>S.movingPath (slotOf S a l i) s (v i)) := by
    funext s
    rw [←moving_chart_closed_position S a k s u i hu,
      ←moving_chart_closed_position S a l s v i hv,he]
  have H1 := S.movingPath_tau (slotOf S a k i) tau (u i)
  rw [H] at H1
  exact H1.unique (S.movingPath_tau (slotOf S a l i) tau (v i))

end Geometry

section Trace
variable {p : ExchangeParams} {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
variable (S : p.GrowthStage E) (a : Fin n→ArcLabel E) (k : cellOf S a)
variable (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
variable (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)

/-- Noncollision internal faces retain their genuine globally chosen
logarithms. Everywhere else the trace is identically zero, including
invalid/inactive cells and both true endpoints. -/
def movingFluxTrace (c : ℝ) (label : Fin n→StagePuncture E) (i : Fin n)
    (tau : ℝ) (t : Fin n→ℝ) : ℂ := by
  classical
  exact if t∈movingFaceDomain S a k then (chart S a k L LP).sumFlux c label i tau t else 0

theorem movingFluxTrace_on_face (c : ℝ) (label : Fin n→StagePuncture E) (i : Fin n)
    (tau : ℝ) (t : Fin n→ℝ) (h : t∈movingFaceDomain S a k) :
    movingFluxTrace S a k L LP c label i tau t=(chart S a k L LP).sumFlux c label i tau t := by
  unfold movingFluxTrace
  exact if_pos h

theorem movingFluxTrace_off_face (c : ℝ) (label : Fin n→StagePuncture E) (i : Fin n)
    (tau : ℝ) (t : Fin n→ℝ) (h : t∉movingFaceDomain S a k) :
    movingFluxTrace S a k L LP c label i tau t=0 := by
  unfold movingFluxTrace
  exact if_neg h

theorem movingFluxTrace_inadmissible (c : ℝ) (label : Fin n→StagePuncture E) (i : Fin n)
    (tau : ℝ) (t : Fin n→ℝ) (h : ¬admissibleCell (arcOrder a) k) :
    movingFluxTrace S a k L LP c label i tau t=0 :=
  movingFluxTrace_off_face S a k L LP c label i tau t
    (fun ht=>h (movingFaceDomain_admissible S a k t ht))

theorem movingFluxTrace_corner_congr (l : cellOf S a) (c : ℝ) (label : Fin n→StagePuncture E)
    (i : Fin n) (tau : ℝ) (u v : Fin n→ℝ)
    (hu : ∀ j,u j∈Icc (0:ℝ) 1) (hv : ∀ j,v j∈Icc (0:ℝ) 1)
    (he : cellTranslate k u=cellTranslate l v)
    (hother : ∀ j≠i, (k j).val=(l j).val ∧ u j=v j) :
    movingFluxTrace S a k L LP c label i tau u=movingFluxTrace S a l L LP c label i tau v := by
  have H := movingFaceDomain_corner_iff S a k l u v hu hv he
  by_cases h : u∈movingFaceDomain S a k
  · rw [movingFluxTrace_on_face S a k L LP c label i tau u h,
      movingFluxTrace_on_face S a l L LP c label i tau v (H.mp h)]
    apply MovingCell.sumFlux_corner_congr
    · rfl
    · funext j
      change S.movingPath (slotOf S a k j) tau (u j)=S.movingPath (slotOf S a l j) tau (v j)
      rw [←moving_chart_closed_position S a k tau u j (hu j),
        ←moving_chart_closed_position S a l tau v j (hv j),he]
    · change sheetLogs n (L (tau,cellTranslate k u))
        (fun q=>LP (tau,cellTranslate k u) q+(Real.pi:ℂ)*Complex.I) =
        sheetLogs n (L (tau,cellTranslate l v))
        (fun q=>LP (tau,cellTranslate l v) q+(Real.pi:ℂ)*Complex.I)
      rw [he]
    · rfl
    · exact moving_corner_velocity S a k l tau u v i (hu i) (hv i) (congrFun he i)
    · intro j hj
      obtain ⟨Hk,Hu⟩ := hother j hj
      change S.movingTangent (slotOf S a k j) tau (u j)=S.movingTangent (slotOf S a l j) tau (v j)
      simp only [slotOf,Hk,Hu]
  · rw [movingFluxTrace_off_face S a k L LP c label i tau u h,
      movingFluxTrace_off_face S a l L LP c label i tau v (fun hv=>h (H.mpr hv))]

end Trace

section RelabelTrace
open AVCheck.ActualMovingChartBounds
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {n : ℕ}

theorem relabelChart_kernel_eq (C : MovingCell n I) (e : J≃I) (c : ℝ)
    (label : Fin n→J) (tau : ℝ) (t : Fin n→ℝ) :
    (relabelChart C e).kernel c label tau t = C.kernel c (e ∘ label) tau t := by
  rw [MovingCell.kernel_eq_periodKernel,MovingCell.kernel_eq_periodKernel]
  unfold periodKernel
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  unfold punctureKernel
  congr 1
  exact e.prod_comp (fun j=>Complex.exp ((c:ℂ)*C.logs tau t i j))

theorem relabelChart_sumFlux_eq (C : MovingCell n I) (e : J≃I)
    (c : ℝ) (label : Fin n→J) (i : Fin n) (tau : ℝ) (t : Fin n→ℝ) :
    (relabelChart C e).sumFlux c label i tau t=C.sumFlux c (e ∘ label) i tau t := by
  unfold MovingCell.sumFlux
  apply Finset.sum_congr rfl
  intro σ hσ
  unfold MovingCell.flux
  rw [relabelChart_kernel_eq]
  rfl

variable {p : ExchangeParams} {E : Type*} [Fintype E] [DecidableEq E] {d : ℕ}
variable (S : p.GrowthStage E) (e : Fin d ≃ StagePuncture E)
variable (a : Fin n→ArcLabel E) (k : cellOf S a)
variable (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
variable (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)

def finMovingFluxTrace (c : ℝ) (label : Fin n→Fin d) (i : Fin n) (tau : ℝ) (t : Fin n→ℝ) : ℂ :=
  movingFluxTrace S a k L LP c (e ∘ label) i tau t

theorem finMovingFluxTrace_on_face (c : ℝ) (label : Fin n→Fin d) (i : Fin n) (tau : ℝ)
    (t : Fin n→ℝ) (h : t∈movingFaceDomain S a k) :
    finMovingFluxTrace S e a k L LP c label i tau t =
      (finChart S e a k L LP).sumFlux c label i tau t := by
  unfold finMovingFluxTrace finChart
  rw [movingFluxTrace_on_face S a k L LP c _ i tau t h,relabelChart_sumFlux_eq]

theorem finMovingFluxTrace_off_face (c : ℝ) (label : Fin n→Fin d) (i : Fin n) (tau : ℝ)
    (t : Fin n→ℝ) (h : t∉movingFaceDomain S a k) :
    finMovingFluxTrace S e a k L LP c label i tau t=0 :=
  movingFluxTrace_off_face S a k L LP c _ i tau t h

theorem finMovingFluxTrace_corner_congr (l : cellOf S a) (c : ℝ) (label : Fin n→Fin d)
    (i : Fin n) (tau : ℝ) (u v : Fin n→ℝ)
    (hu : ∀ j,u j∈Icc (0:ℝ) 1) (hv : ∀ j,v j∈Icc (0:ℝ) 1)
    (he : cellTranslate k u=cellTranslate l v)
    (hother : ∀ j≠i, (k j).val=(l j).val ∧ u j=v j) :
    finMovingFluxTrace S e a k L LP c label i tau u=finMovingFluxTrace S e a l L LP c label i tau v :=
  movingFluxTrace_corner_congr S a k L LP l c (e ∘ label) i tau u v hu hv he hother

end RelabelTrace


section SingularGeometry
open AVCheck.ActualMovingChartBounds

def weakUnitChamber {n : ℕ} (ord : Fin n→Fin n→Prop) : Set (Fin n→ℝ) :=
  {t | (∀ i,t i∈Icc (0:ℝ) 1) ∧ ∀ i j,ord i j→t i≤t j}

theorem closure_unitChamber_subset_weak {n : ℕ} (ord : Fin n→Fin n→Prop) :
    closure (unitChamber ord) ⊆ weakUnitChamber ord := by
  apply closure_minimal
  · intro t ht
    exact ⟨fun i=>⟨(ht.1 i).1.le,(ht.1 i).2.le⟩,fun i j h=>(ht.2 i j h).le⟩
  · classical
    have E : weakUnitChamber ord=
      (⋂ i : Fin n, (fun t : Fin n→ℝ=>t i) ⁻¹' Icc (0:ℝ) 1) ∩
      ⋂ i : Fin n,⋂ j : Fin n,if ord i j then {t : Fin n→ℝ | t i≤t j} else univ := by
      ext t
      simp only [weakUnitChamber,mem_setOf_eq,mem_inter_iff,mem_iInter,mem_preimage]
      constructor
      · rintro ⟨h,h'⟩
        exact ⟨h,fun i j=>by split <;> simp_all⟩
      · rintro ⟨h,h'⟩
        exact ⟨h,fun i j hij=>by simpa [hij] using h' i j⟩
    rw [E]
    apply IsClosed.inter
    · exact isClosed_iInter fun i=>isClosed_Icc.preimage (continuous_apply i)
    · apply isClosed_iInter; intro i
      apply isClosed_iInter; intro j
      split
      · exact isClosed_le (continuous_apply i) (continuous_apply j)
      · exact isClosed_univ

theorem globalChamber_open {n : ℕ} (M : Fin n→ℕ) (ord : Fin n→Fin n→Prop) :
    IsOpen (globalChamber M ord) := by
  classical
  have E : globalChamber M ord=
    (⋂ i : Fin n,(fun t : Fin n→ℝ=>t i) ⁻¹' Ioo (0:ℝ) (M i:ℝ)) ∩
    (⋂ i : Fin n,⋂ j : Fin n,if ord i j then {t : Fin n→ℝ | t i<t j} else univ) := by
    ext t
    simp only [globalChamber,mem_setOf_eq,mem_inter_iff,mem_iInter,mem_preimage]
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨h,fun i j=>by split <;> simp_all⟩
    · rintro ⟨h,h'⟩
      exact ⟨h,fun i j hij=>by simpa [hij] using h' i j⟩
  rw [E]
  apply IsOpen.inter
  · exact isOpen_iInter_of_finite fun i=>isOpen_Ioo.preimage (continuous_apply i)
  · apply isOpen_iInter_of_finite; intro i
    apply isOpen_iInter_of_finite; intro j
    split
    · exact isOpen_lt (continuous_apply i) (continuous_apply j)
    · exact isOpen_univ

variable {p : ExchangeParams} {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
variable (S : p.GrowthStage E) (e : Fin d≃StagePuncture E)
variable (a : Fin n→ArcLabel E) (k : cellOf S a)
variable (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
variable (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)

def cellDistance (tau : ℝ) (t : Fin n→ℝ) (f : CellFactor (Fin d) n) : ℂ :=
  let C := finChart S e a k L LP
  factorDistance (punctureDiff n (C.x tau) (C.values tau t))
    (pairDiff n (C.values tau t)) f

theorem cellDistance_continuous (tau : ℝ) (f : CellFactor (Fin d) n) :
    Continuous (fun t=>cellDistance S e a k L LP tau t f) := by
  have h (i : Fin n) : Continuous (fun t : Fin n→ℝ=>S.movingPath (slotOf S a k i) tau (t i)) :=
    (movingPath_joint_continuous S (slotOf S a k i)).comp
      (continuous_const.prodMk (continuous_apply i))
  rcases f with ⟨i,j⟩|q
  · exact (h i).sub continuous_const
  · exact (h q.val.2).sub (h q.val.1)

theorem closedBox_translate_bounds (t : Fin n→ℝ) (hbox : ∀ i,t i∈Icc (0:ℝ) 1) :
    ∀ i,cellTranslate k t i∈Icc (0:ℝ) (arcPieces S (a i):ℝ) := by
  intro i
  rw [cellTranslate_apply]
  have H : ((k i).val:ℝ)+1≤arcPieces S (a i) := by exact_mod_cast (k i).isLt
  exact ⟨by linarith [(hbox i).1,show 0≤((k i).val:ℝ) by positivity],by linarith [(hbox i).2]⟩

theorem closedCell_globalWeak (hk : admissibleCell (arcOrder a) k) (t : Fin n→ℝ)
    (ht : t∈weakUnitChamber (mixedCellOrder (slotOf S a k))) :
    ∀ i j,arcOrder a i j→cellTranslate k t i≤cellTranslate k t j := by
  intro i j hij
  rcases lt_or_eq_of_le (hk i j hij) with h|h
  · have H : ((k i).val:ℝ)+1≤(k j).val := by exact_mod_cast Nat.succ_le_of_lt h
    rw [cellTranslate_apply,cellTranslate_apply]
    linarith [(ht.1 i).2,(ht.1 j).1]
  · have H := ht.2 i j ((localOrder_eq_mixed S a k) ▸ (show localOrder (arcOrder a) k i j from ⟨hij,h⟩))
    rw [cellTranslate_apply,cellTranslate_apply,h]
    linarith

theorem actualArc_start (b : ArcLabel E) (tau : ℝ) (htau : tau∈Ioc (0:ℝ) 1) :
    movingArcPath S b tau 0=S.movingPuncture (Sum.inl false) tau := by
  rw [movingArcPath_stageAtTime S b tau 0 htau,←puncture_stageAtTime S (Sum.inl false) tau htau]
  cases b with
  | none => rw [arcPath_none_zero]; rfl
  | some o =>
    rw [arcPath_straight _ _ (by norm_num : (0:ℝ)∈Icc 0 1)]
    simp [ray,puncture]

def terminalPuncture (b : ArcLabel E) : StagePuncture E :=
  match b with
  | none => Sum.inl true
  | some o => Sum.inr o

theorem actualArc_end (b : ArcLabel E) (tau : ℝ) (htau : tau∈Ioc (0:ℝ) 1) :
    movingArcPath S b tau (arcPieces S b:ℝ)=S.movingPuncture (terminalPuncture b) tau := by
  rw [movingArcPath_stageAtTime S b tau _ htau,←puncture_stageAtTime S _ tau htau,
    ←arcPieces_stageAtTime S b tau htau]
  have H := puncture_endpoint (stageAtTime S tau htau) (terminalPuncture b) (by cases b <;> simp [terminalPuncture])
  cases b <;> simpa [terminalPuncture,endpointArc] using H.symm

/-- If the translated closed admissible cell loses a strict global
condition, some genuine physical distance is zero: either a true
endpoint puncture or a collision of two points on one complete arc. -/
theorem closedCell_off_face_zeroDistance (hk : admissibleCell (arcOrder a) k)
    (tau : ℝ) (htau : tau∈Ioc (0:ℝ) 1) (t : Fin n→ℝ)
    (ht : t∈weakUnitChamber (mixedCellOrder (slotOf S a k)))
    (hoff : t∉movingFaceDomain S a k) :
    ∃ f : CellFactor (Fin d) n,cellDistance S e a k L LP tau t f=0 := by
  have hb := closedBox_translate_bounds S a k t ht.1
  have hw := closedCell_globalWeak S a k hk t ht
  by_cases h : ∀ i,cellTranslate k t i∈Ioo (0:ℝ) (arcPieces S (a i):ℝ)
  · have hc : ¬ ∀ i j,arcOrder a i j→cellTranslate k t i<cellTranslate k t j :=
      fun H=>hoff ⟨ht.1,h,H⟩
    push_neg at hc
    obtain ⟨i,j,hij,hle⟩ := hc
    have he : cellTranslate k t i=cellTranslate k t j := le_antisymm (hw i j hij) hle
    refine ⟨Sum.inr ⟨(i,j),by simp [orderedPairs,hij.1]⟩,?_⟩
    change S.movingPath (slotOf S a k j) tau (t j) -
      S.movingPath (slotOf S a k i) tau (t i)=0
    rw [←moving_chart_closed_position S a k tau t j (ht.1 j),
      ←moving_chart_closed_position S a k tau t i (ht.1 i),hij.2,he,sub_self]
  · push_neg at h
    obtain ⟨i,hi⟩ := h
    have he : cellTranslate k t i=0 ∨ cellTranslate k t i=(arcPieces S (a i):ℝ) := by
      have H := hb i
      by_contra! hn
      exact hi ⟨lt_of_le_of_ne H.1 hn.1.symm,lt_of_le_of_ne H.2 hn.2⟩
    rcases he with h0|h1
    · refine ⟨Sum.inl (i,e.symm (Sum.inl false)),?_⟩
      change S.movingPath (slotOf S a k i) tau (t i)-S.movingPuncture (e (e.symm (Sum.inl false))) tau=0
      rw [Equiv.apply_symm_apply,←moving_chart_closed_position S a k tau t i (ht.1 i),
        h0,actualArc_start S _ tau htau,sub_self]
    · refine ⟨Sum.inl (i,e.symm (terminalPuncture (a i))),?_⟩
      change S.movingPath (slotOf S a k i) tau (t i)-
        S.movingPuncture (e (e.symm (terminalPuncture (a i)))) tau=0
      rw [Equiv.apply_symm_apply,←moving_chart_closed_position S a k tau t i (ht.1 i),
        h1,actualArc_end S _ tau htau,sub_self]

end SingularGeometry


section ClosedFaceBounds
open AVCheck.ActualMovingChartBounds
variable {p : ExchangeParams} {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
variable (S : p.GrowthStage E) (e : Fin d≃StagePuncture E)
variable (a : Fin n→ArcLabel E) (k : cellOf S a)
variable (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
variable (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)

structure GlobalLogSource : Prop where
  punctureContinuous : ∀ i j,ContinuousOn (fun z=>L z i j) (timeDomain S a)
  pairContinuous : ∀ q∈orderedPairs n,ContinuousOn (fun z=>LP z q) (timeDomain S a)
  punctureExp : ∀ z∈timeDomain S a,∀ i j,
    Complex.exp (L z i j)=movingGlobalPunctureDistance S a z i j
  pairExp : ∀ z∈timeDomain S a,∀ q∈orderedPairs n,
    Complex.exp (LP z q)=movingGlobalPairDistance S a z q

theorem finChart_face_punctureExp (src : GlobalLogSource S a L LP)
    (tau : ℝ) (htau : tau∈Ioc (0:ℝ) 1) (t : Fin n→ℝ) (ht : t∈movingFaceDomain S a k)
    (i : Fin n) (j : Fin d) :
    Complex.exp ((finChart S e a k L LP).logs tau t i j)=
    punctureDiff n ((finChart S e a k L LP).x tau) ((finChart S e a k L LP).values tau t) i j := by
  change Complex.exp (L (tau,cellTranslate k t) i (e j))=
    S.movingPath (slotOf S a k i) tau (t i)-S.movingPuncture (e j) tau
  rw [src.punctureExp _ ⟨htau,ht.2⟩]
  unfold movingGlobalPunctureDistance
  rw [moving_chart_closed_position S a k tau t i (ht.1 i)]

theorem finChart_face_pairExp (src : GlobalLogSource S a L LP)
    (tau : ℝ) (htau : tau∈Ioc (0:ℝ) 1) (t : Fin n→ℝ) (ht : t∈movingFaceDomain S a k)
    (q : Fin n×Fin n) (hq : q∈orderedPairs n) :
    Complex.exp ((finChart S e a k L LP).pairLogs tau t q)=
    pairDiff n ((finChart S e a k L LP).values tau t) q := by
  change Complex.exp (LP (tau,cellTranslate k t) q+(Real.pi:ℂ)*Complex.I)=
    S.movingPath (slotOf S a k q.2) tau (t q.2)-S.movingPath (slotOf S a k q.1) tau (t q.1)
  rw [Complex.exp_add,src.pairExp _ ⟨htau,ht.2⟩ q hq,Complex.exp_pi_mul_I]
  unfold movingGlobalPairDistance
  rw [moving_chart_closed_position S a k tau t q.1 (ht.1 q.1),
    moving_chart_closed_position S a k tau t q.2 (ht.1 q.2)]
  ring

theorem finChart_face_factorExp (src : GlobalLogSource S a L LP)
    (tau : ℝ) (htau : tau∈Ioc (0:ℝ) 1) (t : Fin n→ℝ) (ht : t∈movingFaceDomain S a k)
    (f : CellFactor (Fin d) n) :
    Complex.exp (factorDistance ((finChart S e a k L LP).logs tau t)
      ((finChart S e a k L LP).pairLogs tau t) f)=cellDistance S e a k L LP tau t f := by
  rcases f with ⟨i,j⟩|q
  · exact finChart_face_punctureExp S e a k L LP src tau htau t ht i j
  · exact finChart_face_pairExp S e a k L LP src tau htau t ht q.val q.property

theorem finChart_face_kernel_product (src : GlobalLogSource S a L LP) (c : ℝ)
    (label : Fin n→Fin d) (tau : ℝ) (htau : tau∈Ioc (0:ℝ) 1)
    (t : Fin n→ℝ) (ht : t∈movingFaceDomain S a k) :
    (finChart S e a k L LP).kernel c label tau t =
      ∏ f : CellFactor (Fin d) n,Complex.exp ((factorExponent label c f:ℂ)*
        factorDistance ((finChart S e a k L LP).logs tau t)
          ((finChart S e a k L LP).pairLogs tau t) f) := by
  rw [MovingCell.kernel_eq_periodKernel,periodKernel_as_factor_exp_product]
  exact finChart_face_punctureExp S e a k L LP src tau htau t ht

theorem finChart_face_each_bound (src : GlobalLogSource S a L LP)
    (c B V : ℝ) (hc : 2<c) (hB : 1≤B) (bounds : StageUpperBounds S B V)
    (label : Fin n→Fin d) (tau : ℝ) (htau : tau∈Ioc (0:ℝ) 1)
    (t : Fin n→ℝ) (ht : t∈movingFaceDomain S a k) (f : CellFactor (Fin d) n) :
    let F := Complex.exp ((factorExponent label c f:ℂ)*
      factorDistance ((finChart S e a k L LP).logs tau t)
        ((finChart S e a k L LP).pairLogs tau t) f)
    ‖F‖≤B^(2*c) ∧ ‖F/cellDistance S e a k L LP tau t f‖≤B^(2*c) :=
  branch_factor_bounds hc (factorExponent_gt_one label hc f)
    (factorExponent_le_double label c hc f) hB (finChart_face_factorExp S e a k L LP src tau htau t ht f)
    ((bounds.finChart_bounds S e a k L LP tau ⟨htau.1.le,htau.2⟩ t ht.1).dist f)

theorem finChart_face_kernel_div_bound (src : GlobalLogSource S a L LP)
    (c B V : ℝ) (hc : 2<c) (hB : 1≤B) (bounds : StageUpperBounds S B V)
    (label : Fin n→Fin d) (tau : ℝ) (htau : tau∈Ioc (0:ℝ) 1)
    (t : Fin n→ℝ) (ht : t∈movingFaceDomain S a k) (f : CellFactor (Fin d) n) :
    ‖(finChart S e a k L LP).kernel c label tau t /
      cellDistance S e a k L LP tau t f‖≤cellKernelBound n (Fin d) c B := by
  let F := fun f : CellFactor (Fin d) n=>Complex.exp ((factorExponent label c f:ℂ)*
    factorDistance ((finChart S e a k L LP).logs tau t)
      ((finChart S e a k L LP).pairLogs tau t) f)
  rw [finChart_face_kernel_product S e a k L LP src c label tau htau t ht]
  change ‖(∏ j,F j)/cellDistance S e a k L LP tau t f‖≤_
  rw [←Finset.prod_erase_mul Finset.univ F (Finset.mem_univ f),mul_div_assoc,norm_mul,norm_prod]
  calc
    _ ≤ (∏ j ∈ Finset.univ.erase f,B^(2*c))*B^(2*c) := by
      apply mul_le_mul
      · apply Finset.prod_le_prod (fun _ _=>norm_nonneg _)
        intro j hj
        exact (finChart_face_each_bound S e a k L LP src c B V hc hB bounds label tau htau t ht j).1
      · exact (finChart_face_each_bound S e a k L LP src c B V hc hB bounds label tau htau t ht f).2
      · exact norm_nonneg _
      · exact Finset.prod_nonneg (fun _ _=>Real.rpow_nonneg (by linarith : 0≤B) _)
    _ = _ := by
      rw [Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ f)]
      simp [cellKernelBound]

theorem finChart_face_kernel_linear_bound (src : GlobalLogSource S a L LP)
    (c B V : ℝ) (hc : 2<c) (hB : 1≤B) (bounds : StageUpperBounds S B V)
    (label : Fin n→Fin d) (tau : ℝ) (htau : tau∈Ioc (0:ℝ) 1)
    (t : Fin n→ℝ) (ht : t∈movingFaceDomain S a k) (f : CellFactor (Fin d) n) :
    ‖(finChart S e a k L LP).kernel c label tau t‖ ≤
      cellKernelBound n (Fin d) c B*‖cellDistance S e a k L LP tau t f‖ := by
  have H := finChart_face_kernel_div_bound S e a k L LP src c B V hc hB bounds label tau htau t ht f
  have hne : cellDistance S e a k L LP tau t f≠0 :=
    finChart_face_factorExp S e a k L LP src tau htau t ht f ▸ Complex.exp_ne_zero _
  rw [norm_div] at H
  exact (div_le_iff₀ (norm_pos_iff.mpr hne)).mp H

def traceScale (c B V : ℝ) (i : Fin n) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin n)):ℝ)*cellKernelBound n (Fin d) c B *
    (2*V) * ∏ j ∈ Finset.univ.erase i,V

theorem traceScale_nonneg (c B V : ℝ) (hB : 1≤B) (hV : 0≤V) (i : Fin n) :
    0≤traceScale (d:=d) c B V i := by
  unfold traceScale cellKernelBound
  positivity

/-- Global linear vanishing estimate for the explicitly extended
primitive. It holds on true puncture and collision boundaries as well
as regular shared faces (where the global logarithms are valid). -/
theorem finMovingFluxTrace_linear_bound (src : GlobalLogSource S a L LP)
    (c B V : ℝ) (hc : 2<c) (hB : 1≤B) (hV : 0≤V) (bounds : StageUpperBounds S B V)
    (label : Fin n→Fin d) (i : Fin n) (tau : ℝ) (htau : tau∈Ioc (0:ℝ) 1)
    (t : Fin n→ℝ) (f : CellFactor (Fin d) n) :
    ‖finMovingFluxTrace S e a k L LP c label i tau t‖ ≤
      traceScale (d:=d) c B V i * ‖cellDistance S e a k L LP tau t f‖ := by
  by_cases ht : t∈movingFaceDomain S a k
  · rw [finMovingFluxTrace_on_face S e a k L LP c label i tau t ht]
    let C := finChart S e a k L LP
    let M := cellKernelBound n (Fin d) c B
    let Q := ∏ j ∈ Finset.univ.erase i,V
    have hb := bounds.finChart_bounds S e a k L LP tau ⟨htau.1.le,htau.2⟩ t ht.1
    have hf (l : Fin n→Fin d) : ‖C.flux c l i tau t‖≤
        M*‖cellDistance S e a k L LP tau t f‖*(2*V)*Q := by
      have hrel : ‖C.vel i tau (t i)-C.xVel tau (l i)‖≤2*V :=
        (norm_sub_le _ _).trans (by linarith [hb.vel i,hb.xVel (l i)])
      have hprod : ‖∏ j ∈ Finset.univ.erase i,C.tan j tau (t j)‖≤Q := by
        rw [norm_prod]
        exact Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun j _=>hb.tan j)
      have hK := finChart_face_kernel_linear_bound S e a k L LP src c B V hc hB bounds l tau htau t ht f
      unfold MovingCell.flux
      rw [norm_mul,norm_mul]
      have hM : 0≤M := by unfold M cellKernelBound; positivity
      exact mul_le_mul (mul_le_mul hK hrel (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))) hprod
        (norm_nonneg _) (mul_nonneg (mul_nonneg hM (norm_nonneg _)) (by linarith))
    unfold MovingCell.sumFlux
    calc
      _ ≤ ∑ σ : Equiv.Perm (Fin n),‖C.flux c (label ∘ σ) i tau t‖ := norm_sum_le _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin n),M*‖cellDistance S e a k L LP tau t f‖*(2*V)*Q :=
        Finset.sum_le_sum (fun σ _=>hf (label ∘ σ))
      _ = _ := by simp [traceScale,M,Q,nsmul_eq_mul]; ring
  · rw [finMovingFluxTrace_off_face S e a k L LP c label i tau t ht,norm_zero]
    exact mul_nonneg (traceScale_nonneg c B V hB hV i) (norm_nonneg _)

theorem finMovingFluxTrace_eq_zero_of_distance_zero (src : GlobalLogSource S a L LP)
    (c : ℝ) (label : Fin n→Fin d) (i : Fin n) (tau : ℝ) (htau : tau∈Ioc (0:ℝ) 1)
    (t : Fin n→ℝ) (f : CellFactor (Fin d) n) (hzero : cellDistance S e a k L LP tau t f=0) :
    finMovingFluxTrace S e a k L LP c label i tau t=0 := by
  apply finMovingFluxTrace_off_face S e a k L LP c label i tau t
  intro h
  exact Complex.exp_ne_zero _ ((finChart_face_factorExp S e a k L LP src tau htau t h f).trans hzero)

theorem finMovingFluxTrace_continuousAt_of_distance_zero (src : GlobalLogSource S a L LP)
    (c B V : ℝ) (hc : 2<c) (hB : 1≤B) (hV : 0≤V) (bounds : StageUpperBounds S B V)
    (label : Fin n→Fin d) (i : Fin n) (tau : ℝ) (htau : tau∈Ioc (0:ℝ) 1)
    (t : Fin n→ℝ) (f : CellFactor (Fin d) n) (hzero : cellDistance S e a k L LP tau t f=0) :
    ContinuousAt (finMovingFluxTrace S e a k L LP c label i tau) t := by
  change Tendsto _ (𝓝 t) (𝓝 _)
  rw [finMovingFluxTrace_eq_zero_of_distance_zero S e a k L LP src c label i tau htau t f hzero]
  have H : Tendsto (fun u=>cellDistance S e a k L LP tau u f) (𝓝 t) (𝓝 0) := by
    rw [←hzero]
    exact (cellDistance_continuous S e a k L LP tau f).continuousAt
  apply squeeze_zero_norm (a:=fun u=>traceScale (d:=d) c B V i*‖cellDistance S e a k L LP tau u f‖)
  · exact fun u=>finMovingFluxTrace_linear_bound S e a k L LP src c B V hc hB hV bounds label i tau htau u f
  · simpa using (tendsto_const_nhds (x:=traceScale (d:=d) c B V i)).mul H.norm

end ClosedFaceBounds


section ActualContinuity
open AVCheck.ActualMovingChartBounds TypeAAV.ActualRadial TypeAAV.Radial
variable {p : ExchangeParams} {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
variable (S : p.GrowthStage E) (e : Fin d≃StagePuncture E)
variable (a : Fin n→ArcLabel E) (k : cellOf S a)
variable (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
variable (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)

/-- At each noncollision face the extended trace is relatively
continuous: the global strict chamber is open and the coordinate
box stays closed. At collision or true endpoint faces the linear
vanishing estimate proves even ambient continuity at that point. -/
theorem finMovingFluxTrace_continuousOn_weakCell (src : GlobalLogSource S a L LP)
    (c : ℝ) (hc : 2<c)
    (label : Fin n→Fin d) (i : Fin n) (tau : ℝ) (htau : tau∈Ioc (0:ℝ) 1) :
    ContinuousOn (finMovingFluxTrace S e a k L LP c label i tau)
      (weakUnitChamber (mixedCellOrder (slotOf S a k))) := by
  classical
  let W := weakUnitChamber (mixedCellOrder (slotOf S a k))
  by_cases hk : admissibleCell (arcOrder a) k
  · intro t ht
    by_cases hface : t∈movingFaceDomain S a k
    · let G := cellTranslate k ⁻¹' globalChamber (fun j=>arcPieces S (a j)) (arcOrder a)
      have hG : G∈𝓝 t :=
        ((globalChamber_open _ _).preimage (cellTranslate_continuous k)).mem_nhds hface.2
      have hdom : movingFaceDomain S a k∈𝓝[W] t := by
        have H : W∩G∈𝓝[W] t := inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hG)
        apply Filter.mem_of_superset H
        intro u hu
        exact ⟨hu.1.1,hu.2⟩
      have hset : movingFaceDomain S a k=cellBoundaryDomain S a k :=
        Set.ext (movingFaceDomain_iff_boundaryDomain S a k)
      have Hcont := (finChart_continuity S e a k hk L LP src.punctureContinuous src.pairContinuous
        src.punctureExp src.pairExp tau htau c label).2.2 i
      rw [←hset] at Hcont
      have HC := (Hcont t hface).mono_of_mem_nhdsWithin hdom
      apply HC.congr_of_eventuallyEq
      · filter_upwards [hdom] with u hu
        exact finMovingFluxTrace_on_face S e a k L LP c label i tau u hu
      · exact finMovingFluxTrace_on_face S e a k L LP c label i tau t hface
    · obtain ⟨f,hf⟩ := closedCell_off_face_zeroDistance S e a k L LP hk tau htau t ht hface
      obtain ⟨B,V,hB,hV,bounds⟩ := actual_stage_upper_bounds S
      exact (finMovingFluxTrace_continuousAt_of_distance_zero S e a k L LP src c B V hc hB hV
        bounds label i tau htau t f hf).continuousWithinAt
  · have H : finMovingFluxTrace S e a k L LP c label i tau=(fun _=>(0:ℂ)) := by
      funext t
      exact movingFluxTrace_inadmissible S a k L LP c (e ∘ label) i tau t hk
    rw [H]
    exact continuousOn_const

end ActualContinuity


section FiberContinuity
local instance {E : Type*} [DecidableEq E] {m : ℕ} (slots : Fin m→Slot E) (i j : Fin m) :
    Decidable (mixedCellOrder slots i j) := inferInstanceAs (Decidable (i<j ∧ slots i=slots j))
open AVCheck.ActualMovingChartBounds AVCheck.ActualCanonicalFlux

theorem fiber_update_weak {n : ℕ} (ord : Fin n→Fin n→Prop)
    [∀ i j,Decidable (ord i j)] (i : Fin n) (t : Fin n→ℝ)
    (hv : otherValid ord i t) (u : ℝ)
    (hu : u∈Icc (lowerEndpoint ord i t) (upperEndpoint ord i t)) :
    Function.update t i u∈weakUnitChamber ord := by
  have h0 : 0≤lowerEndpoint ord i t := Finset.le_max' _ _ (by simp [lowerEndpoints])
  have h1 : upperEndpoint ord i t≤1 := Finset.min'_le _ _ (by simp [upperEndpoints])
  have hlo (j : Fin n) (hj : j≠i) (h : ord j i) : t j≤lowerEndpoint ord i t := by
    apply Finset.le_max'
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hj,h⟩,rfl⟩)
  have hhi (j : Fin n) (hj : j≠i) (h : ord i j) : upperEndpoint ord i t≤t j := by
    apply Finset.min'_le
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hj,h⟩,rfl⟩)
  constructor
  · intro j
    by_cases h : j=i
    · subst j
      rw [Function.update_self]
      exact ⟨h0.trans hu.1,hu.2.trans h1⟩
    · rw [Function.update_of_ne h]
      exact ⟨(hv.1 j h).1.le,(hv.1 j h).2.le⟩
  · intro a b hab
    by_cases ha : a=i
    · subst a
      by_cases hb : b=i
      · subst b; rfl
      · rw [Function.update_self,Function.update_of_ne hb]
        exact hu.2.trans (hhi b hb hab)
    · by_cases hb : b=i
      · subst b
        rw [Function.update_self,Function.update_of_ne ha]
        exact (hlo a ha hab).trans hu.1
      · rw [Function.update_of_ne ha,Function.update_of_ne hb]
        exact (hv.2 a b ha hb hab).le

theorem insertNthLine_continuous {n : ℕ} (i : Fin (n+1)) (v : Fin n→ℝ) :
    Continuous (fun u : ℝ=>i.insertNth (α:=fun _=>ℝ) u v) := by
  have H : (fun u : ℝ=>i.insertNth (α:=fun _=>ℝ) u v) =
      fun u=>Function.update (i.insertNth (α:=fun _=>ℝ) (0:ℝ) v) i u :=
    funext fun u=>insertNth_update i u v
  rw [H]
  exact updateLine_continuous _ _

variable {p : ExchangeParams} {E : Type*} [Fintype E] [DecidableEq E] {n d : ℕ}
variable (S : p.GrowthStage E) (e : Fin d≃StagePuncture E)
variable (a : Fin (n+1)→ArcLabel E) (k : cellOf S a)
variable (L : (ℝ×(Fin (n+1)→ℝ))→Fin (n+1)→StagePuncture E→ℂ)
variable (LP : (ℝ×(Fin (n+1)→ℝ))→(Fin (n+1)×Fin (n+1))→ℂ)

theorem finMovingFluxTrace_fiber_continuity (src : GlobalLogSource S a L LP)
    (c : ℝ) (hc : 2<c) (label : Fin (n+1)→Fin d) (i : Fin (n+1))
    (tau : ℝ) (htau : tau∈Ioc (0:ℝ) 1) (v : Fin n→ℝ)
    (hv : otherValid (mixedCellOrder (slotOf S a k)) i
      (i.insertNth (α:=fun _=>ℝ) (0:ℝ) v)) :
    let lo := lowerEndpoint (mixedCellOrder (slotOf S a k)) i (i.insertNth (α:=fun _=>ℝ) (0:ℝ) v)
    let hi := upperEndpoint (mixedCellOrder (slotOf S a k)) i (i.insertNth (α:=fun _=>ℝ) (0:ℝ) v)
    ContinuousOn (fun u=>finMovingFluxTrace S e a k L LP c label i tau (i.insertNth (α:=fun _=>ℝ) u v))
      (Icc lo hi) := by
  intro lo hi
  exact (finMovingFluxTrace_continuousOn_weakCell S e a k L LP src c hc label i tau htau).comp
    (insertNthLine_continuous i v).continuousOn (fun u hu=>by
      rw [insertNth_update]
      exact fiber_update_weak _ i _ hv u hu)

theorem finChart_sumFluxD_integrable_cell (src : GlobalLogSource S a L LP)
    (hk : admissibleCell (arcOrder a) k) (c : ℝ) (hc : 2<c)
    (label : Fin (n+1)→Fin d) (i : Fin (n+1)) (tau : ℝ) (htau : tau∈Ioo (0:ℝ) 1) :
    IntegrableOn ((finChart S e a k L LP).sumFluxD c label i tau)
      (unitChamber (mixedCellOrder (slotOf S a k))) (cubeMeasure (n+1)) := by
  let C := finChart S e a k L LP
  let U := unitChamber (mixedCellOrder (slotOf S a k))
  have hcont := (finChart_continuity S e a k hk L LP src.punctureContinuous src.pairContinuous
    src.punctureExp src.pairExp tau ⟨htau.1,htau.2.le⟩ c label).2.1 i
  obtain ⟨B,V,hB,hV,bounds⟩ := actual_stage_upper_bounds S
  haveI : IsFiniteMeasure (cubeMeasure (n+1)) := by unfold cubeMeasure; infer_instance
  apply (integrable_const (μ:=(cubeMeasure (n+1)).restrict U)
    ((Fintype.card (Equiv.Perm (Fin (n+1))):ℝ)*fluxDBound (n+1) (Fin d) c B V i)).mono'
  · exact hcont.aestronglyMeasurable (unitChamber_measurable _)
  · filter_upwards [ae_restrict_mem (μ:=cubeMeasure (n+1)) (unitChamber_measurable
      (mixedCellOrder (slotOf S a k)))] with t ht
    have hreg := finChart_regular S e a k hk L LP src.punctureContinuous src.pairContinuous
      src.punctureExp src.pairExp tau htau t ht
    exact C.sumFluxD_norm_bound c B V hc hB hV label i tau t hreg
      (bounds.finChart_bounds S e a k L LP tau ⟨htau.1.le,htau.2.le⟩ t
        (fun j=>⟨(ht.1 j).1.le,(ht.1 j).2.le⟩))

theorem finChart_sumFluxD_integrable_fiber (src : GlobalLogSource S a L LP)
    (hk : admissibleCell (arcOrder a) k) (c : ℝ) (hc : 2<c)
    (label : Fin (n+1)→Fin d) (i : Fin (n+1)) (tau : ℝ) (htau : tau∈Ioo (0:ℝ) 1)
    (v : Fin n→ℝ) (hv : otherValid (mixedCellOrder (slotOf S a k)) i
      (i.insertNth (α:=fun _=>ℝ) (0:ℝ) v)) :
    let lo := lowerEndpoint (mixedCellOrder (slotOf S a k)) i (i.insertNth (α:=fun _=>ℝ) (0:ℝ) v)
    let hi := upperEndpoint (mixedCellOrder (slotOf S a k)) i (i.insertNth (α:=fun _=>ℝ) (0:ℝ) v)
    IntegrableOn (fun u=>(finChart S e a k L LP).sumFluxD c label i tau (i.insertNth (α:=fun _=>ℝ) u v))
      (Ioo lo hi) := by
  intro lo hi
  let C := finChart S e a k L LP
  let U := unitChamber (mixedCellOrder (slotOf S a k))
  let ord := mixedCellOrder (slotOf S a k)
  have hirr : ¬ord i i := by simp [ord,mixedCellOrder]
  have hmem (u : ℝ) (hu : u∈Ioo lo hi) : i.insertNth (α:=fun _=>ℝ) u v∈U := by
    rw [insertNth_update]
    exact (chamber_fiber_iff ord i _ hirr u).mpr ⟨hv,hu⟩
  have Hcont := (finChart_continuity S e a k hk L LP src.punctureContinuous src.pairContinuous
    src.punctureExp src.pairExp tau ⟨htau.1,htau.2.le⟩ c label).2.1 i
  have HD : ContinuousOn (fun u=>C.sumFluxD c label i tau (i.insertNth (α:=fun _=>ℝ) u v)) (Ioo lo hi) :=
    Hcont.comp (insertNthLine_continuous i v).continuousOn (fun u hu=>hmem u hu)
  obtain ⟨B,V,hB,hV,bounds⟩ := actual_stage_upper_bounds S
  haveI : IsFiniteMeasure (volume.restrict (Ioo lo hi)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  apply (integrable_const (μ:=volume.restrict (Ioo lo hi))
    ((Fintype.card (Equiv.Perm (Fin (n+1))):ℝ)*fluxDBound (n+1) (Fin d) c B V i)).mono'
  · exact HD.aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=lo) (b:=hi))] with u hu
    let t := i.insertNth (α:=fun _=>ℝ) u v
    have ht := hmem u hu
    have hreg := finChart_regular S e a k hk L LP src.punctureContinuous src.pairContinuous
      src.punctureExp src.pairExp tau htau t ht
    exact C.sumFluxD_norm_bound c B V hc hB hV label i tau t hreg
      (bounds.finChart_bounds S e a k L LP tau ⟨htau.1.le,htau.2.le⟩ t
        (fun j=>⟨(ht.1 j).1.le,(ht.1 j).2.le⟩))

/-- Actual moving-cell FTC, with every fibre hypothesis derived from
the real globally chosen chart. No boundary continuity, derivative
or integrability hypotheses remain. -/
theorem finChart_sumFluxD_integral_eq_actual_trace (src : GlobalLogSource S a L LP)
    (hk : admissibleCell (arcOrder a) k) (c : ℝ) (hc : 2<c)
    (label : Fin (n+1)→Fin d) (i : Fin (n+1)) (tau : ℝ) (htau : tau∈Ioo (0:ℝ) 1) :
    (∫ t in unitChamber (mixedCellOrder (slotOf S a k)),
      (finChart S e a k L LP).sumFluxD c label i tau t ∂(cubeMeasure (n+1)))=
    cellBoundaryContribution (mixedCellOrder (slotOf S a k)) i
      (finMovingFluxTrace S e a k L LP c label i tau) := by
  apply MovingCell.sumFluxD_integral_eq_trace
  · simp [mixedCellOrder]
  · exact fun t ht=>finChart_regular S e a k hk L LP src.punctureContinuous src.pairContinuous
      src.punctureExp src.pairExp tau htau t ht
  · exact fun t ht=>finMovingFluxTrace_on_face S e a k L LP c label i tau t
      (movingFaceDomain_openCell S a k hk t ht)
  · exact finChart_sumFluxD_integrable_cell S e a k L LP src hk c hc label i tau htau
  · intro v hv
    exact ⟨finMovingFluxTrace_fiber_continuity S e a k L LP src c hc label i tau
      ⟨htau.1,htau.2.le⟩ v hv,
      finChart_sumFluxD_integrable_fiber S e a k L LP src hk c hc label i tau htau v hv⟩

end FiberContinuity


section FaceIntegrability
open AVCheck.ActualMovingChartBounds AVCheck.ActualCanonicalFlux
local instance {E : Type*} [DecidableEq E] {m : ℕ} (slots : Fin m→Slot E) (i j : Fin m) :
    Decidable (mixedCellOrder slots i j) := inferInstanceAs (Decidable (i<j ∧ slots i=slots j))

variable {n : ℕ}

/-- A finite maximum of the predecessor parameters and the default 0.
The extra index i provides the default value even with no predecessor. -/
theorem lowerEndpoint_continuous (ord : Fin (n+1)→Fin (n+1)→Prop)
    [∀ i j,Decidable (ord i j)] (i : Fin (n+1)) :
    Continuous (lowerEndpoint ord i) := by
  let f (j : Fin (n+1)) (t : Fin (n+1)→ℝ) :=
    if j≠i ∧ ord j i then max 0 (t j) else 0
  let U : Finset (Fin (n+1)) := Finset.univ
  have hU : U.Nonempty := ⟨i,Finset.mem_univ _⟩
  have H (t : Fin (n+1)→ℝ) : lowerEndpoint ord i t=U.sup' hU (fun j=>f j t) := by
    apply le_antisymm
    · apply (Finset.max'_le_iff _ _).mpr
      intro z hz
      change z∈insert 0 ((Finset.univ.filter (fun j=>j≠i ∧ ord j i)).image t) at hz
      rcases Finset.mem_insert.mp hz with h|h
      · subst z
        have H := Finset.le_sup' (fun j=>f j t) (s:=U) (Finset.mem_univ i)
        simpa [f] using H
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
        have h' := (Finset.mem_filter.mp hj).2
        have H := Finset.le_sup' (fun j=>f j t) (s:=U) (Finset.mem_univ j)
        exact (le_max_right 0 _).trans (by simpa [f,h'] using H)
    · apply (Finset.sup'_le_iff hU (fun j=>f j t)).mpr
      intro j hj
      have h0 : 0≤lowerEndpoint ord i t := Finset.le_max' _ _ (by simp [lowerEndpoints])
      by_cases H : j≠i ∧ ord j i
      · rw [show f j t=max 0 (t j) by simp [f,H]]
        apply max_le h0
        exact Finset.le_max' _ _ (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩,rfl⟩))
      · simpa [f,H] using h0
  have hfun : lowerEndpoint ord i=U.sup' hU f := by
    funext t
    rw [Finset.sup'_apply,H]
  rw [hfun]
  apply Continuous.finset_sup' hU
  intro j hj
  by_cases H : j≠i ∧ ord j i
  · simpa [f,H] using (continuous_const.max (continuous_apply j) :
      Continuous (fun t : Fin (n+1)→ℝ=>max (0:ℝ) (t j)))
  · simpa [f,H] using (continuous_const : Continuous (fun _ : Fin (n+1)→ℝ=>(0:ℝ)))

theorem upperEndpoint_continuous (ord : Fin (n+1)→Fin (n+1)→Prop)
    [∀ i j,Decidable (ord i j)] (i : Fin (n+1)) :
    Continuous (upperEndpoint ord i) := by
  let f (j : Fin (n+1)) (t : Fin (n+1)→ℝ) :=
    if j≠i ∧ ord i j then min 1 (t j) else 1
  let U : Finset (Fin (n+1)) := Finset.univ
  have hU : U.Nonempty := ⟨i,Finset.mem_univ _⟩
  have H (t : Fin (n+1)→ℝ) : upperEndpoint ord i t=U.inf' hU (fun j=>f j t) := by
    apply le_antisymm
    · apply (Finset.le_inf'_iff hU (fun j=>f j t)).mpr
      intro j hj
      have h1 : upperEndpoint ord i t≤1 := Finset.min'_le _ _ (by simp [upperEndpoints])
      by_cases H : j≠i ∧ ord i j
      · rw [show f j t=min 1 (t j) by simp [f,H]]
        apply le_min h1
        exact Finset.min'_le _ _ (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩,rfl⟩))
      · simpa [f,H] using h1
    · apply (Finset.le_min'_iff _ _).mpr
      intro z hz
      change z∈insert 1 ((Finset.univ.filter (fun j=>j≠i ∧ ord i j)).image t) at hz
      rcases Finset.mem_insert.mp hz with h|h
      · subst z
        have H := Finset.inf'_le (fun j=>f j t) (s:=U) (Finset.mem_univ i)
        simpa [f] using H
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
        have h' := (Finset.mem_filter.mp hj).2
        have H := Finset.inf'_le (fun j=>f j t) (s:=U) (Finset.mem_univ j)
        exact (by simpa [f,h'] using H : U.inf' hU (fun j=>f j t)≤min 1 (t j)).trans (min_le_right _ _)
  have hfun : upperEndpoint ord i=U.inf' hU f := by
    funext t
    rw [Finset.inf'_apply,H]
  rw [hfun]
  apply Continuous.finset_inf' hU
  intro j hj
  by_cases H : j≠i ∧ ord i j
  · simpa [f,H] using (continuous_const.min (continuous_apply j) :
      Continuous (fun t : Fin (n+1)→ℝ=>min (1:ℝ) (t j)))
  · simpa [f,H] using (continuous_const : Continuous (fun _ : Fin (n+1)→ℝ=>(1:ℝ)))

theorem otherValid_open (ord : Fin (n+1)→Fin (n+1)→Prop) (i : Fin (n+1)) :
    IsOpen {t : Fin (n+1)→ℝ | otherValid ord i t} := by
  classical
  have E : {t : Fin (n+1)→ℝ | otherValid ord i t}=
    (⋂ j : Fin (n+1),if j≠i then (fun t : Fin (n+1)→ℝ=>t j) ⁻¹' Ioo (0:ℝ) 1 else univ) ∩
    (⋂ j : Fin (n+1),⋂ l : Fin (n+1),if j≠i ∧ l≠i ∧ ord j l then
      {t : Fin (n+1)→ℝ | t j<t l} else univ) := by
    ext t
    simp only [otherValid,mem_setOf_eq,mem_inter_iff,mem_iInter,mem_preimage]
    constructor
    · rintro ⟨h,h'⟩
      refine ⟨fun j=>?_,fun j l=>?_⟩
      · split <;> simp_all
      · by_cases H : j≠i ∧ l≠i ∧ ord j l
        · exact if_pos H ▸ h' j l H.1 H.2.1 H.2.2
        · simp [H]
    · rintro ⟨h,h'⟩
      exact ⟨fun j hj=>by simpa [hj] using h j,
        fun j l hj hl he=>by simpa [hj,hl,he] using h' j l⟩
  rw [E]
  apply IsOpen.inter
  · apply isOpen_iInter_of_finite
    intro j
    split
    · exact isOpen_Ioo.preimage (continuous_apply j)
    · exact isOpen_univ
  · apply isOpen_iInter_of_finite; intro j
    apply isOpen_iInter_of_finite; intro l
    split
    · exact isOpen_lt (continuous_apply j) (continuous_apply l)
    · exact isOpen_univ

theorem fiberBase_continuous (i : Fin (n+1)) :
    Continuous (fun v : Fin n→ℝ=>i.insertNth (α:=fun _=>ℝ) (0:ℝ) v) := by
  apply continuous_pi
  intro j
  refine i.succAboveCases ?_ (fun l=>?_) j
  · simpa only [Fin.insertNth_apply_same] using
      (continuous_const : Continuous (fun _ : Fin n→ℝ=>(0:ℝ)))
  · simpa using (continuous_apply l : Continuous (fun v : Fin n→ℝ=>v l))

def faceValid (ord : Fin (n+1)→Fin (n+1)→Prop) [∀ i j,Decidable (ord i j)]
    (i : Fin (n+1)) : Set (Fin n→ℝ) :=
  {v | let t := i.insertNth (α:=fun _=>ℝ) (0:ℝ) v
       otherValid ord i t ∧ lowerEndpoint ord i t≤upperEndpoint ord i t}

theorem faceValid_measurable (ord : Fin (n+1)→Fin (n+1)→Prop) [∀ i j,Decidable (ord i j)]
    (i : Fin (n+1)) : MeasurableSet (faceValid ord i) := by
  have H : faceValid ord i=
    (fun v : Fin n→ℝ=>i.insertNth (α:=fun _=>ℝ) (0:ℝ) v) ⁻¹'
      ({t | otherValid ord i t}∩{t | lowerEndpoint ord i t≤upperEndpoint ord i t}) := rfl
  rw [H]
  exact (fiberBase_continuous i).measurable
    ((otherValid_open ord i).measurableSet.inter
      (isClosed_le (lowerEndpoint_continuous ord i) (upperEndpoint_continuous ord i)).measurableSet)

def facePoint (ord : Fin (n+1)→Fin (n+1)→Prop) [∀ i j,Decidable (ord i j)]
    (i : Fin (n+1)) (upper : Bool) (v : Fin n→ℝ) : Fin (n+1)→ℝ :=
  let t := i.insertNth (α:=fun _=>ℝ) (0:ℝ) v
  i.insertNth (α:=fun _=>ℝ)
    (if upper then upperEndpoint ord i t else lowerEndpoint ord i t) v

theorem facePoint_continuous (ord : Fin (n+1)→Fin (n+1)→Prop) [∀ i j,Decidable (ord i j)]
    (i : Fin (n+1)) (upper : Bool) : Continuous (facePoint ord i upper) := by
  let base := fun v : Fin n→ℝ=>i.insertNth (α:=fun _=>ℝ) (0:ℝ) v
  let g := fun v : Fin n→ℝ=> if upper then upperEndpoint ord i (base v) else lowerEndpoint ord i (base v)
  have hg : Continuous g := by
    cases upper
    · exact (lowerEndpoint_continuous ord i).comp (fiberBase_continuous i)
    · exact (upperEndpoint_continuous ord i).comp (fiberBase_continuous i)
  have H : facePoint ord i upper=(fun v=>Function.update (base v) i (g v)) := by
    funext v
    exact insertNth_update i (g v) v
  rw [H]
  exact (fiberBase_continuous i).update i hg

theorem facePoint_mem_weak (ord : Fin (n+1)→Fin (n+1)→Prop) [∀ i j,Decidable (ord i j)]
    (i : Fin (n+1)) (upper : Bool) (v : Fin n→ℝ) (hv : v∈faceValid ord i) :
    facePoint ord i upper v∈weakUnitChamber ord := by
  unfold facePoint
  rw [insertNth_update]
  apply fiber_update_weak _ _ _ hv.1
  cases upper
  · exact ⟨le_rfl,hv.2⟩
  · exact ⟨hv.2,le_rfl⟩

/-- Integrating an actual coordinate face is justified by continuity on
its measurable support, boundedness, and explicit zero outside.
The endpoints are finite maxima/minima of continuous coordinate maps. -/
theorem coordinateFace_integrable_of_weak (ord : Fin (n+1)→Fin (n+1)→Prop)
    [∀ i j,Decidable (ord i j)] (i : Fin (n+1)) (upper : Bool) (P : (Fin (n+1)→ℝ)→ℂ)
    (hP : ContinuousOn P (weakUnitChamber ord)) (B : ℝ)
    (hbound : ∀ t∈weakUnitChamber ord,‖P t‖≤B) :
    Integrable (coordinateFace ord i P upper) (cubeMeasure n) := by
  classical
  haveI : IsFiniteMeasure (cubeMeasure n) := by unfold cubeMeasure; infer_instance
  let T := faceValid ord i
  let f := P ∘ facePoint ord i upper
  have Hcont : ContinuousOn f T := hP.comp (facePoint_continuous ord i upper).continuousOn
    (fun v hv=>facePoint_mem_weak ord i upper v hv)
  have HInt : IntegrableOn f T (cubeMeasure n) := by
    apply (integrable_const (μ:=(cubeMeasure n).restrict T) B).mono'
    · exact Hcont.aestronglyMeasurable (faceValid_measurable ord i)
    · filter_upwards [ae_restrict_mem (μ:=cubeMeasure n) (faceValid_measurable ord i)] with v hv
      exact hbound _ (facePoint_mem_weak ord i upper v hv)
  have H : coordinateFace ord i P upper=T.indicator f := by
    funext v
    by_cases hv : v∈T
    · rw [Set.indicator_of_mem hv]
      unfold coordinateFace
      dsimp only
      change otherValid ord i (i.insertNth (α:=fun _=>ℝ) (0:ℝ) v) ∧
        lowerEndpoint ord i (i.insertNth (α:=fun _=>ℝ) (0:ℝ) v)≤
          upperEndpoint ord i (i.insertNth (α:=fun _=>ℝ) (0:ℝ) v) at hv
      rw [if_pos hv]
      rfl
    · rw [Set.indicator_of_not_mem hv]
      unfold coordinateFace
      dsimp only
      apply if_neg
      exact hv
  rw [H]
  exact (integrable_indicator_iff (faceValid_measurable ord i)).mpr HInt

variable {p : ExchangeParams} {E : Type*} [Fintype E] [DecidableEq E] {d : ℕ}
variable (S : p.GrowthStage E) (e : Fin d≃StagePuncture E)
variable (a : Fin (n+1)→ArcLabel E) (k : cellOf S a)
variable (L : (ℝ×(Fin (n+1)→ℝ))→Fin (n+1)→StagePuncture E→ℂ)
variable (LP : (ℝ×(Fin (n+1)→ℝ))→(Fin (n+1)×Fin (n+1))→ℂ)

theorem finMovingFluxTrace_coordinateFace_integrable (src : GlobalLogSource S a L LP)
    (c : ℝ) (hc : 2<c) (label : Fin (n+1)→Fin d) (i : Fin (n+1))
    (tau : ℝ) (htau : tau∈Ioc (0:ℝ) 1) (upper : Bool) :
    Integrable (coordinateFace (mixedCellOrder (slotOf S a k)) i
      (finMovingFluxTrace S e a k L LP c label i tau) upper) (cubeMeasure n) := by
  obtain ⟨B,V,hB,hV,bounds⟩ := actual_stage_upper_bounds S
  apply coordinateFace_integrable_of_weak _ i upper _
    (finMovingFluxTrace_continuousOn_weakCell S e a k L LP src c hc label i tau htau)
    (traceScale (d:=d) c B V i*B)
  intro t ht
  let f : CellFactor (Fin d) (n+1) := Sum.inl (i,e.symm (Sum.inl false))
  have H := finMovingFluxTrace_linear_bound S e a k L LP src c B V hc hB hV bounds label i tau htau t f
  have Hb := (bounds.finChart_bounds S e a k L LP tau ⟨htau.1.le,htau.2⟩ t ht.1).dist f
  exact H.trans (mul_le_mul_of_nonneg_left Hb (traceScale_nonneg c B V hB hV i))

end FaceIntegrability


section GenericGuardedFlux
open AVCheck.ActualCanonicalFlux
variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}

/-- Reusable guard for another actual motion on the same cell geometry,
e.g. a fixed-endpoint ε-family. Only the continuous relative velocities
and actual branch values of that motion enter the primitive. -/
def guardedFlux (C : MovingCell n I) (D : Set (Fin n→ℝ)) (c : ℝ)
    (label : Fin n→I) (i : Fin n) (tau : ℝ) (t : Fin n→ℝ) : ℂ := by
  classical
  exact if t∈D then C.sumFlux c label i tau t else 0

def actualDistance (C : MovingCell n I) (tau : ℝ) (t : Fin n→ℝ) (f : CellFactor I n) : ℂ :=
  factorDistance (punctureDiff n (C.x tau) (C.values tau t)) (pairDiff n (C.values tau t)) f

theorem guardedFlux_on (C : MovingCell n I) (D : Set (Fin n→ℝ)) (c : ℝ)
    (label : Fin n→I) (i : Fin n) (tau : ℝ) (t : Fin n→ℝ) (ht : t∈D) :
    guardedFlux C D c label i tau t=C.sumFlux c label i tau t := by
  unfold guardedFlux; exact if_pos ht

theorem guardedFlux_off (C : MovingCell n I) (D : Set (Fin n→ℝ)) (c : ℝ)
    (label : Fin n→I) (i : Fin n) (tau : ℝ) (t : Fin n→ℝ) (ht : t∉D) :
    guardedFlux C D c label i tau t=0 := by
  unfold guardedFlux; exact if_neg ht

theorem guardedFlux_corner_congr (C C' : MovingCell n I) (D D' : Set (Fin n→ℝ))
    (c : ℝ) (label : Fin n→I) (i : Fin n) (tau s : ℝ) (t u : Fin n→ℝ)
    (hface : t∈D ↔ u∈D')
    (hx : C.x tau=C'.x s) (hy : C.values tau t=C'.values s u)
    (hsheet : C.sheets tau t=C'.sheets s u)
    (hxv : C.xVel tau=C'.xVel s) (hv : C.vel i tau (t i)=C'.vel i s (u i))
    (htan : ∀ j≠i,C.tan j tau (t j)=C'.tan j s (u j)) :
    guardedFlux C D c label i tau t=guardedFlux C' D' c label i s u := by
  by_cases h : t∈D
  · rw [guardedFlux_on C D c label i tau t h,guardedFlux_on C' D' c label i s u (hface.mp h)]
    exact MovingCell.sumFlux_corner_congr C C' c label i tau s t u hx hy hsheet hxv hv htan
  · rw [guardedFlux_off C D c label i tau t h,
      guardedFlux_off C' D' c label i s u (fun hu=>h (hface.mpr hu))]

def GenericFaceLifts (C : MovingCell n I) (D : Set (Fin n→ℝ)) (tau : ℝ) : Prop :=
  ∀ t∈D, ∀ f : CellFactor I n,
    Complex.exp (factorDistance (C.logs tau t) (C.pairLogs tau t) f)=actualDistance C tau t f

theorem kernel_factor_product_of_face_lifts (C : MovingCell n I) (D : Set (Fin n→ℝ))
    (tau : ℝ) (hlift : GenericFaceLifts C D tau)
    (c : ℝ) (label : Fin n→I) (t : Fin n→ℝ) (ht : t∈D) :
    C.kernel c label tau t=
      ∏ f : CellFactor I n,Complex.exp ((factorExponent label c f:ℂ)*
        factorDistance (C.logs tau t) (C.pairLogs tau t) f) := by
  rw [MovingCell.kernel_eq_periodKernel,periodKernel_as_factor_exp_product]
  exact fun i j=>hlift t ht (Sum.inl (i,j))

theorem generic_face_kernel_div_bound (C : MovingCell n I) (D : Set (Fin n→ℝ))
    (tau : ℝ) (hlift : GenericFaceLifts C D tau)
    (c B : ℝ) (hc : 2<c) (hB : 1≤B) (label : Fin n→I) (t : Fin n→ℝ) (ht : t∈D)
    (hbound : ∀ f,‖actualDistance C tau t f‖≤B) (f : CellFactor I n) :
    ‖C.kernel c label tau t/actualDistance C tau t f‖≤cellKernelBound n I c B := by
  let F := fun f : CellFactor I n=>Complex.exp ((factorExponent label c f:ℂ)*
    factorDistance (C.logs tau t) (C.pairLogs tau t) f)
  have Hb (f : CellFactor I n) : ‖F f‖≤B^(2*c) ∧ ‖F f/actualDistance C tau t f‖≤B^(2*c) :=
    branch_factor_bounds hc (factorExponent_gt_one label hc f)
      (factorExponent_le_double label c hc f) hB (hlift t ht f) (hbound f)
  rw [kernel_factor_product_of_face_lifts C D tau hlift c label t ht]
  change ‖(∏ j,F j)/actualDistance C tau t f‖≤_
  rw [←Finset.prod_erase_mul Finset.univ F (Finset.mem_univ f),mul_div_assoc,norm_mul,norm_prod]
  calc
    _ ≤ (∏ j ∈ Finset.univ.erase f,B^(2*c))*B^(2*c) := by
      apply mul_le_mul
      · apply Finset.prod_le_prod (fun _ _=>norm_nonneg _)
        intro j hj; exact (Hb j).1
      · exact (Hb f).2
      · exact norm_nonneg _
      · exact Finset.prod_nonneg (fun _ _=>Real.rpow_nonneg (by linarith : 0≤B) _)
    _ = _ := by
      rw [Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ f)]
      simp [cellKernelBound]

def genericTraceScale (c B V : ℝ) (i : Fin n) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin n)):ℝ)*cellKernelBound n I c B *
    (2*V)*∏ j ∈ Finset.univ.erase i,V

theorem genericTraceScale_nonneg (c B V : ℝ) (hB : 1≤B) (hV : 0≤V) (i : Fin n) :
    0≤genericTraceScale (I:=I) c B V i := by unfold genericTraceScale cellKernelBound; positivity

theorem guardedFlux_linear_bound (C : MovingCell n I) (D : Set (Fin n→ℝ))
    (tau : ℝ) (hlift : GenericFaceLifts C D tau)
    (c B V : ℝ) (hc : 2<c) (hB : 1≤B) (hV : 0≤V) (label : Fin n→I) (i : Fin n)
    (hbound : ∀ t∈D,C.AtBounds B V tau t) (t : Fin n→ℝ) (f : CellFactor I n) :
    ‖guardedFlux C D c label i tau t‖ ≤ genericTraceScale (I:=I) c B V i*‖actualDistance C tau t f‖ := by
  by_cases ht : t∈D
  · rw [guardedFlux_on C D c label i tau t ht]
    let M := cellKernelBound n I c B
    let Q := ∏ j ∈ Finset.univ.erase i,V
    have hb := hbound t ht
    have hf (l : Fin n→I) : ‖C.flux c l i tau t‖ ≤ M*‖actualDistance C tau t f‖*(2*V)*Q := by
      have hrel : ‖C.vel i tau (t i)-C.xVel tau (l i)‖≤2*V :=
        (norm_sub_le _ _).trans (by linarith [hb.vel i,hb.xVel (l i)])
      have hprod : ‖∏ j ∈ Finset.univ.erase i,C.tan j tau (t j)‖≤Q := by
        rw [norm_prod]
        exact Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun j _=>hb.tan j)
      have hK := generic_face_kernel_div_bound C D tau hlift c B hc hB l t ht hb.dist f
      have hne : actualDistance C tau t f≠0 := hlift t ht f ▸ Complex.exp_ne_zero _
      rw [norm_div] at hK
      have hKL := (div_le_iff₀ (norm_pos_iff.mpr hne)).mp hK
      have hM : 0≤M := by unfold M cellKernelBound; positivity
      unfold MovingCell.flux
      rw [norm_mul,norm_mul]
      exact mul_le_mul (mul_le_mul hKL hrel (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))) hprod
        (norm_nonneg _) (mul_nonneg (mul_nonneg hM (norm_nonneg _)) (by linarith))
    unfold MovingCell.sumFlux
    calc
      _ ≤ ∑ σ : Equiv.Perm (Fin n),‖C.flux c (label ∘ σ) i tau t‖ := norm_sum_le _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin n),M*‖actualDistance C tau t f‖*(2*V)*Q :=
        Finset.sum_le_sum (fun σ _=>hf (label ∘ σ))
      _ = _ := by simp [genericTraceScale,M,Q,nsmul_eq_mul]; ring
  · rw [guardedFlux_off C D c label i tau t ht,norm_zero]
    exact mul_nonneg (genericTraceScale_nonneg c B V hB hV i) (norm_nonneg _)

theorem guardedFlux_continuousOn (C : MovingCell n I) (D W : Set (Fin n→ℝ))
    (tau : ℝ) (hlift : GenericFaceLifts C D tau)
    (c B V : ℝ) (hc : 2<c) (hB : 1≤B) (hV : 0≤V) (label : Fin n→I) (i : Fin n)
    (hbound : ∀ t∈D,C.AtBounds B V tau t)
    (hregular : ContinuousOn (C.sumFlux c label i tau) D)
    (hnear : ∀ t∈W,t∈D→D∈𝓝[W] t)
    (hsingular : ∀ t∈W,t∉D→∃ f : CellFactor I n,actualDistance C tau t f=0)
    (hdistC : ∀ f : CellFactor I n,Continuous (fun t=>actualDistance C tau t f)) :
    ContinuousOn (guardedFlux C D c label i tau) W := by
  intro t ht
  by_cases h : t∈D
  · have H := (hregular t h).mono_of_mem_nhdsWithin (hnear t ht h)
    apply H.congr_of_eventuallyEq
    · filter_upwards [hnear t ht h] with u hu
      exact guardedFlux_on C D c label i tau u hu
    · exact guardedFlux_on C D c label i tau t h
  · obtain ⟨f,hf⟩ := hsingular t ht h
    apply ContinuousAt.continuousWithinAt
    change Tendsto _ (𝓝 t) (𝓝 _)
    rw [guardedFlux_off C D c label i tau t h]
    have H : Tendsto (fun u=>actualDistance C tau u f) (𝓝 t) (𝓝 0) := by
      rw [←hf]
      exact (hdistC f).continuousAt
    apply squeeze_zero_norm (a:=fun u=>genericTraceScale (I:=I) c B V i *
      ‖actualDistance C tau u f‖)
    · exact fun u=>guardedFlux_linear_bound C D tau hlift c B V hc hB hV label i hbound u f
    · simpa using (tendsto_const_nhds (x:=genericTraceScale (I:=I) c B V i)).mul H.norm

theorem guardedFlux_uniform_bound (C : MovingCell n I) (D : Set (Fin n→ℝ))
    (tau : ℝ) (hlift : GenericFaceLifts C D tau)
    (c B V : ℝ) (hc : 2<c) (hB : 1≤B) (hV : 0≤V) (label : Fin n→I) (i : Fin n)
    (hbound : ∀ t∈D,C.AtBounds B V tau t) (t : Fin n→ℝ) (f : CellFactor I n) :
    ‖guardedFlux C D c label i tau t‖ ≤ genericTraceScale (I:=I) c B V i*B := by
  by_cases ht : t∈D
  · exact (guardedFlux_linear_bound C D tau hlift c B V hc hB hV label i hbound t f).trans
      (mul_le_mul_of_nonneg_left ((hbound t ht).dist f) (genericTraceScale_nonneg c B V hB hV i))
  · rw [guardedFlux_off C D c label i tau t ht,norm_zero]
    exact mul_nonneg (genericTraceScale_nonneg c B V hB hV i) (by linarith)

end GenericGuardedFlux

section GenericFibre
open AVCheck.ActualCanonicalFlux
variable {n : ℕ}

theorem continuousOn_weak_fiber (ord : Fin (n+1)→Fin (n+1)→Prop)
    [∀ j l,Decidable (ord j l)] (i : Fin (n+1)) (P : (Fin (n+1)→ℝ)→ℂ)
    (hP : ContinuousOn P (weakUnitChamber ord))
    (v : Fin n→ℝ) (hv : otherValid ord i (i.insertNth (α:=fun _=>ℝ) (0:ℝ) v)) :
    let lo := lowerEndpoint ord i (i.insertNth (α:=fun _=>ℝ) (0:ℝ) v)
    let hi := upperEndpoint ord i (i.insertNth (α:=fun _=>ℝ) (0:ℝ) v)
    ContinuousOn (fun u=>P (i.insertNth (α:=fun _=>ℝ) u v)) (Icc lo hi) := by
  intro lo hi
  exact hP.comp (insertNthLine_continuous i v).continuousOn (fun u hu=>by
    rw [insertNth_update]
    exact fiber_update_weak ord i _ hv u hu)

theorem integrableOn_fiber_of_bound (ord : Fin (n+1)→Fin (n+1)→Prop)
    [∀ j l,Decidable (ord j l)] (i : Fin (n+1)) (hirr : ¬ord i i)
    (F : (Fin (n+1)→ℝ)→ℂ) (hF : ContinuousOn F (unitChamber ord))
    (B : ℝ) (hbound : ∀ t∈unitChamber ord,‖F t‖≤B)
    (v : Fin n→ℝ) (hv : otherValid ord i (i.insertNth (α:=fun _=>ℝ) (0:ℝ) v)) :
    let lo := lowerEndpoint ord i (i.insertNth (α:=fun _=>ℝ) (0:ℝ) v)
    let hi := upperEndpoint ord i (i.insertNth (α:=fun _=>ℝ) (0:ℝ) v)
    IntegrableOn (fun u=>F (i.insertNth (α:=fun _=>ℝ) u v)) (Ioo lo hi) := by
  intro lo hi
  have hm (u : ℝ) (hu : u∈Ioo lo hi) : i.insertNth (α:=fun _=>ℝ) u v∈unitChamber ord := by
    rw [insertNth_update]
    exact (chamber_fiber_iff ord i _ hirr u).mpr ⟨hv,hu⟩
  have HC : ContinuousOn (fun u=>F (i.insertNth (α:=fun _=>ℝ) u v)) (Ioo lo hi) :=
    hF.comp (insertNthLine_continuous i v).continuousOn hm
  haveI : IsFiniteMeasure (volume.restrict (Ioo lo hi)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  apply (integrable_const (μ:=volume.restrict (Ioo lo hi)) B).mono'
  · exact HC.aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=lo) (b:=hi))] with u hu
    exact hbound _ (hm u hu)

end GenericFibre


end
end AVCheck.ActualMovingFlux
