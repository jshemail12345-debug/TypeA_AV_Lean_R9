import AVCheck.ActualEpsilonBounds
import AVCheck.ActualMovingFlux

namespace AVCheck.ActualEpsilonFlux
noncomputable section
open Set Filter MeasureTheory Complex
open scoped BigOperators Topology
open AVCheck.ActualEpsilonMotion AVCheck.ActualEpsilonMotion.EpsilonFamily
open AVCheck.ActualEpsilonBounds AVCheck.ActualFixedPunctureTransport
open AVCheck.ActualMovingFlux AVCheck.ActualMovingChartBounds
open AVCheck.ActualMovingCells AVCheck.ActualMovingCells.GrowthStage
open AVCheck.ActualMovingContour AVCheck.ActualMovingContour.ExchangeParams
open AVCheck.ActualMovingContour.ExchangeParams.GrowthStage
open AVCheck.ActualMovingHorizontal AVCheck.ActualHorizontalTransport
open AVCheck.ActualContourTransport AVCheck.ActualPeriods TypeAAV.ActualRadial
set_option maxHeartbeats 750000
set_option linter.unusedSectionVars false

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
variable (F : EpsilonFamily E) (a : Fin n→ArcLabel E) (k : cellOf F.reference a)
variable (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
variable (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)

structure EpsilonLogSource : Prop where
  punctureContinuous : ∀ i j,ContinuousOn (fun z=>L z i j) (F.epsDomain a)
  pairContinuous : ∀ q∈orderedPairs n,ContinuousOn (fun z=>LP z q) (F.epsDomain a)
  punctureExp : ∀ z∈F.epsDomain a,∀ i j,Complex.exp (L z i j)=F.epsGlobalPunctureDistance a z i j
  pairExp : ∀ z∈F.epsDomain a,∀ q∈orderedPairs n,Complex.exp (LP z q)=F.epsGlobalPairDistance a z q

def epsDistance (eps : ℝ) (t : Fin n→ℝ) (f : CellFactor (StagePuncture E) n) : ℂ :=
  let C := F.epsChart a k L LP
  factorDistance (punctureDiff n (C.x eps) (C.values eps t))
    (pairDiff n (C.values eps t)) f

theorem epsDistance_continuous (eps : ℝ) (f : CellFactor (StagePuncture E) n) :
    Continuous (fun t=>epsDistance F a k L LP eps t f) := by
  have h (i : Fin n) : Continuous (fun t : Fin n→ℝ=>F.epsSlotPath (slotOf F.reference a k i) eps (t i)) :=
    (F.epsSlotPath_joint_continuous (slotOf F.reference a k i)).comp
      (continuous_const.prodMk (continuous_apply i))
  rcases f with ⟨i,j⟩|q
  · exact (h i).sub continuous_const
  · exact (h q.val.2).sub (h q.val.1)

def epsMovingFluxTrace (c : ℝ) (label : Fin n→StagePuncture E) (i : Fin n)
    (eps : ℝ) (t : Fin n→ℝ) : ℂ := by
  classical
  exact if t∈movingFaceDomain F.reference a k then
    (F.epsChart a k L LP).sumFlux c label i eps t else 0

theorem epsMovingFluxTrace_on (c : ℝ) (label : Fin n→StagePuncture E) (i : Fin n)
    (eps : ℝ) (t : Fin n→ℝ) (ht : t∈movingFaceDomain F.reference a k) :
    epsMovingFluxTrace F a k L LP c label i eps t=(F.epsChart a k L LP).sumFlux c label i eps t := by
  classical
  simp [epsMovingFluxTrace,ht]

theorem epsMovingFluxTrace_off (c : ℝ) (label : Fin n→StagePuncture E) (i : Fin n)
    (eps : ℝ) (t : Fin n→ℝ) (ht : t∉movingFaceDomain F.reference a k) :
    epsMovingFluxTrace F a k L LP c label i eps t=0 := by
  classical
  simp [epsMovingFluxTrace,ht]

theorem epsChart_face_punctureExp (src : EpsilonLogSource F a L LP)
    (eps : ℝ) (he : eps∈F.interval) (t : Fin n→ℝ) (ht : t∈movingFaceDomain F.reference a k)
    (i : Fin n) (j : StagePuncture E) :
    Complex.exp ((F.epsChart a k L LP).logs eps t i j)=
    punctureDiff n ((F.epsChart a k L LP).x eps) ((F.epsChart a k L LP).values eps t) i j := by
  change Complex.exp (L (eps,cellTranslate k t) i j)=_
  rw [src.punctureExp _ ⟨he,ht.2⟩]
  unfold epsGlobalPunctureDistance
  rw [epsChart_position_closed F a k eps t i (ht.1 i)]
  rfl

theorem epsChart_face_pairExp (src : EpsilonLogSource F a L LP)
    (eps : ℝ) (he : eps∈F.interval) (t : Fin n→ℝ) (ht : t∈movingFaceDomain F.reference a k)
    (q : Fin n×Fin n) (hq : q∈orderedPairs n) :
    Complex.exp ((F.epsChart a k L LP).pairLogs eps t q)=
    pairDiff n ((F.epsChart a k L LP).values eps t) q := by
  change Complex.exp (LP (eps,cellTranslate k t) q + (Real.pi:ℂ)*Complex.I)=_
  rw [Complex.exp_add,src.pairExp _ ⟨he,ht.2⟩ q hq,Complex.exp_pi_mul_I]
  unfold epsGlobalPairDistance
  rw [epsChart_position_closed F a k eps t q.1 (ht.1 q.1),
    epsChart_position_closed F a k eps t q.2 (ht.1 q.2)]
  change (_-_) * (-1)=_ - _
  unfold MovingCell.values epsChart
  dsimp
  ring

theorem epsChart_face_factorExp (src : EpsilonLogSource F a L LP)
    (eps : ℝ) (he : eps∈F.interval) (t : Fin n→ℝ) (ht : t∈movingFaceDomain F.reference a k)
    (f : CellFactor (StagePuncture E) n) :
    Complex.exp (factorDistance ((F.epsChart a k L LP).logs eps t)
      ((F.epsChart a k L LP).pairLogs eps t) f)=epsDistance F a k L LP eps t f := by
  rcases f with ⟨i,j⟩|q
  · exact epsChart_face_punctureExp F a k L LP src eps he t ht i j
  · exact epsChart_face_pairExp F a k L LP src eps he t ht q.val q.property

theorem epsChart_face_kernel_product (src : EpsilonLogSource F a L LP) (c : ℝ)
    (label : Fin n→StagePuncture E) (eps : ℝ) (he : eps∈F.interval)
    (t : Fin n→ℝ) (ht : t∈movingFaceDomain F.reference a k) :
    (F.epsChart a k L LP).kernel c label eps t =
      ∏ f : CellFactor (StagePuncture E) n,Complex.exp ((factorExponent label c f:ℂ)*
        factorDistance ((F.epsChart a k L LP).logs eps t) ((F.epsChart a k L LP).pairLogs eps t) f) := by
  rw [MovingCell.kernel_eq_periodKernel,periodKernel_as_factor_exp_product]
  exact epsChart_face_punctureExp F a k L LP src eps he t ht

theorem epsChart_face_each_bound (src : EpsilonLogSource F a L LP)
    (c B V : ℝ) (hc : 2<c) (hB : 1≤B) (hV : 0≤V) (bounds : EpsilonUpperBounds F B V)
    (label : Fin n→StagePuncture E) (eps : ℝ) (he : eps∈F.interval)
    (t : Fin n→ℝ) (ht : t∈movingFaceDomain F.reference a k) (f : CellFactor (StagePuncture E) n) :
    let W := Complex.exp ((factorExponent label c f:ℂ)*factorDistance
      ((F.epsChart a k L LP).logs eps t) ((F.epsChart a k L LP).pairLogs eps t) f)
    ‖W‖≤B^(2*c) ∧ ‖W/epsDistance F a k L LP eps t f‖≤B^(2*c) :=
  branch_factor_bounds hc (factorExponent_gt_one label hc f)
    (factorExponent_le_double label c hc f) hB (epsChart_face_factorExp F a k L LP src eps he t ht f)
    ((bounds.chart_bounds F hV a k L LP eps ⟨he.1.le,he.2.le⟩ t ht.1).dist f)

theorem epsChart_face_kernel_linear_bound (src : EpsilonLogSource F a L LP)
    (c B V : ℝ) (hc : 2<c) (hB : 1≤B) (hV : 0≤V) (bounds : EpsilonUpperBounds F B V)
    (label : Fin n→StagePuncture E) (eps : ℝ) (he : eps∈F.interval)
    (t : Fin n→ℝ) (ht : t∈movingFaceDomain F.reference a k) (f : CellFactor (StagePuncture E) n) :
    ‖(F.epsChart a k L LP).kernel c label eps t‖ ≤
      cellKernelBound n (StagePuncture E) c B*‖epsDistance F a k L LP eps t f‖ := by
  let W := fun f : CellFactor (StagePuncture E) n=>Complex.exp ((factorExponent label c f:ℂ)*
    factorDistance ((F.epsChart a k L LP).logs eps t) ((F.epsChart a k L LP).pairLogs eps t) f)
  have H : ‖(F.epsChart a k L LP).kernel c label eps t / epsDistance F a k L LP eps t f‖≤
      cellKernelBound n (StagePuncture E) c B := by
    rw [epsChart_face_kernel_product F a k L LP src c label eps he t ht]
    change ‖(∏ j,W j)/epsDistance F a k L LP eps t f‖≤_
    rw [←Finset.prod_erase_mul Finset.univ W (Finset.mem_univ f),mul_div_assoc,norm_mul,norm_prod]
    calc
      _ ≤ (∏ j ∈ Finset.univ.erase f,B^(2*c))*B^(2*c) := by
        apply mul_le_mul
        · apply Finset.prod_le_prod (fun _ _=>norm_nonneg _)
          intro j hj
          exact (epsChart_face_each_bound F a k L LP src c B V hc hB hV bounds label eps he t ht j).1
        · exact (epsChart_face_each_bound F a k L LP src c B V hc hB hV bounds label eps he t ht f).2
        · exact norm_nonneg _
        · exact Finset.prod_nonneg (fun _ _=>Real.rpow_nonneg (by linarith : 0≤B) _)
      _ = _ := by
        rw [Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ f)]
        simp [cellKernelBound]
  have hne : epsDistance F a k L LP eps t f≠0 :=
    epsChart_face_factorExp F a k L LP src eps he t ht f ▸ Complex.exp_ne_zero _
  rw [norm_div] at H
  exact (div_le_iff₀ (norm_pos_iff.mpr hne)).mp H

theorem epsMovingFluxTrace_linear_bound (src : EpsilonLogSource F a L LP)
    (c B V : ℝ) (hc : 2<c) (hB : 1≤B) (hV : 0≤V) (bounds : EpsilonUpperBounds F B V)
    (label : Fin n→StagePuncture E) (i : Fin n) (eps : ℝ) (he : eps∈F.interval)
    (t : Fin n→ℝ) (f : CellFactor (StagePuncture E) n) :
    ‖epsMovingFluxTrace F a k L LP c label i eps t‖ ≤
      ((Fintype.card (Equiv.Perm (Fin n)):ℝ)*cellKernelBound n (StagePuncture E) c B *
        (2*V)*∏ j ∈ Finset.univ.erase i,V)*‖epsDistance F a k L LP eps t f‖ := by
  let C := F.epsChart a k L LP
  let M := cellKernelBound n (StagePuncture E) c B
  let Q := ∏ j ∈ Finset.univ.erase i,V
  have hM : 0≤M := by unfold M cellKernelBound; positivity
  by_cases ht : t∈movingFaceDomain F.reference a k
  · rw [epsMovingFluxTrace_on F a k L LP c label i eps t ht]
    have hb := bounds.chart_bounds F hV a k L LP eps ⟨he.1.le,he.2.le⟩ t ht.1
    have hf (l : Fin n→StagePuncture E) : ‖C.flux c l i eps t‖≤
        M*‖epsDistance F a k L LP eps t f‖*(2*V)*Q := by
      have hrel : ‖C.vel i eps (t i)-C.xVel eps (l i)‖≤2*V :=
        (norm_sub_le _ _).trans (by linarith [hb.vel i,hb.xVel (l i)])
      have hp : ‖∏ j ∈ Finset.univ.erase i,C.tan j eps (t j)‖≤Q := by
        rw [norm_prod]
        exact Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun j _=>hb.tan j)
      have hK := epsChart_face_kernel_linear_bound F a k L LP src c B V hc hB hV bounds l eps he t ht f
      unfold MovingCell.flux
      rw [norm_mul,norm_mul]
      exact mul_le_mul (mul_le_mul hK hrel (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))) hp
        (norm_nonneg _) (mul_nonneg (mul_nonneg hM (norm_nonneg _)) (by linarith))
    unfold MovingCell.sumFlux
    calc
      _ ≤ ∑ σ : Equiv.Perm (Fin n),‖C.flux c (label ∘ σ) i eps t‖ := norm_sum_le _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin n),M*‖epsDistance F a k L LP eps t f‖*(2*V)*Q :=
        Finset.sum_le_sum (fun σ _=>hf (label ∘ σ))
      _ = _ := by simp [M,Q,nsmul_eq_mul]; ring
  · rw [epsMovingFluxTrace_off F a k L LP c label i eps t ht,norm_zero]
    positivity

theorem epsArc_start (o : ArcLabel E) (eps : ℝ) (he : eps∈F.interval) :
    F.epsArcPath o eps 0=F.xPoint (Sum.inl false) := by
  rw [F.epsArcPath_stage eps he,arcPath_zero]
  rfl

theorem epsArc_end (o : ArcLabel E) (eps : ℝ) (he : eps∈F.interval) :
    F.epsArcPath o eps (arcPieces F.reference o:ℝ)=F.xPoint (terminalPuncture o) := by
  rw [F.epsArcPath_stage eps he,F.xPoint_eq_stage eps he]
  have H := puncture_endpoint (F.stage eps he) (terminalPuncture o) (by cases o <;> simp [terminalPuncture])
  cases o <;> simpa [terminalPuncture,endpointArc] using H.symm

theorem eps_closedCell_off_face_zeroDistance (hk : admissibleCell (arcOrder a) k)
    (eps : ℝ) (he : eps∈F.interval) (t : Fin n→ℝ)
    (ht : t∈weakUnitChamber (mixedCellOrder (slotOf F.reference a k)))
    (hoff : t∉movingFaceDomain F.reference a k) :
    ∃ f : CellFactor (StagePuncture E) n,epsDistance F a k L LP eps t f=0 := by
  have hb := closedBox_translate_bounds F.reference a k t ht.1
  have hw := closedCell_globalWeak F.reference a k hk t ht
  by_cases h : ∀ i,cellTranslate k t i∈Ioo (0:ℝ) (arcPieces F.reference (a i):ℝ)
  · have hc : ¬∀ i j,arcOrder a i j→cellTranslate k t i<cellTranslate k t j :=
      fun H=>hoff ⟨ht.1,h,H⟩
    push_neg at hc
    obtain ⟨i,j,hij,hle⟩ := hc
    have heq : cellTranslate k t i=cellTranslate k t j := le_antisymm (hw i j hij) hle
    refine ⟨Sum.inr ⟨(i,j),by simp [orderedPairs,hij.1]⟩,?_⟩
    change F.epsSlotPath (slotOf F.reference a k j) eps (t j) -
      F.epsSlotPath (slotOf F.reference a k i) eps (t i)=0
    rw [←epsChart_position_closed F a k eps t j (ht.1 j),
      ←epsChart_position_closed F a k eps t i (ht.1 i),hij.2,heq,sub_self]
  · push_neg at h
    obtain ⟨i,hi⟩ := h
    have eq : cellTranslate k t i=0 ∨ cellTranslate k t i=(arcPieces F.reference (a i):ℝ) := by
      have H := hb i
      by_contra! hn
      exact hi ⟨lt_of_le_of_ne H.1 hn.1.symm,lt_of_le_of_ne H.2 hn.2⟩
    rcases eq with h0|h1
    · refine ⟨Sum.inl (i,Sum.inl false),?_⟩
      change F.epsSlotPath (slotOf F.reference a k i) eps (t i)-F.xPoint (Sum.inl false)=0
      rw [←epsChart_position_closed F a k eps t i (ht.1 i),h0,epsArc_start F _ eps he,sub_self]
    · refine ⟨Sum.inl (i,terminalPuncture (a i)),?_⟩
      change F.epsSlotPath (slotOf F.reference a k i) eps (t i)-F.xPoint (terminalPuncture (a i))=0
      rw [←epsChart_position_closed F a k eps t i (ht.1 i),h1,epsArc_end F _ eps he,sub_self]

theorem epsMovingFluxTrace_eq_zero_of_distance_zero (src : EpsilonLogSource F a L LP)
    (c : ℝ) (label : Fin n→StagePuncture E) (i : Fin n) (eps : ℝ) (he : eps∈F.interval)
    (t : Fin n→ℝ) (f : CellFactor (StagePuncture E) n) (hz : epsDistance F a k L LP eps t f=0) :
    epsMovingFluxTrace F a k L LP c label i eps t=0 := by
  apply epsMovingFluxTrace_off
  intro h
  exact Complex.exp_ne_zero _ ((epsChart_face_factorExp F a k L LP src eps he t h f).trans hz)

theorem epsMovingFluxTrace_continuousAt_of_distance_zero (src : EpsilonLogSource F a L LP)
    (c B V : ℝ) (hc : 2<c) (hB : 1≤B) (hV : 0≤V) (bounds : EpsilonUpperBounds F B V)
    (label : Fin n→StagePuncture E) (i : Fin n) (eps : ℝ) (he : eps∈F.interval)
    (t : Fin n→ℝ) (f : CellFactor (StagePuncture E) n) (hz : epsDistance F a k L LP eps t f=0) :
    ContinuousAt (epsMovingFluxTrace F a k L LP c label i eps) t := by
  change Tendsto _ (𝓝 t) (𝓝 _)
  rw [epsMovingFluxTrace_eq_zero_of_distance_zero F a k L LP src c label i eps he t f hz]
  have H : Tendsto (fun u=>epsDistance F a k L LP eps u f) (𝓝 t) (𝓝 0) := by
    rw [←hz]
    exact (epsDistance_continuous F a k L LP eps f).continuousAt
  let M := (Fintype.card (Equiv.Perm (Fin n)):ℝ)*cellKernelBound n (StagePuncture E) c B *
    (2*V)*∏ j ∈ Finset.univ.erase i,V
  apply squeeze_zero_norm (a:=fun u=>M*‖epsDistance F a k L LP eps u f‖)
  · exact fun u=>epsMovingFluxTrace_linear_bound F a k L LP src c B V hc hB hV bounds label i eps he u f
  · simpa using (tendsto_const_nhds (x:=M)).mul H.norm

theorem epsFlux_continuousOn_face (src : EpsilonLogSource F a L LP)
    (c : ℝ) (label : Fin n→StagePuncture E) (i : Fin n) (eps : ℝ) (he : eps∈F.interval) :
    ContinuousOn ((F.epsChart a k L LP).sumFlux c label i eps) (movingFaceDomain F.reference a k) := by
  have H := jointChart_sumFlux_continuous
    (epsChart_jointContinuous F a k L LP src.punctureContinuous src.pairContinuous)
    (epsChart_jointDisjoint F a k L LP) c label i
  let f : (Fin n→ℝ)→ℝ×(Fin n→ℝ) := fun t=>(eps,t)
  have hmap : MapsTo f (movingFaceDomain F.reference a k) (epsFaceDomain F a k) := fun t ht=>⟨he,ht⟩
  have hf : ContinuousOn f (movingFaceDomain F.reference a k) := (continuous_const.prodMk continuous_id).continuousOn
  change ContinuousOn ((fun z : ℝ×(Fin n→ℝ)=>(F.epsChart a k L LP).sumFlux c label i z.1 z.2) ∘ f)
    (movingFaceDomain F.reference a k)
  exact H.comp hf hmap

theorem epsMovingFluxTrace_continuousOn_weakCell (src : EpsilonLogSource F a L LP)
    (c : ℝ) (hc : 2<c) (label : Fin n→StagePuncture E) (i : Fin n) (eps : ℝ) (he : eps∈F.interval) :
    ContinuousOn (epsMovingFluxTrace F a k L LP c label i eps)
      (weakUnitChamber (mixedCellOrder (slotOf F.reference a k))) := by
  classical
  let W := weakUnitChamber (mixedCellOrder (slotOf F.reference a k))
  by_cases hk : admissibleCell (arcOrder a) k
  · intro t ht
    by_cases hface : t∈movingFaceDomain F.reference a k
    · let G := cellTranslate k ⁻¹' globalChamber (fun j=>arcPieces F.reference (a j)) (arcOrder a)
      have hG : G∈𝓝 t := ((globalChamber_open _ _).preimage (cellTranslate_continuous k)).mem_nhds hface.2
      have hdom : movingFaceDomain F.reference a k∈𝓝[W] t := by
        have H : W∩G∈𝓝[W] t := inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hG)
        apply Filter.mem_of_superset H
        intro u hu
        exact ⟨hu.1.1,hu.2⟩
      have Hcont := epsFlux_continuousOn_face F a k L LP src c label i eps he
      have HC := (Hcont t hface).mono_of_mem_nhdsWithin hdom
      apply HC.congr_of_eventuallyEq
      · filter_upwards [hdom] with u hu
        exact epsMovingFluxTrace_on F a k L LP c label i eps u hu
      · exact epsMovingFluxTrace_on F a k L LP c label i eps t hface
    · obtain ⟨f,hf⟩ := eps_closedCell_off_face_zeroDistance F a k L LP hk eps he t ht hface
      obtain ⟨B,V,hB,hV,bounds⟩ := actual_epsilon_upper_bounds F
      exact (epsMovingFluxTrace_continuousAt_of_distance_zero F a k L LP src c B V hc hB hV
        bounds label i eps he t f hf).continuousWithinAt
  · have H : epsMovingFluxTrace F a k L LP c label i eps=(fun _=>(0:ℂ)) := by
      funext t
      apply epsMovingFluxTrace_off
      intro ht
      exact hk (movingFaceDomain_admissible F.reference a k t ht)
    rw [H]
    exact continuousOn_const

theorem epsMovingFluxTrace_corner_congr (l : cellOf F.reference a) (c : ℝ)
    (label : Fin n→StagePuncture E) (i : Fin n) (eps : ℝ) (u v : Fin n→ℝ)
    (hu : ∀ j,u j∈Icc (0:ℝ) 1) (hv : ∀ j,v j∈Icc (0:ℝ) 1)
    (he : cellTranslate k u=cellTranslate l v)
    (hother : ∀ j≠i,(k j).val=(l j).val ∧ u j=v j) :
    epsMovingFluxTrace F a k L LP c label i eps u=epsMovingFluxTrace F a l L LP c label i eps v := by
  have H := movingFaceDomain_corner_iff F.reference a k l u v hu hv he
  by_cases h : u∈movingFaceDomain F.reference a k
  · rw [epsMovingFluxTrace_on F a k L LP c label i eps u h,
      epsMovingFluxTrace_on F a l L LP c label i eps v (H.mp h)]
    apply MovingCell.sumFlux_corner_congr
    · rfl
    · funext j
      change F.epsSlotPath (slotOf F.reference a k j) eps (u j)=F.epsSlotPath (slotOf F.reference a l j) eps (v j)
      rw [←epsChart_position_closed F a k eps u j (hu j),←epsChart_position_closed F a l eps v j (hv j),he]
    · change sheetLogs n (L (eps,cellTranslate k u))
        (fun q=>LP (eps,cellTranslate k u) q+(Real.pi:ℂ)*Complex.I) =
        sheetLogs n (L (eps,cellTranslate l v)) (fun q=>LP (eps,cellTranslate l v) q+(Real.pi:ℂ)*Complex.I)
      rw [he]
    · rfl
    · change F.epsSlotVelocity (slotOf F.reference a k i) eps (u i) =
        F.epsSlotVelocity (slotOf F.reference a l i) eps (v i)
      have H : (fun r=>F.epsSlotPath (slotOf F.reference a k i) r (u i)) =
          fun r=>F.epsSlotPath (slotOf F.reference a l i) r (v i) := by
        funext r
        rw [←epsChart_position_closed F a k r u i (hu i),←epsChart_position_closed F a l r v i (hv i),he]
      have hd := F.epsSlotPath_e (slotOf F.reference a k i) eps (u i)
      rw [H] at hd
      exact hd.unique (F.epsSlotPath_e (slotOf F.reference a l i) eps (v i))
    · intro j hj
      obtain ⟨Hk,Hu⟩ := hother j hj
      change F.epsSlotTangent (slotOf F.reference a k j) eps (u j)=F.epsSlotTangent (slotOf F.reference a l j) eps (v j)
      simp only [slotOf,Hk,Hu]
  · rw [epsMovingFluxTrace_off F a k L LP c label i eps u h,
      epsMovingFluxTrace_off F a l L LP c label i eps v (fun hv=>h (H.mpr hv))]

theorem epsFluxTrace_uniform_weak (src : EpsilonLogSource F a L LP)
    (c B V : ℝ) (hc : 2<c) (hB : 1≤B) (hV : 0≤V) (bounds : EpsilonUpperBounds F B V)
    (label : Fin n→StagePuncture E) (i : Fin n) (eps : ℝ) (he : eps∈F.interval)
    (t : Fin n→ℝ) (ht : t∈weakUnitChamber (mixedCellOrder (slotOf F.reference a k))) :
    ‖epsMovingFluxTrace F a k L LP c label i eps t‖ ≤
      ((Fintype.card (Equiv.Perm (Fin n)):ℝ)*cellKernelBound n (StagePuncture E) c B *
        (2*V)*∏ j ∈ Finset.univ.erase i,V)*B := by
  let f : CellFactor (StagePuncture E) n := Sum.inl (i,Sum.inl false)
  have H := epsMovingFluxTrace_linear_bound F a k L LP src c B V hc hB hV bounds label i eps he t f
  have hb := bounds.chart_bounds F hV a k L LP eps ⟨he.1.le,he.2.le⟩ t ht.1
  apply H.trans
  apply mul_le_mul_of_nonneg_left (hb.dist f)
  unfold cellKernelBound
  positivity

end
end AVCheck.ActualEpsilonFlux
