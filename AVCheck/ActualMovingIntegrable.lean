import AVCheck.ActualMovingEndpoint

namespace AVCheck.ActualMovingIntegrable
noncomputable section
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory
open scoped BigOperators
open AVCheck.ActualMovingContour AVCheck.ActualMovingCells AVCheck.ActualMovingEndpoint
open AVCheck.ActualPeriods AVCheck.ActualHorizontalTransport AVCheck.ActualContourTransport
open AVCheck.ActualMovingCells.GrowthStage
open AVCheck.ActualMovingContour.ExchangeParams
open AVCheck.ActualMovingContour.ExchangeParams.GrowthStage

variable {p : ExchangeParams} {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
variable (S : p.GrowthStage E)

theorem globalWeightedKernel_real_integrable (a : Fin n→ArcLabel E)
    (label : Fin n→StagePuncture E) (pairs : Finset (Fin n×Fin n))
    (hpairs : ∀ q∈pairs, q.1<q.2)
    (L : (Fin n→ℝ)→Fin n→StagePuncture E→ℂ)
    (LP : (Fin n→ℝ)→(Fin n×Fin n)→ℂ)
    (hL : ∀ i j, ContinuousOn (fun t => L t i j) (globalChamber (fun i => arcPieces S (a i)) (arcOrder a)))
    (hLP : ∀ q∈pairs, ContinuousOn (fun t => LP t q) (globalChamber (fun i => arcPieces S (a i)) (arcOrder a)))
    (hexp : ∀ t∈globalChamber (fun i => arcPieces S (a i)) (arcOrder a), ∀ i j,
      Complex.exp (L t i j)=globalPunctureDistance S a t i j)
    (hexpp : ∀ t∈globalChamber (fun i => arcPieces S (a i)) (arcOrder a), ∀ q∈pairs,
      Complex.exp (LP t q)=globalPairDistance S a t q)
    (c : ℝ) (hc : 0<c) :
    IntegrableOn (globalWeightedKernel S a label pairs L LP (c:ℂ))
      (globalChamber (fun i => arcPieces S (a i)) (arcOrder a)) := by
  classical
  apply IntegrableOn.congr_set_ae _ (globalCell_partition_ae _ _)
  rw [integrableOn_finite_iUnion]
  intro k
  by_cases hk : admissibleCell (arcOrder a) k
  · let slots := slotOf S a k
    let C := unitChamber (mixedCellOrder slots)
    let μ := (cubeMeasure n).restrict C
    let path (i : Fin n) := S.slotPath (slots i)
    let tangent (i : Fin n) := S.slotTangent (slots i)
    let z (t : Fin n→ℝ) i j := path i (t i)-S.puncture j
    let w (t : Fin n→ℝ) (q : Fin n×Fin n) := path q.1 (t q.1)-path q.2 (t q.2)
    let l (t : Fin n→ℝ) := L (cellTranslate k t)
    let lp (t : Fin n→ℝ) := LP (cellTranslate k t)
    let amp (t : Fin n→ℝ) := ∏ i, tangent i (t i)
    have ha (t : Fin n→ℝ) (ht : t∈C) : cellTranslate k t∈globalChamber (fun i=>arcPieces S (a i)) (arcOrder a) :=
      (openCell_subset_boundaryDomain S a k hk ht).2
    have hZ (t : Fin n→ℝ) (ht : t∈C) : globalPunctureDistance S a (cellTranslate k t) = z t := by
      funext i j
      unfold globalPunctureDistance z path
      rw [arcPath_at_cellTranslate S a k t i (ht.1 i)]
    have hW (t : Fin n→ℝ) (ht : t∈C) : globalPairDistance S a (cellTranslate k t) = w t := by
      funext q
      unfold globalPairDistance w path
      rw [arcPath_at_cellTranslate S a k t q.1 (ht.1 q.1),arcPath_at_cellTranslate S a k t q.2 (ht.1 q.2)]
    have hav (i j) (u : ℝ) (hu : u∈Ioo (0:ℝ) 1) : path i u≠S.puncture j := by
      intro e
      have H := S.slotPunctureRotation_positive (slots i) (slotOf_valid S a k i) j hu
      change S.slotPath (slots i) u = S.puncture j at e
      rw [e,sub_self,mul_zero,Complex.zero_re] at H
      exact (lt_irrefl _ H)
    obtain ⟨A,B,D,hA,hB,hD,Hchart⟩ := finite_piece_kernel_chart path S.puncture label pairs
      (fun i=>S.slotPath_continuous (slots i)) (fun i=>tangent i 0) (fun i=>tangent i 1)
      (fun i=>S.slotPath_hasDerivAt (slots i) 0) (fun i=>S.slotPath_hasDerivAt (slots i) 1)
      (fun i=>S.slotTangent_nonzero (slots i) 0) (fun i=>S.slotTangent_nonzero (slots i) 1) hav
    have hch : ∀ᵐ t ∂μ, KernelChart label pairs (z t) (l t) (w t) (lp t) t A B D := by
      filter_upwards [ae_restrict_mem (μ:=cubeMeasure n) (unitChamber_measurable _)] with t ht
      apply Hchart t (l t) (lp t) ht.1
      · intro i j
        change Complex.exp (l t i j) = z t i j
        rw [←hZ t ht]
        exact hexp _ (ha t ht) i j
      · intro q hq
        change Complex.exp (lp t q) = w t q
        rw [←hW t ht]
        exact hexpp _ (ha t ht) q hq
    have hLC (i j) : ContinuousOn (fun t=>l t i j) C :=
      (hL i j).comp (cellTranslate_continuous k).continuousOn ha
    have hLPC (q) (hq : q∈pairs) : ContinuousOn (fun t=>lp t q) C :=
      (hLP q hq).comp (cellTranslate_continuous k).continuousOn ha
    have hzC (i j) : Continuous (fun t=>z t i j) :=
      ((S.slotPath_continuous (slots i)).comp (continuous_apply i)).sub continuous_const
    have hrat : ContinuousOn (fun t=>rationalPoleProduct label (z t)) C := by
      unfold rationalPoleProduct
      exact continuousOn_finset_prod _ (fun i _=>(hzC i (label i)).continuousOn.inv₀
        (fun t ht=>sub_ne_zero.mpr (hav i (label i) (t i) (ht.1 i))))
    have hsum : ContinuousOn (fun t=>periodLogSum (l t) pairs (lp t)) C := by
      unfold periodLogSum
      exact (continuousOn_finset_sum _ (fun i _=>continuousOn_finset_sum _ (fun j _=>hLC i j))).add
        (continuousOn_const.mul (continuousOn_finset_sum _ hLPC))
    have hmeas : AEStronglyMeasurable (fun t=>periodKernel (fun _=>c) label (z t) (l t) c pairs (lp t)) μ := by
      simp_rw [periodKernel_as_weightedExp]
      exact (hrat.mul (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hsum))).aestronglyMeasurable
        (unitChamber_measurable _)
    have hInt := periodKernel_integrable_chamber (fun _=>c) (fun _=>hc) label c hc pairs A B D
      hA hB hD C z l w lp hch hmeas
    have hamp : Continuous amp := continuous_finset_prod _ (fun i _ => (S.slotTangent_continuous (slots i)).comp (continuous_apply i))
    have Hbound : ∀ i, ∃ M:ℝ, 0≤M ∧ ∀ u∈Icc (0:ℝ) 1, ‖tangent i u‖≤M := by
      intro i
      obtain ⟨u,hu,H⟩ := isCompact_Icc.exists_isMaxOn
        (show (Icc (0:ℝ) 1).Nonempty from ⟨0,by norm_num⟩) (S.slotTangent_continuous (slots i)).norm.continuousOn
      exact ⟨_,norm_nonneg _,H⟩
    choose M hM HM using Hbound
    have hbound : ∀ᵐ t ∂μ, ‖amp t‖≤ ∏ i,M i := by
      filter_upwards [ae_restrict_mem (μ:=cubeMeasure n) (unitChamber_measurable _)] with t ht
      unfold amp
      rw [norm_prod]
      exact Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun i _=> HM i (t i) ⟨(ht.1 i).1.le,(ht.1 i).2.le⟩)
    have H : Integrable (fun t=>amp t * periodKernel (fun _=>c) label (z t) (l t) c pairs (lp t)) μ := by
      apply ((hInt.norm).const_mul (∏ i,M i)).mono'
        (hamp.aestronglyMeasurable.mul hmeas)
      filter_upwards [hbound] with t ht
      change ‖amp t * _‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    have Hlocal : IntegrableOn (globalWeightedKernel S a label pairs L LP (c:ℂ) ∘ cellTranslate k)
        C (cubeMeasure n) := by
      apply H.congr
      filter_upwards [ae_restrict_mem (μ:=cubeMeasure n) (unitChamber_measurable _)] with t ht
      have he : (∏ i,arcTangent S (a i) (cellTranslate k t i))=amp t := by
        apply Finset.prod_congr rfl
        intro i hi
        exact arcTangent_at_cellTranslate S a k t i (ht.1 i)
      change amp t * periodKernel (fun _=>c) label (z t) (l t) c pairs (lp t) =
        globalWeightedKernel S a label pairs L LP (c:ℂ) (cellTranslate k t)
      unfold globalWeightedKernel
      rw [hZ t ht,he,periodKernel_as_weightedExp]
      unfold weightedExp l lp
      ring
    have HT := (cellTranslate_measurePreserving k).restrict_preimage (globalCell_measurable (arcOrder a) k)
    rw [cellTranslate_preimage (arcOrder a) k,if_pos hk,localOrder_eq_mixed S,←cubeMeasure_restrict_unitChamber] at HT
    exact (HT.integrable_comp_emb (cellTranslate k).measurableEmbedding).mp Hlocal
  · rw [inadmissibleCell_empty _ _ hk]
    exact integrableOn_empty

theorem globalCellPeriod_eq_real_integral (a : Fin n→ArcLabel E)
    (label : Fin n→StagePuncture E) (pairs : Finset (Fin n×Fin n))
    (hpairs : ∀ q∈pairs, q.1<q.2)
    (L : (Fin n→ℝ)→Fin n→StagePuncture E→ℂ)
    (LP : (Fin n→ℝ)→(Fin n×Fin n)→ℂ)
    (hL : ∀ i j, ContinuousOn (fun t => L t i j) (globalChamber (fun i => arcPieces S (a i)) (arcOrder a)))
    (hLP : ∀ q∈pairs, ContinuousOn (fun t => LP t q) (globalChamber (fun i => arcPieces S (a i)) (arcOrder a)))
    (hexp : ∀ t∈globalChamber (fun i => arcPieces S (a i)) (arcOrder a), ∀ i j,
      Complex.exp (L t i j)=globalPunctureDistance S a t i j)
    (hexpp : ∀ t∈globalChamber (fun i => arcPieces S (a i)) (arcOrder a), ∀ q∈pairs,
      Complex.exp (LP t q)=globalPairDistance S a t q)
    (c : ℝ) (hc : 0<c) :
    globalCellPeriod S a label pairs L LP (c:ℂ) =
      ∫ t in globalChamber (fun i => arcPieces S (a i)) (arcOrder a),
        globalWeightedKernel S a label pairs L LP (c:ℂ) t :=
  globalCellPeriod_eq_integral S a label pairs L LP (c:ℂ)
    (globalWeightedKernel_real_integrable S a label pairs hpairs L LP hL hLP hexp hexpp c hc)

/-- For positive real coupling, the analytic finite-cell period is
literally the original contour integral, not merely a formal sum.
The same sheet is used for all the permuted label assignments. -/
theorem globalAveragedCellPeriod_eq_real_integral (a : Fin n→ArcLabel E)
    (label : Fin n→StagePuncture E) (pairs : Finset (Fin n×Fin n))
    (hpairs : ∀ q∈pairs, q.1<q.2)
    (L : (Fin n→ℝ)→Fin n→StagePuncture E→ℂ)
    (LP : (Fin n→ℝ)→(Fin n×Fin n)→ℂ)
    (hL : ∀ i j, ContinuousOn (fun t => L t i j) (globalChamber (fun i => arcPieces S (a i)) (arcOrder a)))
    (hLP : ∀ q∈pairs, ContinuousOn (fun t => LP t q) (globalChamber (fun i => arcPieces S (a i)) (arcOrder a)))
    (hexp : ∀ t∈globalChamber (fun i => arcPieces S (a i)) (arcOrder a), ∀ i j,
      Complex.exp (L t i j)=globalPunctureDistance S a t i j)
    (hexpp : ∀ t∈globalChamber (fun i => arcPieces S (a i)) (arcOrder a), ∀ q∈pairs,
      Complex.exp (LP t q)=globalPairDistance S a t q)
    (c : ℝ) (hc : 0<c) :
    globalAveragedCellPeriod S a label pairs L LP (c:ℂ) =
      ∫ t in globalChamber (fun i => arcPieces S (a i)) (arcOrder a),
        ((n.factorial:ℂ)⁻¹)*∑ π : Equiv.Perm (Fin n),
          globalWeightedKernel S a (label ∘ π) pairs L LP (c:ℂ) t := by
  unfold globalAveragedCellPeriod
  rw [integral_const_mul,integral_finset_sum]
  · congr 1
    apply Finset.sum_congr rfl
    intro π _
    exact globalCellPeriod_eq_real_integral S a (label ∘ π) pairs hpairs L LP hL hLP hexp hexpp c hc
  · intro π _
    exact globalWeightedKernel_real_integrable S a (label ∘ π) pairs hpairs L LP hL hLP hexp hexpp c hc


end
end AVCheck.ActualMovingIntegrable
