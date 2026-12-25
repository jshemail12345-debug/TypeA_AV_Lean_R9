import AVCheck.ActualExchangeGlobalLimit
import AVCheck.ActualExchangePhaseLimit
import AVCheck.ActualExchangeAnalytic
import AVCheck.ActualExchangeLimitNonzero
import AVCheck.ActualExchangeSourceOrder

/-! Uniform actual five-piece cell estimates in the positive-growth
open range c>2. This range suffices for exchange identities by
holomorphy on Re c>0. No inverse-distance constants uniform in the
shrinking gap are required: every pole is absorbed by its own
positive branch exponent before taking the modulus. -/

namespace AVCheck.ActualExchangeCellLimits
noncomputable section
open Set Filter MeasureTheory Complex
open scoped BigOperators Topology
open AVCheck.ActualExchangeGlobalLimit AVCheck.ActualExchangeLimit AVCheck.ActualExchangeChambers
open AVCheck.ActualEpsilonMotion AVCheck.ActualEpsilonMotion.EpsilonFamily
open AVCheck.ActualEpsilonBounds AVCheck.ActualEpsilonFlux AVCheck.ActualEpsilonEndpoint
open AVCheck.ActualMovingEndpoint AVCheck.ActualMovingIntegrable
open AVCheck.ActualMovingChartBounds AVCheck.ActualMovingChart
open AVCheck.ActualMovingCells AVCheck.ActualMovingCells.GrowthStage
open AVCheck.ActualMovingContour AVCheck.ActualMovingContour.ExchangeParams
open AVCheck.ActualMovingContour.ExchangeParams.GrowthStage
open AVCheck.ActualMovingHorizontal AVCheck.ActualHorizontalTransport
open AVCheck.ActualContourTransport AVCheck.ActualPeriods TypeAAV.ActualRadial
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
variable (F : EpsilonFamily E) (labels : Fin (n+1)→ArcLabel E)
variable (L : (ℝ×(Fin (n+1)→ℝ))→Fin (n+1)→StagePuncture E→ℂ)
variable (LP : (ℝ×(Fin (n+1)→ℝ))→(Fin (n+1)×Fin (n+1)→ℂ))

/-- The parameter-independent parameter chamber of a literal cell. -/
def epsilonCellDomain (k : cellOf F.reference labels) : Set (Fin (n+1)→ℝ) :=
  unitChamber (mixedCellOrder (slotOf F.reference labels k))

/-- Literal global integrand restricted to a fixed five-piece cell. -/
def epsilonCellIntegrand (k : cellOf F.reference labels)
    (l : Fin (n+1)→StagePuncture E) (c eps : ℝ) (he : eps∈F.interval)
    (t : Fin (n+1)→ℝ) : ℂ :=
  globalWeightedKernel (F.stage eps he) labels l (orderedPairs (n+1))
    (fun v=>L (eps,v)) (fun v=>LP (eps,v)) (c:ℂ) (cellTranslate k t)

theorem pairPhase_real_norm (m : ℕ) (c : ℝ) : ‖pairPhase m (c:ℂ)‖=1 := by
  rw [pairPhase,Complex.norm_exp]
  have hre : (2*(c:ℂ)*((orderedPairs m).card:ℂ)*(Real.pi:ℂ)*Complex.I).re=0 := by
    simp [Complex.mul_re,Complex.mul_im]
  rw [hre,Real.exp_zero]

/-- Relating the flux-compatible local chart to the literal global
integrand changes no modulus for real coupling. -/
theorem epsilonCellIntegrand_norm (k : cellOf F.reference labels)
    (l : Fin (n+1)→StagePuncture E) (c eps : ℝ) (he : eps∈F.interval)
    (t : Fin (n+1)→ℝ) (ht : t∈epsilonCellDomain F labels k) :
    ‖epsilonCellIntegrand F labels L LP k l c eps he t‖ =
      ‖(F.epsChart labels k L LP).pulled c l eps t‖ := by
  rw [epsChart_pulled_eq_global F labels L LP k l c eps he t ht.1,
    norm_mul,pairPhase_real_norm,one_mul]
  rfl

theorem epsilonCellIntegrand_measurable (src : EpsilonLogSource F labels L LP)
    (k : cellOf F.reference labels) (hk : admissibleCell (arcOrder labels) k)
    (l : Fin (n+1)→StagePuncture E) (c eps : ℝ) (he : eps∈F.interval) :
    AEStronglyMeasurable (epsilonCellIntegrand F labels L LP k l c eps he)
      ((cubeMeasure (n+1)).restrict (epsilonCellDomain F labels k)) := by
  let C := epsilonCellDomain F labels k
  have Hc := jointChart_pulled_continuous
    (epsChart_jointContinuous F labels k L LP src.punctureContinuous src.pairContinuous)
    (epsChart_jointDisjoint F labels k L LP) c l
  let f : (Fin (n+1)→ℝ)→ℝ×(Fin (n+1)→ℝ) := fun t=>(eps,t)
  have hm : MapsTo f C (epsFaceDomain F labels k) :=
    fun t ht=>epsFaceDomain_contains_open F labels k hk eps he t ht
  have hf : ContinuousOn f C := (continuous_const.prodMk continuous_id).continuousOn
  have H := (Hc.comp hf hm).aestronglyMeasurable (μ:=cubeMeasure (n+1)) (unitChamber_measurable _)
  have H' := H.const_mul ((pairPhase (n+1) (c:ℂ))⁻¹)
  apply H'.congr
  filter_upwards [ae_restrict_mem (μ:=cubeMeasure (n+1)) (unitChamber_measurable (mixedCellOrder (slotOf F.reference labels k)))] with t ht
  change (pairPhase (n+1) (c:ℂ))⁻¹ * (F.epsChart labels k L LP).pulled c l eps t =
    epsilonCellIntegrand F labels L LP k l c eps he t
  rw [epsChart_pulled_eq_global F labels L LP k l c eps he t ht.1,←mul_assoc,
    inv_mul_cancel₀ (pairPhase_ne_zero _ _),one_mul]
  rfl

theorem epsilonCellIntegrand_uniform_bound (src : EpsilonLogSource F labels L LP)
    (k : cellOf F.reference labels) (hk : admissibleCell (arcOrder labels) k)
    (l : Fin (n+1)→StagePuncture E) (c : ℝ) (hc : 2<c)
    (B V : ℝ) (hB : 1≤B) (hV : 0≤V) (bounds : EpsilonUpperBounds F B V)
    (eps : ℝ) (he : eps∈F.interval) (t : Fin (n+1)→ℝ)
    (ht : t∈epsilonCellDomain F labels k) :
    ‖epsilonCellIntegrand F labels L LP k l c eps he t‖≤
      pulledBound (n+1) (StagePuncture E) c B V := by
  rw [epsilonCellIntegrand_norm F labels L LP k l c eps he t ht]
  exact (F.epsChart labels k L LP).pulled_norm_bound c B V hc hB hV l eps t
    (F.epsChart_regular labels k hk L LP src.punctureContinuous src.pairContinuous
      src.punctureExp src.pairExp eps he t ht)
    (bounds.chart_bounds F hV labels k L LP eps ⟨he.1.le,he.2.le⟩ t
      (fun i=>⟨(ht.1 i).1.le,(ht.1 i).2.le⟩))

theorem epsilonCellIntegrand_integrable (src : EpsilonLogSource F labels L LP)
    (k : cellOf F.reference labels) (hk : admissibleCell (arcOrder labels) k)
    (l : Fin (n+1)→StagePuncture E) (c : ℝ) (hc : 2<c)
    (eps : ℝ) (he : eps∈F.interval) :
    IntegrableOn (epsilonCellIntegrand F labels L LP k l c eps he)
      (epsilonCellDomain F labels k) (cubeMeasure (n+1)) := by
  haveI : IsFiniteMeasure (cubeMeasure (n+1)) := by unfold cubeMeasure; infer_instance
  obtain ⟨B,V,hB,hV,bounds⟩ := actual_epsilon_upper_bounds F
  apply (integrable_const (μ:=(cubeMeasure (n+1)).restrict (epsilonCellDomain F labels k))
    (pulledBound (n+1) (StagePuncture E) c B V)).mono'
      (epsilonCellIntegrand_measurable F labels L LP src k hk l c eps he)
  filter_upwards [ae_restrict_mem (μ:=cubeMeasure (n+1)) (unitChamber_measurable (mixedCellOrder (slotOf F.reference labels k)))] with t ht
  exact epsilonCellIntegrand_uniform_bound F labels L LP src k hk l c hc B V hB hV bounds eps he t ht

/-- Tangent bound for each of the two genuine disappearing pieces. -/
theorem epsilon_shrinking_tangent (eps : ℝ) (he : eps∈F.interval)
    (u : ℝ) (hu : u∈Icc (0:ℝ) 1) (j : Slot E)
    (hj : j=Sum.inl Piece.circ ∨ j=Sum.inl Piece.connect) :
    ‖F.epsSlotTangent j eps u‖ ≤ eps*(F.x*Real.pi+F.b) := by
  have hx : 0<F.x := F.δpos.trans_le F.δx
  have hb : 0<F.b := F.δpos.trans_le F.δb
  rcases hj with rfl|rfl
  · change ‖F.epsTangent Piece.circ eps u‖≤_
    rw [F.epsTangent_eq_piece eps he, (circle_distance_tangent (F.params eps he) u).2]
    change eps*F.x*Real.pi≤_
    nlinarith [mul_nonneg he.1.le hb.le]
  · change ‖F.epsTangent Piece.connect eps u‖≤_
    rw [F.epsTangent_eq_piece eps he]
    have H := (connector_distance_tangent (F.params eps he) u hu).2.2
    change ‖(F.params eps he).tangent Piece.connect u‖≤eps*F.b at H
    exact H.trans (by nlinarith [mul_nonneg he.1.le (mul_pos hx Real.pi_pos).le])

/-- The complete original period kernel (all variables and all pair
factors), on a cell with a shrinking slot, has an O(epsilon) bound
uniform on the entire unit chamber. -/
theorem epsilonCellIntegrand_shrinking_bound (src : EpsilonLogSource F labels L LP)
    (k : cellOf F.reference labels) (hk : admissibleCell (arcOrder labels) k)
    (l : Fin (n+1)→StagePuncture E) (c : ℝ) (hc : 2<c)
    (B V : ℝ) (hB : 1≤B) (hV : 0≤V) (bounds : EpsilonUpperBounds F B V)
    (i : Fin (n+1))
    (hi : slotOf F.reference labels k i=Sum.inl Piece.circ ∨
      slotOf F.reference labels k i=Sum.inl Piece.connect)
    (eps : ℝ) (he : eps∈F.interval) (t : Fin (n+1)→ℝ)
    (ht : t∈epsilonCellDomain F labels k) :
    ‖epsilonCellIntegrand F labels L LP k l c eps he t‖≤
      eps*(cellKernelBound (n+1) (StagePuncture E) c B *
        (F.x*Real.pi+F.b) * ∏ _j∈Finset.univ.erase i,V) := by
  classical
  let C := F.epsChart labels k L LP
  have hreg := F.epsChart_regular labels k hk L LP src.punctureContinuous
    src.pairContinuous src.punctureExp src.pairExp eps he t ht
  have H := bounds.chart_bounds F hV labels k L LP eps ⟨he.1.le,he.2.le⟩ t
    (fun j=>⟨(ht.1 j).1.le,(ht.1 j).2.le⟩)
  have hK := C.kernel_norm_bound c B hc hB l eps t hreg H.dist
  have hconst : 0 ≤ cellKernelBound (n+1) (StagePuncture E) c B := by
    unfold cellKernelBound
    positivity
  have hti : ‖C.tan i eps (t i)‖≤eps*(F.x*Real.pi+F.b) :=
    epsilon_shrinking_tangent F eps he (t i) ⟨(ht.1 i).1.le,(ht.1 i).2.le⟩ _ hi
  have hT : (∏ j,‖C.tan j eps (t j)‖) ≤
      (eps*(F.x*Real.pi+F.b))*∏ _j∈Finset.univ.erase i,V := by
    rw [←Finset.mul_prod_erase Finset.univ (fun j=>‖C.tan j eps (t j)‖) (Finset.mem_univ i)]
    exact mul_le_mul hti (Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun j _=>H.tan j))
      (Finset.prod_nonneg (fun _ _=>norm_nonneg _))
      ((norm_nonneg _).trans hti)
  rw [epsilonCellIntegrand_norm F labels L LP k l c eps he t ht]
  change ‖C.pulled c l eps t‖≤_
  rw [MovingCell.pulled,norm_mul,norm_prod]
  calc
    _ ≤ cellKernelBound (n+1) (StagePuncture E) c B *
          ((eps*(F.x*Real.pi+F.b))*∏ _j∈Finset.univ.erase i,V) :=
      mul_le_mul hK hT (Finset.prod_nonneg (fun _ _=>norm_nonneg _)) hconst
    _ = _ := by ring

/-- Actual shrinking-variable sector integrals vanish without assuming
any pointwise branch-sheet limit in the disappearing sector. -/
theorem epsilonCellIntegral_shrinking_tendsto (src : EpsilonLogSource F labels L LP)
    (k : cellOf F.reference labels) (hk : admissibleCell (arcOrder labels) k)
    (l : Fin (n+1)→StagePuncture E) (c : ℝ) (hc : 2<c)
    (i : Fin (n+1))
    (hi : slotOf F.reference labels k i=Sum.inl Piece.circ ∨
      slotOf F.reference labels k i=Sum.inl Piece.connect)
    (eps : ℕ→ℝ) (he : ∀ N,eps N∈F.interval) (hlim : Tendsto eps atTop (𝓝 0)) :
    Tendsto (fun N=>∫ t in epsilonCellDomain F labels k,
      epsilonCellIntegrand F labels L LP k l c (eps N) (he N) t ∂cubeMeasure (n+1))
      atTop (𝓝 0) := by
  classical
  obtain ⟨B,V,hB,hV,bounds⟩ := actual_epsilon_upper_bounds F
  let C := cellKernelBound (n+1) (StagePuncture E) c B *
        (F.x*Real.pi+F.b) * ∏ _j∈Finset.univ.erase i,V
  haveI : IsFiniteMeasure (cubeMeasure (n+1)) := by unfold cubeMeasure; infer_instance
  apply vanishing_sector_integral ((cubeMeasure (n+1)).restrict (epsilonCellDomain F labels k))
    1 (by norm_num) eps (fun N=>(he N).1.le) hlim _ (fun _=>C)
    (fun N=>epsilonCellIntegrand_measurable F labels L LP src k hk l c (eps N) (he N))
    (integrable_const C)
  intro N
  filter_upwards [ae_restrict_mem (μ:=cubeMeasure (n+1)) (unitChamber_measurable (mixedCellOrder (slotOf F.reference labels k)))] with t ht
  rw [Real.rpow_one]
  exact epsilonCellIntegrand_shrinking_bound F labels L LP src k hk l c hc B V hB hV bounds i hi (eps N) (he N) t ht


/-- A discarded literal piece assignment contains an actual variable
in circle or connector slot, rather than merely a limiting collision. -/
theorem disappearingAssignment_shrinking_slot {a : ℕ}
    (e : LongEnumeration labels a) (f : PieceAssignment a)
    (hf : ¬∀ r,f.val r≠1 ∧ f.val r≠3) :
    ∃ i : Fin (n+1), slotOf F.reference labels
      (assignmentToCell F.reference rfl labels e f) i = Sum.inl Piece.circ ∨
      slotOf F.reference labels
      (assignmentToCell F.reference rfl labels e f) i = Sum.inl Piece.connect := by
  classical
  push_neg at hf
  obtain ⟨r,hr⟩ := hf
  refine ⟨(e r).val,?_⟩
  have H : labels (e r).val=none := (e r).property
  have K : (assignmentToCell F.reference rfl labels e f (e r).val).val=(f.val r).val := by
    simp [assignmentToCell,H]
  by_cases h1 : f.val r=1
  · left
    rw [slotOf,H,slotAt,K,h1]
    rfl
  · right
    rw [slotOf,H,slotAt,K,hr h1]
    rfl

/-- Every genuinely disappearing five-piece term in the actual
factorial-averaged original contour sum tends to zero. This is the
literal hvan input to the endpoint chamber construction. -/
theorem actual_epsilon_piece_vanishes (src : EpsilonLogSource F labels L LP)
    {a : ℕ} (e : LongEnumeration labels a) (l : Fin (n+1)→StagePuncture E)
    (c : ℝ) (hc : 2<c) (eps : ℕ→ℝ) (he : ∀ N,eps N∈F.interval)
    (hlim : Tendsto eps atTop (𝓝 0))
    (f : PieceAssignment a) (hf : ¬∀ r,f.val r≠1 ∧ f.val r≠3) :
    Tendsto (actualPiecePeriod (fun N=>F.params (eps N) (he N))
      (fun N=>F.stage (eps N) (he N)) (fun _=>rfl) labels e l (orderedPairs (n+1))
      (fun N t=>L (eps N,t)) (fun N t=>LP (eps N,t)) c f) atTop (𝓝 0) := by
  classical
  let k := assignmentToCell F.reference rfl labels e f
  have hk : admissibleCell (arcOrder labels) k := assignmentToCell_admissible F.reference rfl labels e f
  obtain ⟨i,hi⟩ := disappearingAssignment_shrinking_slot F labels e f hf
  have H (π : Equiv.Perm (Fin (n+1))) := epsilonCellIntegral_shrinking_tendsto
    F labels L LP src k hk (l∘π) c hc i hi eps he hlim
  have Hsum := tendsto_finset_sum Finset.univ (fun π _=>H π)
  have G := Hsum.const_mul (((n+1).factorial:ℂ)⁻¹)
  simpa only [Finset.sum_const_zero,mul_zero] using G

/-- The complete sum of discarded original cells tends to zero. -/
theorem actual_epsilon_disappearing_total_vanishes (src : EpsilonLogSource F labels L LP)
    {a : ℕ} (e : LongEnumeration labels a) (l : Fin (n+1)→StagePuncture E)
    (c : ℝ) (hc : 2<c) (eps : ℕ→ℝ) (he : ∀ N,eps N∈F.interval)
    (hlim : Tendsto eps atTop (𝓝 0)) :
    Tendsto (disappearingPieceTotal (actualPiecePeriod (fun N=>F.params (eps N) (he N))
      (fun N=>F.stage (eps N) (he N)) (fun _=>rfl) labels e l (orderedPairs (n+1))
      (fun N t=>L (eps N,t)) (fun N t=>LP (eps N,t)) c)) atTop (𝓝 0) :=
  disappearingPieceTotal_vanishes _ (actual_epsilon_piece_vanishes F labels L LP src e l c hc eps he hlim)


/-- Factorial averaging does not enlarge a uniform modulus bound on
the row summands. -/
theorem permutation_average_norm_bound {m : ℕ} (K : Equiv.Perm (Fin m)→ℂ)
    (C : ℝ) (h : ∀ π,‖K π‖≤C) :
    ‖((m.factorial:ℂ)⁻¹)*∑ π,K π‖≤C := by
  classical
  have hpos : 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
  have H : ‖∑ π,K π‖≤(m.factorial:ℝ)*C := by
    calc
      _ ≤ ∑ π,‖K π‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Equiv.Perm (Fin m),C := Finset.sum_le_sum (fun π _=>h π)
      _ = _ := by simp [Fintype.card_perm]
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  calc
    _ ≤ (m.factorial:ℝ)⁻¹*((m.factorial:ℝ)*C) := mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hpos.le)
    _ = C := by field_simp

/-- Literal full local symmetric integrand (rather than a formal
chamber variable). -/
def epsilonAveragedCellIntegrand (k : cellOf F.reference labels)
    (l : Fin (n+1)→StagePuncture E) (c eps : ℝ) (he : eps∈F.interval)
    (t : Fin (n+1)→ℝ) : ℂ :=
  (((n+1).factorial:ℂ)⁻¹)*∑ π : Equiv.Perm (Fin (n+1)),
    epsilonCellIntegrand F labels L LP k (l∘π) c eps he t

theorem epsilonAveragedCellIntegrand_integrable (src : EpsilonLogSource F labels L LP)
    (k : cellOf F.reference labels) (hk : admissibleCell (arcOrder labels) k)
    (l : Fin (n+1)→StagePuncture E) (c : ℝ) (hc : 2<c)
    (eps : ℝ) (he : eps∈F.interval) :
    IntegrableOn (epsilonAveragedCellIntegrand F labels L LP k l c eps he)
      (epsilonCellDomain F labels k) (cubeMeasure (n+1)) := by
  let μ := (cubeMeasure (n+1)).restrict (epsilonCellDomain F labels k)
  let K (π : Equiv.Perm (Fin (n+1))) := epsilonCellIntegrand F labels L LP k (l∘π) c eps he
  have H (π : Equiv.Perm (Fin (n+1))) : Integrable (K π) μ :=
    epsilonCellIntegrand_integrable F labels L LP src k hk (l∘π) c hc eps he
  have G : Integrable (fun t=>∑ π : Equiv.Perm (Fin (n+1)), K π t) μ :=
    integrable_finset_sum Finset.univ (fun π _=>H π)
  exact G.const_mul (((n+1).factorial:ℂ)⁻¹)

theorem epsilonAveragedCellIntegrand_uniform_bound (src : EpsilonLogSource F labels L LP)
    (k : cellOf F.reference labels) (hk : admissibleCell (arcOrder labels) k)
    (l : Fin (n+1)→StagePuncture E) (c : ℝ) (hc : 2<c)
    (B V : ℝ) (hB : 1≤B) (hV : 0≤V) (bounds : EpsilonUpperBounds F B V)
    (eps : ℝ) (he : eps∈F.interval) (t : Fin (n+1)→ℝ)
    (ht : t∈epsilonCellDomain F labels k) :
    ‖epsilonAveragedCellIntegrand F labels L LP k l c eps he t‖≤
      pulledBound (n+1) (StagePuncture E) c B V :=
  permutation_average_norm_bound _ _ (fun π=>epsilonCellIntegrand_uniform_bound F labels L LP src
    k hk (l∘π) c hc B V hB hV bounds eps he t ht)

section SurvivingCell
variable {d j b e : ℕ}
variable (k : cellOf F.reference labels) (ξ : Fin (n+1)≃JointIndex d j b e)
variable (u : Fin (j+1)) (arc : Fin e→E)
variable (l : Fin (n+1)→StagePuncture E) (c eps : ℝ) (he : eps∈F.interval)

/-- Actual survivor kernel expressed in the joint reflected cut
coordinates, with all exterior variables retained. The logarithms are
pulled from the original epsilon-family global log sheets. -/
def epsilonJointKernel (t : JointChart d j b e) : ℂ :=
  jointCellKernel (F.params eps he) u (F.slope ∘ arc) (F.length ∘ arc)
    (actualFactorPowers (I:=StagePuncture E) (cellPairs ξ (orderedPairs (n+1))) c) F.xPoint
    (l ∘ ξ.symm) (pulledJointLogs (F.stage eps he) labels k ξ u (orderedPairs (n+1))
      (fun v=>L (eps,v)) (fun v=>LP (eps,v)) t) t

theorem epsilonJointKernel_eq (hs : cellOrderCompatibility (slotOf F.reference labels k) ξ u arc)
    (t : Fin (n+1)→ℝ) (ht : ∀ i,t i∈Ioo (0:ℝ) 1) :
    epsilonAveragedCellIntegrand F labels L LP k l c eps he t =
      epsilonJointKernel F labels L LP k ξ u arc l c eps he (cellToJoint ξ u t) := by
  unfold epsilonJointKernel epsilonAveragedCellIntegrand epsilonCellIntegrand
  rw [show F.xPoint=(F.stage eps he).puncture from funext (F.xPoint_eq_stage eps he)]
  exact localAveragedKernel_eq_joint (F.stage eps he) rfl labels k ξ u arc hs l
    (orderedPairs (n+1)) (fun v=>L (eps,v)) (fun v=>LP (eps,v)) c t ht

theorem epsilonJointKernel_domain_ae (hs : cellOrderCompatibility (slotOf F.reference labels k) ξ u arc) :
    epsilonCellDomain F labels k =ᶠ[ae (cubeMeasure (n+1))]
      (cellToJoint ξ u ⁻¹' (rawRegion d j b u ×ˢ exteriorRegion arc)) := by
  rw [←chartMeasure_fin]
  filter_upwards [chart_measure_ae_unit (A:=Fin (n+1))] with t ht
  exact propext (cellToJoint_order _ ξ u arc hs t ht)

theorem epsilonJointKernel_source_ae (hs : cellOrderCompatibility (slotOf F.reference labels k) ξ u arc) :
    ∀ᵐ t ∂(jointMeasure d j b e).restrict (rawRegion d j b u ×ˢ exteriorRegion arc),
      (cellToJoint ξ u).symm t∈epsilonCellDomain F labels k := by
  let R := rawRegion d j b u ×ˢ exteriorRegion arc
  have hR : MeasurableSet R := (measurable_rawRegion d j b u).prod (exteriorRegion_measurable arc)
  have HM := (cellToJoint_preserves ξ u).restrict_preimage hR
  have H := epsilonJointKernel_domain_ae F labels k ξ u arc hs
  have HP : ∀ᵐ t ∂(cubeMeasure (n+1)).restrict ((cellToJoint ξ u)⁻¹' R),
      t∈epsilonCellDomain F labels k := by
    filter_upwards [ae_restrict_of_ae H, ae_restrict_mem (μ:=cubeMeasure (n+1))
      (hR.preimage (cellToJoint ξ u).measurable)] with t h ht
    change t∈epsilonCellDomain F labels k
    exact Eq.mpr h ht
  exact (MeasurePreserving.symm (cellToJoint ξ u) HM).quasiMeasurePreserving.ae HP

/-- Genuine integrability of the entire actual joint kernel at every
positive epsilon, deduced from the original parameter-cell measure. -/
theorem epsilonJointKernel_integrable (src : EpsilonLogSource F labels L LP)
    (hk : admissibleCell (arcOrder labels) k) (hc : 2<c)
    (hs : cellOrderCompatibility (slotOf F.reference labels k) ξ u arc) :
    IntegrableOn (epsilonJointKernel F labels L LP k ξ u arc l c eps he)
      (rawRegion d j b u ×ˢ exteriorRegion arc) (jointMeasure d j b e) := by
  let R := rawRegion d j b u ×ˢ exteriorRegion arc
  let U := epsilonCellDomain F labels k
  let K := epsilonJointKernel F labels L LP k ξ u arc l c eps he
  have hR : MeasurableSet R := (measurable_rawRegion d j b u).prod (exteriorRegion_measurable arc)
  have HM := (cellToJoint_preserves ξ u).restrict_preimage hR
  have HI := epsilonAveragedCellIntegrand_integrable F labels L LP src k hk l c hc eps he
  have HA : IntegrableOn (K ∘ cellToJoint ξ u) U (cubeMeasure (n+1)) := by
    apply HI.congr
    filter_upwards [ae_restrict_of_ae (show ∀ᵐ t ∂cubeMeasure (n+1),∀ i,t i∈Ioo (0:ℝ) 1
      from chart_measure_ae_unit (A:=Fin (n+1)))] with t ht
    exact epsilonJointKernel_eq F labels L LP k ξ u arc l c eps he hs t ht
  have HA' := HA.congr_set_ae (epsilonJointKernel_domain_ae F labels k ξ u arc hs).symm
  exact (HM.integrable_comp_emb (cellToJoint ξ u).measurableEmbedding).mp HA'

/-- Uniform full joint-kernel bound, not just the adjacent two-ray
kernel with the exterior variables held constant. -/
theorem epsilonJointKernel_uniform_bound (src : EpsilonLogSource F labels L LP)
    (hk : admissibleCell (arcOrder labels) k) (hc : 2<c)
    (hs : cellOrderCompatibility (slotOf F.reference labels k) ξ u arc)
    (B V : ℝ) (hB : 1≤B) (hV : 0≤V) (bounds : EpsilonUpperBounds F B V) :
    ∀ᵐ t ∂(jointMeasure d j b e).restrict (rawRegion d j b u ×ˢ exteriorRegion arc),
      ‖epsilonJointKernel F labels L LP k ξ u arc l c eps he t‖≤
        pulledBound (n+1) (StagePuncture E) c B V := by
  filter_upwards [epsilonJointKernel_source_ae F labels k ξ u arc hs] with t ht
  have H := epsilonAveragedCellIntegrand_uniform_bound F labels L LP src k hk l c hc B V hB hV bounds
    eps he ((cellToJoint ξ u).symm t) ht
  rw [epsilonJointKernel_eq F labels L LP k ξ u arc l c eps he hs _ ht.1,
    MeasurableEquiv.apply_symm_apply] at H
  exact H

/-- The literal surviving original cell integral equals its complete
joint cut integral without an integrability premise. -/
theorem epsilon_localAveragedCellIntegral_eq_joint (src : EpsilonLogSource F labels L LP)
    (hk : admissibleCell (arcOrder labels) k) (hc : 2<c)
    (hs : cellOrderCompatibility (slotOf F.reference labels k) ξ u arc) :
    localAveragedCellIntegral (F.stage eps he) labels l (orderedPairs (n+1))
      (fun v=>L (eps,v)) (fun v=>LP (eps,v)) (c:ℂ) k =
    ∫ t in rawRegion d j b u ×ˢ exteriorRegion arc,
      epsilonJointKernel F labels L LP k ξ u arc l c eps he t ∂jointMeasure d j b e := by
  unfold epsilonJointKernel
  rw [show F.xPoint=(F.stage eps he).puncture from funext (F.xPoint_eq_stage eps he)]
  exact localAveragedCellIntegral_eq_joint (F.stage eps he) rfl labels k ξ u arc hs l
    (orderedPairs (n+1)) (fun v=>L (eps,v)) (fun v=>LP (eps,v)) c
    (fun π=>epsilonCellIntegrand_integrable F labels L LP src k hk (l∘π) c hc eps he)

end SurvivingCell


section CommonReindex
open AVCheck.ActualExchangePhase AVCheck.ActualExchangePhaseLimit AVCheck.ActualExchangeAnalytic
open AVCheck.ActualPeriodBasis AVCheck.ActualPeriodBasisBridge
open AVCheck.ActualPeriodDilation AVCheck.ActualPeriodIndependence
open AVCheck.ActualCanonicalAnalytic AVCheck.ActualCanonicalEndpoint AVCheck.ActualTransportODE

/-- Changing the order of the puncture labels is invisible to the
symmetric rational kernel. -/
theorem averagedKernel_label_perm {A I : Type*} [Fintype A] [DecidableEq A] [DecidableEq I]
    (x : I→ℂ) (y : A→ℂ) (l : A→I) (τ : Equiv.Perm A) :
    kernelAverage x y (l ∘ τ)=kernelAverage x y l := by
  rw [kernelAverage,kernelAverage,kernelSum_comp x y l τ]

theorem averagedKernel_label_equiv {A A' I : Type*} [Fintype A] [DecidableEq A]
    [Fintype A'] [DecidableEq I]
    (x : I→ℂ) (y : A→ℂ) (l : A'→I) (ξ η : A'≃A) :
    kernelAverage x y (l ∘ ξ.symm)=kernelAverage x y (l ∘ η.symm) := by
  rw [←averagedKernel_label_perm x y (l ∘ η.symm) (ξ.symm.trans η)]
  congr 1
  funext i
  simp [Function.comp_def]

theorem averagedKernel_puncture_equiv {A I J : Type*} [Fintype A] [DecidableEq A]
    [DecidableEq I] [DecidableEq J]
    (x : I→ℂ) (z : J→ℂ) (ι : I≃J) (hz : ∀ i,z (ι i)=x i)
    (y : A→ℂ) (l : A→I) :
    kernelAverage x y l=kernelAverage z y (ι ∘ l) := by
  unfold kernelAverage kernelSum permKernel kernel TypeAAV.Radial.P
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  apply Finset.prod_congr rfl
  intro i _
  simp [Function.comp_def,hz]

variable {d j b e K : ℕ}
variable (η : Fin (n+1)≃JointIndex d j b e)
variable (k : Fin (j+1)→cellOf F.reference labels)
variable (ξ : Fin (j+1)→Fin (n+1)≃JointIndex d j b e)
variable (arc : Fin e→E)
variable (eps : ℕ→ℝ) (he : ∀ m,eps m∈F.interval)
variable (l : Fin (n+1)→StagePuncture E) (c : ℝ)

/-- Full source kernel on a single common factor index set, even
though the literal source order matches vary with the split u. -/
def commonEpsilonKernel (m : ℕ) (u : Fin (j+1)) (t : JointChart d j b e) : ℂ :=
  jointCellKernel (F.params (eps m) (he m)) u (F.slope∘arc) (F.length∘arc)
    (actualFactorPowers (orderedPairsBy (slotKey η)) c) F.xPoint (l ∘ η.symm)
    (commonRawLogs F labels η k ξ L LP eps m u t) t

theorem commonEpsilonKernel_eq (m : ℕ) (u : Fin (j+1)) (t : JointChart d j b e) :
    commonEpsilonKernel F labels L LP η k ξ arc eps he l c m u t=
      epsilonJointKernel F labels L LP (k u) (ξ u) u arc l c (eps m) (he m) t := by
  unfold commonEpsilonKernel epsilonJointKernel jointCellKernel
  rw [commonRawLogs_weight F labels η k ξ L LP eps c m u t,
    jointEpsLogs_eq_pulled F labels (k u) (ξ u) u L LP (eps m,t) (he m),
    averagedKernel_label_equiv _ _ l η (ξ u)]

variable (A B : Fin K) (ext : Fin e→Fin K)
variable (vdir : Fin K→ℂ) (hvdir : ∀ i,‖vdir i‖=1)
variable (hinj : Function.Injective vdir)
variable (assignment : Fin (n+1)→Fin K) (r : Fin K→ℝ)
variable (ι : StagePuncture E≃Fin (K+1))
variable (hz : ∀ i,puncturePoint (rayEndpoints vdir r) (ι i)=F.xPoint i)

include hz in
/-- Common-factor target kernel is exactly the genuine canonical
joint kernel, matching puncture labels via the actual puncture map. -/
theorem commonTargetKernel_eq (t : JointChart d j b e) :
    jointTargetKernel F.x F.R F.b (F.slope∘arc) (F.length∘arc)
      (actualFactorPowers (orderedPairsBy (slotKey η)) c) F.xPoint (l ∘ η.symm)
      (commonTargetLogs η vdir hvdir hinj assignment r ι t) t =
    jointTargetKernel F.x F.R F.b (F.slope∘arc) (F.length∘arc)
      (actualFactorPowers (I:=Fin (K+1)) (cellPairs η (innerPairs (n+1))) c)
      (puncturePoint (rayEndpoints vdir r)) ((ι∘l) ∘ η.symm)
      (canonicalJointLogs η vdir hvdir hinj assignment r t) t := by
  unfold jointTargetKernel commonTargetLogs
  rw [branchWeight_crossEquiv (targetFactorEquiv η ι) _ _ (targetFactorEquiv_powers η ι c),
    averagedKernel_puncture_equiv F.xPoint _ ι hz _ (l ∘ η.symm)]
  rfl

variable (hr : r∈positiveRadii K)
variable (hcompat : targetOrderCompatibility η A B ext assignment)
variable (hgeo : ∀ i,rayEndpoints vdir r (jointTargetArc A B ext i)=
  jointTargetTangents (d:=d) (j:=j) (b:=b) F.x F.R F.b (F.slope∘arc) (F.length∘arc) i)
variable (hext : exteriorRegion ext=exteriorRegion arc)

/-- Literal unnormalised canonical target period row, holomorphic in
the coupling parameter (no matrix determinant at the comparison
values is needed). -/
def canonicalTargetRow (label : Fin (n+1)→Fin (K+1)) (c : ℂ) : ℂ :=
  ∫ t in orderedRayChamber assignment,
    weightedExp (averagedParameterAmplitude (canonicalRaySheet vdir hvdir hinj assignment) label r t)
      (parameterLog (canonicalRaySheet vdir hvdir hinj assignment) r t) c ∂cubeMeasure (n+1)

include hr in
theorem canonicalTargetRow_analytic (label : Fin (n+1)→Fin (K+1)) :
    AnalyticOnNhd ℂ (canonicalTargetRow vdir hvdir hinj assignment r label) rightHalfPlane := by
  let S := canonicalRaySheet vdir hvdir hinj assignment
  let B := 2*(1+∑ i,r i)
  let M := ∑ f : RayFactor (n+1) K,parameterSlope f
  let μ := (cubeMeasure (n+1)).restrict (orderedRayChamber assignment)
  have hM : 0≤M := Finset.sum_nonneg (fun f _=>parameterSlope_nonneg f)
  have hU : 0≤M*max 0 (Real.log B) := mul_nonneg hM (le_max_left _ _)
  have hV : 0≤M*(2*Real.pi) := mul_nonneg hM (by positivity)
  apply weighted_integral_holomorphic μ (averagedParameterAmplitude S label r) (parameterLog S r)
    ((averagedParameterAmplitude_continuousOn S label r hr).aestronglyMeasurable
      (orderedRayChamber_open assignment).measurableSet)
    ((parameterLog_continuousOn S r hr).aestronglyMeasurable (orderedRayChamber_open assignment).measurableSet)
    (M*max 0 (Real.log B)) (M*(2*Real.pi)) hU hV
  · filter_upwards [ae_restrict_mem (μ:=cubeMeasure (n+1)) (orderedRayChamber_open assignment).measurableSet] with t ht
    exact canonical_parameterLog_bounds vdir hvdir hinj assignment r hr t ht
  · intro c hc
    let F (π : Equiv.Perm (Fin (n+1))) (t : Fin (n+1)→ℝ) :=
      actualRayKernel S (fun _=>c) (label ∘ π) c r t
    have hp (π : Equiv.Perm (Fin (n+1))) : Integrable (F π) μ :=
      actualRayKernel_integrable S hvdir hinj (fun _=>c) (fun _=>hc) (label ∘ π) hc hr
    have hsum : Integrable (fun t=>∑ π : Equiv.Perm (Fin (n+1)),F π t) μ :=
      integrable_finset_sum Finset.univ (fun π _=>hp π)
    apply (hsum.const_mul (((n+1).factorial:ℂ)⁻¹)).congr
    apply Filter.Eventually.of_forall
    intro t
    change (((n+1).factorial:ℂ)⁻¹)*∑ π,F π t =
      weightedExp (averagedParameterAmplitude S label r t) (parameterLog S r t) (c:ℂ)
    rw [averagedParameterAmplitude_weightedExp]
    congr 1
    apply Finset.sum_congr rfl
    intro π _
    exact actualRayKernel_parameter S (label ∘ π) r t c

include hr in
theorem canonicalTargetRow_real (label : Fin (n+1)→Fin (K+1)) (c : ℝ) (hc : 0<c) :
    canonicalTargetRow vdir hvdir hinj assignment r label (c:ℂ)=
      complexAveragedIntegral (canonicalRaySheet vdir hvdir hinj assignment) label r (c:ℂ) := by
  unfold canonicalTargetRow
  simp_rw [averagedParameterAmplitude_weightedExp,←actualRayKernel_parameter]
  rw [←averagedRayIntegral_eq_integral_average (canonicalRaySheet vdir hvdir hinj assignment) hvdir hinj
    (fun _=>c) (fun _=>hc) label hc r hr]
  exact (complexAveragedIntegral_real _ _ _ _).symm

include hr in
theorem canonicalTargetRow_complex (label : Fin (n+1)→Fin (K+1)) (c : ℂ) (hc : c∈rightHalfPlane) :
    canonicalTargetRow vdir hvdir hinj assignment r label c=
      complexAveragedIntegral (canonicalRaySheet vdir hvdir hinj assignment) label r c :=
  horizontal_transport_analytic_continuation
    (canonicalTargetRow_analytic vdir hvdir hinj assignment r hr label)
    (canonical_complexAveragedIntegral_analytic vdir hvdir hinj assignment r hr label)
    (fun t ht=>canonicalTargetRow_real vdir hvdir hinj assignment r hr label t (by linarith)) hc

/-- The actual common logarithm phase exponent. The logarithm limit
S is independent of c, and the sample is in the full joint chamber. -/
def commonGeometricExponent
    (S : ChamberIndex d j→CommonFactors η (StagePuncture E)→JointChart d j b e→ℂ)
    (M : JointChart d j b e→CommonFactors η (StagePuncture E)→ℂ)
    (ch : ChamberIndex d j) : ℂ :=
  phaseExponent (actualFactorPowers (orderedPairsBy (slotKey η)) 1)
    (fun f=>S ch f (jointSample ch.2)) (fun f=>commonPulledTarget η M ch (jointSample ch.2) f)

theorem commonGeometricExponent_eq
    (S : ChamberIndex d j→CommonFactors η (StagePuncture E)→JointChart d j b e→ℂ)
    (M : JointChart d j b e→CommonFactors η (StagePuncture E)→ℂ)
    (ch : ChamberIndex d j) (c : ℝ) :
    jointSamplePhase (actualFactorPowers (orderedPairsBy (slotKey η)) c) ch (S ch)
      (fun f t=>commonPulledTarget η M ch t f) = Complex.exp ((c:ℂ)*commonGeometricExponent η S M ch) := by
  unfold jointSamplePhase commonGeometricExponent
  rw [show actualFactorPowers (I:=StagePuncture E) (orderedPairsBy (slotKey η)) c=
    (fun f=>c*actualFactorPowers (orderedPairsBy (slotKey η)) 1 f) by
      funext f; cases f <;> simp [actualFactorPowers,mul_comm]]
  exact branchPhase_eq_phaseExponent _ _ _ _

include hr hcompat hgeo hz hext in
/-- The surviving-limit theorem with specified actual limiting sheets.
This exposes the *same* exponent for a subsequent winding calculation,
rather than hiding its source behind an existential scalar. -/
theorem actual_canonical_surviving_limit_of_phaseData
    (src : EpsilonLogSource F labels L LP)
    (hk : ∀ u,admissibleCell (arcOrder labels) (k u))
    (hs : ∀ u,cellOrderCompatibility (slotOf F.reference labels (k u)) (ξ u) u arc)
    (hlim : Tendsto eps atTop (𝓝 0))
    (S : ChamberIndex d j→CommonFactors η (StagePuncture E)→JointChart d j b e→ℂ)
    (hSl : ∀ ch t,t∈jointInterior ch.2 arc → ∀ f,
        Tendsto (fun m=>commonRawLogs F labels η k ξ L LP eps m ch.1 t f) atTop (𝓝 (S ch f t)))
    (hSc : ∀ ch f,ContinuousOn (S ch f) (jointInterior ch.2 arc))
    (hMc : ∀ ch f,ContinuousOn (fun t=>commonPulledTarget η
        (commonTargetLogs η vdir hvdir hinj assignment r ι) ch t f) (jointInterior ch.2 arc))
    (hSe : ∀ ch f t,t∈jointInterior ch.2 arc →
        Complex.exp (S ch f t)=(if commonRawFlip η (ξ ch.1) ch f then -1 else 1)*
          Complex.exp (commonPulledTarget η (commonTargetLogs η vdir hvdir hinj assignment r ι) ch t f))
    (l : Fin (n+1)→StagePuncture E) (c : ℝ) (hc : 2<c) :
      Tendsto (fun m=>∑ u,localAveragedCellIntegral (F.stage (eps m) (he m)) labels l
        (orderedPairs (n+1)) (fun v=>L (eps m,v)) (fun v=>LP (eps m,v)) (c:ℂ) (k u))
        atTop (𝓝 (exchangeCoefficient (fun ch=>Complex.exp ((c:ℂ)*
          commonGeometricExponent η S (commonTargetLogs η vdir hvdir hinj assignment r ι) ch))*
          canonicalTargetRow vdir hvdir hinj assignment r (ι ∘ l) (c:ℂ))) := by
  classical
  let M := commonTargetLogs η vdir hvdir hinj assignment r ι
  let Mp (ch : ChamberIndex d j) (f : CommonFactors η (StagePuncture E)) (t : JointChart d j b e) :=
    commonPulledTarget η M ch t f
  let powers := actualFactorPowers (I:=StagePuncture E) (orderedPairsBy (slotKey η)) c
  have hP (ch : ChamberIndex d j) :
      jointSamplePhase powers ch (S ch) (Mp ch)=Complex.exp ((c:ℂ)*commonGeometricExponent η S M ch) :=
    commonGeometricExponent_eq η S M ch c
  obtain ⟨B0,V,hB0,hV,bounds⟩ := actual_epsilon_upper_bounds F
  let C := pulledBound (n+1) (StagePuncture E) c B0 V
  have hint (m : ℕ) (u : Fin (j+1)) : IntegrableOn
      (commonEpsilonKernel F labels L LP η k ξ arc eps he l c m u)
      (rawRegion d j b u ×ˢ exteriorRegion arc) (jointMeasure d j b e) := by
    rw [funext (commonEpsilonKernel_eq F labels L LP η k ξ arc eps he l c m u)]
    exact epsilonJointKernel_integrable F labels L LP (k u) (ξ u) u arc l c (eps m) (he m) src
      (hk u) hc (hs u)
  have hbound (m : ℕ) (u : Fin (j+1)) (σ : Shuffle d j u) :
      ∀ᵐ t ∂(jointMeasure d j b e).restrict (shuffleChamber (b:=b) σ ×ˢ exteriorRegion arc),
        ‖commonEpsilonKernel F labels L LP η k ξ arc eps he l c m u t‖≤
          C*∏ i : JointIndex d j b e,(joinParams d j b e t i*(1-joinParams d j b e t i))^min (0:ℝ) (1-1) := by
    have H := (epsilonJointKernel_uniform_bound F labels L LP (k u) (ξ u) u arc l c (eps m)
      (he m) src (hk u) hc (hs u) B0 V hB0 hV bounds).filter_mono
        (ae_mono (Measure.restrict_mono (Set.prod_mono (chamber_subset_region (b:=b) σ) Subset.rfl) le_rfl))
    filter_upwards [H] with t ht
    rw [commonEpsilonKernel_eq F labels L LP η k ξ arc eps he l c m u]
    simpa [C] using ht
  have hxy (ch : ChamberIndex d j) (t : JointChart d j b e) (ht : t∈jointInterior ch.2 arc) :
      ∀ i q,jointTargetPoints F.x F.R F.b (F.slope∘arc) (F.length∘arc) t i≠F.xPoint q :=
    AVCheck.ActualExchangeLimitNonzero.jointTargetPoints_ne_puncture F arc ch.2 t ht
  have H := actual_joint_partial_exchange_limit (fun m=>F.params (eps m) (he m)) F.x F.R F.b
    (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) hlim hlim arc
    (F.slope∘arc) (F.length∘arc) powers F.xPoint (l∘η.symm)
    (commonRawLogs F labels η k ξ L LP eps) S Mp M (fun ch=>commonRawFlip η (ξ ch.1) ch)
    (commonReindex η) (fun ch=>commonReindex_powers η ch c) hxy hSl hSc hMc hSe
    (fun _ _ _=>rfl) (fun _=>1) (fun _=>by norm_num) C hint hbound
  have HT : (∫ t in targetRegion d j b ×ˢ exteriorRegion arc,
      jointTargetKernel F.x F.R F.b (F.slope∘arc) (F.length∘arc) powers F.xPoint
        (l∘η.symm) (M t) t ∂jointMeasure d j b e)=
      canonicalTargetRow vdir hvdir hinj assignment r (ι∘l) (c:ℂ) := by
    simp_rw [show ∀ t, jointTargetKernel F.x F.R F.b (F.slope∘arc) (F.length∘arc) powers F.xPoint
      (l∘η.symm) (M t) t=_ from commonTargetKernel_eq F η arc l c vdir hvdir hinj assignment r ι hz]
    rw [←hext]
    exact canonical_target_integral_eq η A B ext vdir hvdir hinj assignment r hr hcompat
      F.x F.R F.b (F.slope∘arc) (F.length∘arc) hgeo (ι∘l) c
  have Hcell (m : ℕ) (u : Fin (j+1)) :
      (∫ t in rawRegion d j b u ×ˢ exteriorRegion arc,
        commonEpsilonKernel F labels L LP η k ξ arc eps he l c m u t ∂jointMeasure d j b e)=
      localAveragedCellIntegral (F.stage (eps m) (he m)) labels l (orderedPairs (n+1))
        (fun v=>L (eps m,v)) (fun v=>LP (eps m,v)) (c:ℂ) (k u) := by
    simp_rw [commonEpsilonKernel_eq F labels L LP η k ξ arc eps he l c m u]
    exact (epsilon_localAveragedCellIntegral_eq_joint F labels L LP (k u) (ξ u) u arc l c
      (eps m) (he m) src (hk u) hc (hs u)).symm
  change Tendsto (fun m=>∑ u,∫ t in rawRegion d j b u ×ˢ exteriorRegion arc,
    commonEpsilonKernel F labels L LP η k ξ arc eps he l c m u t ∂jointMeasure d j b e) atTop
    (𝓝 (exchangeCoefficient (fun ch=>jointSamplePhase powers ch (S ch) (Mp ch))*
      ∫ t in targetRegion d j b ×ˢ exteriorRegion arc,
      jointTargetKernel F.x F.R F.b (F.slope∘arc) (F.length∘arc) powers F.xPoint
        (l∘η.symm) (M t) t ∂jointMeasure d j b e)) at H
  simp_rw [Hcell,hP,HT] at H
  exact H

include hr hcompat hgeo hz hext in
/-- The true sum of surviving five-piece cells over the split u,
including every exterior variable, tends to the corresponding actual
canonical target row with a fixed geometric exponential coefficient.
All phase exponents are obtained from the actual transported and
canonical log sheets independently of the real coupling c. -/
theorem actual_canonical_surviving_limit
    (src : EpsilonLogSource F labels L LP)
    (hk : ∀ u,admissibleCell (arcOrder labels) (k u))
    (hs : ∀ u,cellOrderCompatibility (slotOf F.reference labels (k u)) (ξ u) u arc)
    (hlim : Tendsto eps atTop (𝓝 0)) :
    ∃ P : ChamberIndex d j→ℂ,∀ l : Fin (n+1)→StagePuncture E,∀ c : ℝ,2<c →
      Tendsto (fun m=>∑ u,localAveragedCellIntegral (F.stage (eps m) (he m)) labels l
        (orderedPairs (n+1)) (fun v=>L (eps m,v)) (fun v=>LP (eps m,v)) (c:ℂ) (k u))
        atTop (𝓝 (exchangeCoefficient (fun ch=>Complex.exp ((c:ℂ)*P ch))*
          canonicalTargetRow vdir hvdir hinj assignment r (ι ∘ l) (c:ℂ))) := by
  classical
  let M := commonTargetLogs η vdir hvdir hinj assignment r ι
  obtain ⟨S,hSl,hSc,hMc,hSe⟩ := actualCanonicalPhaseData F labels η k ξ arc L LP eps A B ext
    vdir hvdir hinj assignment r hr hcompat hgeo ι hz hext src hk hs he hlim
  exact ⟨commonGeometricExponent η S M,fun l c hc=>
    actual_canonical_surviving_limit_of_phaseData F labels L LP η k ξ arc eps he A B ext
      vdir hvdir hinj assignment r ι hz hr hcompat hgeo hext src hk hs hlim S hSl hSc hMc hSe l c hc⟩

end CommonReindex

section LiteralSpecialization
open AVCheck.ActualExchangeSourceOrder AVCheck.ActualExchangePhaseLimit
open AVCheck.ActualPeriodBasis AVCheck.ActualPeriodBasisBridge
open AVCheck.ActualPeriodDilation AVCheck.ActualPeriodIndependence

variable {a d e K : ℕ}
variable (en : LongEnumeration labels a) (j : Fin (a+1))
variable (extEnum : ExteriorEnumeration labels e)
variable (η : Fin (n+1)≃JointIndex ((Finset.univ.filter (fun i=>labels i=some none)).card)
  j.val (a-j.val) e)
variable (A B : Fin K) (ext : Fin e→Fin K)
variable (vdir : Fin K→ℂ) (hvdir : ∀ i,‖vdir i‖=1) (hinj : Function.Injective vdir)
variable (assignment : Fin (n+1)→Fin K) (r : Fin K→ℝ) (hr : r∈positiveRadii K)
variable (hcompat : targetOrderCompatibility η A B ext assignment)
variable (hgeo : ∀ i : JointIndex ((Finset.univ.filter (fun i=>labels i=some none)).card) j.val (a-j.val) e,
    rayEndpoints vdir r (jointTargetArc A B ext i)=
    jointTargetTangents F.x F.R F.b (F.slope∘exteriorArcOfEnum labels extEnum)
      (F.length∘exteriorArcOfEnum labels extEnum) i)
variable (ι : StagePuncture E≃Fin (K+1))
variable (hz : ∀ i,puncturePoint (rayEndpoints vdir r) (ι i)=F.xPoint i)
variable (hext : exteriorRegion ext=exteriorRegion (exteriorArcOfEnum labels extEnum))
variable (eps : ℕ→ℝ) (he : ∀ m,eps m∈F.interval)

/-- A fixed j survivor contains exactly the source cells selected by
the literal five-piece census. Its coordinate matching is now the
actual count-derived source order equivalence; no arbitrary ξ or
source-order compatibility hypothesis remains. -/
def literalSurvivorCell (u : Fin (j.val+1)) : cellOf F.reference labels :=
  assignmentToCell F.reference rfl labels en (survivorAssignment ⟨j,u⟩)

theorem literalSurvivingPartial_eq (l : Fin (n+1)→StagePuncture E) (c : ℝ) (m : ℕ) :
    survivingPiecePartial (actualPiecePeriod (fun m=>F.params (eps m) (he m))
      (fun m=>F.stage (eps m) (he m)) (fun _=>rfl) labels en l (orderedPairs (n+1))
      (fun m t=>L (eps m,t)) (fun m t=>LP (eps m,t)) c) j m =
    ∑ u,localAveragedCellIntegral (F.stage (eps m) (he m)) labels l (orderedPairs (n+1))
      (fun v=>L (eps m,v)) (fun v=>LP (eps m,v)) (c:ℂ) (literalSurvivorCell F labels en j u) := rfl

include hr hcompat hgeo hz hext in
/-- Literal surviving-piece DCT for the exact five-piece count,
with source permutations constructed from the original labels. -/
theorem actual_epsilon_surviving_piece_limit
    (src : EpsilonLogSource F labels L LP) (hlim : Tendsto eps atTop (𝓝 0)) :
    ∃ P : ChamberIndex ((Finset.univ.filter (fun i=>labels i=some none)).card) j.val→ℂ,
      ∀ l : Fin (n+1)→StagePuncture E,∀ c : ℝ,2<c →
        Tendsto (survivingPiecePartial (actualPiecePeriod (fun m=>F.params (eps m) (he m))
          (fun m=>F.stage (eps m) (he m)) (fun _=>rfl) labels en l (orderedPairs (n+1))
          (fun m t=>L (eps m,t)) (fun m t=>LP (eps m,t)) c) j) atTop
        (𝓝 (exchangeCoefficient (fun ch=>Complex.exp ((c:ℂ)*P ch))*
          canonicalTargetRow vdir hvdir hinj assignment r (ι ∘ l) (c:ℂ))) := by
  let k := literalSurvivorCell F labels en j
  let ξ (u : Fin (j.val+1)) := sourceOrderEquiv labels en ⟨j,u⟩ extEnum
  let arc := exteriorArcOfEnum labels extEnum
  have hk (u : Fin (j.val+1)) : admissibleCell (arcOrder labels) (k u) :=
    assignmentToCell_admissible F.reference rfl labels en (survivorAssignment ⟨j,u⟩)
  have hs (u : Fin (j.val+1)) :
      cellOrderCompatibility (slotOf F.reference labels (k u)) (ξ u) u arc :=
    sourceOrderEquiv_compatible F.reference rfl labels en ⟨j,u⟩ extEnum
  obtain ⟨P,H⟩ := actual_canonical_surviving_limit F labels L LP η k ξ arc eps he
    A B ext vdir hvdir hinj assignment r ι hz hr hcompat hgeo hext src hk hs hlim
  exact ⟨P,fun l c hc=>H l c hc⟩

end LiteralSpecialization

section SingletonCell
open AVCheck.ActualExchangePhaseLimit AVCheck.ActualExchangePhase
open AVCheck.ActualPeriodBasis AVCheck.ActualPeriodBasisBridge
open AVCheck.ActualPeriodDilation AVCheck.ActualPeriodIndependence

variable {b e K : ℕ}
variable (η ξ : Fin (n+1)≃JointIndex 0 1 b e)
variable (k : Fin 2→cellOf F.reference labels) (arc : Fin e→E)
variable (eps : ℕ→ℝ) (he : ∀ m,eps m∈F.interval)
variable (A B : Fin K) (ext : Fin e→Fin K)
variable (vdir : Fin K→ℂ) (hvdir : ∀ i,‖vdir i‖=1) (hinj : Function.Injective vdir)
variable (assignment : Fin (n+1)→Fin K) (r : Fin K→ℝ)
variable (ι : StagePuncture E≃Fin (K+1)) (hz : ∀ i,puncturePoint (rayEndpoints vdir r) (ι i)=F.xPoint i)
variable (hr : r∈positiveRadii K) (hcompat : targetOrderCompatibility η A B ext assignment)
variable (hgeo : ∀ i : JointIndex 0 1 b e,rayEndpoints vdir r (jointTargetArc A B ext i)=
    jointTargetTangents F.x F.R F.b (F.slope∘arc) (F.length∘arc) i)
variable (hext : exteriorRegion ext=exteriorRegion arc)

include hr hcompat hgeo hz hext in
/-- In the critical singleton split, the very same actual five-piece
cell limits give the return/outward winding relation. Unlike an
independent phase choice, the two conclusions use one fixed exponent. -/
theorem actual_canonical_surviving_limit_singleton
    (src : EpsilonLogSource F labels L LP)
    (hk : ∀ u,admissibleCell (arcOrder labels) (k u))
    (hs : ∀ u,cellOrderCompatibility (slotOf F.reference labels (k u)) ξ u arc)
    (hlim : Tendsto eps atTop (𝓝 0)) (hsmall : ∀ m,eps m<F.x/2) :
    ∃ P : ChamberIndex 0 1→ℂ,
      (∀ l : Fin (n+1)→StagePuncture E,∀ c : ℝ,2<c →
        Tendsto (fun m=>∑ u,localAveragedCellIntegral (F.stage (eps m) (he m)) labels l
          (orderedPairs (n+1)) (fun v=>L (eps m,v)) (fun v=>LP (eps m,v)) (c:ℂ) (k u))
          atTop (𝓝 (exchangeCoefficient (fun ch=>Complex.exp ((c:ℂ)*P ch))*
            canonicalTargetRow vdir hvdir hinj assignment r (ι ∘ l) (c:ℂ)))) ∧
      (∀ c : ℝ,Complex.exp ((c:ℂ)*P returnChamber)=
        Complex.exp ((c:ℂ)*P outwardChamber)*Complex.exp ((c:ℂ)*(2*Real.pi*Complex.I))) := by
  let M := commonTargetLogs η vdir hvdir hinj assignment r ι
  obtain ⟨S,hSl,hSc,hMc,hSe⟩ := actualCanonicalPhaseData F labels η k (fun _=>ξ) arc
    L LP eps A B ext vdir hvdir hinj assignment r hr hcompat hgeo ι hz hext src hk hs he hlim
  refine ⟨commonGeometricExponent η S M,?_,?_⟩
  · exact fun l c hc=>actual_canonical_surviving_limit_of_phaseData F labels L LP η k
      (fun _=>ξ) arc eps he A B ext vdir hvdir hinj assignment r ι hz hr hcompat hgeo hext
      src hk hs hlim S hSl hSc hMc hSe l c hc
  · intro c
    have H := actualSingleton_sample_phase_ratio F labels k η ξ arc hs hk L LP src
      eps he hlim hsmall S hSl M c
    rw [commonGeometricExponent_eq η S M returnChamber c,
      commonGeometricExponent_eq η S M outwardChamber c] at H
    exact H

end SingletonCell

section WholeEndpoint
open AVCheck.ActualExchangeAnalytic
variable {a : ℕ} (en : LongEnumeration labels a)

/-- Finite sum and the genuine epsilon-invariance give the exact
real-positive exchange identity for the actual endpoint. The
surviving limits can be supplied by the literal count-derived
canonical survivor theorem above; the discarded limits and constant
split are proved here, not assumed. -/
theorem actual_epsilon_endpoint_real_identity
    (src : EpsilonLogSource F labels L LP)
    (eps : ℕ→ℝ) (he : ∀ m,eps m∈F.interval) (hlim : Tendsto eps atTop (𝓝 0))
    (e0 : ℝ) (he0 : e0∈F.interval) (l : Fin (n+1)→StagePuncture E)
    (pre post : List ℕ) (h : ℕ) (ha : a≤h)
    (ph : PhaseFamily) (v : ℕ→ℂ)
    (c : ℝ) (hc : 2<c)
    (hsurv : ∀ j : Fin (a+1),
      Tendsto (survivingPiecePartial (actualPiecePeriod (fun m=>F.params (eps m) (he m))
        (fun m=>F.stage (eps m) (he m)) (fun _=>rfl) labels en l (orderedPairs (n+1))
        (fun m t=>L (eps m,t)) (fun m t=>LP (eps m,t)) c) j) atTop
      (𝓝 (exchangeCoefficient (ph pre post a (h-a) j.val)*v (h-a+j.val)))) :
    epsilonComplexPeriod F labels L LP e0 he0 l (c:ℂ)=
      ∑ b∈Finset.range (h+1),exchangeFromPhases ph pre post h a b*v b := by
  classical
  let f := actualPiecePeriod (fun m=>F.params (eps m) (he m))
    (fun m=>F.stage (eps m) (he m)) (fun _=>rfl) labels en l (orderedPairs (n+1))
    (fun m t=>L (eps m,t)) (fun m t=>LP (eps m,t)) c
  have Hvan := actual_epsilon_disappearing_total_vanishes F labels L LP src en l c hc eps he hlim
  have Hsurv := tendsto_finset_sum Finset.univ (fun j _=>hsurv j)
  have H := Hvan.add Hsurv
  rw [zero_add] at H
  have Hconst (m : ℕ) :
      disappearingPieceTotal f m + ∑ j,survivingPiecePartial f j m =
        epsilonComplexPeriod F labels L LP e0 he0 l (c:ℂ) := by
    rw [←actual_full_cell_sum (fun m=>F.params (eps m) (he m))
      (fun m=>F.stage (eps m) (he m)) (fun _=>rfl) labels en l (orderedPairs (n+1))
      (fun m t=>L (eps m,t)) (fun m t=>LP (eps m,t)) c m]
    exact (actual_epsilon_period_constant F labels L LP src e0 (eps m) he0 (he m)
      l (c:ℂ) (by simpa [rightHalfPlane] using (show 0<c by linarith))).symm
  change Tendsto (fun m=>disappearingPieceTotal f m+∑ j,survivingPiecePartial f j m)
    atTop (𝓝 (∑ j : Fin (a+1),exchangeCoefficient (ph pre post a (h-a) j.val)*v (h-a+j.val))) at H
  simp_rw [Hconst] at H
  rw [exchangeFromPhases_column ph pre post h a ha v]
  exact tendsto_nhds_unique tendsto_const_nhds H

/-- Actual endpoint identity continued from the literal-cell real
calculation at c>2 to the whole open right half-plane. Target rows
may be unnormalised canonical period rows. No determinant premise at
real comparison parameters is introduced. -/
theorem actual_epsilon_endpoint_complex_identity
    (src : EpsilonLogSource F labels L LP)
    (eps : ℕ→ℝ) (he : ∀ m,eps m∈F.interval) (hlim : Tendsto eps atTop (𝓝 0))
    (e0 : ℝ) (he0 : e0∈F.interval) (l : Fin (n+1)→StagePuncture E)
    (pre post : List ℕ) (h : ℕ) (ha : a≤h)
    (P : PhaseExponentFamily) (v : ℕ→ℂ→ℂ)
    (hv : ∀ b,AnalyticOnNhd ℂ (v b) rightHalfPlane)
    (hsurv : ∀ c : ℝ,2<c → ∀ j : Fin (a+1),
      Tendsto (survivingPiecePartial (actualPiecePeriod (fun m=>F.params (eps m) (he m))
        (fun m=>F.stage (eps m) (he m)) (fun _=>rfl) labels en l (orderedPairs (n+1))
        (fun m t=>L (eps m,t)) (fun m t=>LP (eps m,t)) c) j) atTop
      (𝓝 (exchangeCoefficient (phaseAt P (c:ℂ) pre post a (h-a) j.val)*v (h-a+j.val) (c:ℂ))))
    (c : ℂ) (hc : c∈rightHalfPlane) :
    epsilonComplexPeriod F labels L LP e0 he0 l c=
      ∑ b∈Finset.range (h+1),exchangeFromPhases (phaseAt P c) pre post h a b*v b c :=
  endpoint_column_continue P pre post h a (epsilonComplexPeriod F labels L LP e0 he0 l) v
    (epsilonComplexPeriod_analytic F labels L LP src e0 he0 l) hv
    (fun t ht=>actual_epsilon_endpoint_real_identity F labels L LP en src eps he hlim e0 he0 l
      pre post h ha (phaseAt P (t:ℂ)) (fun b=>v b (t:ℂ)) t ht (hsurv t ht)) c hc

end WholeEndpoint

section CanonicalPair
open AVCheck.ActualExchangeSourceOrder AVCheck.ActualExchangePhaseLimit AVCheck.ActualExchangeAnalytic
open AVCheck.ActualPeriodBasis AVCheck.ActualPeriodBasisBridge
open AVCheck.ActualPeriodDilation AVCheck.ActualPeriodIndependence AVCheck.Uniqueness
open AVCheck.ActualSymmetricWeights
variable {K a d : ℕ} (pre post : List ℕ)
variable (hv : Valid K (n+1) (pair pre post a d))
variable (G : EpsilonFamily (ExchangeExterior (exchangeA pre post hv) (exchangeB pre post hv)))

/-- Exact geometric canonical row in the terminal ray coordinates. -/
def pairTargetRow (j : Fin (a+1)) (l : Fin (n+1)→StagePuncture
    (ExchangeExterior (exchangeA pre post hv) (exchangeB pre post hv))) (c : ℂ) : ℂ :=
  canonicalTargetRow (exchangeDirections _ _ (exchangeAB_ne pre post hv) G)
    (exchangeDirections_unit _ _ (exchangeAB_ne pre post hv) G) (exchangeDirections_injective _ _ (exchangeAB_ne pre post hv) G)
    (sortedRayAssignment (canonicalPairTarget pre post hv j))
    (exchangeRadii _ _ (exchangeAB_ne pre post hv) G) (exchangePunctureEquiv _ _ (exchangeAB_ne pre post hv) ∘ l) c

theorem pairTargetRow_analytic (j : Fin (a+1)) (l : Fin (n+1)→StagePuncture
    (ExchangeExterior (exchangeA pre post hv) (exchangeB pre post hv))) :
    AnalyticOnNhd ℂ (pairTargetRow pre post hv G j l) rightHalfPlane :=
  canonicalTargetRow_analytic _ _ _ _ _ (exchangeRadii_positive _ _ (exchangeAB_ne pre post hv) G) _

variable (LL : (ℝ×(Fin (n+1)→ℝ))→Fin (n+1)→StagePuncture
  (ExchangeExterior (exchangeA pre post hv) (exchangeB pre post hv))→ℂ)
variable (LPP : (ℝ×(Fin (n+1)→ℝ))→(Fin (n+1)×Fin (n+1)→ℂ))
variable (eps : ℕ→ℝ) (he : ∀ m,eps m∈G.interval)

def pairPieceSequence
    (l : Fin (n+1)→StagePuncture (ExchangeExterior (exchangeA pre post hv) (exchangeB pre post hv)))
    (c : ℝ) : PieceAssignment a→ℕ→ℂ :=
  actualPiecePeriod (fun m=>G.params (eps m) (he m)) (fun m=>G.stage (eps m) (he m))
    (fun _=>rfl) (canonicalPairSourceLabels pre post hv) (canonicalPairLongEnumeration pre post hv)
    l (orderedPairs (n+1)) (fun m t=>LL (eps m,t)) (fun m t=>LPP (eps m,t)) c

/-- The entire literal surviving group for exact canonical source and
target compositions. All finite matching and geometric puncture
identifications here are constructed, not supplied independently. -/
theorem actual_pair_cut_phase
    (src : EpsilonLogSource G (canonicalPairSourceLabels pre post hv) LL LPP)
    (hlim : Tendsto eps atTop (𝓝 0)) (j : Fin (a+1)) :
    ∃ P : ChamberIndex d j.val→ℂ,
      ∀ l c,2<c→Tendsto (survivingPiecePartial (pairPieceSequence pre post hv G LL LPP eps he l c) j)
        atTop (𝓝 (exchangeCoefficient (fun ch=>Complex.exp ((c:ℂ)*P ch))*
          pairTargetRow pre post hv G j l (c:ℂ))) := by
  let labels := canonicalPairSourceLabels pre post hv
  let en := canonicalPairLongEnumeration pre post hv
  let k (u : Fin (j.val+1)) := assignmentToCell G.reference rfl labels en (survivorAssignment ⟨j,u⟩)
  let ξ (u : Fin (j.val+1)) := canonicalPairSourceEquiv pre post hv ⟨j,u⟩
  let η := canonicalPairTargetEquiv pre post hv j
  let arc := canonicalPairExteriorArc pre post hv
  let A := exchangeA pre post hv
  let B := exchangeB pre post hv
  let nd := exchangeAB_ne pre post hv
  let r := exchangeRadii A B nd G
  let vdir := exchangeDirections A B nd G
  let target := sortedRayAssignment (canonicalPairTarget pre post hv j)
  have hk (u : Fin (j.val+1)) : admissibleCell (arcOrder labels) (k u) :=
    assignmentToCell_admissible G.reference rfl labels en (survivorAssignment ⟨j,u⟩)
  have hs (u : Fin (j.val+1)) :
      cellOrderCompatibility (slotOf G.reference labels (k u)) (ξ u) u arc :=
    canonicalPairSourceEquiv_compatible pre post hv G.reference rfl ⟨j,u⟩
  obtain ⟨P,H⟩ := actual_canonical_surviving_limit G labels LL LPP η k ξ arc eps he
    A B (Subtype.val ∘ arc) vdir (exchangeDirections_unit A B nd G)
    (exchangeDirections_injective A B nd G) target r (exchangePunctureEquiv A B nd)
    (exchangeCanonical_hz A B nd G) (exchangeRadii_positive A B nd G)
    (canonicalPairTargetEquiv_compatible pre post hv j) (exchangeCanonical_hgeo A B nd G arc)
    (exchangeCanonical_hext A B arc) src hk hs hlim
  exact ⟨P,H⟩

end CanonicalPair

section CanonicalPairSingleton
open AVCheck.ActualExchangeSourceOrder AVCheck.ActualPeriodBasisBridge AVCheck.Uniqueness
variable {K a : ℕ} (pre post : List ℕ)
variable (hv : Valid K (n+1) (pair pre post a 0))
variable (G : EpsilonFamily (ExchangeExterior (exchangeA pre post hv) (exchangeB pre post hv)))
variable (LL : (ℝ×(Fin (n+1)→ℝ))→Fin (n+1)→StagePuncture
  (ExchangeExterior (exchangeA pre post hv) (exchangeB pre post hv))→ℂ)
variable (LPP : (ℝ×(Fin (n+1)→ℝ))→(Fin (n+1)×Fin (n+1)→ℂ))
variable (eps : ℕ→ℝ) (he : ∀ m,eps m∈G.interval)

theorem actual_pair_singleton_phase
    (src : EpsilonLogSource G (canonicalPairSourceLabels pre post hv) LL LPP)
    (hlim : Tendsto eps atTop (𝓝 0)) (hsmall : ∀ m,eps m<G.x/2) (ha : 1≤a) :
    let j : Fin (a+1) := ⟨1,by omega⟩
    ∃ P : ChamberIndex 0 1→ℂ,
      (∀ l c,2<c→Tendsto (survivingPiecePartial (pairPieceSequence pre post hv G LL LPP eps he l c) j)
        atTop (𝓝 (exchangeCoefficient (fun ch=>Complex.exp ((c:ℂ)*P ch))*
          pairTargetRow pre post hv G j l (c:ℂ)))) ∧
      (∀ c : ℝ,Complex.exp ((c:ℂ)*P returnChamber)=
        Complex.exp ((c:ℂ)*P outwardChamber)*Complex.exp ((c:ℂ)*(2*Real.pi*Complex.I))) := by
  dsimp only
  let j : Fin (a+1) := ⟨1,by omega⟩
  let labels := canonicalPairSourceLabels pre post hv
  let en := canonicalPairLongEnumeration pre post hv
  let k (u : Fin 2) := assignmentToCell G.reference rfl labels en (survivorAssignment ⟨j,u⟩)
  let ξ (u : Fin 2) := canonicalPairSourceEquiv pre post hv ⟨j,u⟩
  let η := canonicalPairTargetEquiv pre post hv j
  let arc := canonicalPairExteriorArc pre post hv
  let A := exchangeA pre post hv
  let B := exchangeB pre post hv
  let nd := exchangeAB_ne pre post hv
  let r := exchangeRadii A B nd G
  let vdir := exchangeDirections A B nd G
  let target := sortedRayAssignment (canonicalPairTarget pre post hv j)
  have hk (u : Fin 2) : admissibleCell (arcOrder labels) (k u) :=
    assignmentToCell_admissible G.reference rfl labels en (survivorAssignment ⟨j,u⟩)
  have hs (u : Fin 2) :
      cellOrderCompatibility (slotOf G.reference labels (k u)) (ξ u) u arc :=
    canonicalPairSourceEquiv_compatible pre post hv G.reference rfl ⟨j,u⟩
  have hξ : ξ 0=ξ 1 := singletonSurvivorEquiv_same labels en ha arc
    (canonicalPairSource_A_count pre post hv)
    (exteriorArcOfEnum_count _ (canonicalPairExteriorEnumeration pre post hv))
  have hξc (u : Fin 2) : ξ u=ξ 0 := by fin_cases u <;> simp [←hξ]
  have hs' (u : Fin 2) :
      cellOrderCompatibility (slotOf G.reference labels (k u)) (ξ 0) u arc :=
    hξc u ▸ hs u
  obtain ⟨P,H,Hwind⟩ := actual_canonical_surviving_limit_singleton G labels LL LPP η (ξ 0) k arc eps he
    A B (Subtype.val ∘ arc) vdir (exchangeDirections_unit A B nd G)
    (exchangeDirections_injective A B nd G) target r (exchangePunctureEquiv A B nd)
    (exchangeCanonical_hz A B nd G) (exchangeRadii_positive A B nd G)
    (canonicalPairTargetEquiv_compatible pre post hv j) (exchangeCanonical_hgeo A B nd G arc)
    (exchangeCanonical_hext A B arc) src hk hs' hlim hsmall
  exact ⟨P,H,Hwind⟩

end CanonicalPairSingleton

section PairColumn
open AVCheck.ActualExchangeSourceOrder AVCheck.ActualExchangeAnalytic AVCheck.Uniqueness

/-- A local column phase table extends to the global formal index
family, setting unused adjacent-column indices to zero. -/
def extendColumnPhases (d : ℕ) (Q : (j : ℕ)→ChamberIndex d j→ℂ) : PhaseExponentFamily :=
  fun _ _ _ d' j ch=>if hd : d'=d then Q j (hd ▸ ch) else 0

theorem extendColumnPhases_at (d : ℕ) (Q : (j : ℕ)→ChamberIndex d j→ℂ)
    (pre post : List ℕ) (a j : ℕ) (ch : ChamberIndex d j) :
    extendColumnPhases d Q pre post a d j ch=Q j ch := by
  simp [extendColumnPhases]

variable {K a d : ℕ} (pre post : List ℕ)
variable (hv : Valid K (n+1) (pair pre post a d))
variable (G : EpsilonFamily (ExchangeExterior (exchangeA pre post hv) (exchangeB pre post hv)))
variable (LL : (ℝ×(Fin (n+1)→ℝ))→Fin (n+1)→StagePuncture
  (ExchangeExterior (exchangeA pre post hv) (exchangeB pre post hv))→ℂ)
variable (LPP : (ℝ×(Fin (n+1)→ℝ))→(Fin (n+1)×Fin (n+1)→ℂ))
variable (eps : ℕ→ℝ) (he : ∀ m,eps m∈G.interval)

def pairTargetValue (l : Fin (n+1)→StagePuncture (ExchangeExterior (exchangeA pre post hv) (exchangeB pre post hv)))
    (b : ℕ) (c : ℂ) : ℂ :=
  if h : b≤a+d ∧ d≤b then pairTargetRow pre post hv G ⟨b-d,by omega⟩ l c else 0

theorem pairTargetValue_at (l : Fin (n+1)→StagePuncture
    (ExchangeExterior (exchangeA pre post hv) (exchangeB pre post hv))) (j : Fin (a+1)) (c : ℂ) :
    pairTargetValue pre post hv G l (d+j.val) c=pairTargetRow pre post hv G j l c := by
  unfold pairTargetValue
  rw [dif_pos (by have H:=j.isLt; omega)]
  congr 1
  apply Fin.ext
  change d+j.val-d=j.val
  omega

theorem pairTargetValue_analytic (l : Fin (n+1)→StagePuncture
    (ExchangeExterior (exchangeA pre post hv) (exchangeB pre post hv))) (b : ℕ) :
    AnalyticOnNhd ℂ (pairTargetValue pre post hv G l b) rightHalfPlane := by
  by_cases hb : b≤a+d ∧ d≤b
  · have H : pairTargetValue pre post hv G l b=pairTargetRow pre post hv G ⟨b-d,by omega⟩ l := by
      funext c
      simp [pairTargetValue,hb]
    rw [H]
    exact pairTargetRow_analytic pre post hv G _ l
  · have H : pairTargetValue pre post hv G l b=(fun _=>0) := by funext c; simp [pairTargetValue,hb]
    rw [H]
    exact fun _ _=>analyticAt_const

/-- Choose geometric exponents for each genuine cut simultaneously,
while retaining the exact same-sheet winding in the singleton cut. -/
theorem actual_pair_all_cut_phases
    (src : EpsilonLogSource G (canonicalPairSourceLabels pre post hv) LL LPP)
    (hlim : Tendsto eps atTop (𝓝 0)) (hsmall : ∀ m,eps m<G.x/2) :
    ∃ P : PhaseExponentFamily,
      (∀ j : Fin (a+1),∀ l c,2<c→Tendsto
        (survivingPiecePartial (pairPieceSequence pre post hv G LL LPP eps he l c) j)
        atTop (𝓝 (exchangeCoefficient (phaseAt P (c:ℂ) pre post a d j.val)*
          pairTargetRow pre post hv G j l (c:ℂ)))) ∧
      (d=0→2≤a→∀ c : ℝ,phaseAt P (c:ℂ) pre post a 0 1 returnChamber=
          phaseAt P (c:ℂ) pre post a 0 1 outwardChamber*Complex.exp ((c:ℂ)*(2*Real.pi*Complex.I))) := by
  classical
  choose Q HQ using actual_pair_cut_phase pre post hv G LL LPP eps he src hlim
  by_cases H0 : d=0 ∧ 2≤a
  · have h0 := H0.1
    subst d
    have ha : 1≤a := by omega
    let j1 : Fin (a+1) := ⟨1,by omega⟩
    obtain ⟨q,Hq,Hwind⟩ := actual_pair_singleton_phase pre post hv G LL LPP eps he src hlim hsmall ha
    let Q' (j : ℕ) : ChamberIndex 0 j→ℂ := fun ch=>
      if hj : j=1 then q (hj ▸ ch) else
        if hj' : j<a+1 then Q ⟨j,hj'⟩ ch else 0
    let P := extendColumnPhases 0 Q'
    refine ⟨P,?_,?_⟩
    · intro j l c hc
      by_cases hj : j.val=1
      · have Hjj : j=j1 := Fin.ext hj
        subst j
        change Tendsto _ atTop (𝓝 (exchangeCoefficient (fun ch=>Complex.exp ((c:ℂ)*P pre post a 0 1 ch))*
          pairTargetRow pre post hv G j1 l (c:ℂ)))
        simpa [P,extendColumnPhases_at,Q',j1] using Hq l c hc
      · have HE : phaseAt P (c:ℂ) pre post a 0 j.val=
          (fun ch=>Complex.exp ((c:ℂ)*Q j ch)) := by
          funext ch
          simp [phaseAt,P,extendColumnPhases_at,Q',hj,j.isLt]
        rw [HE]
        exact HQ j l c hc
    · intro _ _ c
      simpa [phaseAt,P,extendColumnPhases_at,Q'] using Hwind c
  · let Q' (j : ℕ) : ChamberIndex d j→ℂ := fun ch=>
      if hj : j<a+1 then Q ⟨j,hj⟩ ch else 0
    let P := extendColumnPhases d Q'
    refine ⟨P,?_,?_⟩
    · intro j l c hc
      have HE : phaseAt P (c:ℂ) pre post a d j.val=
          (fun ch=>Complex.exp ((c:ℂ)*Q j ch)) := by
        funext ch
        simp [phaseAt,P,extendColumnPhases_at,Q',j.isLt]
      rw [HE]
      exact HQ j l c hc
    · intro hd ha
      exact (H0 ⟨hd,ha⟩).elim

include he in
/-- Exact canonical adjacent-pair exchange identity for all rows and
all complex coupling in the positive half-plane, together with the
actual singleton winding relation for the same phase coefficients. -/
theorem actual_canonical_pair_column
    (src : EpsilonLogSource G (canonicalPairSourceLabels pre post hv) LL LPP)
    (hlim : Tendsto eps atTop (𝓝 0)) (hsmall : ∀ m,eps m<G.x/2)
    (e0 : ℝ) (he0 : e0∈G.interval) :
    ∃ P : PhaseExponentFamily,
      (∀ l (c : ℂ),c∈rightHalfPlane →
        epsilonComplexPeriod G (canonicalPairSourceLabels pre post hv) LL LPP e0 he0 l c=
        ∑ b∈Finset.range (a+d+1),exchangeFromPhases (phaseAt P c) pre post (a+d) a b*
          pairTargetValue pre post hv G l b c) ∧
      (d=0→2≤a→∀ c : ℝ,phaseAt P (c:ℂ) pre post a 0 1 returnChamber=
        phaseAt P (c:ℂ) pre post a 0 1 outwardChamber*Complex.exp ((c:ℂ)*(2*Real.pi*Complex.I))) := by
  obtain ⟨P,Hcut,Hwind⟩ := actual_pair_all_cut_phases pre post hv G LL LPP eps he src hlim hsmall
  refine ⟨P,?_,Hwind⟩
  intro l c hc
  apply actual_epsilon_endpoint_complex_identity G (canonicalPairSourceLabels pre post hv) LL LPP
    (canonicalPairLongEnumeration pre post hv) src eps he hlim e0 he0 l pre post (a+d)
    (by omega) P (pairTargetValue pre post hv G l) (pairTargetValue_analytic pre post hv G l) _ c hc
  intro t ht j
  rw [show a+d-a=d by omega,pairTargetValue_at]
  exact Hcut j l t ht

end PairColumn
end
end AVCheck.ActualExchangeCellLimits
