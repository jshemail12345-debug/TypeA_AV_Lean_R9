import AVCheck.ActualExchangeGlobalLimit
import AVCheck.ActualExchangePhase
import AVCheck.ActualEpsilonFlux

/-! Actual global epsilon lifts restrict to the literal surviving cells and
have genuine limiting log sheets on their full open joint chambers. The
same common unordered-factor indexing is used for all cuts. -/
noncomputable section
open Set Filter MeasureTheory Metric Complex
open scoped Topology BigOperators
namespace AVCheck.ActualExchangePhaseLimit
open AVCheck.ActualExchangeGlobalLimit AVCheck.ActualExchangePhase
open AVCheck.ActualExchangeChambers AVCheck.ActualExchangeLimit
open AVCheck.ActualMovingContour AVCheck.ActualMovingContour.ExchangeParams
open AVCheck.ActualMovingCells AVCheck.ActualMovingCells.GrowthStage
open AVCheck.ActualMovingContour.ExchangeParams.GrowthStage
open AVCheck.ActualEpsilonMotion AVCheck.ActualEpsilonMotion.EpsilonFamily
open AVCheck.ActualEpsilonFlux AVCheck.ActualMovingHorizontal AVCheck.ActualHorizontalTransport
open AVCheck.ActualContourTransport AVCheck.ActualPeriods
open AVCheck.ActualPeriodBasis AVCheck.ActualPeriodBasisBridge
open AVCheck.ActualPeriodDilation AVCheck.ActualPeriodIndependence
open TypeAAV.ActualRadial
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

section LiteralCell
variable {E : Type*} [Fintype E] [DecidableEq E]
variable {n d j b e : ℕ}
variable (F : EpsilonFamily E) (a : Fin n→ArcLabel E)
variable (k : cellOf F.reference a)
variable (ξ : Fin n≃JointIndex d j b e) (u : Fin (j+1)) (arc : Fin e→E)

theorem cellToJoint_symm_apply (t : JointChart d j b e) (i : Fin n) :
    (cellToJoint ξ u).symm t i =
      if jointReverse u (ξ i) then 1-joinParams d j b e t (ξ i)
      else joinParams d j b e t (ξ i) := by
  classical
  have H := cellToJoint_apply ξ u ((cellToJoint ξ u).symm t) i
  rw [MeasurableEquiv.apply_symm_apply] at H
  by_cases h : jointReverse u (ξ i)
  · simp only [h,if_true] at H ⊢
    linarith
  · simpa [h] using H.symm

theorem joinParams_coordinate_continuous (i : JointIndex d j b e) :
    Continuous (fun t : JointChart d j b e => joinParams d j b e t i) := by
  cases i with
  | inl i => exact (continuous_apply i).comp continuous_fst
  | inr i => exact (continuous_apply i).comp continuous_snd

theorem cellToJoint_symm_continuous :
    Continuous ((cellToJoint ξ u).symm : JointChart d j b e →Fin n→ℝ) := by
  classical
  apply continuous_pi
  intro i
  simp_rw [cellToJoint_symm_apply]
  by_cases h : jointReverse u (ξ i)
  · simp only [h,if_true]
    exact continuous_const.sub (joinParams_coordinate_continuous (ξ i))
  · simp only [h,if_false]
    exact joinParams_coordinate_continuous (ξ i)

theorem jointInterior_localUnit (σ : Shuffle d j u) (t : JointChart d j b e)
    (ht : t∈jointInterior σ arc) (i : Fin n) :
    (cellToJoint ξ u).symm t i∈Ioo (0:ℝ) 1 := by
  classical
  have H : ∀ q : JointIndex d j b e,joinParams d j b e t q∈Ioo (0:ℝ) 1 := by
    intro q
    cases q with
    | inl q => exact ht.1.1 q
    | inr q => exact ht.2.1 q
  rw [cellToJoint_symm_apply]
  by_cases h : jointReverse u (ξ i)
  · simp only [h,if_true,mem_Ioo]
    exact ⟨by linarith [(H (ξ i)).2],by linarith [(H (ξ i)).1]⟩
  · simpa [h] using H (ξ i)

theorem jointInterior_localChamber (hc : cellOrderCompatibility (slotOf F.reference a k) ξ u arc)
    (σ : Shuffle d j u) (t : JointChart d j b e) (ht : t∈jointInterior σ arc) :
    (cellToJoint ξ u).symm t∈unitChamber (mixedCellOrder (slotOf F.reference a k)) := by
  apply (cellToJoint_order _ ξ u arc hc _ (jointInterior_localUnit ξ u arc σ t ht)).mpr
  rw [MeasurableEquiv.apply_symm_apply]
  exact ⟨chamber_subset_region σ ht.1.2,ht.2⟩

/-- Literal global parameter at the given joint cell. -/
def jointGlobalParam (v : ℝ×JointChart d j b e) : ℝ×(Fin n→ℝ) :=
  (v.1,cellTranslate k ((cellToJoint ξ u).symm v.2))

theorem jointGlobalParam_continuous : Continuous (jointGlobalParam F a k ξ u) :=
  continuous_fst.prodMk ((cellTranslate_continuous k).comp
    ((cellToJoint_symm_continuous ξ u).comp continuous_snd))

theorem jointGlobalParam_mem (hk : admissibleCell (arcOrder a) k)
    (hc : cellOrderCompatibility (slotOf F.reference a k) ξ u arc)
    (σ : Shuffle d j u) {v : ℝ×JointChart d j b e}
    (hv : v∈F.interval×ˢ jointInterior σ arc) :
    jointGlobalParam F a k ξ u v∈F.epsDomain a :=
  F.epsChart_domain a k hk v.1 hv.1 _ (jointInterior_localChamber F a k ξ u arc hc σ v.2 hv.2)

/-- Continuous physical point of the literal local cell, also at epsilon zero. -/
def jointEpsPoint (v : ℝ×JointChart d j b e) (i : JointIndex d j b e) : ℂ :=
  F.epsSlotPath (slotOf F.reference a k (ξ.symm i)) v.1 ((cellToJoint ξ u).symm v.2 (ξ.symm i))

theorem jointEpsPoint_continuous (i : JointIndex d j b e) :
    Continuous (fun v=>jointEpsPoint F a k ξ u v i) :=
  (F.epsSlotPath_joint_continuous _).comp (continuous_fst.prodMk
    ((continuous_apply _).comp ((cellToJoint_symm_continuous ξ u).comp continuous_snd)))

theorem jointEpsPoint_eq_cellPoints
    (hc : cellOrderCompatibility (slotOf F.reference a k) ξ u arc)
    (v : ℝ×JointChart d j b e) (he : v.1∈F.interval) (i : JointIndex d j b e) :
    jointEpsPoint F a k ξ u v i =
      jointCellPoints (F.params v.1 he) u (F.slope∘arc) (F.length∘arc) v.2 i := by
  have H := cellToJoint_points (F.stage v.1 he) rfl
    (slotOf F.reference a k) ξ u arc hc ((cellToJoint ξ u).symm v.2) i
  rw [MeasurableEquiv.apply_symm_apply] at H
  unfold jointEpsPoint
  rw [F.epsSlotPath_eq_stage _ he]
  exact H.symm

theorem jointEpsPoint_zero
    (hc : cellOrderCompatibility (slotOf F.reference a k) ξ u arc)
    (eps : ℕ→ℝ) (he : ∀ m,eps m∈F.interval)
    (hlim : Tendsto eps atTop (𝓝 0)) (t : JointChart d j b e) (i : JointIndex d j b e) :
    jointEpsPoint F a k ξ u (0,t) i =
      jointTargetPoints F.x F.R F.b (F.slope∘arc) (F.length∘arc) t i := by
  have H := (jointEpsPoint_continuous F a k ξ u i).continuousAt.tendsto.comp
    (hlim.prodMk_nhds (tendsto_const_nhds (x:=t)))
  have G := jointCellPoints_limit (fun m=>F.params (eps m) (he m)) F.x F.R F.b
    (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) hlim hlim u (F.slope∘arc) (F.length∘arc) t i
  apply tendsto_nhds_unique H
  have EQ : (fun m=>jointEpsPoint F a k ξ u (eps m,t) i) =
      (fun m=>jointCellPoints (F.params (eps m) (he m)) u (F.slope∘arc) (F.length∘arc) t i) := by
    funext m
    exact jointEpsPoint_eq_cellPoints F a k ξ u arc hc (eps m,t) (he m) i
  change Tendsto (fun m=>jointEpsPoint F a k ξ u (eps m,t) i) atTop _
  rw [EQ]
  exact G

def jointEpsFactor (v : ℝ×JointChart d j b e) :
    PeriodFactors (I:=StagePuncture E) (cellPairs ξ (orderedPairs n))→ℂ :=
  actualFactorLogs (cellPairs ξ (orderedPairs n))
    (fun i q=>jointEpsPoint F a k ξ u v i-F.xPoint q)
    (fun p=>jointEpsPoint F a k ξ u v p.1-jointEpsPoint F a k ξ u v p.2)

theorem jointEpsFactor_continuous (f : PeriodFactors (I:=StagePuncture E) (cellPairs ξ (orderedPairs n))) :
    Continuous (fun v=>jointEpsFactor F a k ξ u v f) := by
  cases f with
  | inl p => exact (jointEpsPoint_continuous F a k ξ u p.1).sub continuous_const
  | inr p =>
    exact (jointEpsPoint_continuous F a k ξ u p.val.1).sub
      (jointEpsPoint_continuous F a k ξ u p.val.2)

variable (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
variable (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)

def jointEpsLogs (v : ℝ×JointChart d j b e) :
    PeriodFactors (I:=StagePuncture E) (cellPairs ξ (orderedPairs n))→ℂ :=
  actualFactorLogs (cellPairs ξ (orderedPairs n))
    (fun i q=>L (jointGlobalParam F a k ξ u v) (ξ.symm i) q)
    (fun p=>LP (jointGlobalParam F a k ξ u v) (ξ.symm p.1,ξ.symm p.2))

theorem jointEpsLogs_eq_pulled (v : ℝ×JointChart d j b e) (he : v.1∈F.interval) :
    jointEpsLogs F a k ξ u L LP v =
      pulledJointLogs (F.stage v.1 he) a k ξ u (orderedPairs n)
        (fun t=>L (v.1,t)) (fun t=>LP (v.1,t)) v.2 := rfl

theorem jointEpsLogs_continuous (src : EpsilonLogSource F a L LP)
    (hk : admissibleCell (arcOrder a) k)
    (hc : cellOrderCompatibility (slotOf F.reference a k) ξ u arc)
    (σ : Shuffle d j u) (f : PeriodFactors (I:=StagePuncture E) (cellPairs ξ (orderedPairs n))) :
    ContinuousOn (fun v=>jointEpsLogs F a k ξ u L LP v f) (F.interval×ˢ jointInterior σ arc) := by
  cases f with
  | inl p =>
    exact (src.punctureContinuous (ξ.symm p.1) p.2).comp
      (jointGlobalParam_continuous F a k ξ u).continuousOn
      (fun _ hv=>jointGlobalParam_mem F a k ξ u arc hk hc σ hv)
  | inr p =>
    have Hp := (cellPairs_mem ξ (orderedPairs n) p.val.1 p.val.2).mp p.property
    exact (src.pairContinuous _ Hp).comp
      (jointGlobalParam_continuous F a k ξ u).continuousOn
      (fun _ hv=>jointGlobalParam_mem F a k ξ u arc hk hc σ hv)

theorem jointEpsLogs_exp (src : EpsilonLogSource F a L LP)
    (hk : admissibleCell (arcOrder a) k)
    (hc : cellOrderCompatibility (slotOf F.reference a k) ξ u arc)
    (σ : Shuffle d j u) {v : ℝ×JointChart d j b e} (hv : v∈F.interval×ˢ jointInterior σ arc)
    (f : PeriodFactors (I:=StagePuncture E) (cellPairs ξ (orderedPairs n))) :
    Complex.exp (jointEpsLogs F a k ξ u L LP v f)=jointEpsFactor F a k ξ u v f := by
  have hg := jointGlobalParam_mem F a k ξ u arc hk hc σ hv
  have H (i : JointIndex d j b e) : F.epsArcPath (a (ξ.symm i)) v.1
      ((jointGlobalParam F a k ξ u v).2 (ξ.symm i)) = jointEpsPoint F a k ξ u v i := by
    exact F.epsChart_position a k v.1 _ _ (jointInterior_localUnit ξ u arc σ v.2 hv.2 _)
  cases f with
  | inl p =>
    change Complex.exp (L _ _ _)=_
    rw [src.punctureExp _ hg]
    unfold EpsilonFamily.epsGlobalPunctureDistance
    exact congrArg (fun z=>z-F.xPoint p.2) (H p.1)
  | inr p =>
    have Hp := (cellPairs_mem ξ (orderedPairs n) p.val.1 p.val.2).mp p.property
    change Complex.exp (LP _ _)=_
    rw [src.pairExp _ hg _ Hp]
    unfold EpsilonFamily.epsGlobalPairDistance
    change F.epsArcPath (a (ξ.symm p.val.1)) v.1 ((jointGlobalParam F a k ξ u v).2 (ξ.symm p.val.1))-
      F.epsArcPath (a (ξ.symm p.val.2)) v.1 ((jointGlobalParam F a k ξ u v).2 (ξ.symm p.val.2)) = _
    rw [H p.val.1,H p.val.2]
    rfl

/-- Actual continuous limiting logs on an arbitrary surviving full chamber.
Only geometric noncollision at epsilon zero is needed; the limit itself
is constructed from the global epsilon sheet. -/
theorem jointTransportedLogLimits (src : EpsilonLogSource F a L LP)
    (hk : admissibleCell (arcOrder a) k)
    (hc : cellOrderCompatibility (slotOf F.reference a k) ξ u arc)
    (σ : Shuffle d j u) (eps : ℕ→ℝ) (he : ∀ m,eps m∈F.interval)
    (hlim : Tendsto eps atTop (𝓝 0))
    (hnz : ∀ t∈jointInterior σ arc,
      ∀ f,jointEpsFactor F a k ξ u (0,t) f≠0) :
    ∃ S : JointChart d j b e→PeriodFactors (I:=StagePuncture E) (cellPairs ξ (orderedPairs n))→ℂ,
      (∀ f,ContinuousOn (fun t=>S t f) (jointInterior σ arc)) ∧
      ∀ t∈jointInterior σ arc, ∀ f,
        Complex.exp (S t f)=jointEpsFactor F a k ξ u (0,t) f ∧
        Tendsto (fun m=>jointEpsLogs F a k ξ u L LP (eps m,t) f) atTop (𝓝 (S t f)) := by
  classical
  have H (f : PeriodFactors (I:=StagePuncture E) (cellPairs ξ (orderedPairs n))) :=
    transportedLog_limit (jointInterior σ arc) (F.interval×ˢ jointInterior σ arc)
      (fun v=>jointEpsFactor F a k ξ u v f) (fun v=>jointEpsLogs F a k ξ u L LP v f)
      (jointEpsFactor_continuous F a k ξ u f)
      (jointEpsLogs_continuous F a k ξ u arc L LP src hk hc σ f)
      (fun _ hv=>jointEpsLogs_exp F a k ξ u arc L LP src hk hc σ hv f)
      (fun t ht=>hnz t ht f)
      (fun _ _=>⟨F.δ,F.δpos,fun _ hδ _ hu=>⟨hδ,hu.2⟩⟩)
      eps (fun m=>(he m).1) hlim
  choose S hS h using H
  exact ⟨fun t f=>S f t,hS,fun t ht f=>h f t ht⟩

end LiteralCell

section CommonFactors
variable {A I I' : Type*} [Fintype A] [DecidableEq A]
variable [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']

/-- Unordered pair representatives for two different slot numberings. -/
def crossPair (key key' : A→ℕ) (hi' : Function.Injective key')
    (p : {p : A×A // p∈orderedPairsBy key}) :
    {p : A×A // p∈orderedPairsBy key'} := by
  have hp := (orderedPairsBy_iff key p.val).mp p.property
  by_cases h : key' p.val.1 < key' p.val.2
  · exact ⟨p.val,(orderedPairsBy_iff key' _).mpr h⟩
  · exact ⟨p.val.swap,(orderedPairsBy_iff key' _).mpr
      (lt_of_le_of_ne (le_of_not_gt h) (fun E=>hp.ne (congrArg key (hi' E.symm))))⟩

theorem crossPair_pos (key key' : A→ℕ) (hi' : Function.Injective key')
    (p : {p : A×A // p∈orderedPairsBy key}) (h : key' p.val.1 < key' p.val.2) :
    (crossPair key key' hi' p).val=p.val := by simp [crossPair,h]

theorem crossPair_neg (key key' : A→ℕ) (hi' : Function.Injective key')
    (p : {p : A×A // p∈orderedPairsBy key}) (h : ¬key' p.val.1 < key' p.val.2) :
    (crossPair key key' hi' p).val=p.val.swap := by simp [crossPair,h]

theorem crossPair_inverse (key key' : A→ℕ) (hi : Function.Injective key)
    (hi' : Function.Injective key') (p : {p : A×A // p∈orderedPairsBy key}) :
    crossPair key' key hi (crossPair key key' hi' p)=p := by
  apply Subtype.ext
  have hp := (orderedPairsBy_iff key p.val).mp p.property
  by_cases h : key' p.val.1 < key' p.val.2
  · have E := crossPair_pos key key' hi' p h
    rw [crossPair_pos key' key hi _ (by simpa [E] using hp),E]
  · have E := crossPair_neg key key' hi' p h
    rw [crossPair_neg key' key hi _ (by simpa [E] using not_lt_of_gt hp),E]
    rfl

def crossPairEquiv (key key' : A→ℕ) (hi : Function.Injective key) (hi' : Function.Injective key') :
    {p : A×A // p∈orderedPairsBy key} ≃ {p : A×A // p∈orderedPairsBy key'} :=
  ⟨crossPair key key' hi',crossPair key' key hi,crossPair_inverse key key' hi hi',
    crossPair_inverse key' key hi' hi⟩

def crossFactorEquiv (key key' : A→ℕ) (hi : Function.Injective key) (hi' : Function.Injective key')
    (ι : I≃I') : PeriodFactors (I:=I) (orderedPairsBy key) ≃
      PeriodFactors (I:=I') (orderedPairsBy key') :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.refl A) ι) (crossPairEquiv key key' hi hi')

theorem crossFactorEquiv_powers (key key' : A→ℕ) (hi : Function.Injective key)
    (hi' : Function.Injective key') (ι : I≃I') (c : ℝ)
    (f : PeriodFactors (I:=I) (orderedPairsBy key)) :
    actualFactorPowers (orderedPairsBy key') c (crossFactorEquiv key key' hi hi' ι f)=
      actualFactorPowers (orderedPairsBy key) c f := by cases f <;> rfl

/-- Orientation of the raw pair, when indexed by common representatives. -/
def crossFlip (key' : A→ℕ) {key : A→ℕ} :
    PeriodFactors (I:=I) (orderedPairsBy key)→Bool
  | Sum.inl _ => false
  | Sum.inr p => decide (¬key' p.val.1 < key' p.val.2)

theorem crossFactorArguments (key key' : A→ℕ) (hi : Function.Injective key)
    (hi' : Function.Injective key') (ι : I≃I')
    (x : I→ℂ) (x' : I'→ℂ) (hx : ∀ i,x' (ι i)=x i) (y : A→ℂ)
    (f : PeriodFactors (I:=I) (orderedPairsBy key)) :
    factorArgumentOpp key' x' y (crossFactorEquiv key key' hi hi' ι f)=
      (if crossFlip (key:=key) key' f then -1 else 1)*factorArgumentOpp key x y f := by
  cases f with
  | inl p => simp [factorArgumentOpp,crossFactorEquiv,crossFlip,hx]
  | inr p =>
    by_cases h : key' p.val.1 < key' p.val.2
    · simp [factorArgumentOpp,crossFactorEquiv,crossPairEquiv,crossPair_pos _ _ _ _ h,crossFlip,h]
    · simp [factorArgumentOpp,crossFactorEquiv,crossPairEquiv,crossPair_neg _ _ _ _ h,crossFlip,h]

/-- The branch product is unchanged by any finite reindexing which
preserves puncture and pair powers. -/
theorem branchWeight_crossEquiv {J K : Type*} [Fintype J] [Fintype K]
    (e : J≃K) (p : J→ℝ) (q : K→ℝ) (hp : ∀ j,q (e j)=p j) (L : K→ℂ) :
    branchWeight p (L∘e)=branchWeight q L := by
  unfold branchWeight
  apply Fintype.prod_equiv e
  intro i
  simp [hp,Function.comp_def]

end CommonFactors

section SlotFactors
variable {n d j b e : ℕ}
variable (η ξ : Fin n≃JointIndex d j b e)

def slotKey (i : JointIndex d j b e) : ℕ := (η.symm i).val

theorem slotKey_injective : Function.Injective (slotKey η) :=
  fun _ _ h=>η.symm.injective (Fin.ext h)

theorem cellPairs_eq_key :
    cellPairs ξ (orderedPairs n)=orderedPairsBy (slotKey ξ) := by
  ext p
  rcases p with ⟨i,j⟩
  rw [cellPairs_mem,orderedPairsBy_iff]
  simp [orderedPairs,slotKey]

theorem innerCellPairs_eq_key :
    cellPairs ξ (innerPairs n)=orderedPairsBy (slotKey ξ) := by
  simpa [orderedPairs,innerPairs] using cellPairs_eq_key ξ

abbrev CommonFactors (I : Type*) := PeriodFactors (I:=I) (orderedPairsBy (slotKey η))

/-- Convert common unordered factors to the literal source factor
set, in its actual slot order; no change of branch is made. -/
def sourceFactorEquiv (I : Type*) [Fintype I] [DecidableEq I] :
    CommonFactors η I ≃ PeriodFactors (I:=I) (cellPairs ξ (orderedPairs n)) :=
  (crossFactorEquiv (slotKey η) (slotKey ξ) (slotKey_injective η) (slotKey_injective ξ) (Equiv.refl I)).trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight
      (fun p=>by rw [cellPairs_eq_key])))

theorem sourceFactorEquiv_powers (I : Type*) [Fintype I] [DecidableEq I] (c : ℝ)
    (f : CommonFactors η I) :
    actualFactorPowers (cellPairs ξ (orderedPairs n)) c (sourceFactorEquiv η ξ I f)=
    actualFactorPowers (orderedPairsBy (slotKey η)) c f := by cases f <;> rfl

def targetFactorEquiv {I I' : Type*} (ι : I≃I') :
    CommonFactors η I ≃ PeriodFactors (I:=I') (cellPairs η (innerPairs n)) :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) ι)
    (Equiv.subtypeEquivRight (fun p=>by rw [innerCellPairs_eq_key]))

theorem targetFactorEquiv_powers {I I' : Type*} (ι : I≃I') (c : ℝ)
    (f : CommonFactors η I) :
    actualFactorPowers (cellPairs η (innerPairs n)) c (targetFactorEquiv η ι f)=
    actualFactorPowers (orderedPairsBy (slotKey η)) c f := by cases f <;> rfl

theorem sourceFactorEquiv_puncture {I : Type*} [Fintype I] [DecidableEq I]
    (p : JointIndex d j b e×I) :
    sourceFactorEquiv η ξ I (Sum.inl p)=Sum.inl p := rfl

theorem sourceFactorEquiv_pair_val {I : Type*} [Fintype I] [DecidableEq I]
    (p : {p : JointIndex d j b e×JointIndex d j b e // p∈orderedPairsBy (slotKey η)}) :
    (sourceFactorEquiv η ξ I (Sum.inr p)) =
      Sum.inr ⟨(crossPair (slotKey η) (slotKey ξ) (slotKey_injective ξ) p).val,
        by rw [cellPairs_eq_key]; exact (crossPair _ _ _ p).property⟩ := rfl

theorem targetFactorEquiv_puncture {I I' : Type*} (ι : I≃I') (p : JointIndex d j b e×I) :
    targetFactorEquiv η ι (Sum.inl p)=Sum.inl (p.1,ι p.2) := rfl

theorem targetFactorEquiv_pair_val {I I' : Type*} (ι : I≃I')
    (p : {p : JointIndex d j b e×JointIndex d j b e // p∈orderedPairsBy (slotKey η)}) :
    targetFactorEquiv η ι (Sum.inr p)=
      Sum.inr ⟨p.val,by rw [innerCellPairs_eq_key]; exact p.property⟩ := rfl

end SlotFactors

section CanonicalLogs
variable {n d j b e K : ℕ}
variable (η : Fin n≃JointIndex d j b e)
variable (A B : Fin K) (ext : Fin e→Fin K)
variable (vdir : Fin K→ℂ) (hvdir : ∀ i,‖vdir i‖=1) (hinj : Function.Injective vdir)
variable (assignment : Fin n→Fin K) (r : Fin K→ℝ) (hr : r∈positiveRadii K)
variable (hcompat : targetOrderCompatibility η A B ext assignment)
variable (x R slopeB : ℝ) (m q : Fin e→ℝ)
variable (hgeo : ∀ i,rayEndpoints vdir r (jointTargetArc A B ext i)=
    jointTargetTangents (d:=d) (j:=j) (b:=b) x R slopeB m q i)

theorem jointToCanonical_continuous :
    Continuous (jointToCanonical η : JointChart d j b e→Fin n→ℝ) := by
  apply continuous_pi
  intro i
  simp_rw [jointToCanonical_apply]
  exact joinParams_coordinate_continuous (η i)

include hcompat in
theorem fullTarget_toCanonical (t : JointChart d j b e)
    (ht : t∈fullTarget d j b (exteriorRegion ext)) :
    jointToCanonical η t∈orderedRayChamber assignment := by
  have H := (jointTargetRegion_order_iff ext t).mp ⟨ht.1.2,ht.2⟩
  refine ⟨fun i=>?_,?_⟩
  · rw [jointToCanonical_apply]
    cases h : η i with
    | inl s => exact ht.1.1 s
    | inr s => exact ht.2.1 s
  · intro i k hik
    rw [jointToCanonical_apply,jointToCanonical_apply]
    exact H.2 _ _ ((hcompat.2 i k).mp hik)

include hcompat hgeo in
theorem jointTargetPoint_eq_canonical (t : JointChart d j b e) (i : JointIndex d j b e) :
    jointTargetPoints x R slopeB m q t i =
      straightPoint (rayEndpoints vdir r) assignment (jointToCanonical η t) (η.symm i) := by
  have H := (congrArg (rayEndpoints vdir r) (hcompat.1 (η.symm i))).trans
    (hgeo (η (η.symm i)))
  simp only [Equiv.apply_symm_apply] at H
  unfold straightPoint
  rw [jointToCanonical_apply,H,Equiv.apply_symm_apply]
  cases i with
  | inl i => cases i <;>
      simp [jointTargetPoints,jointTargetTangents,physicalPoints,targetTangent,joinParams_inl,mul_comm]
  | inr i => simp [jointTargetPoints,jointTargetTangents,ray,joinParams_inr] <;> push_cast <;> ring

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (ι : I≃Fin (K+1)) (z : I→ℂ)
variable (hz : ∀ i,puncturePoint (rayEndpoints vdir r) (ι i)=z i)

/-- The common target log sheet is literally the canonical ray sheet
with the actual puncture and unordered pair reindex. -/
def commonTargetLogs (t : JointChart d j b e) : CommonFactors η I→ℂ :=
  canonicalJointLogs η vdir hvdir hinj assignment r t ∘ targetFactorEquiv η ι

include hr hcompat in
theorem commonTargetLogs_continuous (f : CommonFactors η I) :
    ContinuousOn (fun t=>commonTargetLogs η vdir hvdir hinj assignment r ι t f)
      (fullTarget d j b (exteriorRegion ext)) := by
  let S := canonicalRaySheet vdir hvdir hinj assignment
  have hC : ContinuousOn (jointToCanonical η) (fullTarget d j b (exteriorRegion ext)) :=
    (jointToCanonical_continuous η).continuousOn
  have hM : MapsTo (jointToCanonical η) (fullTarget d j b (exteriorRegion ext))
      (orderedRayChamber assignment) := fun t ht=>fullTarget_toCanonical η A B ext assignment hcompat t ht
  cases f with
  | inl p =>
    change ContinuousOn (fun t=>S.logs r (jointToCanonical η t) (Sum.inl (η.symm p.1,ι p.2))) _
    exact (S.variableContinuous r hr _).comp hC hM
  | inr p =>
    have Hp : (η.symm p.val.1,η.symm p.val.2)∈innerPairs n := by
      have := (orderedPairsBy_iff (slotKey η) p.val).mp p.property
      simpa [innerPairs,slotKey] using this
    unfold commonTargetLogs
    simp only [Function.comp_apply,targetFactorEquiv_pair_val]
    change ContinuousOn (fun t=>if h:(η.symm p.val.1,η.symm p.val.2)∈innerPairs n then
      S.logs r (jointToCanonical η t) (Sum.inr (Sum.inl ⟨_,h⟩)) else 0) _
    simp only [Hp,dif_pos]
    exact (S.variableContinuous r hr _).comp hC hM

include hr hcompat hgeo hz in
theorem commonTargetLogs_exp (t : JointChart d j b e)
    (ht : t∈fullTarget d j b (exteriorRegion ext)) (f : CommonFactors η I) :
    Complex.exp (commonTargetLogs η vdir hvdir hinj assignment r ι t f)=
      factorArgument (slotKey η) z (jointTargetPoints x R slopeB m q t) f := by
  let S := canonicalRaySheet vdir hvdir hinj assignment
  have H := fullTarget_toCanonical η A B ext assignment hcompat t ht
  have Hpt (i : JointIndex d j b e) := jointTargetPoint_eq_canonical η A B ext vdir assignment r
    hcompat x R slopeB m q hgeo t i
  cases f with
  | inl p =>
    change Complex.exp (S.logs r (jointToCanonical η t) (Sum.inl (η.symm p.1,ι p.2))) = _
    rw [S.lift r hr _ H,factorDifference_puncture_eq]
    unfold straightDiff factorArgument
    rw [← Hpt,hz]
  | inr p =>
    have Hp : (η.symm p.val.1,η.symm p.val.2)∈innerPairs n := by
      have := (orderedPairsBy_iff (slotKey η) p.val).mp p.property
      simpa [innerPairs,slotKey] using this
    unfold commonTargetLogs
    simp only [Function.comp_apply,targetFactorEquiv_pair_val]
    change Complex.exp (if h:(η.symm p.val.1,η.symm p.val.2)∈innerPairs n then
      S.logs r (jointToCanonical η t) (Sum.inr (Sum.inl ⟨_,h⟩)) else 0) = _
    simp only [Hp,dif_pos]
    rw [S.lift r hr _ H,factorDifference_pair_eq]
    unfold straightPairDiff factorArgument
    change _ - _ = _ - _
    rw [← Hpt p.val.2,← Hpt p.val.1]

end CanonicalLogs

section SignedLimit
variable {E : Type*} [Fintype E] [DecidableEq E]
variable {n d j b e : ℕ}
variable (F : EpsilonFamily E) (a : Fin n→ArcLabel E)
variable (k : cellOf F.reference a)
variable (η ξ : Fin n≃JointIndex d j b e)
variable (u : Fin (j+1)) (arc : Fin e→E)

def commonRawFlip (ch : ChamberIndex d j) :
    CommonFactors η (StagePuncture E)→Bool :=
  fun f=>xor (crossFlip (key:=slotKey η) (slotKey ξ) f)
    (factorFlipOpp (slotKey η) (fullPointPermutation (T:=Fin e) ch) f)

def commonReindex (ch : ChamberIndex d j) :
    Equiv.Perm (CommonFactors η (StagePuncture E)) :=
  factorPerm (slotKey η) (slotKey_injective η) (fullPointPermutation (T:=Fin e) ch)

theorem commonReindex_powers (ch : ChamberIndex d j) (c : ℝ)
    (f : CommonFactors η (StagePuncture E)) :
    actualFactorPowers (orderedPairsBy (slotKey η)) c (commonReindex η ch f) =
    actualFactorPowers (orderedPairsBy (slotKey η)) c f :=
  factorPerm_preserves_powers _ _ _ _ _

theorem commonEpsFactor_zero
    (hc : cellOrderCompatibility (slotOf F.reference a k) ξ u arc)
    (eps : ℕ→ℝ) (he : ∀ m,eps m∈F.interval)
    (hlim : Tendsto eps atTop (𝓝 0)) (t : JointChart d j b e)
    (f : CommonFactors η (StagePuncture E)) :
    jointEpsFactor F a k ξ u (0,t) (sourceFactorEquiv η ξ _ f)=
      (if crossFlip (key:=slotKey η) (slotKey ξ) f then -1 else 1)*
        factorArgumentOpp (slotKey η) F.xPoint
          (jointTargetPoints F.x F.R F.b (F.slope∘arc) (F.length∘arc) t) f := by
  have H (i : JointIndex d j b e) := jointEpsPoint_zero F a k ξ u arc hc eps he hlim t i
  cases f with
  | inl p =>
    rw [sourceFactorEquiv_puncture]
    change jointEpsPoint F a k ξ u (0,t) p.1-F.xPoint p.2=_
    rw [H]
    simp [crossFlip,factorArgumentOpp]
  | inr p =>
    rw [sourceFactorEquiv_pair_val]
    change jointEpsPoint F a k ξ u (0,t) (crossPair _ _ _ p).val.1-
      jointEpsPoint F a k ξ u (0,t) (crossPair _ _ _ p).val.2=_
    rw [H,H]
    by_cases h : slotKey ξ p.val.1 < slotKey ξ p.val.2
    · simp [crossPair_pos _ _ _ _ h,crossFlip,factorArgumentOpp,h]
    · simp [crossPair_neg _ _ _ _ h,crossFlip,factorArgumentOpp,h]

/-- All source factors at epsilon zero have the signed argument of
their actual shuffled canonical target factors, including exterior slots. -/
theorem commonEpsFactor_signed
    (hc : cellOrderCompatibility (slotOf F.reference a k) ξ u arc)
    (eps : ℕ→ℝ) (he : ∀ m,eps m∈F.interval)
    (hlim : Tendsto eps atTop (𝓝 0)) (ch : ChamberIndex d j) (t : JointChart d j b e)
    (f : CommonFactors η (StagePuncture E)) :
    jointEpsFactor F a k ξ u (0,t) (sourceFactorEquiv η ξ _ f)=
      (if commonRawFlip η ξ ch f then -1 else 1)*
        factorArgument (slotKey η) F.xPoint
          (jointTargetPoints F.x F.R F.b (F.slope∘arc) (F.length∘arc) (sortMapExt ch.2 t))
          (commonReindex η ch f) := by
  rw [commonEpsFactor_zero F a k η ξ u arc hc eps he hlim]
  let y := jointTargetPoints (d:=d) (j:=j) (b:=b) F.x F.R F.b (F.slope∘arc) (F.length∘arc)
  have H (i : JointIndex d j b e) : y (sortMapExt ch.2 t) (fullPointPermutation ch i)=y t i := by
    exact fullPhysicalPoints_relabel ch (F.x:ℂ) (ray F.b F.R)
      (fun v i=>ray ((F.slope∘arc) i) ((F.length∘arc) i*v i)) t i
  rw [factorArgumentOpp_relabel (slotKey η) (slotKey_injective η) (fullPointPermutation ch) _ _ _ H]
  unfold commonRawFlip commonReindex
  cases h1 : crossFlip (key:=slotKey η) (slotKey ξ) f <;>
    cases h2 : factorFlipOpp (slotKey η) (fullPointPermutation (T:=Fin e) ch) f <;>
    simp [h1,h2,y]

end SignedLimit

section ActualPhaseAssembly
variable {E : Type*} [Fintype E] [DecidableEq E]
variable {n d j b e : ℕ}
variable (F : EpsilonFamily E) (a : Fin n→ArcLabel E)
variable (η : Fin n≃JointIndex d j b e)
variable (k : Fin (j+1)→cellOf F.reference a)
variable (ξ : Fin (j+1)→Fin n≃JointIndex d j b e)
variable (arc : Fin e→E)
variable (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
variable (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
variable (eps : ℕ→ℝ)

/-- The common raw logs are exact reindexings of the literal original
global sheets. They are independent of the exponent parameter. -/
def commonRawLogs (m : ℕ) (u : Fin (j+1)) (t : JointChart d j b e) :
    CommonFactors η (StagePuncture E)→ℂ :=
  jointEpsLogs F a (k u) (ξ u) u L LP (eps m,t) ∘ sourceFactorEquiv η (ξ u) _

theorem commonRawLogs_weight (c : ℝ) (m : ℕ) (u : Fin (j+1)) (t : JointChart d j b e) :
    branchWeight (actualFactorPowers (orderedPairsBy (slotKey η)) c)
      (commonRawLogs F a η k ξ L LP eps m u t) =
    branchWeight (actualFactorPowers (cellPairs (ξ u) (orderedPairs n)) c)
      (jointEpsLogs F a (k u) (ξ u) u L LP (eps m,t)) :=
  branchWeight_crossEquiv (sourceFactorEquiv η (ξ u) _) _ _
    (sourceFactorEquiv_powers η (ξ u) _ c) _

def commonPulledTarget (M : JointChart d j b e→CommonFactors η (StagePuncture E)→ℂ)
    (ch : ChamberIndex d j) (t : JointChart d j b e) (f : CommonFactors η (StagePuncture E)) : ℂ :=
  M (sortMapExt ch.2 t) (commonReindex η ch f)

theorem commonPulledTarget_continuous
    (M : JointChart d j b e→CommonFactors η (StagePuncture E)→ℂ)
    (hM : ∀ f,ContinuousOn (fun t=>M t f) (fullTarget d j b (exteriorRegion arc)))
    (ch : ChamberIndex d j) (f : CommonFactors η (StagePuncture E)) :
    ContinuousOn (fun t=>commonPulledTarget η M ch t f) (jointInterior ch.2 arc) :=
  (hM (commonReindex η ch f)).comp (sortPair_continuous ch).continuousOn
    (sortPair_mapsTo_fullTarget ch (exteriorRegion arc))

/-- Full chamber phase data obtained from the same genuine epsilon
log sheets and the canonical target sheet. No dependence on c occurs
in any of these limiting logarithms. -/
theorem actualCommonPhaseData
    (src : EpsilonLogSource F a L LP)
    (hk : ∀ u,admissibleCell (arcOrder a) (k u))
    (hc : ∀ u,cellOrderCompatibility (slotOf F.reference a (k u)) (ξ u) u arc)
    (he : ∀ m,eps m∈F.interval) (hlim : Tendsto eps atTop (𝓝 0))
    (M : JointChart d j b e→CommonFactors η (StagePuncture E)→ℂ)
    (hM : ∀ f,ContinuousOn (fun t=>M t f) (fullTarget d j b (exteriorRegion arc)))
    (hMexp : ∀ t∈fullTarget d j b (exteriorRegion arc), ∀ f,Complex.exp (M t f)=
      factorArgument (slotKey η) F.xPoint
        (jointTargetPoints F.x F.R F.b (F.slope∘arc) (F.length∘arc) t) f) :
    ∃ S : ChamberIndex d j→CommonFactors η (StagePuncture E)→JointChart d j b e→ℂ,
      (∀ ch t,t∈jointInterior ch.2 arc → ∀ f,
        Tendsto (fun m=>commonRawLogs F a η k ξ L LP eps m ch.1 t f) atTop (𝓝 (S ch f t))) ∧
      (∀ ch f,ContinuousOn (S ch f) (jointInterior ch.2 arc)) ∧
      (∀ ch f,ContinuousOn (fun t=>commonPulledTarget η M ch t f) (jointInterior ch.2 arc)) ∧
      (∀ ch f t,t∈jointInterior ch.2 arc →
        Complex.exp (S ch f t)=(if commonRawFlip η (ξ ch.1) ch f then -1 else 1)*
          Complex.exp (commonPulledTarget η M ch t f)) := by
  classical
  have H (ch : ChamberIndex d j) :
    ∃ S : CommonFactors η (StagePuncture E)→JointChart d j b e→ℂ,
      (∀ t∈jointInterior ch.2 arc,∀ f,Tendsto
        (fun m=>commonRawLogs F a η k ξ L LP eps m ch.1 t f) atTop (𝓝 (S f t))) ∧
      (∀ f,ContinuousOn (S f) (jointInterior ch.2 arc)) ∧
      ∀ f t,t∈jointInterior ch.2 arc→Complex.exp (S f t)=
        (if commonRawFlip η (ξ ch.1) ch f then -1 else 1)*
          Complex.exp (commonPulledTarget η M ch t f) := by
    have HE (t : JointChart d j b e) (ht : t∈jointInterior ch.2 arc)
        (f : CommonFactors η (StagePuncture E)) :
        jointEpsFactor F a (k ch.1) (ξ ch.1) ch.1 (0,t) (sourceFactorEquiv η (ξ ch.1) _ f)=
          (if commonRawFlip η (ξ ch.1) ch f then -1 else 1)*
            Complex.exp (commonPulledTarget η M ch t f) := by
      rw [commonEpsFactor_signed F a (k ch.1) η (ξ ch.1) ch.1 arc (hc ch.1) eps he hlim ch t f]
      have H := hMexp (sortPair ch t) (sortPair_mapsTo_fullTarget ch (exteriorRegion arc) ht) (commonReindex η ch f)
      change _ = (if commonRawFlip η (ξ ch.1) ch f then -1 else 1)*Complex.exp (M (sortPair ch t) (commonReindex η ch f))
      rw [H]
      rfl
    have hnz : ∀ t∈jointInterior ch.2 arc,∀ f,jointEpsFactor F a (k ch.1) (ξ ch.1) ch.1 (0,t) f≠0 := by
      intro t ht f
      obtain ⟨f',rfl⟩ := (sourceFactorEquiv η (ξ ch.1) _).surjective f
      rw [HE t ht]
      exact mul_ne_zero (by split <;> norm_num) (Complex.exp_ne_zero _)
    obtain ⟨S,hSc,hS⟩ := jointTransportedLogLimits F a (k ch.1) (ξ ch.1) ch.1 arc
      L LP src (hk ch.1) (hc ch.1) ch.2 eps he hlim hnz
    refine ⟨fun f t=>S t (sourceFactorEquiv η (ξ ch.1) _ f),?_,?_,?_⟩
    · intro t ht f
      exact (hS t ht (sourceFactorEquiv η (ξ ch.1) _ f)).2
    · intro f
      exact hSc _
    · intro f t ht
      rw [(hS t ht (sourceFactorEquiv η (ξ ch.1) _ f)).1,HE t ht]
  choose S hSl hSc hSe using H
  exact ⟨S,hSl,hSc,commonPulledTarget_continuous η arc M hM,hSe⟩

end ActualPhaseAssembly

section CanonicalPhaseAssembly
variable {E : Type*} [Fintype E] [DecidableEq E]
variable {n d j b e K : ℕ}
variable (F : EpsilonFamily E) (a : Fin n→ArcLabel E)
variable (η : Fin n≃JointIndex d j b e)
variable (k : Fin (j+1)→cellOf F.reference a)
variable (ξ : Fin (j+1)→Fin n≃JointIndex d j b e)
variable (arc : Fin e→E)
variable (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
variable (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
variable (eps : ℕ→ℝ)
variable (A B : Fin K) (ext : Fin e→Fin K)
variable (vdir : Fin K→ℂ) (hvdir : ∀ i,‖vdir i‖=1) (hinj : Function.Injective vdir)
variable (assignment : Fin n→Fin K) (r : Fin K→ℝ) (hr : r∈positiveRadii K)
variable (hcompat : targetOrderCompatibility η A B ext assignment)
variable (hgeo : ∀ i,rayEndpoints vdir r (jointTargetArc A B ext i)=
    jointTargetTangents (d:=d) (j:=j) (b:=b) F.x F.R F.b (F.slope∘arc) (F.length∘arc) i)
variable (ι : StagePuncture E≃Fin (K+1))
variable (hz : ∀ i,puncturePoint (rayEndpoints vdir r) (ι i)=F.xPoint i)
variable (hext : exteriorRegion ext=exteriorRegion arc)

include hr hcompat hgeo hz hext in
theorem actualCanonicalPhaseData
    (src : EpsilonLogSource F a L LP)
    (hk : ∀ u,admissibleCell (arcOrder a) (k u))
    (hc : ∀ u,cellOrderCompatibility (slotOf F.reference a (k u)) (ξ u) u arc)
    (he : ∀ m,eps m∈F.interval) (hlim : Tendsto eps atTop (𝓝 0)) :
    let M := commonTargetLogs η vdir hvdir hinj assignment r ι
    ∃ S : ChamberIndex d j→CommonFactors η (StagePuncture E)→JointChart d j b e→ℂ,
      (∀ ch t,t∈jointInterior ch.2 arc → ∀ f,
        Tendsto (fun m=>commonRawLogs F a η k ξ L LP eps m ch.1 t f) atTop (𝓝 (S ch f t))) ∧
      (∀ ch f,ContinuousOn (S ch f) (jointInterior ch.2 arc)) ∧
      (∀ ch f,ContinuousOn (fun t=>commonPulledTarget η M ch t f) (jointInterior ch.2 arc)) ∧
      (∀ ch f t,t∈jointInterior ch.2 arc →
        Complex.exp (S ch f t)=(if commonRawFlip η (ξ ch.1) ch f then -1 else 1)*
          Complex.exp (commonPulledTarget η M ch t f)) := by
  dsimp only
  apply actualCommonPhaseData F a η k ξ arc L LP eps src hk hc he hlim
  · rw [← hext]
    exact commonTargetLogs_continuous η A B ext vdir hvdir hinj assignment r hr hcompat ι
  · rw [← hext]
    exact fun t ht f=>commonTargetLogs_exp η A B ext vdir hvdir hinj assignment r hr hcompat
      F.x F.R F.b (F.slope∘arc) (F.length∘arc) hgeo ι F.xPoint hz t ht f

end CanonicalPhaseAssembly

section MovingSampleLimit
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Transported limiting log sheets also control moving interior
samples. This prevents replacing a moving epsilon sample by a
different fixed sample without proving it legitimate. -/
theorem transportedLog_moving_sample
    (S : Set X) (hS : Convex ℝ S) (δ : ℝ) (hδ : 0<δ)
    (z L : ℝ×X→ℂ) (hz : Continuous z)
    (hL : ContinuousOn L (Ioo (0:ℝ) δ×ˢ S))
    (hexp : ∀ v∈Ioo (0:ℝ) δ×ˢ S,Complex.exp (L v)=z v)
    (t : X) (ht : t∈S) (hnz : z (0,t)≠0)
    (eps : ℕ→ℝ) (he : ∀ m,eps m∈Ioo (0:ℝ) δ) (helim : Tendsto eps atTop (𝓝 0))
    (u : ℕ→X) (hu : ∀ᶠ m in atTop,u m∈S) (hulim : Tendsto u atTop (𝓝 t))
    (w : ℂ) (hfixed : Tendsto (fun m=>L (eps m,t)) atTop (𝓝 w)) :
    Tendsto (fun m=>L (eps m,u m)) atTop (𝓝 w) := by
  let rot := (starRingEnd ℂ) (z (0,t))
  have hrot : rot≠0 := by simpa only [rot,starRingEnd_apply,star_ne_zero] using hnz
  have hp : 0<(rot*z (0,t)).re := by
    rw [show rot*z (0,t)=(Complex.normSq (z (0,t)):ℂ) by rw [Complex.normSq_eq_conj_mul_self]]
    exact_mod_cast Complex.normSq_pos.mpr hnz
  have ho : IsOpen {p : ℝ×X | 0<(rot*z p).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_const.mul hz))
  obtain ⟨ρ,hρ,Hρ⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hp)
  let r := min δ ρ
  have hr : 0<r := lt_min hδ hρ
  have Hrδ : r≤δ := min_le_left _ _
  have Hrρ : r≤ρ := min_le_right _ _
  let U := Ioo (0:ℝ) r×ˢ (ball t r∩S)
  have hU : Convex ℝ U := (convex_Ioo ..).prod ((convex_ball ..).inter hS)
  have hsub : U⊆Ioo (0:ℝ) δ×ˢ S :=
    fun v hv=>⟨⟨hv.1.1,hv.1.2.trans_le Hrδ⟩,hv.2.2⟩
  have hpos (v : ℝ×X) (hv : v∈U) : 0<(rot*z v).re := by
    apply Hρ
    rw [mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg hv.1.1.le]
    exact max_lt_iff.mpr ⟨hv.1.2.trans_le Hrρ,hv.2.1.trans_le Hrρ⟩
  let v0 : ℝ×X := (r/2,t)
  have hv0 : v0∈U := ⟨⟨by dsimp [v0]; linarith,by dsimp [v0]; linarith⟩,mem_ball_self hr,ht⟩
  let sh := L v0-halfplaneLog rot (z v0)
  have hM : ContinuousOn (fun v=>halfplaneLog rot (z v)) U :=
    halfplaneLog_continuousOn U z rot hz.continuousOn hpos
  have H (v : ℝ×X) (hv : v∈U) : L v=halfplaneLog rot (z v)+sh := by
    have HH := log_branch_difference_convex hU L (fun v=>halfplaneLog rot (z v))
      (hL.mono hsub) hM (fun v hv=>(hexp _ (hsub hv)).trans (halfplaneLog_exp hrot (hpos _ hv)).symm) hv hv0
    exact (eq_add_of_sub_eq HH).trans (add_comm _ _)
  have he' : ∀ᶠ m in atTop,eps m∈Ioo (0:ℝ) r :=
    (helim.eventually_lt_const hr).mono fun m hm=>⟨(he m).1,hm⟩
  have hu' : ∀ᶠ m in atTop,u m∈ball t r := hulim.eventually (ball_mem_nhds t hr)
  have hUf : ∀ᶠ m in atTop,(eps m,t)∈U := he'.mono fun m hm=>⟨hm,mem_ball_self hr,ht⟩
  have hUm : ∀ᶠ m in atTop,(eps m,u m)∈U := by
    filter_upwards [he',hu',hu] with m hm hm' hm''
    exact ⟨hm,hm',hm''⟩
  have Hf : Tendsto (fun m=>z (eps m,t)) atTop (𝓝 (z (0,t))) :=
    hz.continuousAt.tendsto.comp (helim.prodMk_nhds tendsto_const_nhds)
  have Hm : Tendsto (fun m=>z (eps m,u m)) atTop (𝓝 (z (0,t))) :=
    hz.continuousAt.tendsto.comp (helim.prodMk_nhds hulim)
  have Lf := (halfplaneLog_limit hrot hnz _ Hf (hUf.mono fun m hm=>hpos _ hm)).add
    (tendsto_const_nhds (x:=sh))
  have Lm := (halfplaneLog_limit hrot hnz _ Hm (hUm.mono fun m hm=>hpos _ hm)).add
    (tendsto_const_nhds (x:=sh))
  have LF : Tendsto (fun m=>L (eps m,t)) atTop (𝓝 (halfplaneLog rot (z (0,t))+sh)) :=
    Lf.congr' (hUf.mono fun m hm=>(H _ hm).symm)
  have LM : Tendsto (fun m=>L (eps m,u m)) atTop (𝓝 (halfplaneLog rot (z (0,t))+sh)) :=
    Lm.congr' (hUm.mono fun m hm=>(H _ hm).symm)
  rwa [← tendsto_nhds_unique hfixed LF] at LM

end MovingSampleLimit

section SingletonSamples
open AVCheck.ActualExchangeLimit.ExchangeCoords
variable {E : Type*} [Fintype E] [DecidableEq E]
variable {n b e : ℕ}
variable (F : EpsilonFamily E) (a : Fin n→ArcLabel E)
variable (k : Fin 2→cellOf F.reference a)
variable (ξ : Fin n≃JointIndex 0 1 b e)
variable (arc : Fin e→E)

def singletonFirst : JointIndex 0 1 b e := Sum.inl (Sum.inl 0)

def singletonMovingIndex : Fin n := ξ.symm singletonFirst

def singletonSample : JointChart 0 1 b e := jointSample outwardChamber.2

theorem singletonSample_return : (singletonSample : JointChart 0 1 b e)=jointSample returnChamber.2 := rfl

theorem singletonSample_mem_out : (singletonSample : JointChart 0 1 b e)∈jointInterior outwardChamber.2 arc :=
  jointSample_mem _ _

theorem singletonSample_mem_ret : (singletonSample : JointChart 0 1 b e)∈jointInterior returnChamber.2 arc := by
  rw [singletonSample_return]
  exact jointSample_mem _ _

theorem singletonSample_first : joinParams 0 1 b e singletonSample singletonFirst=(1/2:ℝ) := by
  rw [singletonFirst,joinParams_inl]
  norm_num [singletonSample,jointSample,chamberPoint,orderedPoint,outwardChamber,
    identityChamber,idShuffle]

theorem singleton_slot_indices
    (hc : ∀ u,cellOrderCompatibility (slotOf F.reference a (k u)) ξ u arc)
    (u : Fin 2) (i : Fin n) :
    (a i,(k u i).val) = (match ξ i with
      | Sum.inl (Sum.inl _) => (none,if u=0 then 2 else 0)
      | Sum.inl (Sum.inr _) => (none,4)
      | Sum.inr t => (some (some (arc t)),0)) := by
  have H := (hc u).1 i
  cases hi : ξ i with
  | inl t =>
    cases t with
    | inl t =>
      have ht : t=0 := Fin.eq_zero t
      subst t
      fin_cases u
      · rw [hi] at H
        change slotOf F.reference a (k 0) i=Sum.inl Piece.up at H
        exact (Prod.ext_iff.mpr (slotAt_injective_indices F.reference (k 0 i).isLt
          (by change 2<5; decide : 2<arcPieces F.reference (none : ArcLabel E)) H))
      · rw [hi] at H
        change slotOf F.reference a (k 1) i=Sum.inl Piece.low at H
        exact (Prod.ext_iff.mpr (slotAt_injective_indices F.reference (k 1 i).isLt
          (by change 0<5; decide : 0<arcPieces F.reference (none : ArcLabel E)) H))
    | inr t =>
      rw [hi] at H
      change slotOf F.reference a (k u) i=Sum.inl Piece.tail at H
      exact Prod.ext_iff.mpr (slotAt_injective_indices F.reference (k u i).isLt
        (by change 4<5; decide : 4<arcPieces F.reference (none : ArcLabel E)) H)
  | inr t =>
    rw [hi] at H
    change slotOf F.reference a (k u) i=Sum.inr (some (arc t)) at H
    exact Prod.ext_iff.mpr (slotAt_injective_indices F.reference (k u i).isLt
      (by change 0<1; decide : 0<arcPieces F.reference (some (some (arc t)))) H)

def returnMovingSample (p : ExchangeParams) : JointChart 0 1 b e :=
  (Function.update (singletonSample : JointChart 0 1 b e).1 (Sum.inl 0) (1-returnParam p (p.x/2)),(singletonSample : JointChart 0 1 b e).2)

theorem returnMovingSample_mem (p : ExchangeParams) (hp : p.r<p.x/2) :
    returnMovingSample (b:=b) (e:=e) p∈jointInterior returnChamber.2 arc := by
  have H := returnParam_mem p (t:=p.x/2) ⟨hp,by linarith [p.x_pos]⟩
  refine ⟨⟨?_,?_,?_⟩,singletonSample_mem_ret (b:=b) arc |>.2⟩
  · intro i
    cases i with
    | inl i =>
      have hi : i=0 := Fin.eq_zero i
      subst i
      simp only [returnMovingSample,Function.update_self,mem_Ioo]
      exact ⟨by linarith [H.2],by linarith [H.1]⟩
    | inr i =>
      simpa [returnMovingSample] using (singletonSample_mem_ret (b:=b) arc).1.1 (Sum.inr i)
  · intro i j h
    have hi : i=0 := Fin.eq_zero i
    have hj : j=0 := Fin.eq_zero j
    subst i; subst j
    exact (lt_irrefl _ h).elim
  · intro i j h
    simpa [returnMovingSample] using (singletonSample_mem_ret (b:=b) arc).1.2.2 h

theorem returnMovingSample_tendsto (eps : ℕ→ℝ) (he : ∀ m,eps m∈F.interval)
    (hlim : Tendsto eps atTop (𝓝 0)) :
    Tendsto (fun m=>returnMovingSample (b:=b) (e:=e) (F.params (eps m) (he m))) atTop
      (𝓝 singletonSample) := by
  unfold returnMovingSample
  change Tendsto (fun m : ℕ => (Function.update (singletonSample : JointChart 0 1 b e).1 (Sum.inl 0)
    (1-returnParam (F.params (eps m) (he m)) ((F.params (eps m) (he m)).x/2)), (singletonSample : JointChart 0 1 b e).2)) atTop
    (𝓝 ((singletonSample : JointChart 0 1 b e).1,(singletonSample : JointChart 0 1 b e).2))
  apply Tendsto.prodMk_nhds _ tendsto_const_nhds
  apply tendsto_pi_nhds.mpr
  intro i
  cases i with
  | inl i =>
    have hi : i=0 := Fin.eq_zero i
    subst i
    have H : Tendsto (fun m => (F.x-F.x/2)/(F.x-eps m)) atTop
        (𝓝 ((F.x-F.x/2)/(F.x-0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub hlim) (by simpa using (F.δpos.trans_le F.δx).ne')
    have G := tendsto_const_nhds.sub H (a:=1)
    have Hhalf : 1-(F.x-F.x/2)/(F.x-0)=1/2 := by
      field_simp [(F.δpos.trans_le F.δx).ne']; ring
    rw [Hhalf] at G
    change Tendsto (fun m=>Function.update singletonSample.1 (Sum.inl 0)
      (1-returnParam (F.params (eps m) (he m)) ((F.params (eps m) (he m)).x/2)) (Sum.inl 0)) atTop _
    have Hs : (singletonSample : JointChart 0 1 b e).1 (Sum.inl 0)=1/2 :=
      singletonSample_first (b:=b) (e:=e)
    rw [Hs]
    simpa [returnParam,EpsilonFamily.params] using G
  | inr i =>
    simpa [returnMovingSample] using (tendsto_const_nhds
      (x:=(singletonSample : JointChart 0 1 b e).1 (Sum.inr i)) (f:=(atTop : Filter ℕ)))

end SingletonSamples

section SingletonComparison
open AVCheck.ActualExchangeLimit.ExchangeCoords
variable {E : Type*} [Fintype E] [DecidableEq E]
variable {n b e : ℕ}
variable (F : EpsilonFamily E) (a : Fin n→ArcLabel E)
variable (k : Fin 2→cellOf F.reference a)
variable (ξ : Fin n≃JointIndex 0 1 b e)
variable (arc : Fin e→E)
variable (hc : ∀ u,cellOrderCompatibility (slotOf F.reference a (k u)) ξ u arc)
variable (hkc : ∀ u,admissibleCell (arcOrder a) (k u))

def singletonOutParams (p : ℝ) : Fin n→ℝ :=
  (jointGlobalParam F a (k 1) ξ 1 (p,singletonSample)).2

include hc in
theorem singletonOutParams_first (p : ℝ) :
    singletonOutParams F a k ξ p (singletonMovingIndex ξ)=1/2 := by
  classical
  have H := singleton_slot_indices F a k ξ arc hc 1 (singletonMovingIndex ξ)
  have HE : ξ (singletonMovingIndex ξ)=singletonFirst := by simp [singletonMovingIndex]
  rw [HE] at H
  have Hk : (k 1 (singletonMovingIndex ξ)).val=0 := congrArg Prod.snd H
  dsimp only [singletonOutParams,jointGlobalParam]
  rw [cellTranslate_apply,cellToJoint_symm_apply,HE,Hk]
  have Hp := singletonSample_first (b:=b) (e:=e)
  simp [jointReverse,singletonFirst,group] at Hp ⊢
  exact Hp

include hc in
theorem singletonRetParams_first (p : ℝ) (hp : p∈F.interval) :
    (jointGlobalParam F a (k 0) ξ 0 (p,returnMovingSample (F.params p hp))).2
      (singletonMovingIndex ξ)=2+returnParam (F.params p hp) (F.x/2) := by
  classical
  have H := singleton_slot_indices F a k ξ arc hc 0 (singletonMovingIndex ξ)
  have HE : ξ (singletonMovingIndex ξ)=singletonFirst := by simp [singletonMovingIndex]
  rw [HE] at H
  have Hk : (k 0 (singletonMovingIndex ξ)).val=2 := congrArg Prod.snd H
  dsimp only [jointGlobalParam]
  rw [cellTranslate_apply,cellToJoint_symm_apply,HE,Hk]
  simp only [singletonFirst,jointReverse,group,Fin.val_zero,Fin.val_one,zero_add,lt_self_iff_false,if_false,if_true] at *
  rw [joinParams_inl]
  simp [returnMovingSample,EpsilonFamily.params]
  ring

include hc in
theorem singletonRetParams_other (p : ℝ) (hp : p∈F.interval) (i : Fin n)
    (hi : i≠singletonMovingIndex ξ) :
    (jointGlobalParam F a (k 0) ξ 0 (p,returnMovingSample (F.params p hp))).2 i =
      singletonOutParams F a k ξ p i := by
  classical
  have H0 := singleton_slot_indices F a k ξ arc hc 0 i
  have H1 := singleton_slot_indices F a k ξ arc hc 1 i
  have Hne : ξ i≠singletonFirst := fun H=>hi (ξ.injective (by simpa [singletonMovingIndex] using H))
  dsimp only [singletonOutParams,jointGlobalParam]
  rw [cellTranslate_apply,cellTranslate_apply,cellToJoint_symm_apply,cellToJoint_symm_apply]
  cases h : ξ i with
  | inl t =>
    cases t with
    | inl t =>
      have ht : t=0 := Fin.eq_zero t
      subst t
      exact (Hne h).elim
    | inr t =>
      rw [h] at H0 H1
      have Hk0 : (k 0 i).val=4 := congrArg Prod.snd H0
      have Hk1 : (k 1 i).val=4 := congrArg Prod.snd H1
      rw [Hk0,Hk1]
      simp only [jointReverse,if_false]
      rw [joinParams_inl,joinParams_inl]
      simp [returnMovingSample]
  | inr t =>
    rw [h] at H0 H1
    have Hk0 : (k 0 i).val=0 := congrArg Prod.snd H0
    have Hk1 : (k 1 i).val=0 := congrArg Prod.snd H1
    rw [Hk0,Hk1]
    simp only [jointReverse,if_false]
    rw [joinParams_inr,joinParams_inr]
    rfl

include hc in
theorem singletonComparison_out_eq (p : ℝ) (hp : p∈F.interval) :
    comparisonConfiguration F p hp (singletonMovingIndex ξ)
      (singletonOutParams F a k ξ p) (F.x/2) false =
      jointGlobalParam F a (k 1) ξ 1 (p,singletonSample) := by
  classical
  apply Prod.ext
  · rfl
  funext i
  by_cases hi : i=singletonMovingIndex ξ
  · subst i
    change Function.update (singletonOutParams F a k ξ p) _ _ _=_
    simp only [Function.update_self]
    change _ = singletonOutParams F a k ξ p (singletonMovingIndex ξ)
    rw [singletonOutParams_first F a k ξ arc hc]
    simp [comparisonLongParam,LoopParams.coord,EpsilonFamily.params,div_div]
    field_simp [(F.δpos.trans_le F.δx).ne']; ring
  · exact Function.update_of_ne hi _ _

include hc in
theorem singletonComparison_ret_eq (p : ℝ) (hp : p∈F.interval) :
    comparisonConfiguration F p hp (singletonMovingIndex ξ)
      (singletonOutParams F a k ξ p) (F.x/2) true =
      jointGlobalParam F a (k 0) ξ 0 (p,returnMovingSample (F.params p hp)) := by
  classical
  apply Prod.ext
  · rfl
  funext i
  by_cases hi : i=singletonMovingIndex ξ
  · subst i
    change Function.update (singletonOutParams F a k ξ p) _ _ _=_
    simp only [Function.update_self]
    rw [singletonRetParams_first F a k ξ arc hc]
    simp [comparisonLongParam,LoopParams.coord]
  · rw [singletonRetParams_other F a k ξ arc hc p hp i hi]
    exact Function.update_of_ne hi _ _

include hc in
theorem singletonFirst_long : a (singletonMovingIndex ξ)=none := by
  have H := singleton_slot_indices F a k ξ arc hc 1 (singletonMovingIndex ξ)
  rw [show ξ (singletonMovingIndex ξ)=singletonFirst by simp [singletonMovingIndex]] at H
  exact congrArg Prod.fst H

include hc hkc in
theorem singletonOutParams_domain (p : ℝ) (hp : p∈F.interval) :
    singletonOutParams F a k ξ p∈globalChamber (fun i=>arcPieces F.reference (a i)) (arcOrder a) := by
  exact (jointGlobalParam_mem F a (k 1) ξ 1 arc (hkc 1) (hc 1) outwardChamber.2
    (v:=(p,singletonSample)) ⟨hp,singletonSample_mem_out arc⟩).2

include hc hkc in
theorem singletonOutParams_tail (p : ℝ) (hp : p∈F.interval) (i : Fin n)
    (hi : i≠singletonMovingIndex ξ) (hai : a i=none) :
    singletonMovingIndex ξ < i ∧ 4 < singletonOutParams F a k ξ p i := by
  classical
  have H := singleton_slot_indices F a k ξ arc hc 1 i
  have Hf := singleton_slot_indices F a k ξ arc hc 1 (singletonMovingIndex ξ)
  rw [show ξ (singletonMovingIndex ξ)=singletonFirst by simp [singletonMovingIndex]] at Hf
  have Hfk : (k 1 (singletonMovingIndex ξ)).val=0 := congrArg Prod.snd Hf
  cases h : ξ i with
  | inl t =>
    cases t with
    | inl t =>
      have ht : t=0 := Fin.eq_zero t
      subst t
      exact (hi (ξ.injective (by simpa [singletonMovingIndex,singletonFirst] using h))).elim
    | inr t =>
      rw [h] at H
      have Hk : (k 1 i).val=4 := congrArg Prod.snd H
      constructor
      · by_contra HE
        have hi' : i<singletonMovingIndex ξ := lt_of_le_of_ne (le_of_not_gt HE) hi
        have HH := hkc 1 i _ ⟨hi',hai.trans (singletonFirst_long F a k ξ arc hc).symm⟩
        rw [Hk,Hfk] at HH
        omega
      · dsimp only [singletonOutParams,jointGlobalParam]
        rw [cellTranslate_apply,cellToJoint_symm_apply,Hk,h]
        simp only [jointReverse,if_false,joinParams_inl,Nat.cast_ofNat]
        have Hp := orderedPoint_mem t
        change 4<orderedPoint t+4
        linarith [Hp.1]
  | inr t =>
    rw [h] at H
    have Ha : a i=some (some (arc t)) := congrArg Prod.fst H
    rw [hai] at Ha
    contradiction

include hc in
theorem singletonOtherCenters_off (i : Fin n) (hi : i≠singletonMovingIndex ξ) :
    LoopParams.OffRealSegment (F.x/2) F.x
      (jointTargetPoints F.x F.R F.b (F.slope∘arc) (F.length∘arc) singletonSample (ξ i)) := by
  cases h : ξ i with
  | inl t =>
    cases t with
    | inl t =>
      have ht : t=0 := Fin.eq_zero t
      subst t
      exact (hi (ξ.injective (by simpa [singletonMovingIndex,singletonFirst] using h))).elim
    | inr t =>
      have H : jointTargetPoints F.x F.R F.b (F.slope∘arc) (F.length∘arc)
          (singletonSample : JointChart 0 1 b e) (Sum.inl (Sum.inr t)) =
          ray F.b (F.R*orderedPoint t) := by
        simp [jointTargetPoints,physicalPoints,singletonSample,jointSample,chamberPoint,ray]
        push_cast
        ring
      rw [H]
      exact ray_off_segment_of_slope (F.δpos.trans_le F.δb).ne'
        (mul_pos (F.δpos.trans_le F.δR) (orderedPoint_mem t).1)
  | inr t =>
    have hs : F.slope (arc t)≠0 := by
      rcases F.external (arc t) with H|H <;> linarith [F.δpos,F.δb]
    exact ray_off_segment_of_slope hs (mul_pos (F.length_pos _) (orderedPoint_mem t).1)

end SingletonComparison

section SingletonWinding
open AVCheck.ActualExchangeLimit.ExchangeCoords
variable {E : Type*} [Fintype E] [DecidableEq E]
variable {n b e : ℕ}
variable (F : EpsilonFamily E) (a : Fin n→ArcLabel E)
variable (k : Fin 2→cellOf F.reference a)
variable (η ξ : Fin n≃JointIndex 0 1 b e)
variable (arc : Fin e→E)
variable (hc : ∀ u,cellOrderCompatibility (slotOf F.reference a (k u)) ξ u arc)
variable (hkc : ∀ u,admissibleCell (arcOrder a) (k u))
variable (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
variable (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
variable (src : EpsilonLogSource F a L LP)
variable (eps : ℕ→ℝ) (he : ∀ m,eps m∈F.interval) (hlim : Tendsto eps atTop (𝓝 0))
variable (hsmall : ∀ m,eps m<F.x/2)

def rawGlobalFactor (f : CommonFactors η (StagePuncture E)) :
    PeriodFactors (I:=StagePuncture E) (orderedPairs n) :=
  match sourceFactorEquiv η ξ _ f with
  | Sum.inl p => Sum.inl (ξ.symm p.1,p.2)
  | Sum.inr p => Sum.inr ⟨(ξ.symm p.val.1,ξ.symm p.val.2),
      (cellPairs_mem ξ (orderedPairs n) p.val.1 p.val.2).mp p.property⟩

theorem rawGlobalFactor_marked (f : CommonFactors η (StagePuncture E)) :
    rawGlobalFactor η ξ f=Sum.inl (singletonMovingIndex ξ,Sum.inr none) ↔
      f=Sum.inl (singletonFirst,Sum.inr none) := by
  cases f with
  | inl p =>
    rw [rawGlobalFactor,sourceFactorEquiv_puncture]
    simp only [Sum.inl.injEq,Prod.mk.injEq]
    rw [singletonMovingIndex,ξ.symm.injective.eq_iff]
    constructor
    · rintro ⟨h1,h2⟩
      exact Prod.ext h1 h2
    · intro h; subst p; exact ⟨rfl,rfl⟩
  | inr p =>
    rw [rawGlobalFactor,sourceFactorEquiv_pair_val]
    simp

theorem jointEpsLogs_global_factor (u : Fin 2) (v : ℝ×JointChart 0 1 b e)
    (f : CommonFactors η (StagePuncture E)) :
    jointEpsLogs F a (k u) ξ u L LP v (sourceFactorEquiv η ξ _ f)=
      actualFactorLogs (orderedPairs n) (L (jointGlobalParam F a (k u) ξ u v))
        (LP (jointGlobalParam F a (k u) ξ u v)) (rawGlobalFactor η ξ f) := by
  unfold rawGlobalFactor
  generalize sourceFactorEquiv η ξ (StagePuncture E) f=g
  cases g <;> rfl

include hc he hlim in
theorem singletonOutCenters_tendsto (i : Fin n) :
    Tendsto (fun m=>F.epsArcPath (a i) (eps m) (singletonOutParams F a k ξ (eps m) i)) atTop
      (𝓝 (jointTargetPoints F.x F.R F.b (F.slope∘arc) (F.length∘arc) singletonSample (ξ i))) := by
  have H := (jointEpsPoint_continuous F a (k 1) ξ 1 (ξ i)).continuousAt.tendsto.comp
    (hlim.prodMk_nhds (tendsto_const_nhds (x:=(singletonSample : JointChart 0 1 b e))))
  rw [jointEpsPoint_zero F a (k 1) ξ 1 arc (hc 1) eps he hlim] at H
  refine H.congr' (Eventually.of_forall fun m=>?_)
  have hh := F.epsChart_position a (k 1) (eps m) ((cellToJoint ξ 1).symm singletonSample) i
    (jointInterior_localUnit ξ 1 arc outwardChamber.2 singletonSample (singletonSample_mem_out arc) i)
  simpa [jointEpsPoint,Function.comp_def,singletonOutParams,jointGlobalParam] using hh.symm

variable (S : ChamberIndex 0 1→CommonFactors η (StagePuncture E)→JointChart 0 1 b e→ℂ)
variable (hS : ∀ ch t,t∈jointInterior ch.2 arc → ∀ f,
  Tendsto (fun m=>commonRawLogs F a η k (fun _=>ξ) L LP eps m ch.1 t f) atTop (𝓝 (S ch f t)))

include hc hkc src he hlim hsmall hS in
theorem singletonReturnLog_moving_limit (f : CommonFactors η (StagePuncture E)) :
    Tendsto (fun m=>commonRawLogs F a η k (fun _=>ξ) L LP eps m 0
      (returnMovingSample (F.params (eps m) (he m))) f) atTop
      (𝓝 (S returnChamber f singletonSample)) := by
  let g := sourceFactorEquiv η ξ (StagePuncture E) f
  let z := fun v=>jointEpsFactor F a (k 0) ξ 0 v g
  let u := fun m=>returnMovingSample (b:=b) (e:=e) (F.params (eps m) (he m))
  let ell := fun v=>jointEpsLogs F a (k 0) ξ 0 L LP v g
  have ht := singletonSample_mem_ret (b:=b) arc
  have hfixed := hS returnChamber singletonSample ht f
  have hZ : Tendsto (fun m=>z (eps m,singletonSample)) atTop (𝓝 (z (0,singletonSample))) :=
    (jointEpsFactor_continuous F a (k 0) ξ 0 g).continuousAt.tendsto.comp
      (hlim.prodMk_nhds tendsto_const_nhds)
  have hZ' : Tendsto (fun m=>z (eps m,singletonSample)) atTop
      (𝓝 (Complex.exp (S returnChamber f singletonSample))) := by
    have H := Complex.continuous_exp.continuousAt.tendsto.comp hfixed
    refine H.congr' (Eventually.of_forall fun m=>?_)
    exact jointEpsLogs_exp F a (k 0) ξ 0 arc L LP src (hkc 0) (hc 0) returnChamber.2
      (v:=(eps m,singletonSample)) ⟨he m,ht⟩ g
  have hnz : z (0,singletonSample)≠0 := by
    rw [tendsto_nhds_unique hZ hZ']
    exact Complex.exp_ne_zero _
  exact transportedLog_moving_sample (jointInterior returnChamber.2 arc)
    (jointInterior_convex returnChamber.2 arc) F.δ F.δpos z ell
    (jointEpsFactor_continuous F a (k 0) ξ 0 g)
    (jointEpsLogs_continuous F a (k 0) ξ 0 arc L LP src (hkc 0) (hc 0) returnChamber.2 g)
    (fun v hv=>jointEpsLogs_exp F a (k 0) ξ 0 arc L LP src (hkc 0) (hc 0) returnChamber.2 hv g)
    singletonSample ht hnz eps he hlim u
    (Eventually.of_forall fun m=>returnMovingSample_mem arc _ (hsmall m))
    (returnMovingSample_tendsto F eps he hlim) _ hfixed

include hc hkc src he hlim hsmall in
theorem singletonCommonLog_increment (f : CommonFactors η (StagePuncture E)) :
    Tendsto (fun m=>commonRawLogs F a η k (fun _=>ξ) L LP eps m 0
      (returnMovingSample (F.params (eps m) (he m))) f -
        commonRawLogs F a η k (fun _=>ξ) L LP eps m 1 singletonSample f) atTop
      (𝓝 (if f=Sum.inl (singletonFirst,Sum.inr none) then 2*(Real.pi:ℂ)*Complex.I else 0)) := by
  let v := fun m=>singletonOutParams F a k ξ (eps m)
  let g := singletonMovingIndex ξ
  have ha := singletonFirst_long F a k ξ arc hc
  have hv (m : ℕ) := singletonOutParams_domain F a k ξ arc hc hkc (eps m) (he m)
  have hothers (m : ℕ) (i : Fin n) (hi : i≠g) (hai : a i=none) :=
    singletonOutParams_tail F a k ξ arc hc hkc (eps m) (he m) i hi hai
  have ht (m : ℕ) : F.x/2∈Ioo (eps m) F.x := ⟨hsmall m,by linarith [F.δpos,F.δx]⟩
  have H := actualFactor_comparison_increment F eps he hlim a g ha v hv hothers (F.x/2) ht
    (fun i=>jointTargetPoints F.x F.R F.b (F.slope∘arc) (F.length∘arc) singletonSample (ξ i))
    (fun i _=>singletonOutCenters_tendsto F a k ξ arc hc eps he hlim i)
    (fun i hi=>singletonOtherCenters_off F a k ξ arc hc i hi)
    (orderedPairs n) (fun p hp=>by simpa [orderedPairs] using hp) L LP
    src.punctureContinuous src.pairContinuous src.punctureExp src.pairExp (rawGlobalFactor η ξ f)
  have Hif : (if rawGlobalFactor η ξ f=Sum.inl (g,Sum.inr none) then 2*(Real.pi:ℂ)*Complex.I else 0) =
      (if f=Sum.inl (singletonFirst,Sum.inr none) then 2*(Real.pi:ℂ)*Complex.I else 0) := by
    by_cases hf : f=Sum.inl (singletonFirst,Sum.inr none) <;>
      simp [g,rawGlobalFactor_marked,hf]
  rw [Hif] at H
  refine H.congr' (Eventually.of_forall fun m=>?_)
  dsimp only [v,g]
  rw [singletonComparison_out_eq F a k ξ arc hc (eps m) (he m),
    singletonComparison_ret_eq F a k ξ arc hc (eps m) (he m)]
  simp only [commonRawLogs,Function.comp_apply,jointEpsLogs_global_factor]

theorem singletonCommonTarget_same
    (M : JointChart 0 1 b e→CommonFactors η (StagePuncture E)→ℂ) :
    (fun f=>commonPulledTarget η M returnChamber singletonSample f)=
      (fun f=>commonPulledTarget η M outwardChamber singletonSample f) := by
  funext f
  unfold commonPulledTarget commonReindex
  rw [singleton_permutation_return_eq_outward]
  rfl

include hc hkc src he hlim hsmall hS in
/-- The actual two-cut exchange phase ratio, for the very same
limiting sheets used in the surviving integrals. The return sample
moves in its source chart to keep the physical radius fixed; the
moving-sample limit is derived above, not assumed. -/
theorem actualSingleton_sample_phase_ratio
    (M : JointChart 0 1 b e→CommonFactors η (StagePuncture E)→ℂ) (c : ℝ) :
    jointSamplePhase (actualFactorPowers (orderedPairsBy (slotKey η)) c) returnChamber
      (S returnChamber) (fun f t=>commonPulledTarget η M returnChamber t f)=
    jointSamplePhase (actualFactorPowers (orderedPairsBy (slotKey η)) c) outwardChamber
      (S outwardChamber) (fun f t=>commonPulledTarget η M outwardChamber t f) *
      Complex.exp ((c:ℂ)*(2*(Real.pi:ℂ)*Complex.I)) := by
  let powers := actualFactorPowers (I:=StagePuncture E) (orderedPairsBy (slotKey η)) c
  have H := phase_ratio_of_increment_limit powers (Sum.inl (singletonFirst,Sum.inr none))
    (fun m=>commonRawLogs F a η k (fun _=>ξ) L LP eps m 1 singletonSample)
    (fun m=>commonRawLogs F a η k (fun _=>ξ) L LP eps m 0
      (returnMovingSample (F.params (eps m) (he m))))
    (fun f=>S outwardChamber f singletonSample)
    (fun f=>S returnChamber f singletonSample)
    (fun f=>commonPulledTarget η M outwardChamber singletonSample f)
    (fun f=>hS outwardChamber singletonSample (singletonSample_mem_out arc) f)
    (singletonReturnLog_moving_limit F a k η ξ arc hc hkc L LP src eps he hlim hsmall S hS)
    (fun f=>by
      by_cases hf : f=Sum.inl (singletonFirst,Sum.inr none) <;>
        simpa [hf] using singletonCommonLog_increment F a k η ξ arc hc hkc L LP src eps he hlim hsmall f)
  unfold jointSamplePhase
  rw [← singletonSample_return (b:=b) (e:=e)]
  rw [singletonCommonTarget_same η M]
  exact H

end SingletonWinding

section PhaseNonzero
variable {E : Type*} [Fintype E] [DecidableEq E]
variable {n b e : ℕ}
variable (F : EpsilonFamily E) (a : Fin n→ArcLabel E)
variable (k : Fin 2→cellOf F.reference a)
variable (η : Fin n≃JointIndex 0 1 b e)
variable (ξ : Fin 2→Fin n≃JointIndex 0 1 b e)
variable (arc : Fin e→E)
variable (hc : ∀ u,cellOrderCompatibility (slotOf F.reference a (k u)) (ξ u) u arc)
variable (hkc : ∀ u,admissibleCell (arcOrder a) (k u))
variable (hξ : ξ 0=ξ 1)
variable (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
variable (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
variable (src : EpsilonLogSource F a L LP)
variable (eps : ℕ→ℝ) (he : ∀ m,eps m∈F.interval) (hlim : Tendsto eps atTop (𝓝 0))
variable (hsmall : ∀ m,eps m<F.x/2)
variable (S : ChamberIndex 0 1→CommonFactors η (StagePuncture E)→JointChart 0 1 b e→ℂ)
variable (hS : ∀ ch t,t∈jointInterior ch.2 arc → ∀ f,
  Tendsto (fun m=>commonRawLogs F a η k ξ L LP eps m ch.1 t f) atTop (𝓝 (S ch f t)))

include hc hkc hξ src he hlim hsmall hS in
theorem actualSingleton_sample_phase_ratio_family
    (M : JointChart 0 1 b e→CommonFactors η (StagePuncture E)→ℂ) (c : ℝ) :
    jointSamplePhase (actualFactorPowers (orderedPairsBy (slotKey η)) c) returnChamber
      (S returnChamber) (fun f t=>commonPulledTarget η M returnChamber t f)=
    jointSamplePhase (actualFactorPowers (orderedPairsBy (slotKey η)) c) outwardChamber
      (S outwardChamber) (fun f t=>commonPulledTarget η M outwardChamber t f) *
      Complex.exp ((c:ℂ)*(2*(Real.pi:ℂ)*Complex.I)) := by
  have hξ' : ξ=fun _=>ξ 0 := by funext u; fin_cases u <;> simp [hξ]
  have hc' (u : Fin 2) : cellOrderCompatibility (slotOf F.reference a (k u)) (ξ 0) u arc := by
    have H := hc u
    fin_cases u <;> simpa [hξ] using H
  have hS' : ∀ ch t,t∈jointInterior ch.2 arc → ∀ f,Tendsto
      (fun m=>commonRawLogs F a η k (fun _=>ξ 0) L LP eps m ch.1 t f) atTop (𝓝 (S ch f t)) := by
    intro ch t ht f
    have H := hS ch t ht f
    have Hξ : (fun m=>commonRawLogs F a η k ξ L LP eps m ch.1 t f)=
        (fun m=>commonRawLogs F a η k (fun _=>ξ 0) L LP eps m ch.1 t f) := by
      funext m
      have HE : ξ ch.1=ξ 0 := congrFun hξ' ch.1
      exact congrArg (fun ζ : Fin n≃JointIndex 0 1 b e => jointEpsLogs F a (k ch.1) ζ ch.1 L LP (eps m,t) (sourceFactorEquiv η ζ _ f)) HE
    rwa [Hξ] at H
  exact actualSingleton_sample_phase_ratio F a k η (ξ 0) arc hc' hkc L LP src eps he hlim hsmall S hS' M c

include hc hkc hξ src he hlim hsmall hS in
theorem actualSingleton_exchangeCoefficient_ne_zero
    (M : JointChart 0 1 b e→CommonFactors η (StagePuncture E)→ℂ) (c : ℝ)
    (hci : ∀ z : ℤ,c≠(z:ℝ)) :
    exchangeCoefficient (fun ch=>jointSamplePhase (actualFactorPowers (orderedPairsBy (slotKey η)) c)
      ch (S ch) (fun f t=>commonPulledTarget η M ch t f)) ≠0 := by
  let powers := actualFactorPowers (I:=StagePuncture E) (orderedPairsBy (slotKey η)) c
  let phase := fun ch=>jointSamplePhase powers ch (S ch) (fun f t=>commonPulledTarget η M ch t f)
  have H := actualSingleton_sample_phase_ratio_family F a k η ξ arc hc hkc hξ L LP src eps he hlim hsmall S hS M c
  change exchangeCoefficient phase≠0
  rw [exchangeCoefficient_one,show phase returnChamber=phase outwardChamber*
    Complex.exp ((c:ℂ)*(2*(Real.pi:ℂ)*Complex.I)) from H,← mul_one_sub]
  apply mul_ne_zero (jointSamplePhase_ne_zero _ _ _ _)
  intro H'
  have Hexp : Complex.exp ((c:ℂ)*(2*(Real.pi:ℂ)*Complex.I))=1 := (sub_eq_zero.mp H').symm
  obtain ⟨m,hm⟩ := Complex.exp_eq_one_iff.mp Hexp
  have hn : (2*(Real.pi:ℂ)*Complex.I)≠0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  exact hci m (by exact_mod_cast mul_right_cancel₀ hn hm)

end PhaseNonzero

/-- The zero-transfer cut has one chamber, whose actual branch ratio
never vanishes, independent of choices of coherent sheets. -/
theorem actualZero_exchangeCoefficient_ne_zero {E : Type*} [Fintype E] [DecidableEq E]
    {n d b e : ℕ} (η : Fin n≃JointIndex d 0 b e)
    (S : ChamberIndex d 0→CommonFactors η (StagePuncture E)→JointChart d 0 b e→ℂ)
    (M : JointChart d 0 b e→CommonFactors η (StagePuncture E)→ℂ) (c : ℝ) :
    exchangeCoefficient (fun ch=>jointSamplePhase (actualFactorPowers (orderedPairsBy (slotKey η)) c)
      ch (S ch) (fun f t=>commonPulledTarget η M ch t f))≠0 :=
  exchangeCoefficient_zero_ne_zero _ (jointSamplePhase_ne_zero _ _ _ _)

end AVCheck.ActualExchangePhaseLimit
