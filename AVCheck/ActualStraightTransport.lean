import AVCheck.ActualStraightOcc
import AVCheck.ActualStraightPhase
import AVCheck.ActualCanonicalEndpoint
import AVCheck.ActualComplexScale

/-!
Actual straight-star periods at complex exponent. A coherent transported
branch is compared with its literal canonical normalized-ray chart by a
single row-independent phase. This proves holomorphy and gives precisely
the actual radial transport identity, not a presumed period transport.
-/
namespace AVCheck.ActualStraightTransport
noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology BigOperators
open AVCheck.ActualStraightMotion AVCheck.ActualStraightOcc AVCheck.ActualStraightPhase
open AVCheck.ActualStraightJoins AVCheck.ActualCanonicalBase AVCheck.ActualCanonicalEndpoint
open AVCheck.ActualPeriodBasis AVCheck.ActualPeriodBasisBridge AVCheck.ActualPeriodDilation
open AVCheck.ActualPeriodIndependence AVCheck.ActualCanonicalAnalytic AVCheck.ActualPeriods
open AVCheck.ActualHorizontalTransport AVCheck.ActualContourTransport AVCheck.ActualTransportODE
open AVCheck.ActualHighExchangePath AVCheck.ActualHighIdentification AVCheck.ActualSymmetricWeights
open AVCheck.ActualMovingHorizontal AVCheck.ActualMovingContour AVCheck.ActualMovingCells
open AVCheck.ActualPeriodContraction
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
variable {L n k : ℕ}

/-- A genuine embedded straight star (away from its common origin). -/
structure StraightStar (L : ℕ) where
  ends : Fin L→ℂ
  nonzero : ∀ i, ends i≠0
  separate : ∀ i j, i≠j → ∀ u v : ℝ, 0<u → 0<v → (u:ℂ)*ends i≠(v:ℂ)*ends j

namespace StraightStar
variable (X : StraightStar L)

def radii (i : Fin L) := ‖X.ends i‖
def directions (i : Fin L) : ℂ := ((X.radii i)⁻¹:ℝ)*X.ends i

theorem radii_positive : X.radii∈positiveRadii L := fun i=>norm_pos_iff.mpr (X.nonzero i)

theorem directions_norm (i : Fin L) : ‖X.directions i‖=1 := by
  unfold directions
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (X.radii_positive i))]
  exact inv_mul_cancel₀ (X.radii_positive i).ne'

theorem directions_injective : Function.Injective X.directions := by
  intro i j h
  by_contra hij
  exact X.separate i j hij _ _ (inv_pos.mpr (X.radii_positive i)) (inv_pos.mpr (X.radii_positive j)) h

theorem endpoints_eq : rayEndpoints X.directions X.radii=X.ends := by
  funext i
  unfold rayEndpoints directions radii
  rw [←mul_assoc,←Complex.ofReal_mul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (X.nonzero i)),Complex.ofReal_one,one_mul]

end StraightStar

def StraightStage.starAt (S : StraightStage L) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : StraightStar L where
  ends := S.ends s
  nonzero := S.nonzero s hs
  separate := S.separate s hs

/-- The genuine branch chart and its literal sheet continuity. -/
structure CoherentChart (ends : Fin L→ℂ) (b : Fin n→Fin L) extends StraightBranchChart ends b where
  punctContinuous : ∀ i j,ContinuousOn (fun t=>logs t i j) (orderedRayChamber b)
  pairContinuous : ∀ q∈innerPairs n,ContinuousOn (fun t=>pairLogs t q) (orderedRayChamber b)

def stageChart (S : StraightStage L) (b : Fin n→Fin L) (A : S.Sheets b)
    (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : CoherentChart (S.ends s) b where
  toStraightBranchChart := S.sheetAt b A s hs
  punctContinuous := S.sheetAt_punct_cont b A s hs
  pairContinuous := fun q hq=>S.sheetAt_pair_cont b A s hs q hq

def CoherentChart.cast {E E' : Fin L→ℂ} (h : E=E') {b : Fin n→Fin L}
    (C : CoherentChart E b) : CoherentChart E' b where
  logs := C.logs
  pairLogs := C.pairLogs
  puncture_log t ht i j := by rw [←h]; exact C.puncture_log t ht i j
  pair_log t ht q hq := by rw [←h]; exact C.pair_log t ht q hq
  punctContinuous := C.punctContinuous
  pairContinuous := C.pairContinuous

def canonicalCoherent {n L : ℕ} (a : Fin L→ℂ) (ha : ∀ i,‖a i‖=1)
    (hinj : Function.Injective a) (b : Fin n→Fin L) (r : Fin L→ℝ)
    (hr : r∈positiveRadii L) : CoherentChart (rayEndpoints a r) b where
  toStraightBranchChart := canonicalStraightChart a ha hinj b r hr
  punctContinuous := fun i j=>(canonicalRaySheet a ha hinj b).variableContinuous r hr (Sum.inl (i,j))
  pairContinuous := fun q hq=>by
    simpa [canonicalStraightChart,straightChartOfRaySheet,hq] using
      (canonicalRaySheet a ha hinj b).variableContinuous r hr (Sum.inr (Sum.inl ⟨q,hq⟩))

def StraightStar.canonical (X : StraightStar L) (b : Fin n→Fin L) : CoherentChart X.ends b :=
  (canonicalCoherent X.directions X.directions_norm X.directions_injective b X.radii X.radii_positive).cast
    X.endpoints_eq

/-- The complex weighted integrand is the actual factorial-averaged
straight-ray product, with its original rational poles and tangents. -/
def complexStraightIntegrand {E : Fin L→ℂ} {b : Fin n→Fin L}
    (C : StraightBranchChart E b) (label : Fin n→Fin (L+1)) (c : ℂ)
    (t : Fin n→ℝ) : ℂ :=
  ((n.factorial:ℂ)⁻¹)*∑ π : Equiv.Perm (Fin n),
    weightedExp (rationalPoleProduct (label∘π) (straightDiff E b t))
      (periodLogSum (C.logs t) (innerPairs n) (C.pairLogs t)) c *
      ∏ i,E (b i)

def complexStraightRow {E : Fin L→ℂ} {b : Fin n→Fin L}
    (C : StraightBranchChart E b) (label : Fin n→Fin (L+1)) (c : ℂ) : ℂ :=
  ∫ t in orderedRayChamber b,complexStraightIntegrand C label c t ∂(cubeMeasure n)

def complexStraightColumn {E : Fin L→ℂ} {b : Fin (k+1)→Fin L}
    (C : StraightBranchChart E b) (c : ℂ) (x : Occ (L+1) (k+1)) : ℂ :=
  complexStraightRow C (representative x) c

theorem complexStraightIntegrand_real {E : Fin L→ℂ} {b : Fin n→Fin L}
    (C : StraightBranchChart E b) (label : Fin n→Fin (L+1)) (c : ℝ) (t : Fin n→ℝ) :
    complexStraightIntegrand C label (c:ℂ) t =
      straightIntegrand c E b label C.logs C.pairLogs t := by
  unfold complexStraightIntegrand straightIntegrand
  simp only [periodKernel_as_weightedExp]

theorem complexStraightColumn_real {E : Fin L→ℂ} {b : Fin (k+1)→Fin L}
    (C : StraightBranchChart E b) (c : ℝ) (x : Occ (L+1) (k+1)) :
    complexStraightColumn C (c:ℂ) x =
      straightIntegral c E b (representative x) C.logs C.pairLogs := by
  unfold complexStraightColumn complexStraightRow straightIntegral
  simp_rw [complexStraightIntegrand_real]

theorem complexStraightRow_cast {E E' : Fin L→ℂ} (h : E=E') {b : Fin n→Fin L}
    (C : CoherentChart E b) (l : Fin n→Fin (L+1)) (c : ℂ) :
    complexStraightRow (C.cast h).toStraightBranchChart l c = complexStraightRow C.toStraightBranchChart l c := by
  subst E'; rfl

theorem complexStraightRow_eq_of_sheets {E : Fin L→ℂ} {b : Fin n→Fin L}
    (C D : StraightBranchChart E b) (l : Fin n→Fin (L+1)) (c : ℂ)
    (h : ∀ t∈orderedRayChamber b,∀ i j,C.logs t i j=D.logs t i j)
    (hp : ∀ t∈orderedRayChamber b,∀ q∈innerPairs n,C.pairLogs t q=D.pairLogs t q) :
    complexStraightRow C l c=complexStraightRow D l c := by
  unfold complexStraightRow
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=cubeMeasure n) (orderedRayChamber_open b).measurableSet] with t ht
  unfold complexStraightIntegrand periodLogSum
  simp_rw [h t ht]
  rw [Finset.sum_congr rfl (hp t ht)]

/-- The common logarithmic shift contributes exactly one scalar phase
to every row of the actual period vector, even for complex exponent. -/
theorem complexStraightRow_phase {E : Fin L→ℂ} {b : Fin n→Fin L}
    (C D : CoherentChart E b) :
    ∃ s : ℂ,∀ c : ℂ,∀ l : Fin n→Fin (L+1),
      complexStraightRow C.toStraightBranchChart l c=
        Complex.exp (c*s)*complexStraightRow D.toStraightBranchChart l c := by
  obtain ⟨s,hs⟩ := straightChart_total_shift E b C.toStraightBranchChart D.toStraightBranchChart
    C.punctContinuous D.punctContinuous C.pairContinuous D.pairContinuous
  refine ⟨s,fun c l=>?_⟩
  unfold complexStraightRow
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=cubeMeasure n) (orderedRayChamber_open b).measurableSet] with t ht
  unfold complexStraightIntegrand
  rw [hs t ht]
  have hterm (π : Equiv.Perm (Fin n)) :
      weightedExp (rationalPoleProduct (l∘π) (straightDiff E b t))
        (periodLogSum (D.logs t) (innerPairs n) (D.pairLogs t)+s) c * (∏ i,E (b i)) =
      Complex.exp (c*s)*(weightedExp (rationalPoleProduct (l∘π) (straightDiff E b t))
        (periodLogSum (D.logs t) (innerPairs n) (D.pairLogs t)) c * (∏ i,E (b i))) := by
    unfold weightedExp; rw [mul_add,Complex.exp_add]; ring
  simp_rw [hterm]
  rw [←Finset.mul_sum]
  ring

/-- Canonical parameterLog equals the literal sum of puncture and pair
logs, including the exact pair orientation used by the straight chart. -/
theorem canonical_parameterLog_eq {n L : ℕ} (a : Fin L→ℂ) (ha : ∀ i,‖a i‖=1)
    (hinj : Function.Injective a) (b : Fin n→Fin L) (r : Fin L→ℝ)
    (hr : r∈positiveRadii L) (t : Fin n→ℝ) :
    parameterLog (canonicalRaySheet a ha hinj b) r t =
      periodLogSum ((canonicalStraightChart a ha hinj b r hr).logs t) (innerPairs n)
        ((canonicalStraightChart a ha hinj b r hr).pairLogs t) := by
  classical
  unfold parameterLog periodLogSum canonicalStraightChart straightChartOfRaySheet
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [parameterSlope,Complex.ofReal_one,one_mul,Complex.ofReal_ofNat,Complex.ofReal_zero,zero_mul,Finset.sum_const_zero,add_zero]
  rw [←Finset.mul_sum]
  congr 1
  congr 1
  rw [Finset.sum_subtype (innerPairs n) (fun _=>Iff.rfl)]
  apply Finset.sum_congr rfl
  intro q hq
  simp [hq]

/-- At c=0 the exponential kernel contains just the actual rational
poles and ray differentials; this identifies the complex amplitude
without an integrability assertion at the boundary parameter. -/
theorem canonical_parameterAmplitude_eq {n L : ℕ} (a : Fin L→ℂ) (ha : ∀ i,‖a i‖=1)
    (hinj : Function.Injective a) (b : Fin n→Fin L) (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (l : Fin n→Fin (L+1)) (t : Fin n→ℝ) (ht : t∈orderedRayChamber b) :
    parameterAmplitude (canonicalRaySheet a ha hinj b) l r t =
      rationalPoleProduct l (straightDiff (rayEndpoints a r) b t)*∏ i,(rayEndpoints a r) (b i) := by
  have H := actualRayKernel_parameter (canonicalRaySheet a ha hinj b) l r t 0
  rw [actualRayKernel_eq_periodKernel (canonicalRaySheet a ha hinj b) _ _ _ hr ht,
    periodKernel_as_weightedExp] at H
  simp only [weightedExp,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one] at H
  simp_rw [factorDifference_puncture_eq] at H
  exact H.symm



theorem canonical_complexStraightColumn_weighted (a : Fin L→ℂ) (ha : ∀ i,‖a i‖=1)
    (hinj : Function.Injective a) (b : Fin (k+1)→Fin L) (r : Fin L→ℝ)
    (hr : r∈positiveRadii L) (c : ℂ) :
    complexStraightColumn (canonicalStraightChart a ha hinj b r hr) c =
      (canonicalWeightedEndpoint a ha hinj b r hr).value c := by
  funext x
  let C := canonicalStraightChart a ha hinj b r hr
  let S := canonicalRaySheet a ha hinj b
  change (∫ t in orderedRayChamber b,complexStraightIntegrand C (representative x) c t ∂(cubeMeasure (k+1))) =
      ∫ t in orderedRayChamber b,weightedExp (averagedParameterAmplitude S (representative x) r t)
        (parameterLog S r t) c ∂(cubeMeasure (k+1))
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=cubeMeasure (k+1)) (orderedRayChamber_open b).measurableSet] with t ht
  unfold complexStraightIntegrand
  rw [averagedParameterAmplitude_weightedExp]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  rw [canonical_parameterLog_eq a ha hinj b r hr t,canonical_parameterAmplitude_eq a ha hinj b r hr _ t ht]
  unfold weightedExp
  ring

theorem canonical_complexStraightColumn_analytic (a : Fin L→ℂ) (ha : ∀ i,‖a i‖=1)
    (hinj : Function.Injective a) (b : Fin (k+1)→Fin L) (r : Fin L→ℝ)
    (hr : r∈positiveRadii L) :
    AnalyticOnNhd ℂ (complexStraightColumn (canonicalStraightChart a ha hinj b r hr)) rightHalfPlane := by
  have h : (complexStraightColumn (canonicalStraightChart a ha hinj b r hr)) =
      (canonicalWeightedEndpoint a ha hinj b r hr).value :=
    funext (canonical_complexStraightColumn_weighted a ha hinj b r hr)
  rw [h]
  exact weightedPeriodEndpoint_holomorphic _

theorem straightStar_canonical_column_analytic (X : StraightStar L) (b : Fin (k+1)→Fin L) :
    AnalyticOnNhd ℂ (complexStraightColumn (X.canonical b).toStraightBranchChart) rightHalfPlane := by
  have h : complexStraightColumn (X.canonical b).toStraightBranchChart =
      complexStraightColumn (canonicalStraightChart X.directions X.directions_norm
        X.directions_injective b X.radii X.radii_positive) := by
    funext c x
    exact complexStraightRow_cast X.endpoints_eq
      (canonicalCoherent X.directions X.directions_norm X.directions_injective b X.radii X.radii_positive)
      (representative x) c
  rw [h]
  exact canonical_complexStraightColumn_analytic X.directions X.directions_norm X.directions_injective b
    X.radii X.radii_positive

/-- Arbitrary coherently transported sheets on an actual straight star
yield holomorphic periods on the full open right half-plane. -/
theorem coherent_column_analytic (X : StraightStar L) (b : Fin (k+1)→Fin L)
    (C : CoherentChart X.ends b) :
    AnalyticOnNhd ℂ (complexStraightColumn C.toStraightBranchChart) rightHalfPlane := by
  obtain ⟨s,hs⟩ := complexStraightRow_phase C (X.canonical b)
  apply analyticOnNhd_pi_iff.mpr
  intro x c hc
  have he : (fun c=>complexStraightColumn C.toStraightBranchChart c x)=
      fun c=>Complex.exp (c*s)*complexStraightColumn (X.canonical b).toStraightBranchChart c x :=
    funext (fun c=>hs c (representative x))
  rw [he]
  apply AnalyticAt.mul
  · have hd : Differentiable ℂ (fun w : ℂ=>Complex.exp (w*s)) := by fun_prop
    exact hd.analyticAt c
  · exact (analyticOnNhd_pi_iff.mp (straightStar_canonical_column_analytic X b)) x c hc

def complexStageColumn (S : StraightStage L) (b : Fin (k+1)→Fin L) (A : S.Sheets b)
    (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : ℂ→Occ (L+1) (k+1)→ℂ :=
  complexStraightColumn (stageChart S b A s hs).toStraightBranchChart

theorem complexStageColumn_analytic (S : StraightStage L) (b : Fin (k+1)→Fin L)
    (A : S.Sheets b) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    AnalyticOnNhd ℂ (complexStageColumn S b A s hs) rightHalfPlane :=
  coherent_column_analytic (StraightStage.starAt S s hs) b (stageChart S b A s hs)

theorem complexStageColumn_real (S : StraightStage L) (b : Fin (k+1)→Fin L)
    (A : S.Sheets b) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (c : ℝ) :
    complexStageColumn S b A s hs (c:ℂ)=normalizedOccPeriod S b A c s := by
  funext x
  rw [normalizedOccPeriod_eq_straightIntegral S b A c s hs x]
  exact complexStraightColumn_real (S.sheetAt b A s hs) c x

/-- Actual analytically continued straight-star transport, on the true
occupation coordinates, for every common exponent Re c > 0. -/
theorem complexStageColumn_transport (S : StraightStage L) (b : Fin (k+1)→Fin L)
    (A : S.Sheets b) (c : ℂ) (hc : c∈rightHalfPlane) :
    complexStageColumn S b A 1 (by norm_num) c =
      stageTransport (S.concrete.operator k) c (complexStageColumn S b A 0 (by norm_num) c) := by
  have H := radialPath_horizontal_analytic_continuation 1 zero_le_one S.pos S.vel occPairMatrix
    S.pos_continuous.continuousOn continuousOn_const (fun s hs=>S.pos_injective hs)
    (complexStageColumn S b A 0 (by norm_num)) (complexStageColumn S b A 1 (by norm_num))
    (complexStageColumn_analytic S b A 0 (by norm_num))
    (complexStageColumn_analytic S b A 1 (by norm_num)) (fun r hr=>by
      refine ⟨normalizedOccPeriod S b A r,normalizedOccPeriod_radial S b A r hr,?_,?_⟩
      · exact (complexStageColumn_real S b A 0 (by norm_num) r).symm
      · exact (complexStageColumn_real S b A 1 (by norm_num) r).symm) hc
  exact H

/-- A chosen extension of the entire coherent initial chart, preserving
each individual incoming logarithm throughout the initial chamber. -/
def continuedSheets (S : StraightStage L) (b : Fin n→Fin L) (C : CoherentChart S.start b) :
    S.Sheets b :=
  Classical.choose (S.sheets_continue b C.toStraightBranchChart C.punctContinuous C.pairContinuous)

theorem continuedSheets_initial (S : StraightStage L) (b : Fin n→Fin L) (C : CoherentChart S.start b) :
    (∀ t∈orderedRayChamber b,∀ i j,(continuedSheets S b C).punct (0,t) i j=C.logs t i j) ∧
    (∀ t∈orderedRayChamber b,∀ q∈orderedPairs n,(continuedSheets S b C).pair (0,t) q=C.pairLogs t q) :=
  Classical.choose_spec (S.sheets_continue b C.toStraightBranchChart C.punctContinuous C.pairContinuous)

theorem stageEnds_zero (S : StraightStage L) : S.ends 0=S.start := affineEnds_zero _ _
theorem stageEnds_one (S : StraightStage L) : S.ends 1=S.finish := affineEnds_one _ _

/-- The actual outgoing sheet, from the same continued branch. -/
def continuedChart (S : StraightStage L) (b : Fin n→Fin L) (C : CoherentChart S.start b) :
    CoherentChart S.finish b :=
  (stageChart S b (continuedSheets S b C) 1 (by norm_num)).cast (stageEnds_one S)

theorem continuedChart_transport (S : StraightStage L) (b : Fin (k+1)→Fin L)
    (C : CoherentChart S.start b) (c : ℂ) (hc : c∈rightHalfPlane) :
    complexStraightColumn (continuedChart S b C).toStraightBranchChart c =
      stageTransport (S.concrete.operator k) c (complexStraightColumn C.toStraightBranchChart c) := by
  let A := continuedSheets S b C
  have H := complexStageColumn_transport S b A c hc
  have h1 : complexStraightColumn (continuedChart S b C).toStraightBranchChart c =
      complexStageColumn S b A 1 (by norm_num) c := by
    funext x
    exact complexStraightRow_cast (stageEnds_one S) (stageChart S b A 1 (by norm_num)) (representative x) c
  have h0 : complexStageColumn S b A 0 (by norm_num) c =
      complexStraightColumn C.toStraightBranchChart c := by
    funext x
    let D := stageChart S b A 0 (by norm_num)
    have E := complexStraightRow_cast (stageEnds_zero S) D (representative x) c
    change complexStraightRow D.toStraightBranchChart (representative x) c = complexStraightRow C.toStraightBranchChart (representative x) c
    rw [←E]
    apply complexStraightRow_eq_of_sheets
    · exact (continuedSheets_initial S b C).1
    · exact (continuedSheets_initial S b C).2
  rw [h1,H,h0]


theorem complexStraightRow_perm {E : Fin L→ℂ} {b : Fin n→Fin L}
    (C : StraightBranchChart E b) (l : Fin n→Fin (L+1))
    (σ : Equiv.Perm (Fin n)) (c : ℂ) :
    complexStraightRow C (l∘σ) c=complexStraightRow C l c := by
  unfold complexStraightRow
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  unfold complexStraightIntegrand
  congr 1
  let E' : Equiv.Perm (Equiv.Perm (Fin n)) := {
    toFun π:=π.trans σ
    invFun π:=π.trans σ.symm
    left_inv π:=by ext i; simp
    right_inv π:=by ext i; simp }
  exact Equiv.sum_comp E' (fun π=>
    weightedExp (rationalPoleProduct (l∘π) (straightDiff E b t))
      (periodLogSum (C.logs t) (innerPairs n) (C.pairLogs t)) c * ∏ i,E (b i))

theorem complexStraightRow_occ {E : Fin L→ℂ} {b : Fin n→Fin L}
    (C : StraightBranchChart E b) (l l' : Fin n→Fin (L+1))
    (h : occurrence l=occurrence l') (c : ℂ) :
    complexStraightRow C l c=complexStraightRow C l' c := by
  obtain ⟨π,hπ⟩ := (count_eq_iff_perm l' l).mp (congrArg Subtype.val h.symm)
  have he : l'=l∘π := funext (fun i=>(hπ i).symm)
  rw [he,complexStraightRow_perm]

theorem coherent_row_analytic (X : StraightStar L) (b : Fin (k+1)→Fin L)
    (C : CoherentChart X.ends b) (l : Fin (k+1)→Fin (L+1)) :
    AnalyticOnNhd ℂ (complexStraightRow C.toStraightBranchChart l) rightHalfPlane := by
  have h : complexStraightRow C.toStraightBranchChart l =
      (fun c=>complexStraightColumn C.toStraightBranchChart c (occurrence l)) := by
    funext c
    exact complexStraightRow_occ C.toStraightBranchChart l (representative (occurrence l))
      (representative_occurrence (occurrence l)).symm c
  rw [h]
  exact (analyticOnNhd_pi_iff.mp (coherent_column_analytic X b C)) (occurrence l)

/-- The unnormalized tuple row used in the actual moving-cell ODE.
The factorial normalization can be restored after the transport. -/
def complexTupleRow {E : Fin L→ℂ} {b : Fin (k+1)→Fin L}
    (C : StraightBranchChart E b) (c : ℂ) (l : Fin (k+1)→Fin (L+1)) : ℂ :=
  ((k+1).factorial:ℂ)*complexStraightRow C l c

theorem complexTupleRow_analytic (X : StraightStar L) (b : Fin (k+1)→Fin L)
    (C : CoherentChart X.ends b) :
    AnalyticOnNhd ℂ (complexTupleRow C.toStraightBranchChart) rightHalfPlane := by
  apply analyticOnNhd_pi_iff.mpr
  intro l c hc
  exact analyticAt_const.mul (coherent_row_analytic X b C l c hc)

def straightTupleStage (S : StraightStage L) (k : ℕ) :
    TransportStage ((Fin (k+1)→Fin (L+1))→ℂ) :=
  makeRadialStage 1 zero_le_one S.pos S.vel AVCheck.ActualHighCollision.occupancyPairMatrix
    S.pos_continuous.continuousOn continuousOn_const (fun s hs=>S.pos_injective hs)

theorem complexTupleStage_real (S : StraightStage L) (b : Fin (k+1)→Fin L)
    (A : S.Sheets b) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (c : ℝ) :
    complexTupleRow (S.sheetAt b A s hs) (c:ℂ)=S.sumPeriod b A c s := by
  funext l
  let C := S.movingCell b A
  let μ := (cubeMeasure (k+1)).restrict (orderedRayChamber b)
  let F := complexStraightIntegrand (S.sheetAt b A s hs) l (c:ℂ)
  let G := C.sumPulled c l s
  have hfac : ((k+1).factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (k+1)
  have hE (t : Fin (k+1)→ℝ) : ((k+1).factorial:ℂ)*F t=G t := by
    unfold F
    rw [complexStraightIntegrand_real]
    unfold straightIntegrand G MovingCell.sumPulled
    rw [←mul_assoc,mul_inv_cancel₀ hfac,one_mul]
    apply Finset.sum_congr rfl
    intro π _
    rw [MovingCell.pulled,MovingCell.kernel_eq_periodKernel]
    rfl
  change ((k+1).factorial:ℂ)*(∫ t,F t ∂μ)=∫ t,G t ∂μ
  rw [←integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall hE)

theorem complexTupleStage_transport (S : StraightStage L) (b : Fin (k+1)→Fin L)
    (A : S.Sheets b) (c : ℂ) (hc : c∈rightHalfPlane) :
    complexTupleRow (S.sheetAt b A 1 (by norm_num)) c =
      stageTransport (straightTupleStage S k) c (complexTupleRow (S.sheetAt b A 0 (by norm_num)) c) := by
  exact radialPath_horizontal_analytic_continuation 1 zero_le_one S.pos S.vel
    AVCheck.ActualHighCollision.occupancyPairMatrix S.pos_continuous.continuousOn
    continuousOn_const (fun s hs=>S.pos_injective hs)
    (complexTupleRow (S.sheetAt b A 0 (by norm_num))) (complexTupleRow (S.sheetAt b A 1 (by norm_num)))
    (complexTupleRow_analytic (StraightStage.starAt S 0 (by norm_num)) b (stageChart S b A 0 (by norm_num)))
    (complexTupleRow_analytic (StraightStage.starAt S 1 (by norm_num)) b (stageChart S b A 1 (by norm_num)))
    (fun r hr=>⟨S.sumPeriod b A r,S.sumPeriod_radial b A r hr,
      (complexTupleStage_real S b A 0 (by norm_num) r).symm,
      (complexTupleStage_real S b A 1 (by norm_num) r).symm⟩) hc

theorem continuedChart_tuple_transport (S : StraightStage L) (b : Fin (k+1)→Fin L)
    (C : CoherentChart S.start b) (c : ℂ) (hc : c∈rightHalfPlane) :
    complexTupleRow (continuedChart S b C).toStraightBranchChart c =
      stageTransport (straightTupleStage S k) c (complexTupleRow C.toStraightBranchChart c) := by
  let A := continuedSheets S b C
  have H := complexTupleStage_transport S b A c hc
  have h1 : complexTupleRow (continuedChart S b C).toStraightBranchChart c =
      complexTupleRow (S.sheetAt b A 1 (by norm_num)) c := by
    funext l
    unfold complexTupleRow
    congr 1
    exact complexStraightRow_cast (stageEnds_one S) (stageChart S b A 1 (by norm_num)) l c
  have h0 : complexTupleRow (S.sheetAt b A 0 (by norm_num)) c = complexTupleRow C.toStraightBranchChart c := by
    funext l
    unfold complexTupleRow
    congr 1
    let D := stageChart S b A 0 (by norm_num)
    change complexStraightRow D.toStraightBranchChart l c=_
    rw [←complexStraightRow_cast (stageEnds_zero S) D l c]
    apply complexStraightRow_eq_of_sheets
    · exact (continuedSheets_initial S b C).1
    · exact (continuedSheets_initial S b C).2
  rw [h1,H,h0]

/-- A chain of literal straight stages with the actual labels preserved. -/
def EndsJoin : List (StraightStage L)→(Fin L→ℂ)→(Fin L→ℂ)→Prop
  | [],z,w=>z=w
  | S::ss,z,w=>S.start=z ∧ EndsJoin ss S.finish w

theorem EndsJoin.punctures (ss : List (StraightStage L)) (z w : Fin L→ℂ)
    (h : EndsJoin ss z w) :
    PositionsJoin (ss.map StraightStage.concrete) (puncturePoint z) (puncturePoint w) := by
  induction ss generalizing z w with
  | nil => exact congrArg puncturePoint h
  | cons S ss ih =>
    obtain ⟨hS,hss⟩ := h
    simp only [List.map_cons,PositionsJoin,StraightStage.concrete_start,StraightStage.concrete_finish]
    exact ⟨congrArg puncturePoint hS,ih _ _ hss⟩

/-- Continue the incoming chart through every actual straight stage,
with equality of the full incoming and outgoing sheet at each joint.
Both tuple and true occupation transport identities hold for the very
same outgoing chart. -/
theorem straightChain_continue (ss : List (StraightStage L)) (z w : Fin L→ℂ)
    (h : EndsJoin ss z w) (b : Fin (k+1)→Fin L) (C : CoherentChart z b) :
    ∃ D : CoherentChart w b,∀ c∈rightHalfPlane,
      (complexStraightColumn D.toStraightBranchChart c =
        chainTransport (ss.map (fun S=>S.concrete.operator k)) c
          (complexStraightColumn C.toStraightBranchChart c)) ∧
      (complexTupleRow D.toStraightBranchChart c =
        chainTransport (ss.map (fun S=>straightTupleStage S k)) c
          (complexTupleRow C.toStraightBranchChart c)) := by
  induction ss generalizing z w with
  | nil =>
    change z=w at h
    subst w
    exact ⟨C,fun c hc=>by simp [chainTransport]⟩
  | cons S ss ih =>
    obtain ⟨hS,hss⟩ := h
    let C' := C.cast hS.symm
    let B := continuedChart S b C'
    obtain ⟨D,hD⟩ := ih S.finish w hss B
    refine ⟨D,fun c hc=>?_⟩
    have h0 : complexStraightColumn C'.toStraightBranchChart c=complexStraightColumn C.toStraightBranchChart c :=
      funext (fun x=>complexStraightRow_cast hS.symm C (representative x) c)
    have ht0 : complexTupleRow C'.toStraightBranchChart c=complexTupleRow C.toStraightBranchChart c := by
      funext l
      exact congrArg (fun v=>((k+1).factorial:ℂ)*v) (complexStraightRow_cast hS.symm C l c)
    have H := hD c hc
    constructor
    · rw [H.1,continuedChart_transport S b C' c hc,h0]
      rfl
    · rw [H.2,continuedChart_tuple_transport S b C' c hc,ht0]
      rfl


end
end AVCheck.ActualStraightTransport
