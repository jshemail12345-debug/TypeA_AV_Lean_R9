import AVCheck.ActualCurvedRotation
import AVCheck.ActualStraightTransport
import AVCheck.ActualScalarTransport

/-! The literal terminal inverted rotation returns every label to the
canonical base with precisely the chosen adjacent labels exchanged.
The endpoint reference columns are exactly reindexed straight periods,
up to the single coherent logarithmic shift. -/
namespace AVCheck.ActualCurvedTarget
noncomputable section
open Set Complex MeasureTheory Filter
open scoped BigOperators
open AVCheck.ActualCurvedRotation AVCheck.ActualStraightTransport AVCheck.ActualStraightJoins AVCheck.ActualStraightMotion AVCheck.ActualHighExchangePath
open AVCheck.ActualCanonicalBase AVCheck.ActualPeriodIndependence AVCheck.ActualPeriodBasisBridge
open AVCheck.ActualPeriodDilation AVCheck.ActualPeriodBasis AVCheck.ActualCanonicalEndpoint
open AVCheck.ActualHighIdentification AVCheck.ActualSymmetricWeights
open AVCheck.ActualHorizontalTransport AVCheck.ActualContourTransport
open AVCheck.ActualMovingContour AVCheck.ActualMovingContour.ExchangeParams
open AVCheck.ActualMovingContour.ExchangeParams.GrowthStage
open AVCheck.ActualPeriods
set_option maxHeartbeats 400000
variable {L n k : ℕ}

/-- Extend the ray label permutation to the full puncture list, fixing
the distinguished common origin. -/
def extendPermutation (π : Equiv.Perm (Fin L)) : Equiv.Perm (Fin (L+1)) where
  toFun := Fin.cases 0 (fun i=>(π i).succ)
  invFun := Fin.cases 0 (fun i=>(π.symm i).succ)
  left_inv j := by refine Fin.cases ?_ (fun i=>?_) j <;> simp
  right_inv j := by refine Fin.cases ?_ (fun i=>?_) j <;> simp

@[simp] theorem extendPermutation_zero (π : Equiv.Perm (Fin L)) :
    extendPermutation π 0=0 := rfl
@[simp] theorem extendPermutation_succ (π : Equiv.Perm (Fin L)) (j : Fin L) :
    extendPermutation π j.succ=(π j).succ := rfl

theorem puncturePoint_reindex (E : Fin L→ℂ) (π : Equiv.Perm (Fin L)) (j : Fin (L+1)) :
    puncturePoint (E∘π) j=puncturePoint E (extendPermutation π j) := by
  refine Fin.cases ?_ (fun i=>?_) j <;> rfl

theorem extendPermutation_swap (i j : Fin L) :
    extendPermutation (Equiv.swap i j)=Equiv.swap i.succ j.succ := by
  ext q
  refine Fin.cases ?_ (fun k=>?_) q
  · have hi : (0:Fin (L+1))≠i.succ := (Fin.succ_ne_zero i).symm
    have hj : (0:Fin (L+1))≠j.succ := (Fin.succ_ne_zero j).symm
    simp [Equiv.swap_apply_of_ne_of_ne hi hj]
  · by_cases hi:k=i
    · subst k; simp
    · by_cases hj:k=j
      · subst k; simp
      · have hi' : k.succ≠i.succ := fun e=>hi (Fin.succ_injective _ e)
        have hj' : k.succ≠j.succ := fun e=>hj (Fin.succ_injective _ e)
        simp [Equiv.swap_apply_of_ne_of_ne hi hj,Equiv.swap_apply_of_ne_of_ne hi' hj']

/-- The actual inverse rotation of the terminal curved-star punctures
returns to the canonical base with exactly the transposed labels. -/
theorem terminal_rotated_punctures (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (i j : Fin L) (hij : i<j) (hadj : ∀ k,¬(i<k ∧ k<j)) (eps : ℝ) (he : 0<eps)
    (hx : eps<alignedLength r i i) (hR : eps<alignedLength r i j)
    (hb : eps<relativeSlope (baseSlope i) (baseSlope j)) (hgap : eps<lowerGap L) :
    let S:=adjacentGrowthStage r hr i j hij hadj eps he hx hR hb hgap .tail 1 (by norm_num)
    (fun q=>rotatedPuncture S (baseDirection i) (stagePunctureEquiv i j hij.ne q)) =
      puncturePoint (rayEndpoints baseDirection r) ∘ Equiv.swap i.succ j.succ := by
  intro S
  funext q
  have H := growth_terminal_inverse_join r hr i j hij hadj eps he hx hR hb hgap
  change S.puncture ∘ stagePunctureEquiv i j hij.ne =
    (canonicalInverseRotate r hr i j).concrete.position 0 at H
  rw [StraightStage.concrete_start] at H
  unfold rotatedPuncture
  have H' := congrFun H q
  rw [Function.comp_apply] at H'
  rw [H',←puncturePoint_scale]
  have hf : (fun z=>baseDirection i*(canonicalInverseRotate r hr i j).start z)=
      (canonicalInverseRotate r hr i j).finish := rfl
  rw [hf,canonicalInverseRotate_finish,puncturePoint_reindex,extendPermutation_swap]
  rfl

/-- The chamber inequalities depend only on whether two slots are
assigned the same ray; a ray permutation leaves the chamber exactly
unchanged. -/
theorem chamber_reindex (π : Equiv.Perm (Fin L)) (b : Fin n→Fin L) :
    orderedRayChamber (π∘b)=orderedRayChamber b := by
  ext t
  change ((∀ i,t i∈Ioo (0:ℝ) 1) ∧ ∀ i j,π (b i)=π (b j) ∧ i<j→t i<t j) ↔
    (∀ i,t i∈Ioo (0:ℝ) 1) ∧ ∀ i j,b i=b j ∧ i<j→t i<t j
  simp only [π.injective.eq_iff]

theorem straightDiff_reindex (E : Fin L→ℂ) (π : Equiv.Perm (Fin L)) (b : Fin n→Fin L)
    (t : Fin n→ℝ) (i : Fin n) (j : Fin (L+1)) :
    straightDiff (E∘π) b t i j=straightDiff E (π∘b) t i (extendPermutation π j) := by
  unfold straightDiff straightPoint
  rw [puncturePoint_reindex]
  rfl

theorem straightPairDiff_reindex (E : Fin L→ℂ) (π : Equiv.Perm (Fin L)) (b : Fin n→Fin L)
    (t : Fin n→ℝ) (q : Fin n×Fin n) :
    straightPairDiff (E∘π) b t q=straightPairDiff E (π∘b) t q := rfl

def reindexedChart {E : Fin L→ℂ} (π : Equiv.Perm (Fin L)) {b : Fin n→Fin L}
    (C : CoherentChart E (π∘b)) : CoherentChart (E∘π) b where
  logs t i j := C.logs t i (extendPermutation π j)
  pairLogs := C.pairLogs
  puncture_log t ht i j := by
    rw [straightDiff_reindex]
    exact C.puncture_log t ((chamber_reindex π b).symm ▸ ht) i _
  pair_log t ht q hq := by
    rw [straightPairDiff_reindex]
    exact C.pair_log t ((chamber_reindex π b).symm ▸ ht) q hq
  punctContinuous i j := by rw [←chamber_reindex π b]; exact C.punctContinuous i _
  pairContinuous q hq := by rw [←chamber_reindex π b]; exact C.pairContinuous q hq

theorem complexStraightRow_reindex {E : Fin L→ℂ} (π : Equiv.Perm (Fin L))
    {b : Fin n→Fin L} (C : CoherentChart E (π∘b)) (l : Fin n→Fin (L+1)) (c : ℂ) :
    complexStraightRow (reindexedChart π C).toStraightBranchChart l c =
      complexStraightRow C.toStraightBranchChart (extendPermutation π∘l) c := by
  unfold complexStraightRow
  rw [chamber_reindex]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  unfold complexStraightIntegrand
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  have Hlog : periodLogSum (fun i j=>C.logs t i (extendPermutation π j)) (innerPairs n) (C.pairLogs t) =
      periodLogSum (C.logs t) (innerPairs n) (C.pairLogs t) := by
    unfold periodLogSum
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    exact Equiv.sum_comp (extendPermutation π) (C.logs t i)
  have Hden :
      rationalPoleProduct (l∘σ) (straightDiff (E∘π) b t) =
      rationalPoleProduct ((extendPermutation π∘l)∘σ) (straightDiff E (π∘b) t) := by
    unfold rationalPoleProduct
    apply Finset.prod_congr rfl
    intro i hi
    rw [straightDiff_reindex]
    rfl
  change weightedExp (rationalPoleProduct (l∘σ) (straightDiff (E∘π) b t)) _
      c * (∏ i,E (π (b i))) = _
  rw [Hden]
  change weightedExp _ (periodLogSum (fun i j=>C.logs t i (extendPermutation π j)) (innerPairs n) (C.pairLogs t))
      c * (∏ i,E (π (b i)))=_
  rw [Hlog]
  rfl

/-- The actual final reindexed straight reference column differs from the
canonical permuted column by precisely one row-independent branch scalar.
This phase is never replaced by independent per-row choices. -/
theorem final_reference_phase (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (π : Equiv.Perm (Fin L)) (b : Fin (k+1)→Fin L)
    (C : CoherentChart (rayEndpoints baseDirection r∘π) b) :
    ∃ s : ℂ,∀ c∈rightHalfPlane,∀ x : Occ (L+1) (k+1),
      complexStraightColumn C.toStraightBranchChart c x =
        Complex.exp (c*s) *
          (canonicalWeightedEndpoint baseDirection baseDirection_norm (baseDirection_injective L)
            (π∘b) r hr).value c (permOcc (extendPermutation π) x) := by
  let D := canonicalCoherent baseDirection baseDirection_norm (baseDirection_injective L) (π∘b) r hr
  obtain ⟨s,hs⟩ := complexStraightRow_phase C (reindexedChart π D)
  refine ⟨s,fun c hc x=>?_⟩
  change complexStraightRow C.toStraightBranchChart (representative x) c=_
  rw [hs c (representative x),complexStraightRow_reindex]
  congr 1
  have hOcc : occurrence (extendPermutation π∘representative x)=
      occurrence (representative (permOcc (extendPermutation π) x)) := by
    rw [representative_occurrence]
    rfl
  rw [complexStraightRow_occ _ _ _ hOcc]
  exact congrFun (canonical_complexStraightColumn_weighted baseDirection baseDirection_norm
    (baseDirection_injective L) (π∘b) r hr c) _


open AVCheck.ActualScalarTransport AVCheck.ActualGrowthOccTransport AVCheck.ActualGrowthTransport
open AVCheck.ActualTransportODE AVCheck.ActualMovingGlobalODE AVCheck.ActualOccupancyCasimir

/-- The true rotating curved endpoint, with its actual shifted logs and
unchanged piece domains, is the value transported by the regular common
exponential scalar path on a top occupation vector. -/
theorem actual_curved_exp_rotation {p : ExchangeParams} {E : Type*} [Fintype E] [DecidableEq E]
    (S : p.GrowthStage E) (e : Fin L ≃ StagePuncture E) (hS : Function.Injective S.puncture)
    (a : Fin (k+1)→AVCheck.ActualMovingCells.ArcLabel E)
    (A : StageLogs E k) (AP : StagePairLogs k) (ell c : ℂ)
    (htop : contraction (growthOccRow S e a A AP S.τ S.hτ c)=0) :
    rotatedOccRow S e a A AP S.τ S.hτ (Complex.exp ell) ell c =
      stageTransport ((scalarConcreteStage ell (S.puncture∘e) (hS.comp e.injective)).operator k) c
        (growthOccRow S e a A AP S.τ S.hτ c) := by
  rw [rotatedOccRow_scale S e a A AP S.τ S.hτ _ _ c (Complex.exp_ne_zero ell),
    scalarConcreteStage_top_transport ell c _ _ _ htop,complexDegree_eq]
  congr 1
  push_cast
  ring

end
end AVCheck.ActualCurvedTarget
