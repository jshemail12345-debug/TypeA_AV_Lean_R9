import AVCheck.ActualCanonicalAnalytic
import AVCheck.ActualPeriodCoordinates

/-! The induction over the number of rays is performed on the actual
canonical period matrices. The residual analytic obligations are exactly
the entrywise collapse of these matrices and its diagonal readout. -/
namespace AVCheck.ActualCanonicalInduction
noncomputable section
set_option maxHeartbeats 0
open Set Filter
open scoped BigOperators Topology Matrix
open AVCheck.ActualPeriodBasis AVCheck.ActualPeriodBasisBridge
open AVCheck.ActualPeriodIndependence AVCheck.ActualContourTransport
open AVCheck.ActualCanonicalAnalytic AVCheck.ActualOccupancyCasimir
open AVCheck.ActualPeriodCoordinates AVCheck.ActualPeriodContraction
open AVCheck.ActualSymmetricWeights AVCheck.Uniqueness

local instance (L n : ℕ) : DecidableEq (Composition L n) := Classical.decEq _

def shrinkingRadius (m : ℕ) : ℝ := 1/((m:ℝ)+1)

theorem shrinkingRadius_pos (m : ℕ) : 0 < shrinkingRadius m := by
  unfold shrinkingRadius; positivity

theorem shrinkingRadius_tendsto : Tendsto shrinkingRadius atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem shrinkRadii_positive {L : ℕ} (r : Fin L → ℝ) (hr : r ∈ positiveRadii L) (m : ℕ) :
    Fin.cons (shrinkingRadius m) r ∈ positiveRadii (L+1) := by
  intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · exact shrinkingRadius_pos m
  · exact hr j

/-- The normalized matrix is literally the canonical matrix at the
shrinking first radius, normalized by the manuscript's column factor. -/
def canonicalShrunkMatrix (L n : ℕ) (a : Fin (L+1)→ℂ)
    (ha : ∀ i, ‖a i‖=1) (hinj : Function.Injective a)
    (γ : Fin (L+2)→ℝ) (c : ℝ) (r : Fin L→ℝ) (m : ℕ) :
    Matrix (Composition (L+1) n) (Composition (L+1) n) ℂ :=
  normalizedPeriodMatrix
    (canonicalPeriodMatrix (L+1) n a ha hinj γ c (Fin.cons (shrinkingRadius m) r))
    (shrinkingRadius m) (fun b => innerScaleExponent (headGrade b) (γ 0) (γ 1) c)

theorem canonicalShrunkMatrix_apply (L n : ℕ) (a : Fin (L+1)→ℂ)
    (ha : ∀ i, ‖a i‖=1) (hinj : Function.Injective a)
    (γ : Fin (L+2)→ℝ) (c : ℝ) (r : Fin L→ℝ) (m : ℕ) (x y : Composition (L+1) n) :
    canonicalShrunkMatrix L n a ha hinj γ c r m x y =
      canonicalPeriodMatrix (L+1) n a ha hinj γ c (Fin.cons (shrinkingRadius m) r) x y *
      (((shrinkingRadius m)^(innerScaleExponent (headGrade y) (γ 0) (γ 1) c):ℝ):ℂ)⁻¹ := by
  simp [canonicalShrunkMatrix,normalizedPeriodMatrix,Matrix.mul_diagonal]

/-- The local analytic result has only the actual normalized limit,
its strictly above-diagonal entries, and the actual diagonal blocks
as fields. In particular no nondeterminant or induction result is
postulated here. -/
structure CanonicalCollapse (L n : ℕ) (a : Fin (L+1)→ℂ)
    (ha : ∀ i, ‖a i‖=1) (hinj : Function.Injective a)
    (γ : Fin (L+2)→ℝ) (c : ℝ) where
  limitMatrix : (Fin L→ℝ) → Matrix (Composition (L+1) n) (Composition (L+1) n) ℂ
  columnScale : (Fin L→ℝ) → Composition (L+1) n → ℂ
  scale_ne_zero : ∀ r∈positiveRadii L, ∀ b, columnScale r b ≠ 0
  zero_above : ∀ r∈positiveRadii L, ∀ x y, headGrade x < headGrade y → limitMatrix r x y=0
  diagonal : ∀ r∈positiveRadii L, ∀ k : Fin (n+1),
    ∀ x y : {x : Composition (L+1) n // headGrade x=k.val},
    limitMatrix r x.val y.val =
      remainingCanonicalMatrix L n a ha hinj γ c k r
        (tailCompositionEquiv L n k.val (by omega) x)
        (tailCompositionEquiv L n k.val (by omega) y) * columnScale r y.val
  convergence : ∀ r∈positiveRadii L, ∀ x y,
    Tendsto (fun m => canonicalShrunkMatrix L n a ha hinj γ c r m x y) atTop
      (𝓝 (limitMatrix r x y))

/-- A single analytic collapse result and the true smaller determinants
give an actual nonsingular period matrix at strictly positive radii. -/
theorem CanonicalCollapse.nonsingular {L n : ℕ} {a : Fin (L+1)→ℂ}
    {ha : ∀ i, ‖a i‖=1} {hinj : Function.Injective a}
    {γ : Fin (L+2)→ℝ} {c : ℝ} (hγ : ∀ i, 0<γ i) (hc : 0<c)
    (C : CanonicalCollapse L n a ha hinj γ c)
    (hind : ∀ k : Fin (n+1), ∃ r∈positiveRadii L,
      (remainingCanonicalMatrix L n a ha hinj γ c k r).det≠0) :
    ∃ r∈positiveRadii (L+1), (canonicalPeriodMatrix (L+1) n a ha hinj γ c r).det≠0 := by
  obtain ⟨r,hr,hdet⟩ := choose_nonsingular_limiting_period_matrix_line L n
    (remainingCanonicalMatrix L n a ha hinj γ c)
    (fun k => canonicalPeriodMatrix_det_lineAnalytic L (n-k.val) (a ∘ Fin.succ)
      (fun i=>ha i.succ) (hinj.comp (Fin.succ_injective L))
      (mergedPunctureExponent γ k.val c) (mergedPunctureExponent_pos γ hγ k.val hc) hc)
    hind C.limitMatrix C.columnScale C.scale_ne_zero C.zero_above C.diagonal
  obtain ⟨m,hm⟩ := nonsingular_period_of_normalized_limit
    (fun m => canonicalPeriodMatrix (L+1) n a ha hinj γ c (Fin.cons (shrinkingRadius m) r))
    (C.limitMatrix r) shrinkingRadius shrinkingRadius_pos
    (fun b => innerScaleExponent (headGrade b) (γ 0) (γ 1) c) (C.convergence r hr) hdet
  exact ⟨Fin.cons (shrinkingRadius m) r,shrinkRadii_positive r hr m,hm⟩

/-- The full induction: the local analytic collapse is required only
when there are at least two rays. The number of integration variables
and every positive merged puncture exponent vary in the induction. -/
theorem canonicalPeriodMatrix_nonsingular_induction
    (hCollapse : ∀ (L n : ℕ), 0<L → ∀ (a : Fin (L+1)→ℂ)
      (ha : ∀ i, ‖a i‖=1) (hinj : Function.Injective a)
      (γ : Fin (L+2)→ℝ), (∀ i, 0<γ i) → ∀ c : ℝ, 0<c →
        Nonempty (CanonicalCollapse L n a ha hinj γ c)) :
    ∀ (L n : ℕ) (a : Fin (L+1)→ℂ) (ha : ∀ i, ‖a i‖=1)
      (hinj : Function.Injective a) (γ : Fin (L+2)→ℝ), (∀ i, 0<γ i) → ∀ (c : ℝ), 0<c →
        ∃ r∈positiveRadii (L+1), (canonicalPeriodMatrix (L+1) n a ha hinj γ c r).det≠0 := by
  intro L
  induction L with
  | zero =>
    intro n a ha hinj γ hγ c hc
    let r : Fin 1→ℝ := fun _=>1
    have hr : r∈positiveRadii 1 := fun _ => by norm_num [r]
    exact ⟨r,hr,oneRay_canonicalPeriodMatrix_nonzero n a ha hinj γ hγ hc⟩
  | succ L ih =>
    intro n a ha hinj γ hγ c hc
    obtain ⟨C⟩ := hCollapse (L+1) n (by omega) a ha hinj γ hγ c hc
    apply C.nonsingular hγ hc
    intro k
    exact ih (n-k.val) (a ∘ Fin.succ) (fun i => ha i.succ)
      (hinj.comp (Fin.succ_injective (L+1))) (mergedPunctureExponent γ k.val c)
      (mergedPunctureExponent_pos γ hγ k.val hc) c hc

/-- Actual canonical period columns: the normalized row-omitting
matrix and the column family are not independently chosen. -/
def canonicalColumns (L k : ℕ) (a : Fin L→ℂ) (ha : ∀ i, ‖a i‖=1)
    (hinj : Function.Injective a) (r : Fin L→ℝ) (hr : r∈positiveRadii L) (c : ℝ) :
    Composition L (k+1) → Occ (L+1) (k+1) → ℂ :=
  fun y => straightColumn c (rayEndpoints a r) (sortedRayAssignment y)
    (canonicalStraightChart a ha hinj (sortedRayAssignment y) r hr)

theorem canonicalColumns_minor (L k : ℕ) (a : Fin L→ℂ) (ha : ∀ i, ‖a i‖=1)
    (hinj : Function.Injective a) (r : Fin L→ℝ) (hr : r∈positiveRadii L) {c : ℝ} (hc : 0<c) :
    periodMinor L k (canonicalColumns L k a ha hinj r hr c) =
      canonicalPeriodMatrix L (k+1) a ha hinj (fun _=>c) c r :=
  (canonicalPeriodMatrix_eq_straightMinor L k a ha hinj hc r hr).symm

/-- At any nonsingular canonical radii, real c>2 flux identities give
the actual top-space basis for every positive c. -/
def canonicalPeriodBasis (L k : ℕ) (a : Fin L→ℂ) (ha : ∀ i, ‖a i‖=1)
    (hinj : Function.Injective a) (r : Fin L→ℝ) (hr : r∈positiveRadii L) (c : ℝ) (hc : 0<c)
    (hReal : ∀ (c : ℝ), 2<c → ∀ y, contraction (canonicalColumns L k a ha hinj r hr c y)=0)
    (hdet : (canonicalPeriodMatrix L (k+1) a ha hinj (fun _=>c) c r).det≠0) :
    supported (K:=ℂ) L (k+1) ≃ₗ[ℂ] LinearMap.ker (contraction (n:=L+1) (s:=k)) :=
  periodBasis_from_minor L k (canonicalColumns L k a ha hinj r hr c)
    (fun y => canonicalColumn_top_of_real_top a ha hinj (sortedRayAssignment y) r hr
      (fun t ht => hReal t ht y) c hc)
    (by rw [canonicalColumns_minor L k a ha hinj r hr hc]; exact hdet)


end
end AVCheck.ActualCanonicalInduction
