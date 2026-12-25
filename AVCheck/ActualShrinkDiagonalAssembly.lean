import AVCheck.ActualShrinkDiagonal
import AVCheck.ActualShrinkFubini
import AVCheck.ActualCanonicalInduction

/-! Exact diagonal block formula in the normalized shrinking-ray
period matrix, obtained by genuine factor splitting, Fubini and the
finite permutation average. -/

namespace AVCheck.ActualShrinkDiagonalAssembly
noncomputable section
open scoped BigOperators Matrix Topology
open Finset Set MeasureTheory Filter
open AVCheck.ActualShrinkDiagonal AVCheck.ActualShrinkFubini
open AVCheck.ActualShrinkEstimates AVCheck.ActualPeriodBasis
open AVCheck.ActualPeriodBasisBridge AVCheck.ActualPeriods
open AVCheck.ActualPeriodIndependence AVCheck.ActualPeriodCoordinates
open AVCheck.ActualSymmetricWeights AVCheck.Uniqueness
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
local instance compositionEq (L n : ℕ) : DecidableEq (Composition L n) := Classical.decEq _

section ProductIntegral
variable {L k m : ℕ}

/-- Fubini on the actual split chamber, after the exact branch
factorization, gives the product of the inner period and the actual
smaller canonical-kernel integral. -/
theorem reducedDiagonalIntegral (a : Fin (L+1)→ℂ)
    (ha : ∀ i,‖a i‖=1) (hinj : Function.Injective a) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (γ : Fin (L+2)→ℝ) (l : Fin m→Fin (L+1)) (hl : ∀ i,l i≠0) (c : ℝ) :
    (∫ t in orderedRayChamber (splitRay k b),
      reducedKernel a (splitRay k b) r 0 γ (splitLabel k l) c t ∂(cubeMeasure (k+m))) =
      diagonalBranchScale a b r γ k c*diagonalInnerIntegral a ha γ c k*
        actualRayIntegral (canonicalRaySheet (a∘Fin.succ) (fun i=>ha i.succ)
          (hinj.comp (Fin.succ_injective L)) b) (mergedPunctureExponent γ k c) l c r := by
  unfold diagonalInnerIntegral actualRayIntegral
  apply split_chamber_integral_factor
  intro u hu v hv
  exact reducedKernel_diagonal_factorization a ha hinj b r hr γ l hl c u v (fun i=>(hv.1 i).1)

theorem splitLimitAverage_factorization (a : Fin (L+1)→ℂ)
    (ha : ∀ i,‖a i‖=1) (hinj : Function.Injective a) (b : Fin m→Fin L)
    (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (γ : Fin (L+2)→ℝ) (l : Fin m→Fin (L+1)) (hl : ∀ i,l i≠0) (c : ℝ) :
    shrinkingLimitAveragedIntegral a (splitRay k b) r γ (splitLabel k l) c =
      averagedRayIntegral (canonicalRaySheet (a∘Fin.succ) (fun i=>ha i.succ)
        (hinj.comp (Fin.succ_injective L)) b) (mergedPunctureExponent γ k c) l c r *
        diagonalColumnScale a ha b r γ k c :=
  splitLimitAverage_of_factorizedIntegrals a ha hinj b r γ l hl c
    (fun q=>reducedDiagonalIntegral a ha hinj b r hr γ (l∘q) (fun i=>hl (q i)) c)

/-- Actual diagonal entries in cons-indexed row and column bases. -/
theorem shrinkingLimitMatrix_cons_diagonal (a : Fin (L+1)→ℂ)
    (ha : ∀ i,‖a i‖=1) (hinj : Function.Injective a)
    (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (γ : Fin (L+2)→ℝ) (c : ℝ) (x y : Composition L m) :
    shrinkingLimitMatrix L (k+m) a γ c r (consComposition k x) (consComposition k y) =
      canonicalPeriodMatrix L m (a∘Fin.succ) (fun i=>ha i.succ)
        (hinj.comp (Fin.succ_injective L)) (mergedPunctureExponent γ k c) c r x y *
      diagonalColumnScale a ha (sortedRayAssignment y) r γ k c := by
  unfold shrinkingLimitMatrix canonicalPeriodMatrix
  rw [sortedRayAssignment_cons]
  obtain ⟨π,hπ⟩ := fullRow_perm_split x k
  rw [hπ,shrinkingLimitAveragedIntegral_relabel]
  exact splitLimitAverage_factorization a ha hinj (sortedRayAssignment y) r hr γ
    (representative (omitRow L m x)) (representative_omitRow_ne_origin x) c

end ProductIntegral

section HeadGradeReadout
variable {L n k m : ℕ}

theorem headGrade_le_size (y : Composition (L+1) n) : headGrade y≤n :=
  headGrade_le y

/-- The column scale of the actual head-grade indexed period matrix. -/
def shrinkingDiagonalScale (a : Fin (L+1)→ℂ) (ha : ∀ i,‖a i‖=1)
    (r : Fin L→ℝ) (γ : Fin (L+2)→ℝ) (c : ℝ) (y : Composition (L+1) n) : ℂ :=
  diagonalColumnScale a ha
    (sortedRayAssignment (tailCompositionEquiv L n (headGrade y) (headGrade_le_size y) ⟨y,rfl⟩))
    r γ (headGrade y) c

theorem shrinkingDiagonalScale_ne_zero (a : Fin (L+1)→ℂ) (ha : ∀ i,‖a i‖=1)
    (r : Fin L→ℝ) (γ : Fin (L+2)→ℝ) (hγ : ∀ i,0<γ i) (c : ℝ) (hc : 0<c)
    (y : Composition (L+1) n) :
    shrinkingDiagonalScale a ha r γ c y≠0 :=
  diagonalColumnScale_ne_zero a ha _ r γ hγ _ c hc

/-- Any composition with prescribed first entry k is uniquely a
cons-prefix of its actual tail. -/
theorem exists_consComposition (x : Composition (L+1) (k+m)) (hx : headGrade x=k) :
    ∃ u : Composition L m, x=consComposition k u := by
  have H := composition_head_tail x
  let u : Composition L m := ⟨x.val.tail,by
    have hlen := congrArg List.length H
    have hsum := congrArg List.sum H
    simp only [List.length_cons,List.sum_cons] at hlen hsum
    rw [x.property.1] at hlen
    rw [x.property.2,hx] at hsum
    exact ⟨by omega,by omega⟩⟩
  refine ⟨u,?_⟩
  apply Subtype.ext
  change _=k::x.val.tail
  exact H.symm.trans (congrArg (fun a=>a::x.val.tail) hx)


theorem canonicalEntry_reindex_size {N N' : ℕ} (h : N=N')
    (a : Fin L→ℂ) (ha : ∀ i,‖a i‖=1) (hinj : Function.Injective a)
    (γ : Fin (L+1)→ℝ) (c : ℝ) (r : Fin L→ℝ)
    (x y : Composition L N) (x' y' : Composition L N')
    (hx : x.val=x'.val) (hy : y.val=y'.val) :
    canonicalPeriodMatrix L N a ha hinj γ c r x y=
      canonicalPeriodMatrix L N' a ha hinj γ c r x' y' := by
  subst N'
  have Hx : x=x' := Subtype.ext hx
  have Hy : y=y' := Subtype.ext hy
  rw [Hx,Hy]

theorem diagonalScale_reindex_size {N N' : ℕ} (h : N=N')
    (a : Fin (L+1)→ℂ) (ha : ∀ i,‖a i‖=1) (r : Fin L→ℝ)
    (γ : Fin (L+2)→ℝ) (k : ℕ) (c : ℝ)
    (y : Composition L N) (y' : Composition L N') (hy : y.val=y'.val) :
    diagonalColumnScale a ha (sortedRayAssignment y) r γ k c =
      diagonalColumnScale a ha (sortedRayAssignment y') r γ k c := by
  subst N'
  have H : y=y' := Subtype.ext hy
  rw [H]

/-- The genuine shrinking limit has the exact diagonal block shape
required by the recursive determinant step. -/
theorem shrinkingLimitMatrix_diagonal (a : Fin (L+1)→ℂ)
    (ha : ∀ i,‖a i‖=1) (hinj : Function.Injective a)
    (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (γ : Fin (L+2)→ℝ) (c : ℝ) (k : Fin (n+1))
    (x y : {z : Composition (L+1) n // headGrade z=k.val}) :
    shrinkingLimitMatrix L n a γ c r x.val y.val =
      remainingCanonicalMatrix L n a ha hinj γ c k r
        (tailCompositionEquiv L n k.val (by omega) x)
        (tailCompositionEquiv L n k.val (by omega) y) *
      shrinkingDiagonalScale a ha r γ c y.val := by
  rcases k with ⟨k,hk⟩
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ hk)
  subst n
  rcases x with ⟨x,hx⟩
  rcases y with ⟨y,hy⟩
  obtain ⟨x',rfl⟩ := exists_consComposition x hx
  obtain ⟨y',rfl⟩ := exists_consComposition y hy
  rw [shrinkingLimitMatrix_cons_diagonal (k:=k) a ha hinj r hr γ c x' y']
  have hsize : m=k+m-k := by omega
  unfold remainingCanonicalMatrix shrinkingDiagonalScale
  simp only [consComposition_head]
  congr 1
  · apply canonicalEntry_reindex_size hsize
    · rfl
    · rfl
  · apply diagonalScale_reindex_size hsize
    rfl

end HeadGradeReadout
end
end AVCheck.ActualShrinkDiagonalAssembly
