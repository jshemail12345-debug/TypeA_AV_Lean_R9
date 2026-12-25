import AVCheck.ActualMovingHorizontal
import AVCheck.ActualMovingCells

namespace AVCheck.ActualBoundaryAssembly
noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped BigOperators
open AVCheck.ActualMovingHorizontal AVCheck.ActualMovingCells
open AVCheck.ActualHorizontalTransport AVCheck.ActualPeriods

/-- Literal lower/upper coordinate face functions used by the fibre FTC
in a moving cell. The same validity predicate is used on both faces. -/
def coordinateFace {n : ℕ} (ord : Fin (n+1)→Fin (n+1)→Prop)
    [∀ i j, Decidable (ord i j)] (a : Fin (n+1))
    (P : (Fin (n+1)→ℝ)→ℂ) (upper : Bool) (v : Fin n→ℝ) : ℂ :=
  let t := a.insertNth (α:=fun _=>ℝ) (0:ℝ) v
  let lo := lowerEndpoint ord a t
  let hi := upperEndpoint ord a t
  if otherValid ord a t ∧ lo≤hi then
    P (a.insertNth (α:=fun _=>ℝ) (if upper then hi else lo) v)
  else 0

theorem cellBoundaryContribution_split {n : ℕ} (ord : Fin (n+1)→Fin (n+1)→Prop)
    [∀ i j, Decidable (ord i j)] (a : Fin (n+1)) (P : (Fin (n+1)→ℝ)→ℂ)
    (hu : Integrable (coordinateFace ord a P true) (cubeMeasure n))
    (hl : Integrable (coordinateFace ord a P false) (cubeMeasure n)) :
    cellBoundaryContribution ord a P =
      (∫ v,coordinateFace ord a P true v ∂(cubeMeasure n))-
      (∫ v,coordinateFace ord a P false v ∂(cubeMeasure n)) := by
  rw [←integral_sub hu hl]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  unfold coordinateFace
  dsimp
  split <;> simp_all

/-- Once the integrated actual coordinate faces have been matched at
neighboring piece corners and vanish at the two true ends, the total
finite-cell boundary term is zero. The reindexing and telescoping
are the proved dependent product identities, not assumed cancellation. -/
theorem finiteCell_boundary_sum_cancel {n : ℕ} (M : Fin (n+1)→ℕ)
    (hM : ∀ i,0<M i)
    (lo hi : Fin (n+1)→CellIndex M→ℂ)
    (hlo : ∀ i (v : OtherCell M i),
      lo i (i.insertNth (α:=fun j=>Fin (M j)) ⟨0,hM i⟩ v)=0)
    (hhi : ∀ i (v : OtherCell M i),
      hi i (i.insertNth (α:=fun j=>Fin (M j)) ⟨M i-1,Nat.sub_lt (hM i) (by decide)⟩ v)=0)
    (hjoin : ∀ i (v : OtherCell M i) (k : ℕ) (hk : k+1<M i),
      hi i (i.insertNth (α:=fun j=>Fin (M j)) ⟨k,by omega⟩ v) =
        lo i (i.insertNth (α:=fun j=>Fin (M j)) ⟨k+1,hk⟩ v)) :
    ∑ k : CellIndex M, ∑ i : Fin (n+1), (hi i k-lo i k)=0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero (fun i _=>finite_coordinate_boundary_cancel M i (hM i) (lo i) (hi i)
    (hlo i) (hhi i) (hjoin i))

end
end AVCheck.ActualBoundaryAssembly
