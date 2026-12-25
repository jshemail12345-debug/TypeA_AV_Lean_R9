import AVCheck.ActualMovingChartIntegral
import AVCheck.ActualSurvivingCellLimit
import AVCheck.ActualBoundaryAssembly
import AVCheck.ActualMovingChart
import AVCheck.ActualMovingEndpoint
import AVCheck.ActualMovingIntegrable
import AVCheck.ActualMovingFlux

/-!
# Finite moving-cell face cancellation

The fibre endpoints are literal predecessor/successor extrema in each
integer parameter cell. Internal corners are paired with the consecutive
cell assignment. If a consecutive assignment is inadmissible, the
corresponding valid face is instead an adjacent-variable collision,
so the trace vanishes there. This is an actual combinatorial boundary
calculation, not a hypothesis that the finite sum of faces cancels.
-/
noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology BigOperators
namespace AVCheck.ActualMovingGlobalODE
open AVCheck.ActualMovingContour AVCheck.ActualMovingCells
open AVCheck.ActualMovingCells.GrowthStage
open AVCheck.ActualMovingContour.ExchangeParams AVCheck.ActualMovingContour.ExchangeParams.GrowthStage
open AVCheck.ActualBoundaryAssembly AVCheck.ActualMovingHorizontal
open AVCheck.ActualHorizontalTransport AVCheck.ActualPeriods AVCheck.ActualContourTransport
set_option maxHeartbeats 1000000

section FibreGeometry

variable {n : ℕ}

def fiberPoint (i : Fin (n+1)) (u : ℝ) (v : Fin n→ℝ) : Fin (n+1)→ℝ :=
  i.insertNth (α:=fun _=>ℝ) u v

@[simp] theorem fiberPoint_same (i : Fin (n+1)) (u : ℝ) (v : Fin n→ℝ) :
    fiberPoint i u v i=u := by simp [fiberPoint]

theorem fiberPoint_other (i : Fin (n+1)) (u w : ℝ) (v : Fin n→ℝ) (j : Fin (n+1)) (hj : j≠i) :
    fiberPoint i u v j=fiberPoint i w v j := by
  rcases i.eq_self_or_eq_succAbove j with rfl|⟨k,rfl⟩
  · exact (hj rfl).elim
  · simp [fiberPoint]

theorem fiberPoint_update (i : Fin (n+1)) (u : ℝ) (v : Fin n→ℝ) :
    fiberPoint i u v=Function.update (fiberPoint i 0 v) i u := by
  funext j
  by_cases hj : j=i
  · subst j
    simp
  · rw [Function.update_of_ne hj]
    exact fiberPoint_other i u 0 v j hj

def fiberLo (ord : Fin (n+1)→Fin (n+1)→Prop) [∀ i j, Decidable (ord i j)]
    (i : Fin (n+1)) (v : Fin n→ℝ) : ℝ := lowerEndpoint ord i (fiberPoint i 0 v)
def fiberHi (ord : Fin (n+1)→Fin (n+1)→Prop) [∀ i j, Decidable (ord i j)]
    (i : Fin (n+1)) (v : Fin n→ℝ) : ℝ := upperEndpoint ord i (fiberPoint i 0 v)

variable (ord : Fin (n+1)→Fin (n+1)→Prop) [∀ i j, Decidable (ord i j)]
variable (i : Fin (n+1)) (v : Fin n→ℝ)

theorem lower_mem_cases :
    fiberLo ord i v=0 ∨ ∃ j≠i, ord j i ∧ fiberLo ord i v=fiberPoint i 0 v j := by
  have H : fiberLo ord i v∈lowerEndpoints ord i (fiberPoint i 0 v) := Finset.max'_mem _ (by simp [lowerEndpoints])
  rw [lowerEndpoints,Finset.mem_insert,Finset.mem_image] at H
  rcases H with h|⟨j,hj,he⟩
  · exact Or.inl h
  · have H := Finset.mem_filter.mp hj
    exact Or.inr ⟨j,H.2.1,H.2.2,he.symm⟩

theorem upper_mem_cases :
    fiberHi ord i v=1 ∨ ∃ j≠i, ord i j ∧ fiberHi ord i v=fiberPoint i 0 v j := by
  have H : fiberHi ord i v∈upperEndpoints ord i (fiberPoint i 0 v) := Finset.min'_mem _ (by simp [upperEndpoints])
  rw [upperEndpoints,Finset.mem_insert,Finset.mem_image] at H
  rcases H with h|⟨j,hj,he⟩
  · exact Or.inl h
  · have H := Finset.mem_filter.mp hj
    exact Or.inr ⟨j,H.2.1,H.2.2,he.symm⟩

theorem fiberLo_nonneg : 0≤fiberLo ord i v :=
  Finset.le_max' _ _ (by simp [lowerEndpoints])

theorem fiberHi_le_one : fiberHi ord i v≤1 :=
  Finset.min'_le _ _ (by simp [upperEndpoints])

theorem predecessor_le_fiberLo (j : Fin (n+1)) (hj : j≠i) (hp : ord j i) :
    fiberPoint i 0 v j≤fiberLo ord i v :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,hp⟩,rfl⟩))

theorem fiberHi_le_successor (j : Fin (n+1)) (hj : j≠i) (hp : ord i j) :
    fiberHi ord i v≤fiberPoint i 0 v j :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,hp⟩,rfl⟩))

theorem fiberLo_eq_zero_of_no_predecessor (h : ∀ j ≠ i, ¬ord j i) :
    fiberLo ord i v=0 := by
  rcases lower_mem_cases ord i v with H|⟨j,hj,hord,_⟩
  · exact H
  · exact (h j hj hord).elim

theorem fiberHi_eq_one_of_no_successor (h : ∀ j ≠ i, ¬ord i j) :
    fiberHi ord i v=1 := by
  rcases upper_mem_cases ord i v with H|⟨j,hj,hord,_⟩
  · exact H
  · exact (h j hj hord).elim

/-- A valid slice of a transitive strict order has a genuine nonempty
open interval. In particular, local collision faces cannot be confused
with empty fibres. -/
theorem fiberLo_lt_fiberHi (htrans : Transitive ord)
    (hv : otherValid ord i (fiberPoint i 0 v)) :
    fiberLo ord i v<fiberHi ord i v := by
  rcases lower_mem_cases ord i v with H0|⟨j,hj,hp,He⟩
  · rcases upper_mem_cases ord i v with H1|⟨k,hk,hq,He'⟩
    · linarith
    · rw [H0,He']
      exact (hv.1 k hk).1
  · rcases upper_mem_cases ord i v with H1|⟨k,hk,hq,He'⟩
    · rw [He,H1]
      exact (hv.1 j hj).2
    · rw [He,He']
      exact hv.2 j k hj hk (htrans hp hq)

/-- Every true closed fibre endpoint is in the closure of the open local
cell; this justifies taking continuous trace values at actual corners. -/
theorem fiberPoint_mem_closure (hirr : ¬ord i i) (htrans : Transitive ord)
    (hv : otherValid ord i (fiberPoint i 0 v)) {u : ℝ}
    (hu : u∈Icc (fiberLo ord i v) (fiberHi ord i v)) :
    fiberPoint i u v∈closure (unitChamber ord) := by
  let f : ℝ→Fin (n+1)→ℝ := fun w => fiberPoint i w v
  have HC : Continuous f := by
    have E : f=(fun w : ℝ => Function.update (fiberPoint i 0 v) i w) := funext (fun w => fiberPoint_update i w v)
    rw [E]
    exact (continuous_const : Continuous (fun _ : ℝ => fiberPoint i 0 v)).update i continuous_id
  have Hsub : Ioo (fiberLo ord i v) (fiberHi ord i v)⊆ f ⁻¹' closure (unitChamber ord) := by
    intro w hw
    have H := (chamber_fiber_iff ord i (fiberPoint i 0 v) hirr w).mpr ⟨hv,hw⟩
    change fiberPoint i w v∈closure (unitChamber ord)
    apply subset_closure
    rwa [fiberPoint_update]
  have Hcl := closure_minimal Hsub (isClosed_closure.preimage HC)
  have Hmem : u∈closure (Ioo (fiberLo ord i v) (fiberHi ord i v)) := by
    rwa [closure_Ioo (fiberLo_lt_fiberHi ord i v htrans hv).ne]
  exact Hcl Hmem

theorem fiberLo_collision_or_zero (hv : otherValid ord i (fiberPoint i 0 v)) :
    fiberLo ord i v=0 ∨ ∃ j≠i, ord j i ∧
      fiberPoint i (fiberLo ord i v) v i=fiberPoint i (fiberLo ord i v) v j := by
  rcases lower_mem_cases ord i v with H|⟨j,hj,hord,He⟩
  · exact Or.inl H
  · exact Or.inr ⟨j,hj,hord,by rw [fiberPoint_same,fiberPoint_other i _ 0 v j hj,He]⟩

theorem fiberHi_collision_or_one (hv : otherValid ord i (fiberPoint i 0 v)) :
    fiberHi ord i v=1 ∨ ∃ j≠i, ord i j ∧
      fiberPoint i (fiberHi ord i v) v i=fiberPoint i (fiberHi ord i v) v j := by
  rcases upper_mem_cases ord i v with H|⟨j,hj,hord,He⟩
  · exact Or.inl H
  · exact Or.inr ⟨j,hj,hord,by rw [fiberPoint_same,fiberPoint_other i _ 0 v j hj,He]⟩

end FibreGeometry

section AdjacentGeometry

variable {n : ℕ}
variable {M : Fin (n+1)→ℕ} (r : Fin (n+1)→Fin (n+1)→Prop)

noncomputable instance localOrderDecidable (k : CellIndex M) (i j : Fin (n+1)) :
    Decidable (localOrder r k i j) := Classical.propDecidable _

theorem localOrder_transitive (k : CellIndex M) (htrans : Transitive r) :
    Transitive (localOrder r k) :=
  fun _ _ _ h h' => ⟨htrans h.1 h'.1,h.2.trans h'.2⟩

theorem localOrder_irrefl (k : CellIndex M) (hirr : ∀ i, ¬r i i) (i : Fin (n+1)) :
    ¬localOrder r k i i := fun h => hirr i h.1

/-- All constraints on the other coordinates survive changing only
coordinate i's piece. This is the exact equality of the two transverse
integration domains at an adjacent face. -/
theorem otherValid_neighbor {k l : CellIndex M} {i : Fin (n+1)}
    (hother : ∀ j ≠ i, (k j).val=(l j).val) (v : Fin n→ℝ) :
    otherValid (localOrder r k) i (fiberPoint i 0 v) ↔
      otherValid (localOrder r l) i (fiberPoint i 0 v) := by
  constructor <;> rintro ⟨hunit,hord⟩
  · refine ⟨hunit,fun a b ha hb he => hord a b ha hb ?_⟩
    exact ⟨he.1,by rw [hother a ha,hother b hb,he.2]⟩
  · refine ⟨hunit,fun a b ha hb he => hord a b ha hb ?_⟩
    exact ⟨he.1,by rw [← hother a ha,← hother b hb,he.2]⟩

/-- If both consecutive assignments are admissible, the earlier cell's
upper face is its whole piece endpoint 1, and the later cell's lower
face is endpoint 0. A same-piece successor/predecessor would contradict
the neighboring assignment's global order. -/
theorem neighbor_valid_bounds {k l : CellIndex M} {i : Fin (n+1)}
    (hstep : (k i).val+1=(l i).val) (hother : ∀ j ≠ i, (k j).val=(l j).val)
    (hk : admissibleCell r k) (hl : admissibleCell r l) (v : Fin n→ℝ) :
    fiberHi (localOrder r k) i v=1 ∧ fiberLo (localOrder r l) i v=0 := by
  constructor
  · apply fiberHi_eq_one_of_no_successor
    intro j hj he
    have h := hl i j he.1
    rw [← hstep,← hother j hj,he.2] at h
    omega
  · apply fiberLo_eq_zero_of_no_predecessor
    intro j hj he
    have h := hk j i he.1
    rw [hother j hj,he.2,← hstep] at h
    omega

/-- If the next piece assignment is inadmissible while the current one
is admissible, some successor is still in the current piece. The upper
face is consequently a collision, not a contour corner. -/
theorem invalid_next_has_successor {k l : CellIndex M} {i : Fin (n+1)}
    (hstep : (k i).val+1=(l i).val) (hother : ∀ j ≠ i, (k j).val=(l j).val)
    (hk : admissibleCell r k) (hl : ¬admissibleCell r l) :
    ∃ j≠i, localOrder r k i j := by
  classical
  by_contra hn
  apply hl
  intro a b hab
  by_cases ha : a=i
  · subst a
    by_cases hb : b=i
    · subst b; exact le_rfl
    · have H := hk i b hab
      have E : (k i).val≠(k b).val := fun h => hn ⟨b,hb,hab,h⟩
      rw [← hstep,← hother b hb]
      exact Nat.succ_le_of_lt (lt_of_le_of_ne H E)
  · by_cases hb : b=i
    · subst b
      rw [← hother a ha,← hstep]
      exact (hk a i hab).trans (Nat.le_succ _)
    · rw [← hother a ha,← hother b hb]
      exact hk a b hab

theorem invalid_prev_has_predecessor {k l : CellIndex M} {i : Fin (n+1)}
    (hstep : (k i).val+1=(l i).val) (hother : ∀ j ≠ i, (k j).val=(l j).val)
    (hk : ¬admissibleCell r k) (hl : admissibleCell r l) :
    ∃ j≠i, localOrder r l j i := by
  classical
  by_contra hn
  apply hk
  intro a b hab
  by_cases ha : a=i
  · subst a
    by_cases hb : b=i
    · subst b; exact le_rfl
    · rw [hother b hb]
      exact (Nat.le_succ _).trans (hstep.le.trans (hl i b hab))
  · by_cases hb : b=i
    · subst b
      have H := hl a i hab
      have E : (l a).val≠(l i).val := fun e => hn ⟨a,ha,hab,e⟩
      rw [hother a ha]
      rw [← hstep] at H E
      omega
    · rw [hother a ha,hother b hb]
      exact hl a b hab

theorem invalid_next_upper_collision {k l : CellIndex M} {i : Fin (n+1)}
    (hstep : (k i).val+1=(l i).val) (hother : ∀ j ≠ i, (k j).val=(l j).val)
    (hk : admissibleCell r k) (hl : ¬admissibleCell r l) (v : Fin n→ℝ)
    (hv : otherValid (localOrder r k) i (fiberPoint i 0 v)) :
    ∃ j≠i, localOrder r k i j ∧
      fiberPoint i (fiberHi (localOrder r k) i v) v i =
        fiberPoint i (fiberHi (localOrder r k) i v) v j := by
  obtain ⟨j,hj,he⟩ := invalid_next_has_successor r hstep hother hk hl
  have Hlt := (fiberHi_le_successor (localOrder r k) i v j hj he).trans_lt (hv.1 j hj).2
  rcases fiberHi_collision_or_one (localOrder r k) i v hv with H|H
  · linarith
  · exact H

theorem invalid_prev_lower_collision {k l : CellIndex M} {i : Fin (n+1)}
    (hstep : (k i).val+1=(l i).val) (hother : ∀ j ≠ i, (k j).val=(l j).val)
    (hk : ¬admissibleCell r k) (hl : admissibleCell r l) (v : Fin n→ℝ)
    (hv : otherValid (localOrder r l) i (fiberPoint i 0 v)) :
    ∃ j≠i, localOrder r l j i ∧
      fiberPoint i (fiberLo (localOrder r l) i v) v i =
        fiberPoint i (fiberLo (localOrder r l) i v) v j := by
  obtain ⟨j,hj,he⟩ := invalid_prev_has_predecessor r hstep hother hk hl
  have Hpos := (hv.1 j hj).1.trans_le (predecessor_le_fiberLo (localOrder r l) i v j hj he)
  rcases fiberLo_collision_or_zero (localOrder r l) i v hv with H|H
  · linarith
  · exact H

end AdjacentGeometry

section GuardedFaceCancellation
variable {n : ℕ} {M : Fin (n+1)→ℕ} (r : Fin (n+1)→Fin (n+1)→Prop)

/-- A local collision within one piece really is a collision in the
strictly ordered global path parameter. -/
theorem collision_not_global (k : CellIndex M) (t : Fin (n+1)→ℝ)
    {i j : Fin (n+1)} (h : localOrder r k i j) (he : t i=t j) :
    cellTranslate k t∉globalChamber M r := by
  intro H
  have H' := H.2 i j h.1
  rw [cellTranslate_apply,cellTranslate_apply,h.2,he] at H'
  exact lt_irrefl _ H'

theorem first_endpoint_not_global (k : CellIndex M) (t : Fin (n+1)→ℝ)
    (i : Fin (n+1)) (hk : (k i).val=0) (ht : t i=0) :
    cellTranslate k t∉globalChamber M r := by
  intro H
  have H' := (H.1 i).1
  rw [cellTranslate_apply,hk,ht,Nat.cast_zero,zero_add] at H'
  exact lt_irrefl _ H'

theorem last_endpoint_not_global (k : CellIndex M) (t : Fin (n+1)→ℝ)
    (i : Fin (n+1)) (hk : (k i).val+1=M i) (ht : t i=1) :
    cellTranslate k t∉globalChamber M r := by
  intro H
  have H' := (H.1 i).2
  rw [cellTranslate_apply,ht] at H'
  have E : ((k i).val:ℝ)+1=(M i:ℝ) := by exact_mod_cast hk
  linarith

/-- Across adjacent pieces, a matching tuple with all other parameters
held fixed gives exactly the same global parameter point. -/
theorem adjacent_fiber_translate_equal {k l : CellIndex M} (i : Fin (n+1))
    (hstep : (k i).val+1=(l i).val) (hother : ∀ j ≠ i, (k j).val=(l j).val)
    (v : Fin n→ℝ) :
    cellTranslate k (fiberPoint i 1 v)=cellTranslate l (fiberPoint i 0 v) := by
  funext j
  simp only [cellTranslate_apply]
  by_cases h : j=i
  · subst j
    rw [fiberPoint_same,fiberPoint_same]
    have E : ((k i).val:ℝ)+1=(l i).val := by exact_mod_cast hstep
    linarith
  · rw [hother j h,fiberPoint_other i 1 0 v j h]

/-- Trace data extracted from actual cell charts. Outside the strict
global chamber, a face is a true endpoint or collision and its trace is
zero. On two neighboring admissible assignments the trace agrees at
the shared physical corner. No integrated cancellation is assumed. -/
structure GuardedTrace (P : CellIndex M→Fin (n+1)→(Fin (n+1)→ℝ)→ℂ) : Prop where
  vanish : ∀ k i t, admissibleCell r k →
    cellTranslate k t∉globalChamber M r → P k i t=0
  corner : ∀ k l i v, admissibleCell r k → admissibleCell r l →
    (k i).val+1=(l i).val → (∀ j ≠ i, (k j).val=(l j).val) →
    otherValid (localOrder r k) i (fiberPoint i 0 v) →
    P k i (fiberPoint i 1 v)=P l i (fiberPoint i 0 v)

/-- Guard empty or order-inadmissible cells by zero. -/
def guardedCoordinateFace (P : CellIndex M→Fin (n+1)→(Fin (n+1)→ℝ)→ℂ)
    (k : CellIndex M) (i : Fin (n+1)) (upper : Bool) (v : Fin n→ℝ) : ℂ :=
  if admissibleCell r k then coordinateFace (localOrder r k) i (P k i) upper v else 0

variable {P : CellIndex M→Fin (n+1)→(Fin (n+1)→ℝ)→ℂ}

theorem guardedFace_first_zero (hP : GuardedTrace r P) (htrans : Transitive r)
    (k : CellIndex M) (i : Fin (n+1)) (hfirst : (k i).val=0) (v : Fin n→ℝ) :
    guardedCoordinateFace r P k i false v=0 := by
  by_cases hk : admissibleCell r k
  · rw [guardedCoordinateFace,if_pos hk]
    by_cases hv : otherValid (localOrder r k) i (fiberPoint i 0 v)
    · have hlt := fiberLo_lt_fiberHi (localOrder r k) i v (localOrder_transitive r k htrans) hv
      change (if otherValid (localOrder r k) i (fiberPoint i 0 v) ∧
          fiberLo (localOrder r k) i v ≤ fiberHi (localOrder r k) i v
        then P k i (fiberPoint i (fiberLo (localOrder r k) i v) v) else 0)=0
      rw [if_pos ⟨hv,hlt.le⟩]
      apply hP.vanish k i _ hk
      rcases fiberLo_collision_or_zero (localOrder r k) i v hv with H|⟨j,hj,ho,He⟩
      · exact first_endpoint_not_global r k _ i hfirst (by rw [fiberPoint_same,H])
      · exact collision_not_global r k _ ho He.symm
    · unfold coordinateFace
      simp only [fiberPoint] at hv
      simp [hv]
  · exact if_neg hk

theorem guardedFace_last_zero (hP : GuardedTrace r P) (htrans : Transitive r)
    (k : CellIndex M) (i : Fin (n+1)) (hlast : (k i).val+1=M i) (v : Fin n→ℝ) :
    guardedCoordinateFace r P k i true v=0 := by
  by_cases hk : admissibleCell r k
  · rw [guardedCoordinateFace,if_pos hk]
    by_cases hv : otherValid (localOrder r k) i (fiberPoint i 0 v)
    · have hlt := fiberLo_lt_fiberHi (localOrder r k) i v (localOrder_transitive r k htrans) hv
      change (if otherValid (localOrder r k) i (fiberPoint i 0 v) ∧
          fiberLo (localOrder r k) i v ≤ fiberHi (localOrder r k) i v
        then P k i (fiberPoint i (fiberHi (localOrder r k) i v) v) else 0)=0
      rw [if_pos ⟨hv,hlt.le⟩]
      apply hP.vanish k i _ hk
      rcases fiberHi_collision_or_one (localOrder r k) i v hv with H|⟨j,hj,ho,He⟩
      · exact last_endpoint_not_global r k _ i hlast (by rw [fiberPoint_same,H])
      · exact collision_not_global r k _ ho He
    · unfold coordinateFace
      simp only [fiberPoint] at hv
      simp [hv]
  · exact if_neg hk

/-- Exact pointwise matching of the upper and lower actual coordinate
faces, including the possibility that an adjacent assignment is
inadmissible. The invalid neighbor forces a local ordered collision
and hence a zero trace, as proved above. -/
theorem guardedFace_neighbor (hP : GuardedTrace r P) (htrans : Transitive r)
    (k l : CellIndex M) (i : Fin (n+1)) (hstep : (k i).val+1=(l i).val)
    (hother : ∀ j ≠ i, (k j).val=(l j).val) (v : Fin n→ℝ) :
    guardedCoordinateFace r P k i true v=guardedCoordinateFace r P l i false v := by
  by_cases hk : admissibleCell r k <;> by_cases hl : admissibleCell r l
  · rw [guardedCoordinateFace,guardedCoordinateFace,if_pos hk,if_pos hl]
    have Hv := otherValid_neighbor r hother v
    by_cases hv : otherValid (localOrder r k) i (fiberPoint i 0 v)
    · have hv' := Hv.mp hv
      have hklt := fiberLo_lt_fiberHi (localOrder r k) i v (localOrder_transitive r k htrans) hv
      have hllt := fiberLo_lt_fiberHi (localOrder r l) i v (localOrder_transitive r l htrans) hv'
      obtain ⟨Hhi,Hlo⟩ := neighbor_valid_bounds r hstep hother hk hl v
      change (if otherValid (localOrder r k) i (fiberPoint i 0 v) ∧ fiberLo (localOrder r k) i v≤fiberHi (localOrder r k) i v
        then P k i (fiberPoint i (fiberHi (localOrder r k) i v) v) else 0)=
        (if otherValid (localOrder r l) i (fiberPoint i 0 v) ∧ fiberLo (localOrder r l) i v≤fiberHi (localOrder r l) i v
          then P l i (fiberPoint i (fiberLo (localOrder r l) i v) v) else 0)
      rw [if_pos ⟨hv,hklt.le⟩,if_pos ⟨hv',hllt.le⟩,Hhi,Hlo]
      exact hP.corner k l i v hk hl hstep hother hv
    · have hv' : ¬otherValid (localOrder r l) i (fiberPoint i 0 v) := fun h => hv (Hv.mpr h)
      unfold coordinateFace
      simp only [fiberPoint] at hv hv'
      simp [hv,hv']
  · rw [guardedCoordinateFace,guardedCoordinateFace,if_pos hk,if_neg hl]
    by_cases hv : otherValid (localOrder r k) i (fiberPoint i 0 v)
    · have Hlt := fiberLo_lt_fiberHi (localOrder r k) i v (localOrder_transitive r k htrans) hv
      change (if otherValid (localOrder r k) i (fiberPoint i 0 v) ∧ fiberLo (localOrder r k) i v≤fiberHi (localOrder r k) i v
        then P k i (fiberPoint i (fiberHi (localOrder r k) i v) v) else 0)=0
      rw [if_pos ⟨hv,Hlt.le⟩]
      obtain ⟨j,hj,ho,He⟩ := invalid_next_upper_collision r hstep hother hk hl v hv
      exact hP.vanish k i _ hk (collision_not_global r k _ ho He)
    · unfold coordinateFace
      simp only [fiberPoint] at hv
      simp [hv]
  · rw [guardedCoordinateFace,guardedCoordinateFace,if_neg hk,if_pos hl]
    by_cases hv : otherValid (localOrder r l) i (fiberPoint i 0 v)
    · have Hlt := fiberLo_lt_fiberHi (localOrder r l) i v (localOrder_transitive r l htrans) hv
      change (0:ℂ)=(if otherValid (localOrder r l) i (fiberPoint i 0 v) ∧ fiberLo (localOrder r l) i v≤fiberHi (localOrder r l) i v
        then P l i (fiberPoint i (fiberLo (localOrder r l) i v) v) else 0)
      rw [if_pos ⟨hv,Hlt.le⟩]
      obtain ⟨j,hj,ho,He⟩ := invalid_prev_lower_collision r hstep hother hk hl v hv
      exact (hP.vanish l i _ hl (collision_not_global r l _ ho He.symm)).symm
    · unfold coordinateFace
      simp only [fiberPoint] at hv
      simp [hv]
  · simp [guardedCoordinateFace,hk,hl]

/-- Integrating the pointwise neighboring face equalities and then using
the actual dependent-product Fin telescoping proves the **finite full
boundary sum** vanishes. No integrated-face equality hypothesis remains. -/
theorem guarded_finite_boundary_cancel (hP : GuardedTrace r P) (htrans : Transitive r)
    (hM : ∀ i, 0<M i)
    (hInt : ∀ k i b, admissibleCell r k →
      Integrable (coordinateFace (localOrder r k) i (P k i) b) (cubeMeasure n)) :
    ∑ k : CellIndex M, (if admissibleCell r k then
      (∑ i, cellBoundaryContribution (localOrder r k) i (P k i)) else 0) =0 := by
  classical
  let lo := fun (i : Fin (n+1)) (k : CellIndex M) =>
    ∫ v, guardedCoordinateFace r P k i false v ∂(cubeMeasure n)
  let hi := fun (i : Fin (n+1)) (k : CellIndex M) =>
    ∫ v, guardedCoordinateFace r P k i true v ∂(cubeMeasure n)
  have HE : ∀ k : CellIndex M,
      (if admissibleCell r k then ∑ i, cellBoundaryContribution (localOrder r k) i (P k i) else 0) =
        ∑ i, (hi i k-lo i k) := by
    intro k
    by_cases hk : admissibleCell r k
    · rw [if_pos hk]
      apply Finset.sum_congr rfl
      intro i _
      rw [cellBoundaryContribution_split _ _ _ (hInt k i true hk) (hInt k i false hk)]
      simp [hi,lo,guardedCoordinateFace,hk]
    · simp [hk,hi,lo,guardedCoordinateFace]
  simp_rw [HE]
  apply finiteCell_boundary_sum_cancel M hM lo hi
  · intro i v
    unfold lo
    have hfirst : (i.insertNth (α:=fun j=>Fin (M j)) ⟨0,hM i⟩ v i).val=0 := by simp
    simp_rw [guardedFace_first_zero r hP htrans _ _ hfirst]
    exact integral_zero _ _
  · intro i v
    unfold hi
    have hlast : (i.insertNth (α:=fun j=>Fin (M j)) ⟨M i-1,Nat.sub_lt (hM i) (by decide)⟩ v i).val+1=M i := by
      simp only [Fin.insertNth_apply_same]
      exact Nat.sub_add_cancel (hM i)
    simp_rw [guardedFace_last_zero r hP htrans _ _ hlast]
    exact integral_zero _ _
  · intro i v j hj
    unfold hi lo
    apply integral_congr_ae
    apply Eventually.of_forall
    intro t
    apply guardedFace_neighbor r hP htrans
    · simp
    · intro b hb
      rcases i.eq_self_or_eq_succAbove b with h|⟨q,rfl⟩
      · exact (hb h).elim
      · simp

end GuardedFaceCancellation


section ActualTraceCancellation
open AVCheck.ActualMovingFlux AVCheck.ActualMovingChartBounds
variable {p : ExchangeParams} {E : Type*} [Fintype E] [DecidableEq E]
variable {n d : ℕ} (S : p.GrowthStage E) (e : Fin d ≃ StagePuncture E)
variable (a : Fin (n+1)→ArcLabel E)

theorem arcOrder_transitive : Transitive (arcOrder a) :=
  fun _ _ _ h h' => ⟨h.1.trans h'.1,h.2.trans h'.2⟩

theorem arcOrder_irrefl (i : Fin (n+1)) : ¬arcOrder a i i := fun h => lt_irrefl _ h.1

noncomputable instance mixedCellOrderDecidable (k : cellOf S a) (i j : Fin (n+1)) :
    Decidable (mixedCellOrder (slotOf S a k) i j) := Classical.propDecidable _

/-- The actual trace defined from the canonical global branch charts.
It satisfies the guarded pointwise conditions by the literal physical
corner theorem, with no face-matching premise. -/
theorem actual_trace_guarded
    (L : (ℝ×(Fin (n+1)→ℝ))→Fin (n+1)→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin (n+1)→ℝ))→(Fin (n+1)×Fin (n+1))→ℂ)
    (c : ℝ) (label : Fin (n+1)→Fin d) (tau : ℝ) :
    GuardedTrace (arcOrder a)
      (fun k i t => finMovingFluxTrace S e a k L LP c label i tau t) := by
  constructor
  · intro k i t hk ht
    exact finMovingFluxTrace_off_face S e a k L LP c label i tau t (fun h => ht h.2)
  · intro k l i v hk hl hstep hother hvalid
    have he := adjacent_fiber_translate_equal i hstep hother v
    have Hclosed (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
        ∀ j, fiberPoint i u v j∈Icc (0:ℝ) 1 := by
      intro j
      by_cases h : j=i
      · subst j; simpa using hu
      · rw [fiberPoint_other i u 0 v j h]
        exact ⟨(hvalid.1 j h).1.le,(hvalid.1 j h).2.le⟩
    exact finMovingFluxTrace_corner_congr S e a k L LP l c label i tau
      (fiberPoint i 1 v) (fiberPoint i 0 v) (Hclosed 1 (by norm_num)) (Hclosed 0 (by norm_num))
      he (fun j hj => ⟨hother j hj,fiberPoint_other i 1 0 v j hj⟩)

/-- Conversion of the local integer-cell order to the literal slot order
also preserves the fibre face formula. -/
theorem coordinateFace_actual_order (k : cellOf S a) (i : Fin (n+1))
    (P : (Fin (n+1)→ℝ)→ℂ) (b : Bool) :
    coordinateFace (localOrder (arcOrder a) k) i P b =
      coordinateFace (mixedCellOrder (slotOf S a k)) i P b := by
  unfold localOrderDecidable mixedCellOrderDecidable
  rw [localOrder_eq_mixed S a k]

theorem cellBoundaryContribution_actual_order (k : cellOf S a) (i : Fin (n+1))
    (P : (Fin (n+1)→ℝ)→ℂ) :
    cellBoundaryContribution (localOrder (arcOrder a) k) i P=
      cellBoundaryContribution (mixedCellOrder (slotOf S a k)) i P := by
  unfold localOrderDecidable mixedCellOrderDecidable
  rw [localOrder_eq_mixed S a k]

/-- Full moving-star boundary cancellation for the actual globally
chosen trace. The only analytic input left is integrability of the
individual coordinate face functions. In particular, integrated face
matching and all endpoint/collision zero values are proved. -/
theorem actual_finite_boundary_cancel
    (L : (ℝ×(Fin (n+1)→ℝ))→Fin (n+1)→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin (n+1)→ℝ))→(Fin (n+1)×Fin (n+1))→ℂ)
    (c : ℝ) (label : Fin (n+1)→Fin d) (tau : ℝ)
    (hInt : ∀ k : cellOf S a, admissibleCell (arcOrder a) k → ∀ i b,
      Integrable (coordinateFace (mixedCellOrder (slotOf S a k)) i
        (finMovingFluxTrace S e a k L LP c label i tau) b) (cubeMeasure n)) :
    ∑ k : cellOf S a, (if admissibleCell (arcOrder a) k then
      (∑ i, cellBoundaryContribution (mixedCellOrder (slotOf S a k)) i
        (finMovingFluxTrace S e a k L LP c label i tau)) else 0)=0 := by
  simp_rw [← cellBoundaryContribution_actual_order S a]
  apply guarded_finite_boundary_cancel (arcOrder a)
    (actual_trace_guarded S e a L LP c label tau) (arcOrder_transitive a)
    (fun i => arcPieces_pos S (a i))
  intro k i b hk
  rw [coordinateFace_actual_order S a]
  exact hInt k hk i b

end ActualTraceCancellation


section ActualStageODE
open AVCheck.ActualMovingFlux AVCheck.ActualMovingChartBounds AVCheck.ActualTransportODE AVCheck.ActualMovingChartIntegral
open AVCheck.ActualHighCollision
variable {p : ExchangeParams} {E : Type*} [Fintype E] [DecidableEq E]
variable {n d : ℕ} (S : p.GrowthStage E) (e : Fin d ≃ StagePuncture E)
variable (a : Fin (n+1)→ArcLabel E)

abbrev StageLogs (E : Type*) (n : ℕ) := (ℝ×(Fin (n+1)→ℝ))→Fin (n+1)→StagePuncture E→ℂ
abbrev StagePairLogs (n : ℕ) := (ℝ×(Fin (n+1)→ℝ))→(Fin (n+1)×Fin (n+1))→ℂ

/-- One globally continuous joint choice of sheets, independent of both
the row label and the real or complex period exponent. -/
structure JointStageSheets (L : StageLogs E n) (LP : StagePairLogs n) : Prop where
  punctureCont : ∀ i j, ContinuousOn (fun z => L z i j) (timeDomain S a)
  pairCont : ∀ q∈orderedPairs (n+1), ContinuousOn (fun z => LP z q) (timeDomain S a)
  punctureExp : ∀ z∈timeDomain S a, ∀ i j, Complex.exp (L z i j)=movingGlobalPunctureDistance S a z i j
  pairExp : ∀ z∈timeDomain S a, ∀ q∈orderedPairs (n+1), Complex.exp (LP z q)=movingGlobalPairDistance S a z q

theorem exists_jointStageSheets : ∃ (L : StageLogs E n) (LP : StagePairLogs n),
    JointStageSheets S a L LP := by
  obtain ⟨L,LP,hL,hLP,he,hep⟩ := moving_global_period_log_sheets S a (orderedPairs (n+1))
    (fun q hq => by simpa [orderedPairs] using hq)
  exact ⟨L,LP,hL,hLP,he,hep⟩

/-- The literal actual row integral on an admissible moving cell,
unnormalized permutation sum with the radial module's reversed pair
orientation. Inadmissible cells are zero. -/
def stageCellRow (L : StageLogs E n) (LP : StagePairLogs n)
    (c : ℝ) (k : cellOf S a) (tau : ℝ) (label : Fin (n+1)→Fin d) : ℂ :=
  if admissibleCell (arcOrder a) k then
    ∫ t in unitChamber (mixedCellOrder (slotOf S a k)),
      (finChart S e a k L LP).sumPulled c label tau t ∂(cubeMeasure (n+1))
  else 0

def stageGlobalRow (L : StageLogs E n) (LP : StagePairLogs n)
    (c : ℝ) (tau : ℝ) (label : Fin (n+1)→Fin d) : ℂ :=
  ∑ k : cellOf S a, stageCellRow S e a L LP c k tau label

def stageCellBoundary (L : StageLogs E n) (LP : StagePairLogs n)
    (c : ℝ) (k : cellOf S a) (tau : ℝ) (label : Fin (n+1)→Fin d) : ℂ :=
  if admissibleCell (arcOrder a) k then
    ∑ i, cellBoundaryContribution (mixedCellOrder (slotOf S a k)) i
      (finMovingFluxTrace S e a k L LP c label i tau)
  else 0

/-- The derivative of an actual cell row: all moving-chart regularity,
uniform local bounds, and integrand measurability/continuity are now
proved by the chart modules. Only the actual fibre trace continuity
is kept as an explicit input here, so it can be independently audited. -/
theorem stageCellRow_derivative
    (L : StageLogs E n) (LP : StagePairLogs n) (hs : JointStageSheets S a L LP)
    (c : ℝ) (hc : 2<c) (k : cellOf S a) (tau : ℝ) (htau : tau∈Ioo (0:ℝ) 1)
    (label : Fin (n+1)→Fin d)
    (htrace : admissibleCell (arcOrder a) k →
      ∀ i (v : Fin n→ℝ), otherValid (mixedCellOrder (slotOf S a k)) i (fiberPoint i 0 v) →
        ContinuousOn (fun u => finMovingFluxTrace S e a k L LP c label i tau (fiberPoint i u v))
          (Icc (fiberLo (mixedCellOrder (slotOf S a k)) i v)
            (fiberHi (mixedCellOrder (slotOf S a k)) i v))) :
    HasDerivAt (fun s => stageCellRow S e a L LP c k s label)
      ((c:ℂ)*∑ i, ∑ j ∈ Finset.univ.erase i,
        (S.movingPunctureVelocity (e i) tau/(S.movingPuncture (e i) tau-S.movingPuncture (e j) tau))*
        (∑ b, occupancyPairMatrix i j label b*stageCellRow S e a L LP c k tau b)
        + stageCellBoundary S e a L LP c k tau label) tau := by
  classical
  by_cases hk : admissibleCell (arcOrder a) k
  · obtain ⟨eps,B,V,H,heps,hB,hV,hH,hball,hbounds,hinv⟩ :=
      finChart_local_bounds S e a k L LP tau htau
    let ord := mixedCellOrder (slotOf S a k)
    let C := finChart S e a k L LP
    have hreg : ∀ s∈Metric.ball tau eps, ∀ t∈unitChamber ord, C.Regular s t :=
      fun s hs' t ht => finChart_regular S e a k hk L LP hs.punctureCont hs.pairCont hs.punctureExp hs.pairExp
        s (hball hs') t ht
    have hb : ∀ s∈Metric.ball tau eps, ∀ t∈unitChamber ord, C.AtBounds B V s t :=
      fun s hs' t ht => hbounds s hs' t (fun i => ⟨(ht.1 i).1.le,(ht.1 i).2.le⟩)
    have hFcont : ∀ s∈Metric.ball tau eps, ∀ b, ContinuousOn (C.sumPulled c b s) (unitChamber ord) :=
      fun s hs' b => (finChart_continuity S e a k hk L LP hs.punctureCont hs.pairCont hs.punctureExp hs.pairExp
        s ⟨(hball hs').1,(hball hs').2.le⟩ c b).1
    have hDcont : ∀ i, ContinuousOn (C.sumFluxD c label i tau) (unitChamber ord) :=
      (finChart_continuity S e a k hk L LP hs.punctureCont hs.pairCont hs.punctureExp hs.pairExp
        tau ⟨htau.1,htau.2.le⟩ c label).2.1
    have hP : ∀ i t, t∈unitChamber ord →
        finMovingFluxTrace S e a k L LP c label i tau t=C.sumFlux c label i tau t :=
      fun i t ht => finMovingFluxTrace_on_face S e a k L LP c label i tau t
        (movingFaceDomain_openCell S a k hk t ht)
    have Hder := MovingCell.integratedCell_hasDerivAt C ord (fun i h => lt_irrefl _ h.1)
      c B V H hc hB hV hH label tau eps heps hreg hb hinv hFcont hDcont
      (fun i => finMovingFluxTrace S e a k L LP c label i tau) hP (htrace hk)
    simpa [stageCellRow,stageCellBoundary,hk,C,ord] using Hder
  · simpa [stageCellRow,stageCellBoundary,hk] using (hasDerivAt_const tau (0:ℂ))

/-- The actual finite-cell sum obeys the homogeneous radial ODE on
every positive interior growth time. The proved actual finite boundary
cancellation theorem removes all side terms. Only integrability and
continuity of actual face traces remain as local analytic inputs. -/
theorem stageGlobalRow_derivative
    (L : StageLogs E n) (LP : StagePairLogs n) (hs : JointStageSheets S a L LP)
    (c : ℝ) (hc : 2<c) (tau : ℝ) (htau : tau∈Ioo (0:ℝ) 1)
    (label : Fin (n+1)→Fin d)
    (htrace : ∀ k : cellOf S a, admissibleCell (arcOrder a) k →
      ∀ b i (v : Fin n→ℝ), otherValid (mixedCellOrder (slotOf S a k)) i (fiberPoint i 0 v) →
        ContinuousOn (fun u => finMovingFluxTrace S e a k L LP c b i tau (fiberPoint i u v))
          (Icc (fiberLo (mixedCellOrder (slotOf S a k)) i v)
            (fiberHi (mixedCellOrder (slotOf S a k)) i v)))
    (hInt : ∀ k : cellOf S a, admissibleCell (arcOrder a) k → ∀ i b,
      Integrable (coordinateFace (mixedCellOrder (slotOf S a k)) i
        (finMovingFluxTrace S e a k L LP c label i tau) b) (cubeMeasure n)) :
    HasDerivAt (fun s => stageGlobalRow S e a L LP c s label)
      ((c:ℂ)*∑ i, ∑ j ∈ Finset.univ.erase i,
        (S.movingPunctureVelocity (e i) tau/(S.movingPuncture (e i) tau-S.movingPuncture (e j) tau))*
        (∑ b, occupancyPairMatrix i j label b*stageGlobalRow S e a L LP c tau b)) tau := by
  classical
  have HD := finiteCell_sum_hasDerivAt (fun i => S.movingPunctureVelocity (e i) tau)
    (fun i => S.movingPuncture (e i) tau) (c:ℂ) tau
    (stageCellRow S e a L LP c) (fun k b => stageCellBoundary S e a L LP c k tau b)
    (fun k b => stageCellRow_derivative S e a L LP hs c hc k tau htau b
      (fun hk => htrace k hk b)) label
  have Hcancel := actual_finite_boundary_cancel S e a L LP c label tau hInt
  simpa [stageGlobalRow,stageCellBoundary,Hcancel] using HD

/-- Actual finite-cell row continuity extends up to the closed right endpoint
of the growth stage. -/
theorem stageGlobalRow_continuousOn_Ioc
    (L : StageLogs E n) (LP : StagePairLogs n) (hs : JointStageSheets S a L LP)
    (c : ℝ) (hc : 2<c) (label : Fin (n+1)→Fin d) :
    ContinuousOn (fun tau => stageGlobalRow S e a L LP c tau label) (Ioc (0:ℝ) 1) := by
  classical
  unfold stageGlobalRow
  apply continuousOn_finset_sum
  intro k hk
  by_cases h : admissibleCell (arcOrder a) k
  · simp only [stageCellRow,h,if_true]
    exact finChart_integrated_continuousOn_Ioc S e a k h L LP
      hs.punctureCont hs.pairCont hs.punctureExp hs.pairExp c hc label
  · simp only [stageCellRow,h,if_false]
    exact continuousOn_const

/-- RadialPathSolution on any genuine compact subinterval of the
positive interior growth stage, using the true shifted puncture path
and velocity. This is useful for comparing periods by the actual
entire transport operator without presuming any endpoint identity. -/
theorem stageGlobalRow_radialPathSolution_segment
    (L : StageLogs E n) (LP : StagePairLogs n)
    (hs : JointStageSheets S a L LP) (c : ℝ) (hc : 2<c)
    (alpha beta : ℝ) (hα : 0<alpha) (hab : alpha≤beta) (hβ : beta≤1)
    (htrace : ∀ tau∈Ioo (0:ℝ) 1, ∀ k : cellOf S a, admissibleCell (arcOrder a) k →
      ∀ b i (v : Fin n→ℝ), otherValid (mixedCellOrder (slotOf S a k)) i (fiberPoint i 0 v) →
        ContinuousOn (fun u => finMovingFluxTrace S e a k L LP c b i tau (fiberPoint i u v))
          (Icc (fiberLo (mixedCellOrder (slotOf S a k)) i v)
            (fiberHi (mixedCellOrder (slotOf S a k)) i v)))
    (hInt : ∀ tau∈Ioo (0:ℝ) 1, ∀ label, ∀ k : cellOf S a, admissibleCell (arcOrder a) k → ∀ i b,
      Integrable (coordinateFace (mixedCellOrder (slotOf S a k)) i
        (finMovingFluxTrace S e a k L LP c label i tau) b) (cubeMeasure n)) :
    RadialPathSolution (beta-alpha) (fun s j => S.movingPuncture (e j) (alpha+s))
      (fun s j => S.movingPunctureVelocity (e j) (alpha+s)) occupancyPairMatrix (c:ℂ)
      (fun s => stageGlobalRow S e a L LP c (alpha+s)) := by
  have HD (tau : ℝ) (htau : tau∈Ioo (0:ℝ) 1) (label : Fin (n+1)→Fin d) :=
    stageGlobalRow_derivative S e a L LP hs c hc tau htau label (htrace tau htau) (hInt tau htau label)
  constructor
  · apply continuousOn_pi.mpr
    intro label
    exact (stageGlobalRow_continuousOn_Ioc S e a L LP hs c hc label).comp
      (continuous_const.add continuous_id).continuousOn (fun s ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  · intro s hs label
    have Hτ : alpha+s∈Ioo (0:ℝ) 1 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have Htime : HasDerivAt (fun u : ℝ => alpha+u) 1 s := by
      simpa using (hasDerivAt_id s).const_add alpha
    simpa [smul_eq_mul] using (HD (alpha+s) Hτ label).scomp s Htime

/-- The actual fibre continuity is proved by the weak-cell zero extension:
no analytic boundary trace hypothesis is needed. -/
theorem actual_stage_fiber_continuity
    (L : StageLogs E n) (LP : StagePairLogs n) (hs : JointStageSheets S a L LP)
    (c : ℝ) (hc : 2<c) (tau : ℝ) (htau : tau∈Ioo (0:ℝ) 1)
    (k : cellOf S a) (b : Fin (n+1)→Fin d) (i : Fin (n+1)) (v : Fin n→ℝ)
    (hv : otherValid (mixedCellOrder (slotOf S a k)) i (fiberPoint i 0 v)) :
    ContinuousOn (fun u => finMovingFluxTrace S e a k L LP c b i tau (fiberPoint i u v))
      (Icc (fiberLo (mixedCellOrder (slotOf S a k)) i v)
        (fiberHi (mixedCellOrder (slotOf S a k)) i v)) := by
  have H := finMovingFluxTrace_fiber_continuity S e a k L LP
    ⟨hs.punctureCont,hs.pairCont,hs.punctureExp,hs.pairExp⟩
    c hc b i tau ⟨htau.1,htau.2.le⟩ v hv
  dsimp only at H
  unfold fiberLo fiberHi fiberPoint
  convert H using 2 <;> congr 1

open AVCheck.ActualMovingEndpoint AVCheck.ActualMovingChartIntegral

/-- The actual complex parameter period vector, matching the unnormalized
real ODE chart. The only extra factor is the explicit constant phase
from reversing each pair distance in the radial kernel. -/
def stageComplexRow (L : StageLogs E n) (LP : StagePairLogs n)
    (tau : ℝ) (htau : tau∈Ioc (0:ℝ) 1) (c : ℂ) (label : Fin (n+1)→Fin d) : ℂ :=
  (((n+1).factorial:ℂ)*pairPhase (n+1) c) *
    globalAveragedCellPeriod (stageAtTime S tau htau) a (e∘label) (orderedPairs (n+1))
      (fun v => L (tau,v)) (fun v => LP (tau,v)) c

/-- The very same globally chosen sheets restrict to the fixed-time
configuration. Thus the full row vector is holomorphic in Re c>0. -/
theorem stageComplexRow_analytic
    (L : StageLogs E n) (LP : StagePairLogs n) (hs : JointStageSheets S a L LP)
    (tau : ℝ) (htau : tau∈Ioc (0:ℝ) 1) :
    AnalyticOnNhd ℂ (stageComplexRow S e a L LP tau htau) rightHalfPlane := by
  let T := stageAtTime S tau htau
  let D := globalChamber (fun i => arcPieces T (a i)) (arcOrder a)
  have hM : MapsTo (fun t : Fin (n+1)→ℝ => (tau,t)) D (timeDomain S a) := by
    intro t ht
    exact ⟨htau,by simpa [D,T,arcPieces_stageAtTime] using ht⟩
  have hc : Continuous (fun t : Fin (n+1)→ℝ => (tau,t)) := continuous_const.prodMk continuous_id
  have hL : ∀ i j, ContinuousOn (fun t => L (tau,t) i j) D :=
    fun i j => (hs.punctureCont i j).comp hc.continuousOn hM
  have hLP : ∀ q∈orderedPairs (n+1), ContinuousOn (fun t => LP (tau,t) q) D :=
    fun q hq => (hs.pairCont q hq).comp hc.continuousOn hM
  have he : ∀ t∈D, ∀ i j, Complex.exp (L (tau,t) i j)=globalPunctureDistance T a t i j := by
    intro t ht i j
    rw [hs.punctureExp _ (hM ht) i j]
    unfold movingGlobalPunctureDistance globalPunctureDistance T
    rw [movingArcPath_stageAtTime S _ _ _ htau,←puncture_stageAtTime S _ _ htau]
  have hep : ∀ t∈D, ∀ q∈orderedPairs (n+1), Complex.exp (LP (tau,t) q)=globalPairDistance T a t q := by
    intro t ht q hq
    rw [hs.pairExp _ (hM ht) q hq]
    unfold movingGlobalPairDistance globalPairDistance T
    rw [movingArcPath_stageAtTime S _ _ _ htau,movingArcPath_stageAtTime S _ _ _ htau]
  apply analyticOnNhd_pi_iff.mpr
  intro label c hc'
  unfold stageComplexRow
  apply (analyticAt_const.mul (pairPhase_analytic (n+1) c (mem_univ _))).mul
  exact actual_globalAveragedCellPeriod_analytic T a (e∘label) (orderedPairs (n+1))
    (fun q hq => by simpa [orderedPairs] using hq) _ _ hL hLP he hep c hc'

/-- The real cell row equals the holomorphic moving-star period evaluated
at real c>2, with the exact common orientation and factorial factors. -/
theorem stageComplexRow_real
    (L : StageLogs E n) (LP : StagePairLogs n) (hs : JointStageSheets S a L LP)
    (tau : ℝ) (htau : tau∈Ioc (0:ℝ) 1) (c : ℝ) (hc : 2<c)
    (label : Fin (n+1)→Fin d) :
    stageComplexRow S e a L LP tau htau (c:ℂ) label =
      stageGlobalRow S e a L LP c tau label := by
  classical
  let T := stageAtTime S tau htau
  have H (k : cellOf S a) :
      stageCellRow S e a L LP c k tau label =
      pairPhase (n+1) (c:ℂ) * ∑ q : Equiv.Perm (Fin (n+1)),
        (if admissibleCell (arcOrder a) k then
          ∫ t in unitChamber (mixedCellOrder (slotOf S a k)),
            globalWeightedKernel T a ((e∘label)∘q) (orderedPairs (n+1))
              (fun v => L (tau,v)) (fun v => LP (tau,v)) (c:ℂ) (cellTranslate k t) ∂(cubeMeasure (n+1))
        else 0) := by
    by_cases hk : admissibleCell (arcOrder a) k
    · simp only [stageCellRow,hk,if_true]
      exact finChart_cell_integral_eq_global S e a k hk L LP
        hs.punctureCont hs.pairCont hs.punctureExp hs.pairExp tau htau c hc label
    · simp [stageCellRow,hk]
  unfold stageGlobalRow stageComplexRow globalAveragedCellPeriod globalCellPeriod
  simp_rw [H, ← Finset.mul_sum]
  -- Move the factorial inverse adjacent to its nonzero scalar.
  have hf : ((n+1).factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (n+1)
  rw [mul_assoc, mul_left_comm ((n+1).factorial:ℂ), ←mul_assoc (((n+1).factorial:ℂ)),mul_inv_cancel₀ hf,one_mul]
  congr 1
  exact Finset.sum_comm

/-- Entire radial transport connects the actual globally lifted periods on
each compact positive-time subsegment, for every complex exponent of
positive real part. The only remaining real-c input is face integrability
(which is a local boundedness/measurability statement). -/
theorem stageComplexRow_transport_segment
    (L : StageLogs E n) (LP : StagePairLogs n) (hs : JointStageSheets S a L LP)
    (alpha beta : ℝ) (hα : 0<alpha) (hab : alpha≤beta) (hβ : beta≤1)
    (hInt : ∀ c : ℝ, 2<c → ∀ tau∈Ioo (0:ℝ) 1, ∀ label,
      ∀ k : cellOf S a, admissibleCell (arcOrder a) k → ∀ i b,
      Integrable (coordinateFace (mixedCellOrder (slotOf S a k)) i
        (finMovingFluxTrace S e a k L LP c label i tau) b) (cubeMeasure n))
    (c : ℂ) (hc : c∈rightHalfPlane) :
    stageComplexRow S e a L LP beta ⟨hα.trans_le hab,hβ⟩ c =
      transport (radialPathOperator (beta-alpha)
        (fun s j => S.movingPuncture (e j) (alpha+s))
        (fun s j => S.movingPunctureVelocity (e j) (alpha+s)) occupancyPairMatrix)
        c (beta-alpha) (stageComplexRow S e a L LP alpha ⟨hα,(hab.trans hβ)⟩ c) := by
  have ha : alpha∈Ioc (0:ℝ) 1 := ⟨hα,hab.trans hβ⟩
  have hb : beta∈Ioc (0:ℝ) 1 := ⟨hα.trans_le hab,hβ⟩
  have hT : ∀ s∈Icc (0:ℝ) (beta-alpha), alpha+s∈Icc (0:ℝ) 1 := by
    intro s h
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hx : Continuous (fun (s : ℝ) (j : Fin d) => S.movingPuncture (e j) (alpha+s)) :=
    continuous_pi (fun j => (S.movingPuncture_continuous (e j)).comp (continuous_const.add continuous_id))
  have hv : Continuous (fun (s : ℝ) (j : Fin d) => S.movingPunctureVelocity (e j) (alpha+s)) :=
    continuous_pi (fun j => (S.movingPunctureVelocity_continuous (e j)).comp (continuous_const.add continuous_id))
  have hreg : ∀ s∈Icc (0:ℝ) (beta-alpha),
      Function.Injective (fun j : Fin d => S.movingPuncture (e j) (alpha+s)) :=
    fun s ht => (S.movingPuncture_injective (hT s ht) (Or.inr (by linarith [ht.1]))).comp e.injective
  apply radialPath_horizontal_analytic_continuation (beta-alpha) (sub_nonneg.mpr hab) _ _ _
    hx.continuousOn hv.continuousOn hreg
    (stageComplexRow S e a L LP alpha ha) (stageComplexRow S e a L LP beta hb)
    (stageComplexRow_analytic S e a L LP hs alpha ha) (stageComplexRow_analytic S e a L LP hs beta hb) _ hc
  intro r hr
  refine ⟨fun s => stageGlobalRow S e a L LP r (alpha+s),?_,?_,?_⟩
  · apply stageGlobalRow_radialPathSolution_segment S e a L LP hs r hr alpha beta hα hab hβ
    · intro tau ht k hk b i v hval
      exact actual_stage_fiber_continuity S e a L LP hs r hr tau ht k b i v hval
    · exact hInt r hr
  · funext b
    simpa using (stageComplexRow_real S e a L LP hs alpha ha r hr b).symm
  · funext b
    have htime : alpha+(beta-alpha)=beta := by ring
    change stageGlobalRow S e a L LP r (alpha+(beta-alpha)) b = _
    rw [htime]
    exact (stageComplexRow_real S e a L LP hs beta hb r hr b).symm

/-- The coordinate face is a genuinely integrable function of the
remaining variables, including the zero extension from an empty fibre. -/
theorem actual_stage_face_integrable
    (L : StageLogs E n) (LP : StagePairLogs n) (hs : JointStageSheets S a L LP)
    (c : ℝ) (hc : 2<c) (tau : ℝ) (htau : tau∈Ioc (0:ℝ) 1)
    (label : Fin (n+1)→Fin d) (k : cellOf S a) (i : Fin (n+1)) (b : Bool) :
    Integrable (coordinateFace (mixedCellOrder (slotOf S a k)) i
        (finMovingFluxTrace S e a k L LP c label i tau) b) (cubeMeasure n) := by
  have H := finMovingFluxTrace_coordinateFace_integrable S e a k L LP
    ⟨hs.punctureCont,hs.pairCont,hs.punctureExp,hs.pairExp⟩ c hc label i tau htau b
  convert H using 2 <;> congr 1

/-- The actual moving-star row solves the radial ODE at every positive
interior growth time, with all regularity, face matching, integrability
and boundary vanishing established from the explicit five-piece charts. -/
theorem actual_stageGlobalRow_derivative
    (L : StageLogs E n) (LP : StagePairLogs n) (hs : JointStageSheets S a L LP)
    (c : ℝ) (hc : 2<c) (tau : ℝ) (htau : tau∈Ioo (0:ℝ) 1)
    (label : Fin (n+1)→Fin d) :
    HasDerivAt (fun s => stageGlobalRow S e a L LP c s label)
      ((c:ℂ)*∑ i, ∑ j ∈ Finset.univ.erase i,
        (S.movingPunctureVelocity (e i) tau/(S.movingPuncture (e i) tau-S.movingPuncture (e j) tau))*
        (∑ b, occupancyPairMatrix i j label b*stageGlobalRow S e a L LP c tau b)) tau := by
  apply stageGlobalRow_derivative S e a L LP hs c hc tau htau label
  · intro k hk b i v hval
    exact actual_stage_fiber_continuity S e a L LP hs c hc tau htau k b i v hval
  · intro k hk i b
    exact actual_stage_face_integrable S e a L LP hs c hc tau ⟨htau.1,htau.2.le⟩ label k i b

/-- The actual globally lifted period vector transports horizontally
through a positive growth substage, including its closed right endpoint,
for every complex c with Re c>0. There are no analytic or boundary
hypotheses beyond the displayed coherent logarithm branch source
(which has already been constructed on the time domain). -/
theorem actual_stageComplexRow_transport_segment
    (L : StageLogs E n) (LP : StagePairLogs n) (hs : JointStageSheets S a L LP)
    (alpha beta : ℝ) (hα : 0<alpha) (hab : alpha≤beta) (hβ : beta≤1)
    (c : ℂ) (hc : c∈rightHalfPlane) :
    stageComplexRow S e a L LP beta ⟨hα.trans_le hab,hβ⟩ c =
      transport (radialPathOperator (beta-alpha)
        (fun s j => S.movingPuncture (e j) (alpha+s))
        (fun s j => S.movingPunctureVelocity (e j) (alpha+s)) occupancyPairMatrix)
        c (beta-alpha) (stageComplexRow S e a L LP alpha ⟨hα,(hab.trans hβ)⟩ c) := by
  apply stageComplexRow_transport_segment S e a L LP hs alpha beta hα hab hβ
  · intro r hr tau ht label k hk i b
    exact actual_stage_face_integrable S e a L LP hs r hr tau ⟨ht.1,ht.2.le⟩ label k i b
  · exact hc

end ActualStageODE

section PredecessorGeometry
open AVCheck.ActualMovingEndpoint
variable {p : ExchangeParams} {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
variable (S : p.GrowthStage E) (hS : S.active≠.low)

/-- The already completed predecessor of a noninitial growth stage. -/
def previousStage : p.GrowthStage E :=
  {S with active:=pieceAt (pieceNumber S.active-1), τ:=1, hτ:=by norm_num}
include hS

theorem previous_number_succ : pieceNumber (previousStage S).active+1=pieceNumber S.active := by
  cases h : S.active <;> simp_all [previousStage,pieceNumber,pieceAt]

theorem previousArcPieces_le (b : ArcLabel E) :
    arcPieces (previousStage S) b ≤ arcPieces S b := by
  cases b with
  | none =>
    simp only [arcPieces]
    rw [previous_number_succ S hS]
    omega
  | some o => rfl

theorem previous_chamber_subset (a : Fin n→ArcLabel E) :
    globalChamber (fun i => arcPieces (previousStage S) (a i)) (arcOrder a) ⊆
      globalChamber (fun i => arcPieces S (a i)) (arcOrder a) := by
  intro t ht
  constructor
  · intro i
    exact ⟨(ht.1 i).1,(ht.1 i).2.trans_le (by exact_mod_cast previousArcPieces_le S hS (a i))⟩
  · exact ht.2

theorem arcIndex_previous_eq (b : ArcLabel E) (u : ℝ)
    (hu : u∈Ioo (0:ℝ) (arcPieces (previousStage S) b:ℝ)) :
    arcIndex S b u=arcIndex (previousStage S) b u := by
  have H : ⌊u⌋₊ < arcPieces (previousStage S) b := (Nat.floor_lt hu.1.le).2 hu.2
  have H' := H.trans_le (previousArcPieces_le S hS b)
  unfold arcIndex
  rw [min_eq_left (by omega : ⌊u⌋₊≤arcPieces S b-1),
    min_eq_left (by omega : ⌊u⌋₊≤arcPieces (previousStage S) b-1)]

theorem previous_slot_not_active (b : ArcLabel E) (u : ℝ)
    (hu : u∈Ioo (0:ℝ) (arcPieces (previousStage S) b:ℝ)) :
    slotAt S b (arcIndex (previousStage S) b u)≠Sum.inl S.active := by
  cases b with
  | some o => simp [slotAt]
  | none =>
    intro he
    have H : arcIndex (previousStage S) none u < pieceNumber S.active := by
      rw [← previous_number_succ S hS]
      exact arcIndex_valid (previousStage S) none u
    have H' : pieceAt (arcIndex (previousStage S) none u)=S.active := by simpa [slotAt] using he
    have hfour := (H.le.trans (pieceNumber_le_four S.active))
    have E := congrArg pieceNumber H'
    rw [pieceNumber_pieceAt hfour] at E
    omega

/-- Every surviving open arc coordinate has literally the preceding
completed path and tangent when the next piece has growth length zero. -/
theorem movingArc_previous_zero (b : ArcLabel E) (u : ℝ)
    (hu : u∈Ioo (0:ℝ) (arcPieces (previousStage S) b:ℝ)) :
    movingArcPath S b 0 u=arcPath (previousStage S) b u ∧
    movingArcTangent S b 0 u=arcTangent (previousStage S) b u := by
  have hidx := arcIndex_previous_eq S hS b u hu
  have hslot := previous_slot_not_active S hS b u hu
  unfold movingArcPath movingArcTangent arcPath arcTangent arcLocal
  rw [hidx]
  simp only [movingPath,movingTangent,hslot,if_false]
  cases b with
  | none =>
    have hj : pieceAt (arcIndex (previousStage S) none u) ≠ S.active := by simpa [slotAt] using hslot
    have H1 : S.scale (pieceAt (arcIndex (previousStage S) none u))=1 := if_neg hj
    have H2 : ∀ j, (previousStage S).scale j=1 := by
      intro j
      unfold scale
      split <;> rfl
    simp only [slotAt,slotPath,slotTangent,path,GrowthStage.tangent,H1,H2,one_mul,Complex.ofReal_one]
    exact ⟨trivial,trivial⟩
  | some o =>
    constructor <;> cases o <;> rfl

/-- The moving endpoint at time zero is exactly the terminal endpoint
of the predecessor; all other punctures remain fixed. -/
theorem movingPuncture_previous_zero (j : StagePuncture E) :
    S.movingPuncture j 0=(previousStage S).puncture j := by
  rcases j with (b|o)
  · cases b
    · rfl
    · change p.piece S.active 0=p.piece (previousStage S).active 1
      have h := previous_number_succ S hS
      have h4 : pieceNumber (previousStage S).active<4 := by
        have H := pieceNumber_le_four S.active
        omega
      have H := pieceAt_joint (p:=p) _ h4
      rw [pieceAt_number,h,pieceAt_number] at H
      exact H.symm
  · cases o <;> rfl

omit hS in
/-- The closed time domain retaining the predecessor's arc chamber.
It excludes all variables belonging to the new collapsing segment. -/
def survivingTimeDomain (a : Fin n→ArcLabel E) : Set (ℝ×(Fin n→ℝ)) :=
  Icc (0:ℝ) 1 ×ˢ globalChamber (fun i => arcPieces (previousStage S) (a i)) (arcOrder a)

omit hS in
def survivingPositiveDomain (a : Fin n→ArcLabel E) : Set (ℝ×(Fin n→ℝ)) :=
  Ioc (0:ℝ) 1 ×ˢ globalChamber (fun i => arcPieces (previousStage S) (a i)) (arcOrder a)

omit hS in
theorem survivingTimeDomain_convex (a : Fin n→ArcLabel E) :
    Convex ℝ (survivingTimeDomain S a) := (convex_Icc _ _).prod (globalChamber_convex _ _)

omit hS in
theorem survivingPositiveDomain_convex (a : Fin n→ArcLabel E) :
    Convex ℝ (survivingPositiveDomain S a) := (convex_Ioc _ _).prod (globalChamber_convex _ _)

theorem survivingPositiveDomain_subset_timeDomain (a : Fin n→ArcLabel E) :
    survivingPositiveDomain S a ⊆ timeDomain S a :=
  fun _ h => ⟨h.1,previous_chamber_subset S hS a h.2⟩

omit hS in
theorem survivingPositiveDomain_subset_closed (a : Fin n→ArcLabel E) :
    survivingPositiveDomain S a ⊆ survivingTimeDomain S a :=
  fun _ h => ⟨⟨h.1.1.le,h.1.2⟩,h.2⟩

theorem movingSurvivingGlobalPath_continuousOn (a : Fin n→ArcLabel E) (i : Fin n) :
    ContinuousOn (fun z : ℝ×(Fin n→ℝ) => movingArcPath S (a i) z.1 (z.2 i))
      (survivingTimeDomain S a) := by
  let P : (ℝ×(Fin n→ℝ))→ℝ×ℝ := fun z => (z.1,z.2 i)
  have hP : Continuous P := continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)
  have HM : MapsTo P (survivingTimeDomain S a) (univ×ˢ Icc (0:ℝ) (arcPieces S (a i):ℝ)) := by
    intro z hz
    have H := (previous_chamber_subset S hS a hz.2).1 i
    exact ⟨mem_univ _,⟨H.1.le,H.2.le⟩⟩
  exact (movingArcPath_joint_continuous S (a i)).comp' hP.continuousOn HM

theorem movingSurvivingPuncture_nonzero (a : Fin n→ArcLabel E)
    {z : ℝ×(Fin n→ℝ)} (hz : z∈survivingTimeDomain S a) (i : Fin n) (j : StagePuncture E) :
    movingGlobalPunctureDistance S a z i j ≠ 0 := by
  rcases eq_or_lt_of_le hz.1.1 with h0|hpos
  · unfold movingGlobalPunctureDistance
    rw [←h0,(movingArc_previous_zero S hS (a i) (z.2 i) (hz.2.1 i)).1,
      movingPuncture_previous_zero S hS]
    exact sub_ne_zero.mpr (arcPath_avoids_puncture (previousStage S) (a i) j (hz.2.1 i))
  · exact movingGlobalPuncture_nonzero S a
      (survivingPositiveDomain_subset_timeDomain S hS a ⟨⟨hpos,hz.1.2⟩,hz.2⟩) i j

theorem movingSurvivingPair_nonzero (a : Fin n→ArcLabel E)
    {z : ℝ×(Fin n→ℝ)} (hz : z∈survivingTimeDomain S a) (q : Fin n×Fin n) (hq : q.1<q.2) :
    movingGlobalPairDistance S a z q ≠ 0 := by
  rcases eq_or_lt_of_le hz.1.1 with h0|hpos
  · unfold movingGlobalPairDistance
    rw [←h0,(movingArc_previous_zero S hS (a q.1) (z.2 q.1) (hz.2.1 q.1)).1,
      (movingArc_previous_zero S hS (a q.2) (z.2 q.2) (hz.2.1 q.2)).1]
    exact sub_ne_zero.mpr (global_pair_nonzero (previousStage S) a hz.2 hq)
  · exact movingGlobalPair_nonzero S a
      (survivingPositiveDomain_subset_timeDomain S hS a ⟨⟨hpos,hz.1.2⟩,hz.2⟩) q hq

omit hS in
/-- A prescribed continuous logarithm branch on a smaller convex subset
extends to the larger convex nonvanishing domain, without changing its
value anywhere on the smaller subset. -/
theorem extend_log_lift_convex {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul ℝ X]
    {A B : Set X} (hA : Convex ℝ A) (hB : Convex ℝ B) (hAB : A⊆B)
    (f L : X→ℂ) (hf : ContinuousOn f B) (hnz : ∀ z∈B,f z≠0)
    (hL : ContinuousOn L A) (hE : ∀ z∈A,Complex.exp (L z)=f z) :
    ∃ M : X→ℂ, ContinuousOn M B ∧ (∀ z∈B,Complex.exp (M z)=f z) ∧ EqOn M L A := by
  obtain ⟨M,hM,hME⟩ := exists_log_lift_convex_any hB f hf hnz
  by_cases H : A.Nonempty
  · obtain ⟨z,hz⟩ := H
    let k := L z-M z
    have hk : Complex.exp k=1 := by
      unfold k
      rw [Complex.exp_sub,hE z hz,hME z (hAB hz),div_self (hnz z (hAB hz))]
    refine ⟨fun w => M w+k,hM.add continuousOn_const,?_,?_⟩
    · intro w hw
      rw [Complex.exp_add,hME w hw,hk,mul_one]
    · intro w hw
      have H' := log_branch_difference_convex hA L M hL (hM.mono hAB)
        (fun x hx => (hE x hx).trans (hME x (hAB hx)).symm) hw hz
      unfold k
      linear_combination -H'
  · rw [Set.not_nonempty_iff_eq_empty.mp H]
    exact ⟨M,hM,hME,by simp⟩

/-- The globally lifted new stage sheets actually extend to τ=0 on
the surviving predecessor chamber. This gives a coherent logarithmic
branch at the join, rather than merely matching the physical points. -/
theorem extend_jointStageSheets_previous (a : Fin (n+1)→ArcLabel E)
    (L : StageLogs E n) (LP : StagePairLogs n) (hs : JointStageSheets S a L LP) :
    ∃ (M : StageLogs E n) (MP : StagePairLogs n),
      (∀ i j,ContinuousOn (fun z => M z i j) (survivingTimeDomain S a)) ∧
      (∀ q∈orderedPairs (n+1),ContinuousOn (fun z => MP z q) (survivingTimeDomain S a)) ∧
      (∀ z∈survivingTimeDomain S a,∀ i j,Complex.exp (M z i j)=movingGlobalPunctureDistance S a z i j) ∧
      (∀ z∈survivingTimeDomain S a,∀ q∈orderedPairs (n+1),Complex.exp (MP z q)=movingGlobalPairDistance S a z q) ∧
      (∀ z∈survivingPositiveDomain S a,∀ i j,M z i j=L z i j) ∧
      (∀ z∈survivingPositiveDomain S a,∀ q∈orderedPairs (n+1),MP z q=LP z q) := by
  let A := survivingPositiveDomain S a
  let B := survivingTimeDomain S a
  have hAB : A⊆B := survivingPositiveDomain_subset_closed S a
  have hAT : A⊆timeDomain S a := survivingPositiveDomain_subset_timeDomain S hS a
  have H (i : Fin (n+1)) (j : StagePuncture E) :
      ∃ M : (ℝ×(Fin (n+1)→ℝ))→ℂ, ContinuousOn M B ∧
        (∀ z∈B,Complex.exp (M z)=movingGlobalPunctureDistance S a z i j) ∧ EqOn M (fun z => L z i j) A := by
    exact extend_log_lift_convex (survivingPositiveDomain_convex S a) (survivingTimeDomain_convex S a)
      hAB _ _ ((movingSurvivingGlobalPath_continuousOn S hS a i).sub
        ((S.movingPuncture_continuous j).comp continuous_fst).continuousOn)
      (fun z hz => movingSurvivingPuncture_nonzero S hS a hz i j)
      ((hs.punctureCont i j).mono hAT) (fun z hz => hs.punctureExp z (hAT hz) i j)
  have HP (q : Fin (n+1)×Fin (n+1)) :
      ∃ M : (ℝ×(Fin (n+1)→ℝ))→ℂ, q∈orderedPairs (n+1) →
        ContinuousOn M B ∧ (∀ z∈B,Complex.exp (M z)=movingGlobalPairDistance S a z q) ∧ EqOn M (fun z => LP z q) A := by
    by_cases hq : q∈orderedPairs (n+1)
    · have hlt : q.1<q.2 := by simpa [orderedPairs] using hq
      obtain ⟨M,hM,hME,hML⟩ := extend_log_lift_convex (survivingPositiveDomain_convex S a)
        (survivingTimeDomain_convex S a) hAB _ _
        ((movingSurvivingGlobalPath_continuousOn S hS a q.1).sub
          (movingSurvivingGlobalPath_continuousOn S hS a q.2))
        (fun z hz => movingSurvivingPair_nonzero S hS a hz q hlt)
        ((hs.pairCont q hq).mono hAT) (fun z hz => hs.pairExp z (hAT hz) q hq)
      exact ⟨M,fun _ => ⟨hM,hME,hML⟩⟩
    · exact ⟨fun _ => 0,fun h => (hq h).elim⟩
  choose M hM hME hML using H
  choose MP hMP using HP
  exact ⟨fun z i j => M i j z,fun z q => MP q z,hM,fun q hq => (hMP q hq).1,
    fun z hz i j => hME i j z hz,fun z hz q hq => (hMP q hq).2.1 z hz,
    fun z hz i j => hML i j hz,fun z hz q hq => (hMP q hq).2.2 hz⟩

/-- Cells that retain only completed predecessor pieces are in bijection
with the literal predecessor cells. This map preserves their integer
coordinates, mixed order and translated domains exactly. -/
def previousCellEmbed (a : Fin n→ArcLabel E) (k : cellOf (previousStage S) a) : cellOf S a :=
  fun i => Fin.castLE (previousArcPieces_le S hS (a i)) (k i)

theorem previousCellEmbed_injective (a : Fin n→ArcLabel E) :
    Function.Injective (previousCellEmbed S hS a) := by
  intro k l h
  funext i
  apply Fin.ext
  exact congrArg (fun f : cellOf S a => (f i).val) h

theorem previousCellEmbed_slot (a : Fin n→ArcLabel E) (k : cellOf (previousStage S) a) :
    slotOf S a (previousCellEmbed S hS a k)=slotOf (previousStage S) a k := rfl

theorem previousCellEmbed_translate (a : Fin n→ArcLabel E) (k : cellOf (previousStage S) a)
    (t : Fin n→ℝ) : cellTranslate (previousCellEmbed S hS a k) t=cellTranslate k t := rfl

theorem previousCellEmbed_admissible (a : Fin n→ArcLabel E) (k : cellOf (previousStage S) a) :
    admissibleCell (arcOrder a) (previousCellEmbed S hS a k) ↔ admissibleCell (arcOrder a) k := Iff.rfl

theorem previousCellEmbed_not_active (a : Fin n→ArcLabel E) (k : cellOf (previousStage S) a) (i : Fin n) :
    slotOf S a (previousCellEmbed S hS a k) i≠Sum.inl S.active := by
  unfold slotOf
  cases h : a i with
  | some o => simp [h,slotAt]
  | none =>
    intro he
    have H : (k i).val < pieceNumber S.active := by
      rw [←previous_number_succ S hS]
      have H' := (k i).isLt
      change (k i).val < arcPieces (previousStage S) (a i) at H'
      simpa [h,arcPieces] using H'
    have E : pieceAt (k i).val=S.active := by
      simpa [previousCellEmbed,h,slotAt] using he
    have F := congrArg pieceNumber E
    rw [pieceNumber_pieceAt (H.le.trans (pieceNumber_le_four S.active))] at F
    omega

theorem previousCellEmbed_surj_nonactive (a : Fin n→ArcLabel E) (k : cellOf S a)
    (hk : ∀ i,slotOf S a k i≠Sum.inl S.active) :
    ∃ l : cellOf (previousStage S) a, previousCellEmbed S hS a l=k := by
  have H (i : Fin n) : (k i).val < arcPieces (previousStage S) (a i) := by
    have H' := (k i).isLt
    cases h : a i with
    | some o =>
      change (k i).val<arcPieces S (a i) at H'
      simpa [h,arcPieces] using H'
    | none =>
      change (k i).val < pieceNumber (previousStage S).active+1
      rw [previous_number_succ S hS]
      have H0 : (k i).val < pieceNumber S.active+1 := by simpa [h,arcPieces] using H'
      have Hneq : (k i).val≠pieceNumber S.active := by
        intro E
        exact hk i (by simp [slotOf,h,slotAt,E,pieceAt_number])
      omega
  let l : cellOf (previousStage S) a := fun i => ⟨(k i).val,H i⟩
  exact ⟨l,funext (fun i => Fin.ext rfl)⟩

/-- The embedded predecessor cell's entire local box at positive or zero
time lies on the surviving ordered domain. -/
theorem previousCellEmbed_surviving_mem (a : Fin n→ArcLabel E) (k : cellOf (previousStage S) a)
    (hk : admissibleCell (arcOrder a) k) (tau : ℝ) (htau : tau∈Icc (0:ℝ) 1)
    (t : Fin n→ℝ) (ht : t∈unitChamber (mixedCellOrder (slotOf S a (previousCellEmbed S hS a k)))) :
    (tau,cellTranslate (previousCellEmbed S hS a k) t)∈survivingTimeDomain S a := by
  refine ⟨htau,?_⟩
  rw [previousCellEmbed_translate S hS a]
  exact (openCell_subset_boundaryDomain (previousStage S) a k hk
    (by simpa only [previousCellEmbed_slot S hS a] using ht)).2

/-- Extend the actual globally lifted branch values to the zero time
surviving cells while retaining every original value on the positive-time
global chamber. The extension is a single common sheet, not a separate
choice for each cell. -/
theorem patched_jointStageSheets_previous (a : Fin (n+1)→ArcLabel E)
    (L : StageLogs E n) (LP : StagePairLogs n) (hs : JointStageSheets S a L LP) :
    ∃ (M : StageLogs E n) (MP : StagePairLogs n),
      (∀ i j,ContinuousOn (fun z => M z i j) (survivingTimeDomain S a)) ∧
      (∀ q∈orderedPairs (n+1),ContinuousOn (fun z => MP z q) (survivingTimeDomain S a)) ∧
      (∀ z∈survivingTimeDomain S a,∀ i j,Complex.exp (M z i j)=movingGlobalPunctureDistance S a z i j) ∧
      (∀ z∈survivingTimeDomain S a,∀ q∈orderedPairs (n+1),Complex.exp (MP z q)=movingGlobalPairDistance S a z q) ∧
      (∀ z∈timeDomain S a,∀ i j,M z i j=L z i j) ∧
      (∀ z∈timeDomain S a,∀ q∈orderedPairs (n+1),MP z q=LP z q) := by
  classical
  obtain ⟨M,MP,hM,hMP,hE,hEP,hEq,hEqP⟩ := extend_jointStageSheets_previous S hS a L LP hs
  let N : StageLogs E n := fun z => if z∈survivingTimeDomain S a then M z else L z
  let NP : StagePairLogs n := fun z => if z∈survivingTimeDomain S a then MP z else LP z
  have hN (z : ℝ×(Fin (n+1)→ℝ)) (hz : z∈survivingTimeDomain S a) : N z=M z := if_pos hz
  have hNP (z : ℝ×(Fin (n+1)→ℝ)) (hz : z∈survivingTimeDomain S a) : NP z=MP z := if_pos hz
  refine ⟨N,NP,?_,?_,?_,?_,?_,?_⟩
  · intro i j
    exact (hM i j).congr (fun z hz => congrFun (congrFun (hN z hz) i) j)
  · intro q hq
    exact (hMP q hq).congr (fun z hz => congrFun (hNP z hz) q)
  · intro z hz i j
    rw [hN z hz]
    exact hE z hz i j
  · intro z hz q hq
    rw [hNP z hz]
    exact hEP z hz q hq
  · intro z hz i j
    unfold N
    split
    · rename_i h
      exact hEq z ⟨hz.1,h.2⟩ i j
    · rfl
  · intro z hz q hq
    unfold NP
    split
    · rename_i h
      exact hEqP z ⟨hz.1,h.2⟩ q hq
    · rfl

open AVCheck.ActualMovingChartBounds AVCheck.ActualSurvivingCellLimit
open AVCheck.ActualMovingChart AVCheck.ActualMovingHorizontal

/-- Dominated convergence now applies to each literal surviving cell.
The compatible extended sheets were constructed above on the closed
surviving time domain. -/
theorem previousCell_integral_tendsto_zero {d : ℕ}
    (e : Fin d≃StagePuncture E) (a : Fin (n+1)→ArcLabel E)
    (k : cellOf (previousStage S) a) (hk : admissibleCell (arcOrder a) k)
    (M : StageLogs E n) (MP : StagePairLogs n)
    (hM : ∀ i j,ContinuousOn (fun z => M z i j) (survivingTimeDomain S a))
    (hMP : ∀ q∈orderedPairs (n+1),ContinuousOn (fun z => MP z q) (survivingTimeDomain S a))
    (hE : ∀ z∈survivingTimeDomain S a,∀ i j,Complex.exp (M z i j)=movingGlobalPunctureDistance S a z i j)
    (hEP : ∀ z∈survivingTimeDomain S a,∀ q∈orderedPairs (n+1),Complex.exp (MP z q)=movingGlobalPairDistance S a z q)
    (c : ℝ) (hc : 2<c) (l : Fin (n+1)→Fin d) :
    Tendsto (fun tau => stageCellRow S e a M MP c (previousCellEmbed S hS a k) tau l)
      (𝓝[Ioc (0:ℝ) 1] 0)
      (𝓝 (stageCellRow S e a M MP c (previousCellEmbed S hS a k) 0 l)) := by
  let k' := previousCellEmbed S hS a k
  let T := unitChamber (mixedCellOrder (slotOf S a k'))
  let D := Icc (0:ℝ) 1 ×ˢ T
  let C := finChart S e a k' M MP
  have hk' : admissibleCell (arcOrder a) k' := (previousCellEmbed_admissible S hS a k).2 hk
  have HM : MapsTo (fun z : ℝ×(Fin (n+1)→ℝ) => (z.1,cellTranslate k' z.2)) D (survivingTimeDomain S a) :=
    fun z hz => previousCellEmbed_surviving_mem S hS a k hk z.1 hz.1 z.2 hz.2
  have Hcont : Continuous (fun z : ℝ×(Fin (n+1)→ℝ) => (z.1,cellTranslate k' z.2)) :=
    continuous_fst.prodMk ((cellTranslate_continuous k').comp continuous_snd)
  have HJC : JointChartContinuous C D :=
    finChart_jointContinuous_local S e a k' M MP D
      (fun i j => (hM i j).comp Hcont.continuousOn HM)
      (fun q hq => (hMP q hq).comp Hcont.continuousOn HM)
  have HE : ∀ z∈D,∀ q,Complex.exp (C.sheets z.1 z.2 q)=TypeAAV.ActualRadial.phiArg (C.x z.1) (C.values z.1 z.2) q := by
    intro z hz
    apply finChart_sheet_exp_of_local_log_id S e a k' M MP z.1 z.2
    · intro i j
      rw [hE _ (HM hz) i j,movingGlobalPunctureDistance,chart_position S a k' z.1 z.2 i (hz.2.1 i)]
    · intro q hq
      rw [hEP _ (HM hz) q hq,movingGlobalPairDistance,
        chart_position S a k' z.1 z.2 q.1 (hz.2.1 q.1),
        chart_position S a k' z.1 z.2 q.2 (hz.2.1 q.2)]
  have HJD := jointChartDisjoint_of_sheet_exp C D HE
  have H := finChart_integral_tendsto_at_zero_local S e a k' hk' M MP HJC HJD
    (fun z hz => HE z ⟨⟨hz.1.1.le,hz.1.2⟩,hz.2⟩) c hc l
  simpa only [stageCellRow,show admissibleCell (arcOrder a) (previousCellEmbed S hS a k) from hk',
    if_true] using H

end PredecessorGeometry

end AVCheck.ActualMovingGlobalODE
