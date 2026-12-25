import AVCheck.ActualExchangeLimit
import AVCheck.ActualMovingEndpoint
import AVCheck.ActualCanonicalEndpoint
import AVCheck.ActualEpsilonEndpoint

/-!
# Global finite exchange limit

Literal five-piece cells of the moving star are encoded by their four
ordered cuts. The surviving product coordinate chart is split into the
two adjacent rays and all exterior ray coordinates, keeping the latter
in the actual kernel and measure throughout.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AVCheck.ActualExchangeGlobalLimit
open AVCheck.ActualExchangeChambers AVCheck.ActualExchangeLimit
open AVCheck.ActualMovingContour AVCheck.ActualMovingCells AVCheck.ActualMovingEndpoint
open AVCheck.ActualContourTransport AVCheck.ActualPeriods
open AVCheck.ActualMovingContour.ExchangeParams
open AVCheck.ActualMovingContour.ExchangeParams.GrowthStage
open AVCheck.ActualMovingCells.GrowthStage
set_option maxHeartbeats 1500000

section CutCensus

/-- Nondecreasing actual long-arc piece assignments. -/
abbrev PieceAssignment (a : ℕ) := {f : Fin a→Fin 5 // Monotone f}

instance (a : ℕ) : DecidablePred (fun f : Fin a→Fin 5 => Monotone f) :=
  fun _=>Classical.propDecidable _

def cutCount {a : ℕ} (f : Fin a→Fin 5) (k : Fin 4) : ℕ :=
  (Finset.univ.filter (fun i=>(f i).val≤k.val)).card

theorem cutCount_le {a : ℕ} (f : Fin a→Fin 5) (k : Fin 4) : cutCount f k≤a :=
  (Finset.card_filter_le _ _).trans (by simp)

theorem cutCount_mono {a : ℕ} (f : Fin a→Fin 5) : Monotone (cutCount f) := by
  intro i j h
  apply Finset.card_mono
  intro k hk
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((Finset.mem_filter.mp hk).2).trans h⟩

/-- Each cut of a nondecreasing piece assignment is an actual prefix,
including empty pieces and zero total occupancy. -/
theorem cutCount_iff {a : ℕ} (f : PieceAssignment a) (k : Fin 4) (i : Fin a) :
    (f.val i).val≤k.val ↔ i.val<cutCount f.val k := by
  classical
  constructor
  · intro H
    have E : Finset.Iic i ⊆ Finset.univ.filter (fun j=>(f.val j).val≤k.val) := by
      intro j hj
      have Hji : (f.val j).val ≤ (f.val i).val := f.property (Finset.mem_Iic.mp hj)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Hji.trans H⟩
    have G := Finset.card_mono E
    rw [Fin.card_Iic] at G
    exact G
  · intro H
    by_contra hn
    have E : Finset.univ.filter (fun j=>(f.val j).val≤k.val) ⊆ Finset.Iio i := by
      intro j hj
      apply Finset.mem_Iio.mpr
      by_contra hij
      have hij' : (f.val i).val ≤ (f.val j).val := f.property (le_of_not_gt hij)
      exact hn (hij'.trans (Finset.mem_filter.mp hj).2)
    have G := Finset.card_mono E
    rw [Fin.card_Iio] at G
    exact (Nat.not_lt.mpr G) H

def cutsOfAssignment {a : ℕ} (f : PieceAssignment a) : FiveSplit a :=
  ⟨fun k=>⟨cutCount f.val k,Nat.lt_succ_of_le (cutCount_le f.val k)⟩,
    cutCount_mono f.val⟩

/-- Explicit five-piece assignment from the four increasing cut
indices. -/
def pieceOfCuts {a : ℕ} (s : FiveSplit a) (i : Fin a) : Fin 5 :=
  if i.val<(s.val 0).val then 0 else if i.val<(s.val 1).val then 1
  else if i.val<(s.val 2).val then 2 else if i.val<(s.val 3).val then 3 else 4

theorem pieceOfCuts_le_iff {a : ℕ} (s : FiveSplit a) (i : Fin a) (k : Fin 4) :
    (pieceOfCuts s i).val≤k.val ↔ i.val<(s.val k).val := by
  have H01 : (s.val 0).val≤(s.val 1).val := s.property (by decide)
  have H12 : (s.val 1).val≤(s.val 2).val := s.property (by decide)
  have H23 : (s.val 2).val≤(s.val 3).val := s.property (by decide)
  fin_cases k <;> unfold pieceOfCuts <;> split_ifs <;> simp_all <;> omega

theorem pieceOfCuts_mono {a : ℕ} (s : FiveSplit a) : Monotone (pieceOfCuts s) := by
  intro i j hij
  by_contra H
  have H' : (pieceOfCuts s j).val<(pieceOfCuts s i).val := lt_of_not_ge H
  let k : Fin 4 := ⟨(pieceOfCuts s j).val,by have hk := (pieceOfCuts s i).isLt; omega⟩
  have hj : j.val<(s.val k).val := (pieceOfCuts_le_iff s j k).mp (by rfl)
  have hi := (pieceOfCuts_le_iff s i k).mpr (lt_of_le_of_lt hij hj)
  exact (not_le.mpr H') hi

/-- Ordered cut counts characterize each individual piece label. -/
theorem pieceOfCuts_cutsOfAssignment {a : ℕ} (f : PieceAssignment a) (i : Fin a) :
    pieceOfCuts (cutsOfAssignment f) i=f.val i := by
  apply Fin.ext
  by_contra h
  rcases lt_or_gt_of_ne h with H|H
  · let k : Fin 4 := ⟨(pieceOfCuts (cutsOfAssignment f) i).val,by
        have h := (f.val i).isLt; omega⟩
    have E := (pieceOfCuts_le_iff (cutsOfAssignment f) i k).mp (le_refl _)
    have G := (cutCount_iff f k i).mpr E
    exact (not_le.mpr H) G
  · let k : Fin 4 := ⟨(f.val i).val,by
        have h := (pieceOfCuts (cutsOfAssignment f) i).isLt; omega⟩
    have E := (cutCount_iff f k i).mp (le_refl _)
    have G := (pieceOfCuts_le_iff (cutsOfAssignment f) i k).mpr E
    exact (not_le.mpr H) G

theorem card_prefix_fin (a h : ℕ) (hle : h≤a) :
    (Finset.univ.filter (fun i : Fin a=>i.val<h)).card=h := by
  by_cases hh : h=a
  · subst h
    simp [Fin.isLt]
  · let k : Fin a := ⟨h,lt_of_le_of_ne hle hh⟩
    have E : Finset.univ.filter (fun i : Fin a=>i.val<h)=Finset.Iio k := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio]
      rfl
    rw [E,Fin.card_Iio]

theorem cutsOfAssignment_pieceOfCuts {a : ℕ} (s : FiveSplit a) :
    cutsOfAssignment ⟨pieceOfCuts s,pieceOfCuts_mono s⟩=s := by
  apply Subtype.ext
  funext k
  apply Fin.ext
  change cutCount (pieceOfCuts s) k=(s.val k).val
  unfold cutCount
  simp_rw [pieceOfCuts_le_iff]
  exact card_prefix_fin a _ (Nat.lt_succ_iff.mp (s.val k).isLt)

/-- Every actual ordered five-piece assignment corresponds to
one and only one cut tuple. -/
def pieceAssignmentCutEquiv (a : ℕ) : PieceAssignment a ≃ FiveSplit a where
  toFun := cutsOfAssignment
  invFun s := ⟨pieceOfCuts s,pieceOfCuts_mono s⟩
  left_inv f := Subtype.ext (funext (pieceOfCuts_cutsOfAssignment f))
  right_inv := cutsOfAssignment_pieceOfCuts

theorem alive_iff_piece_avoids {a : ℕ} (s : FiveSplit a) :
    s.alive ↔ ∀ i:Fin a,pieceOfCuts s i≠1 ∧ pieceOfCuts s i≠3 := by
  have H01 : (s.val 0).val≤(s.val 1).val := s.property (by decide)
  have H12 : (s.val 1).val≤(s.val 2).val := s.property (by decide)
  have H23 : (s.val 2).val≤(s.val 3).val := s.property (by decide)
  constructor
  · rintro ⟨h1,h3⟩ i
    unfold pieceOfCuts
    rw [h1,h3]
    split_ifs <;> decide
  · intro H
    constructor
    · apply Fin.ext
      by_contra h
      have hlt := lt_of_le_of_ne H01 (Ne.symm h)
      let i : Fin a := ⟨(s.val 0).val,by have h1 := (s.val 1).isLt; omega⟩
      exact (H i).1 (by simp [pieceOfCuts,i,hlt])
    · apply Fin.ext
      by_contra h
      have hlt := lt_of_le_of_ne H23 (Ne.symm h)
      let i : Fin a := ⟨(s.val 2).val,by have h1 := (s.val 3).isLt; omega⟩
      have h0 : ¬i.val<(s.val 0).val := by dsimp [i]; omega
      have h1 : ¬i.val<(s.val 1).val := by dsimp [i]; omega
      exact (H i).2 (by simp [pieceOfCuts,i,h0,h1,hlt])

/-- The surviving monotone piece assignments, exactly those with no
points on semicircle/connector, are in bijection with the actual
outward/return/B triple. -/
def survivingPieceAssignmentEquiv (a : ℕ) :
    {f : PieceAssignment a // ∀ i,f.val i≠1 ∧ f.val i≠3} ≃ LongSplit a :=
  (Equiv.subtypeEquiv (pieceAssignmentCutEquiv a) (fun f=>by
    change (∀ i,f.val i≠1 ∧ f.val i≠3) ↔ (cutsOfAssignment f).alive
    rw [alive_iff_piece_avoids]
    simp_rw [pieceOfCuts_cutsOfAssignment])).trans (aliveFiveSplitEquiv a)

end CutCensus


section LiteralCells

variable {p : ExchangeParams} {E : Type*} [Fintype E] [DecidableEq E]
variable (S : p.GrowthStage E) {n a : ℕ}

/-- The long arc's actual variable indices in their increasing order. -/
abbrev LongEnumeration (labels : Fin n→ArcLabel E) (a : ℕ) :=
  Fin a ≃o {i : Fin n // labels i=none}

/-- Existence of an increasing enumeration of the actual long-arc
indices from their cardinality. -/
def longEnumerationOfCard (labels : Fin n→ArcLabel E)
    (h : (Finset.univ.filter (fun i=>labels i=none)).card=a) :
    LongEnumeration labels a := by
  classical
  let T := Finset.univ.filter (fun i=>labels i=none)
  let O := T.orderIsoOfFin h
  exact O.trans (OrderIso.setCongr _ _ (by
    ext i
    change i∈T ↔ labels i=none
    simp [T]))

theorem final_arcPieces_none (h : S.active=Piece.tail) : arcPieces S (none : ArcLabel E)=5 := by
  simp [arcPieces,h,pieceNumber]

theorem final_cell_straight_zero (labels : Fin n→ArcLabel E) (k : cellOf S labels)
    (i : Fin n) (hi : labels i≠none) : (k i).val=0 := by
  cases h : labels i with
  | none => exact (hi h).elim
  | some o =>
    have H := (k i).isLt
    change (k i).val<arcPieces S (labels i) at H
    rw [h,arcPieces] at H
    omega

/-- Actual piece assignment of an admissible supplied cell. Only the
long-arc variables can be assigned a nonzero piece index. -/
def cellToAssignment (h : S.active=Piece.tail) (labels : Fin n→ArcLabel E)
    (e : LongEnumeration labels a)
    (k : {k : cellOf S labels // admissibleCell (arcOrder labels) k}) :
    PieceAssignment a :=
  ⟨fun r=>⟨(k.val (e r).val).val,by
    have H := (k.val (e r).val).isLt
    change (k.val (e r).val).val<arcPieces S (labels (e r).val) at H
    rw [(e r).property,final_arcPieces_none S h] at H
    exact H⟩,
    by
      intro r s hrs
      rcases lt_or_eq_of_le hrs with H|rfl
      · exact k.property _ _ ⟨e.strictMono H,(e r).property.trans (e s).property.symm⟩
      · exact le_rfl⟩

/-- Recover every original cell coordinate from its long-arc piece
assignment, fixing all straight-ray piece indices at zero. -/
def assignmentToCell (h : S.active=Piece.tail) (labels : Fin n→ArcLabel E)
    (e : LongEnumeration labels a) (f : PieceAssignment a) : cellOf S labels :=
  fun i=>if hi : labels i=none then
    ⟨(f.val (e.symm ⟨i,hi⟩)).val,by
      change _<arcPieces S (labels i)
      rw [hi,final_arcPieces_none S h]
      exact Fin.isLt _⟩
    else ⟨0,arcPieces_pos S _⟩

theorem assignmentToCell_admissible (h : S.active=Piece.tail) (labels : Fin n→ArcLabel E)
    (e : LongEnumeration labels a) (f : PieceAssignment a) :
    admissibleCell (arcOrder labels) (assignmentToCell S h labels e f) := by
  intro i j hij
  have hij' : i≤j := hij.1.le
  by_cases hi : labels i=none
  · have hj : labels j=none := hij.2.symm.trans hi
    simp only [assignmentToCell,dif_pos hi,dif_pos hj]
    exact f.property (e.symm.monotone hij')
  · have hj : labels j≠none := by rw [← hij.2]; exact hi
    simp [assignmentToCell,hi,hj]

/-- Literal admissible cells are in bijection with monotone five-piece
assignments, with no factor from straight exterior pieces. -/
def admissibleCellPieceEquiv (h : S.active=Piece.tail) (labels : Fin n→ArcLabel E)
    (e : LongEnumeration labels a) :
    {k : cellOf S labels // admissibleCell (arcOrder labels) k} ≃ PieceAssignment a where
  toFun := cellToAssignment S h labels e
  invFun f := ⟨assignmentToCell S h labels e f,assignmentToCell_admissible S h labels e f⟩
  left_inv k := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    by_cases hi : labels i=none
    · simp only [cellToAssignment,assignmentToCell,dif_pos hi]
      rw [OrderIso.apply_symm_apply]
    · simp [assignmentToCell,hi,final_cell_straight_zero S labels k.val i hi]
  right_inv f := by
    apply Subtype.ext
    funext r
    apply Fin.ext
    simp [cellToAssignment,assignmentToCell,(e r).property]

/-- Five-piece global cell sum, with the actual factorial averaging
on each cell. -/
def localAveragedCellIntegral (labels : Fin n→ArcLabel E)
    (label : Fin n→StagePuncture E)
    (pairs : Finset (Fin n×Fin n))
    (L : (Fin n→ℝ)→Fin n→StagePuncture E→ℂ)
    (LP : (Fin n→ℝ)→(Fin n×Fin n)→ℂ) (c : ℂ)
    (k : cellOf S labels) : ℂ :=
  ((n.factorial:ℂ)⁻¹)*∑ π : Equiv.Perm (Fin n),
    ∫ t in unitChamber (mixedCellOrder (slotOf S labels k)),
      globalWeightedKernel S labels (label ∘ π) pairs L LP c (cellTranslate k t)
        ∂(cubeMeasure n)

theorem globalAveragedCellPeriod_piece_sum (h : S.active=Piece.tail)
    (labels : Fin n→ArcLabel E) (e : LongEnumeration labels a)
    (label : Fin n→StagePuncture E) (pairs : Finset (Fin n×Fin n))
    (L : (Fin n→ℝ)→Fin n→StagePuncture E→ℂ)
    (LP : (Fin n→ℝ)→(Fin n×Fin n)→ℂ) (c : ℂ) :
    globalAveragedCellPeriod S labels label pairs L LP c =
      ∑ f : PieceAssignment a,
        localAveragedCellIntegral S labels label pairs L LP c
          (assignmentToCell S h labels e f) := by
  classical
  unfold globalAveragedCellPeriod globalCellPeriod
  rw [Finset.sum_comm,Finset.mul_sum]
  calc
    _ = ∑ k : cellOf S labels, if admissibleCell (arcOrder labels) k then
      localAveragedCellIntegral S labels label pairs L LP c k else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : admissibleCell (arcOrder labels) k
        · simp [hk,localAveragedCellIntegral]
        · simp [hk]
    _ = ∑ k : {k : cellOf S labels // admissibleCell (arcOrder labels) k},
          localAveragedCellIntegral S labels label pairs L LP c k.val := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (fun k=>by simp)
        (localAveragedCellIntegral S labels label pairs L LP c)
    _ = _ := by
      apply Fintype.sum_equiv (admissibleCellPieceEquiv S h labels e)
      intro k
      change localAveragedCellIntegral S labels label pairs L LP c k.val =
        localAveragedCellIntegral S labels label pairs L LP c
          ((admissibleCellPieceEquiv S h labels e).symm ((admissibleCellPieceEquiv S h labels e) k)).val
      rw [Equiv.symm_apply_apply]

/-- Splitting into actual surviving/disappearing sectors: every
surviving cell is counted once in the (j,u) sum. -/
theorem piece_sum_alive (a : ℕ) (F : PieceAssignment a→ℂ) :
    (∑ f,F f) =
      (∑ s : LongSplit a,F ((survivingPieceAssignmentEquiv a).symm s).val) +
        ∑ f∈Finset.univ.filter (fun f : PieceAssignment a=>¬∀ i,f.val i≠1 ∧ f.val i≠3), F f := by
  classical
  let p : PieceAssignment a→Prop := fun f=>∀ i,f.val i≠1 ∧ f.val i≠3
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p F]
  have H : (∑ f∈Finset.univ.filter p,F f)=∑ f : {f : PieceAssignment a // p f},F f.val :=
    Finset.sum_subtype _ (fun f=>by simp [p]) F
  rw [H]
  congr 1
  apply Fintype.sum_equiv (survivingPieceAssignmentEquiv a)
  intro f
  rw [Equiv.symm_apply_apply]

end LiteralCells


section JointChart

abbrev JointIndex (d j b e : ℕ) := (Fin (d+j) ⊕ Fin b) ⊕ Fin e
abbrev JointChart (d j b e : ℕ) := Chart d j b × (Fin e→ℝ)

def joinParams (d j b e : ℕ) : JointChart d j b e ≃ᵐ (JointIndex d j b e→ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : JointIndex d j b e=>ℝ)).symm

theorem joinParams_preserves (d j b e : ℕ) :
    MeasurePreserving (joinParams d j b e)
      ((chartMeasure (Fin (d+j) ⊕ Fin b)).prod (chartMeasure (Fin e)))
      (chartMeasure (JointIndex d j b e)) :=
  measurePreserving_sumPiEquivProdPi_symm (fun _ : JointIndex d j b e=>
    volume.restrict (Ioo (0:ℝ) 1))

theorem joinParams_inl {d j b e : ℕ} (t : JointChart d j b e) (i : Fin (d+j) ⊕ Fin b) :
    joinParams d j b e t (Sum.inl i)=t.1 i := rfl

theorem joinParams_inr {d j b e : ℕ} (t : JointChart d j b e) (i : Fin e) :
    joinParams d j b e t (Sum.inr i)=t.2 i := rfl

/-- Unit product simplex for all other rays, with their own ordered
variables, without freezing them at a chosen point. -/
def exteriorRegion {T : Type*} {e : ℕ} (arc : Fin e→T) : Set (Fin e→ℝ) :=
  unitChamber (fun i k=>i<k ∧ arc i=arc k)

theorem exteriorRegion_convex {T : Type*} {e : ℕ} (arc : Fin e→T) :
    Convex ℝ (exteriorRegion arc) := unitChamber_convex _

theorem exteriorRegion_measurable {T : Type*} {e : ℕ} (arc : Fin e→T) :
    MeasurableSet (exteriorRegion arc) :=
  AVCheck.ActualHorizontalTransport.unitChamber_measurable _

theorem exteriorRegion_sample {T : Type*} {e : ℕ} (arc : Fin e→T) :
    (fun i : Fin e=>orderedPoint i)∈exteriorRegion arc :=
  ⟨fun i=>orderedPoint_mem i,fun i k h=>orderedPoint_strict h.1⟩

def jointInterior {T : Type*} {d j b e : ℕ} {u : Fin (j+1)}
    (σ : Shuffle d j u) (arc : Fin e→T) : Set (JointChart d j b e) :=
  chamberInterior (b:=b) σ ×ˢ exteriorRegion arc

theorem jointInterior_convex {T : Type*} {d j b e : ℕ} {u : Fin (j+1)}
    (σ : Shuffle d j u) (arc : Fin e→T) :
    Convex ℝ (jointInterior (b:=b) σ arc) :=
  (chamberInterior_convex σ).prod (exteriorRegion_convex arc)

def jointSample {d j b e : ℕ} {u : Fin (j+1)} (σ : Shuffle d j u) :
    JointChart d j b e :=
  (chamberPoint σ,orderedPoint)

theorem jointSample_mem {T : Type*} {d j b e : ℕ} {u : Fin (j+1)}
    (σ : Shuffle d j u) (arc : Fin e→T) :
    jointSample σ∈jointInterior (b:=b) σ arc :=
  ⟨chamberPoint_mem σ,exteriorRegion_sample arc⟩

/-- A chamber phase is the actual branch ratio evaluated at one
joint interior sample, so it is independent of every exterior
integration variable as well as all adjacent variables. -/
def jointSamplePhase {J : Type*} [Fintype J] {d j b e : ℕ}
    (powers : J→ℝ) (ch : ChamberIndex d j) (L M : J→JointChart d j b e→ℂ) : ℂ :=
  branchPhase powers (fun k=>L k (jointSample ch.2)) (fun k=>M k (jointSample ch.2))

theorem jointSamplePhase_ne_zero {J : Type*} [Fintype J] {d j b e : ℕ}
    (powers : J→ℝ) (ch : ChamberIndex d j) (L M : J→JointChart d j b e→ℂ) :
    jointSamplePhase powers ch L M≠0 := branchPhase_ne_zero _ _ _

theorem joint_phase_constant {J T : Type*} [Fintype J] {d j b e : ℕ}
    (ch : ChamberIndex d j) (arc : Fin e→T)
    (powers : J→ℝ) (flip : J→Bool) (L M : J→JointChart d j b e→ℂ)
    (hL : ∀ k,ContinuousOn (L k) (jointInterior (b:=b) ch.2 arc))
    (hM : ∀ k,ContinuousOn (M k) (jointInterior (b:=b) ch.2 arc))
    (he : ∀ k t,t∈jointInterior (b:=b) ch.2 arc→Complex.exp (L k t)=
        (if flip k then -1 else 1)*Complex.exp (M k t))
    (t : JointChart d j b e) (ht : t∈jointInterior ch.2 arc) :
    branchPhase powers (fun k=>L k t) (fun k=>M k t)=jointSamplePhase powers ch L M :=
  branchPhase_const (jointInterior_convex ch.2 arc) powers flip L M hL hM he ht
    (jointSample_mem ch.2 arc)

theorem jointInterior_ae {T : Type*} {d j b e : ℕ} {u : Fin (j+1)}
    (σ : Shuffle d j u) (arc : Fin e→T) :
    ∀ᵐ t ∂((chartMeasure (Fin (d+j) ⊕ Fin b)).prod (chartMeasure (Fin e))).restrict
      (shuffleChamber (b:=b) σ ×ˢ exteriorRegion arc), t∈jointInterior σ arc := by
  have H := ae_chamberInterior (b:=b) σ
  have Hae := (ae_restrict_iff' (measurable_shuffleChamber (b:=b) σ)).mp H
  have Heq : chamberInterior (b:=b) σ =ᶠ[ae (chartMeasure (Fin (d+j) ⊕ Fin b))]
      shuffleChamber σ := by
    filter_upwards [Hae] with t ht
    exact propext ⟨fun h=>h.2,ht⟩
  have Hprod := Measure.set_prod_ae_eq Heq
    (Filter.EventuallyEq.rfl : exteriorRegion arc=ᶠ[ae (chartMeasure (Fin e))] exteriorRegion arc)
  filter_upwards [ae_restrict_of_ae Hprod,
    ae_restrict_mem ((measurable_shuffleChamber (b:=b) σ).prod (exteriorRegion_measurable arc))]
    with t ht hs
  exact (Iff.of_eq ht).mpr hs

/-- Joint endpoint majorant integrability follows from the actual
product of all one-variable factors via the literal coordinate
measure equivalence. -/
theorem joint_endpoint_majorant {d j b e : ℕ} (γ : JointIndex d j b e→ℝ)
    (hγ : ∀ i,0<γ i) :
    Integrable (fun t : JointChart d j b e=>∏ i,
      (joinParams d j b e t i*(1-joinParams d j b e t i))^min 0 (γ i-1))
      ((chartMeasure (Fin (d+j) ⊕ Fin b)).prod (chartMeasure (Fin e))) :=
  ((joinParams_preserves d j b e).integrable_comp_emb (joinParams d j b e).measurableEmbedding).mpr
    (chart_endpoint_majorant γ hγ)

end JointChart


section TrueJointLimit
open TypeAAV.ActualRadial

/-- Finite-epsilon surviving variables in the original traversal
coordinates, with the return parameter reflected. Unlike the
physical-coordinate zero extension, these unit cells have no
epsilon-dependent domain. -/
def adjacentCellPoints {d j b : ℕ} (p : ExchangeParams) (u : Fin (j+1))
    (t : Chart d j b) : Fin (d+j) ⊕ Fin b→ℂ :=
  Sum.elim (fun i=>
    if group d j u i=0 then ray 0 (p.x*t (Sum.inl i))
    else if group d j u i=1 then p.lower (t (Sum.inl i))
    else p.upper (1-t (Sum.inl i))) (fun i=>p.tail (t (Sum.inr i)))

/-- Tangent is the original traversal tangent, including its actual
negative real part on the reflected return pass. The reflection
preserves positive parameter measure and introduces no extra sign. -/
def adjacentCellTangents {d j b : ℕ} (p : ExchangeParams) (u : Fin (j+1))
    (t : Chart d j b) : Fin (d+j) ⊕ Fin b→ℂ :=
  Sum.elim (fun i=>
    if group d j u i=0 then ray 0 p.x
    else if group d j u i=1 then p.tangent .low (t (Sum.inl i))
    else p.tangent .up (1-t (Sum.inl i))) (fun i=>p.tangent .tail (t (Sum.inr i)))

def jointCellPoints {d j b e : ℕ} (p : ExchangeParams) (u : Fin (j+1))
    (m q : Fin e→ℝ) (t : JointChart d j b e) : JointIndex d j b e→ℂ :=
  Sum.elim (adjacentCellPoints p u t.1) (fun i=>ray (m i) (q i*t.2 i))

def jointCellTangents {d j b e : ℕ} (p : ExchangeParams) (u : Fin (j+1))
    (m q : Fin e→ℝ) (t : JointChart d j b e) : JointIndex d j b e→ℂ :=
  Sum.elim (adjacentCellTangents p u t.1) (fun i=>ray (m i) (q i))

def jointTargetPoints {d j b e : ℕ} (x R B : ℝ)
    (m q : Fin e→ℝ) (t : JointChart d j b e) : JointIndex d j b e→ℂ :=
  Sum.elim (physicalPoints (x:ℂ) (ray B R) t.1) (fun i=>ray (m i) (q i*t.2 i))

def jointLimitTangents {d j b e : ℕ} (x R B : ℝ) (u : Fin (j+1))
    (m q : Fin e→ℝ) : JointIndex d j b e→ℂ :=
  Sum.elim (rawTangent (d:=d) (b:=b) (x:ℂ) (ray B R) u) (fun i=>ray (m i) (q i))

def jointTargetTangents {d j b e : ℕ} (x R B : ℝ)
    (m q : Fin e→ℝ) : JointIndex d j b e→ℂ :=
  Sum.elim (targetTangent (d:=d) (j:=j) (b:=b) (x:ℂ) (ray B R)) (fun i=>ray (m i) (q i))

theorem adjacentCellPoints_limit {d j b : ℕ}
    (p : ℕ→ExchangeParams) (x R B : ℝ)
    (hx : ∀ n,(p n).x=x) (hR : ∀ n,(p n).R=R) (hB : ∀ n,(p n).b=B)
    (he : Tendsto (fun n=>(p n).eps) atTop (𝓝 0))
    (hr : Tendsto (fun n=>(p n).r) atTop (𝓝 0))
    (u : Fin (j+1)) (t : Chart d j b) (i : Fin (d+j) ⊕ Fin b) :
    Tendsto (fun n=>adjacentCellPoints (p n) u t i) atTop
      (𝓝 (physicalPoints (x:ℂ) (ray B R) t i)) := by
  cases i with
  | inl i =>
    by_cases h0 : group d j u i=0
    · simpa [adjacentCellPoints,physicalPoints,h0,hx,ray] using
        (tendsto_const_nhds (x:=((x:ℂ)*(t (Sum.inl i):ℂ))) (f:=(atTop : Filter ℕ)))
    · by_cases h1 : group d j u i=1
      · have H := ray_tendsto he.neg (tendsto_const_nhds (x:=x*t (Sum.inl i)))
        simpa [adjacentCellPoints,physicalPoints,h0,h1,hx,ExchangeParams.lower,ray] using H
      · have H : Tendsto (fun n=>LoopParams.coord x (p n).r (1-t (Sum.inl i))) atTop
          (𝓝 (x*t (Sum.inl i))) := by
          have G := (tendsto_const_nhds (x:=t (Sum.inl i)*x)).add
            ((tendsto_const_nhds (x:=1-t (Sum.inl i))).mul hr)
          simpa [LoopParams.coord,mul_comm] using G
        have G := ray_tendsto he H
        simpa [adjacentCellPoints,physicalPoints,h0,h1,hx,ExchangeParams.upper,ray] using G
  | inr i =>
    have H : Tendsto (fun n=>LoopParams.coord (p n).r R (t (Sum.inr i))) atTop
        (𝓝 (R*t (Sum.inr i))) := by
      have G := ((tendsto_const_nhds (x:=1-t (Sum.inr i))).mul hr).add
        (tendsto_const_nhds (x:=t (Sum.inr i)*R))
      simpa [LoopParams.coord,mul_comm] using G
    have G := ray_tendsto (tendsto_const_nhds (x:=B)) H
    have E : ray B (R*t (Sum.inr i))=ray B R*(t (Sum.inr i):ℂ) := by
      unfold ray; push_cast; ring
    simpa [adjacentCellPoints,physicalPoints,hB,hR,ExchangeParams.tail,E] using G

theorem adjacentCellTangents_limit {d j b : ℕ}
    (p : ℕ→ExchangeParams) (x R B : ℝ)
    (hx : ∀ n,(p n).x=x) (hR : ∀ n,(p n).R=R) (hB : ∀ n,(p n).b=B)
    (he : Tendsto (fun n=>(p n).eps) atTop (𝓝 0))
    (hr : Tendsto (fun n=>(p n).r) atTop (𝓝 0))
    (u : Fin (j+1)) (t : Chart d j b) (i : Fin (d+j) ⊕ Fin b) :
    Tendsto (fun n=>adjacentCellTangents (p n) u t i) atTop
      (𝓝 (rawTangent (d:=d) (b:=b) (x:ℂ) (ray B R) u i)) := by
  cases i with
  | inl i =>
    by_cases h0 : group d j u i=0
    · simpa [adjacentCellTangents,rawTangent,h0,hx,ray] using
        (tendsto_const_nhds (x:=(x:ℂ)) (f:=(atTop : Filter ℕ)))
    · by_cases h1 : group d j u i=1
      · have H := ray_tendsto he.neg (tendsto_const_nhds (x:=x))
        simpa [adjacentCellTangents,rawTangent,h0,h1,hx,ExchangeParams.tangent,ray] using H
      · have h2 : group d j u i=2 := by
          have hv := (group d j u i).isLt
          apply Fin.ext
          have H0 : (group d j u i).val≠0 := fun h=>h0 (Fin.ext h)
          have H1 : (group d j u i).val≠1 := fun h=>h1 (Fin.ext h)
          omega
        have H := ray_tendsto he (hr.sub (tendsto_const_nhds (x:=x)))
        simpa [adjacentCellTangents,rawTangent,h0,h1,h2,hx,ExchangeParams.tangent,ray] using H
  | inr i =>
    have H := ray_tendsto (tendsto_const_nhds (x:=B)) ((tendsto_const_nhds (x:=R)).sub hr)
    simpa [adjacentCellTangents,rawTangent,hR,hB,ExchangeParams.tangent] using H

theorem jointCellPoints_limit {d j b e : ℕ}
    (p : ℕ→ExchangeParams) (x R B : ℝ)
    (hx : ∀ n,(p n).x=x) (hR : ∀ n,(p n).R=R) (hB : ∀ n,(p n).b=B)
    (he : Tendsto (fun n=>(p n).eps) atTop (𝓝 0))
    (hr : Tendsto (fun n=>(p n).r) atTop (𝓝 0))
    (u : Fin (j+1)) (m q : Fin e→ℝ) (t : JointChart d j b e) (i : JointIndex d j b e) :
    Tendsto (fun n=>jointCellPoints (p n) u m q t i) atTop
      (𝓝 (jointTargetPoints x R B m q t i)) := by
  cases i with
  | inl i => exact adjacentCellPoints_limit p x R B hx hR hB he hr u t.1 i
  | inr i => exact tendsto_const_nhds

theorem jointCellTangents_limit {d j b e : ℕ}
    (p : ℕ→ExchangeParams) (x R B : ℝ)
    (hx : ∀ n,(p n).x=x) (hR : ∀ n,(p n).R=R) (hB : ∀ n,(p n).b=B)
    (he : Tendsto (fun n=>(p n).eps) atTop (𝓝 0))
    (hr : Tendsto (fun n=>(p n).r) atTop (𝓝 0))
    (u : Fin (j+1)) (m q : Fin e→ℝ) (t : JointChart d j b e) (i : JointIndex d j b e) :
    Tendsto (fun n=>jointCellTangents (p n) u m q t i) atTop
      (𝓝 (jointLimitTangents x R B u m q i)) := by
  cases i with
  | inl i => exact adjacentCellTangents_limit p x R B hx hR hB he hr u t.1 i
  | inr i => exact tendsto_const_nhds

theorem jointLimitTangents_product {d j b e : ℕ}
    (x R B : ℝ) (ch : ChamberIndex d j) (m q : Fin e→ℝ) :
    (∏ i,jointLimitTangents (d:=d) (b:=b) x R B ch.1 m q i)=
    orientation ch*∏ i,jointTargetTangents (d:=d) (j:=j) (b:=b) x R B m q i := by
  rw [Fintype.prod_sum_type (jointLimitTangents (d:=d) (b:=b) x R B ch.1 m q),
    Fintype.prod_sum_type (jointTargetTangents (d:=d) (j:=j) (b:=b) x R B m q)]
  simp only [jointLimitTangents,jointTargetTangents,Sum.elim_inl,Sum.elim_inr]
  rw [rawTangent_product (x:ℂ) (ray B R) ch]
  ring

/-- Actual symmetric joint kernel, including every exterior variable. -/
def jointCellKernel {d j b e : ℕ} {I J : Type*} [Fintype J] [DecidableEq I]
    (p : ExchangeParams) (u : Fin (j+1)) (m q : Fin e→ℝ) (powers : J→ℝ)
    (z : I→ℂ) (l : JointIndex d j b e→I) (logs : J→ℂ) (t : JointChart d j b e) : ℂ :=
  branchWeight powers logs*kernelAverage z (jointCellPoints p u m q t) l*
    ∏ i,jointCellTangents p u m q t i

def jointTargetKernel {d j b e : ℕ} {I J : Type*} [Fintype J] [DecidableEq I]
    (x R B : ℝ) (m q : Fin e→ℝ) (powers : J→ℝ)
    (z : I→ℂ) (l : JointIndex d j b e→I) (logs : J→ℂ) (t : JointChart d j b e) : ℂ :=
  branchWeight powers logs*kernelAverage z (jointTargetPoints x R B m q t) l*
    ∏ i,jointTargetTangents (d:=d) (j:=j) (b:=b) x R B m q i

theorem jointCellKernel_point_limit {d j b e : ℕ} {I J : Type*}
    [Fintype J] [DecidableEq I]
    (p : ℕ→ExchangeParams) (x R B : ℝ)
    (hx : ∀ n,(p n).x=x) (hR : ∀ n,(p n).R=R) (hB : ∀ n,(p n).b=B)
    (he : Tendsto (fun n=>(p n).eps) atTop (𝓝 0))
    (hr : Tendsto (fun n=>(p n).r) atTop (𝓝 0))
    (u : Fin (j+1)) (m q : Fin e→ℝ) (t : JointChart d j b e)
    (powers : J→ℝ) (z : I→ℂ) (l : JointIndex d j b e→I)
    (logs : ℕ→J→ℂ) (logs0 : J→ℂ)
    (hL : ∀ k,Tendsto (fun n=>logs n k) atTop (𝓝 (logs0 k)))
    (hxy : ∀ i k,jointTargetPoints x R B m q t i≠z k) :
    Tendsto (fun n=>jointCellKernel (p n) u m q powers z l (logs n) t) atTop
      (𝓝 (branchWeight powers logs0*kernelAverage z (jointTargetPoints x R B m q t) l*
        ∏ i,jointLimitTangents (d:=d) (b:=b) x R B u m q i)) :=
  actual_kernel_point_limit powers logs logs0 (fun _=>z) z
    (fun n=>jointCellPoints (p n) u m q t) (fun n=>jointCellTangents (p n) u m q t)
    (jointTargetPoints x R B m q t) (jointLimitTangents (d:=d) (b:=b) x R B u m q)
    l hL (fun _=>tendsto_const_nhds)
    (jointCellPoints_limit p x R B hx hR hB he hr u m q t) hxy
    (jointCellTangents_limit p x R B hx hR hB he hr u m q t)

/-- Actual limit on a full joint chamber equals one row-independent
phase and the signed orientation times the target joint kernel. -/
theorem jointCellKernel_chamber_limit {d j b e : ℕ} {I J T : Type*}
    [Fintype J] [DecidableEq I]
    (p : ℕ→ExchangeParams) (x R B : ℝ)
    (hx : ∀ n,(p n).x=x) (hR : ∀ n,(p n).R=R) (hB : ∀ n,(p n).b=B)
    (he : Tendsto (fun n=>(p n).eps) atTop (𝓝 0))
    (hr : Tendsto (fun n=>(p n).r) atTop (𝓝 0))
    (ch : ChamberIndex d j) (arc : Fin e→T)
    (m q : Fin e→ℝ) (t : JointChart d j b e) (ht : t∈jointInterior ch.2 arc)
    (powers : J→ℝ) (flip : J→Bool) (z : I→ℂ) (l : JointIndex d j b e→I)
    (logs : ℕ→J→ℂ) (L M : J→JointChart d j b e→ℂ)
    (hL : ∀ k,Tendsto (fun n=>logs n k) atTop (𝓝 (L k t)))
    (hxy : ∀ i k,jointTargetPoints x R B m q t i≠z k)
    (hLc : ∀ k,ContinuousOn (L k) (jointInterior ch.2 arc))
    (hMc : ∀ k,ContinuousOn (M k) (jointInterior ch.2 arc))
    (hlogs : ∀ k v,v∈jointInterior ch.2 arc→Complex.exp (L k v)=
      (if flip k then -1 else 1)*Complex.exp (M k v)) :
    Tendsto (fun n=>jointCellKernel (p n) ch.1 m q powers z l (logs n) t) atTop
      (𝓝 ((orientation ch*jointSamplePhase powers ch L M)*
        jointTargetKernel x R B m q powers z l (fun k=>M k t) (sortMapExt ch.2 t))) := by
  have H := jointCellKernel_point_limit p x R B hx hR hB he hr ch.1 m q t powers z l
    logs (fun k=>L k t) hL hxy
  rw [jointLimitTangents_product x R B ch m q,
    branchWeight_eq_phase_mul powers (fun k=>L k t) (fun k=>M k t),
    joint_phase_constant ch arc powers flip L M hLc hMc hlogs t ht] at H
  convert H using 2
  unfold jointTargetKernel jointTargetPoints
  have E : (sortMapExt ch.2 t).1=sortMap ch.2 t.1 := rfl
  have E2 : (sortMapExt ch.2 t).2=t.2 := rfl
  rw [E,E2,averagedKernel_full_relabel]
  ring

end TrueJointLimit


section FullDCT
open TypeAAV.ActualRadial

def jointMeasure (d j b e : ℕ) : Measure (JointChart d j b e) :=
  (chartMeasure (Fin (d+j) ⊕ Fin b)).prod (chartMeasure (Fin e))

/-- DCT on each real joint chamber, followed by the true
measure-preserving relabelling. All exterior parameters remain
integrated. -/
theorem joint_partial_exchange_limit {d j b e : ℕ} {T : Type*}
    (arc : Fin e→T) (F : ℕ→Fin (j+1)→JointChart d j b e→ℂ)
    (K : JointChart d j b e→ℂ) (phase : ChamberIndex d j→ℂ)
    (γ : JointIndex d j b e→ℝ) (hγ : ∀ i,0<γ i) (C : ℝ)
    (hint : ∀ n u,IntegrableOn (F n u)
      (rawRegion d j b u ×ˢ exteriorRegion arc) (jointMeasure d j b e))
    (hbound : ∀ n u (σ : Shuffle d j u),
      ∀ᵐ t ∂(jointMeasure d j b e).restrict (shuffleChamber (b:=b) σ ×ˢ exteriorRegion arc),
      ‖F n u t‖ ≤ C*∏ i,(joinParams d j b e t i*(1-joinParams d j b e t i))^min 0 (γ i-1))
    (hlim : ∀ u (σ : Shuffle d j u),
      ∀ᵐ t ∂(jointMeasure d j b e).restrict (shuffleChamber (b:=b) σ ×ˢ exteriorRegion arc),
      Tendsto (fun n=>F n u t) atTop
        (𝓝 ((orientation ⟨u,σ⟩*phase ⟨u,σ⟩)*K (sortMapExt σ t)))) :
    Tendsto (fun n=>∑ u,∫ t in rawRegion d j b u ×ˢ exteriorRegion arc,
      F n u t ∂jointMeasure d j b e) atTop
      (𝓝 (exchangeCoefficient phase *
        ∫ t in targetRegion d j b ×ˢ exteriorRegion arc,K t ∂jointMeasure d j b e)) := by
  let ν := chartMeasure (Fin e)
  letI : IsFiniteMeasure ν := by unfold ν chartMeasure; infer_instance
  have H (u : Fin (j+1)) (σ : Shuffle d j u) :
      Tendsto (fun n=>∫ t in shuffleChamber (b:=b) σ ×ˢ exteriorRegion arc,
        F n u t ∂jointMeasure d j b e) atTop
      (𝓝 ((orientation ⟨u,σ⟩*phase ⟨u,σ⟩)*
        ∫ t in targetRegion d j b ×ˢ exteriorRegion arc,K t ∂jointMeasure d j b e)) := by
    have Hsub := Set.prod_mono (chamber_subset_region (b:=b) σ) (Subset.rfl : exteriorRegion arc⊆exteriorRegion arc)
    have E := tendsto_integral_of_dominated_convergence
      (μ:=(jointMeasure d j b e).restrict (shuffleChamber (b:=b) σ ×ˢ exteriorRegion arc))
      (f:=fun t=>(orientation ⟨u,σ⟩*phase ⟨u,σ⟩)*K (sortMapExt σ t))
      (fun t=>C*∏ i,(joinParams d j b e t i*(1-joinParams d j b e t i))^min 0 (γ i-1))
      (fun n=>((hint n u).mono_set Hsub).aestronglyMeasurable)
      (((joint_endpoint_majorant γ hγ).mono_measure Measure.restrict_le_self).const_mul C)
      (fun n=>hbound n u σ) (hlim u σ)
    rw [integral_const_mul] at E
    have R := integral_exterior_relabel (b:=b) ν σ (exteriorRegion arc)
      (exteriorRegion_measurable arc) K
    change (∫ t in shuffleChamber (b:=b) σ ×ˢ exteriorRegion arc,
        K (sortMapExt σ t) ∂jointMeasure d j b e) =
      ∫ t in targetRegion d j b ×ˢ exteriorRegion arc,K t ∂jointMeasure d j b e at R
    rw [R] at E
    exact E
  have G := tendsto_finset_sum Finset.univ (fun u _ =>
    tendsto_finset_sum Finset.univ (fun σ _=>H u σ))
  have Hpart (n : ℕ) (u : Fin (j+1)) :
      (∫ t in rawRegion d j b u ×ˢ exteriorRegion arc,F n u t ∂jointMeasure d j b e) =
      ∑ σ : Shuffle d j u,∫ t in shuffleChamber (b:=b) σ ×ˢ exteriorRegion arc,
        F n u t ∂jointMeasure d j b e :=
    integral_exterior_partition ν u (exteriorRegion arc) (exteriorRegion_measurable arc) _ (hint n u)
  simp_rw [← Hpart] at G
  rw [← Fintype.sum_sigma',← Finset.sum_mul,← exchangeCoefficient] at G
  exact G

/-- Concrete full-kernel joint limit, including actual exterior ray
points and tangents, branch phases from all factor logs, and the
canonical target factor relabelling. -/
theorem actual_joint_partial_exchange_limit {d j b e : ℕ} {I J T : Type*}
    [Fintype J] [DecidableEq I]
    (p : ℕ→ExchangeParams) (x R B : ℝ)
    (hx : ∀ n,(p n).x=x) (hR : ∀ n,(p n).R=R) (hB : ∀ n,(p n).b=B)
    (he : Tendsto (fun n=>(p n).eps) atTop (𝓝 0))
    (hr : Tendsto (fun n=>(p n).r) atTop (𝓝 0))
    (arc : Fin e→T) (m q : Fin e→ℝ)
    (powers : J→ℝ) (z : I→ℂ) (l : JointIndex d j b e→I)
    (logs : ℕ→Fin (j+1)→JointChart d j b e→J→ℂ)
    (L M : ChamberIndex d j→J→JointChart d j b e→ℂ)
    (targetLogs : JointChart d j b e→J→ℂ)
    (flip : ChamberIndex d j→J→Bool) (reindex : ChamberIndex d j→Equiv.Perm J)
    (hreindex : ∀ ch k,powers (reindex ch k)=powers k)
    (hxy : ∀ (ch : ChamberIndex d j) (t : JointChart d j b e),t∈jointInterior ch.2 arc →
      ∀ i k,jointTargetPoints x R B m q t i≠z k)
    (hL : ∀ ch t,t∈jointInterior ch.2 arc →
      ∀ k,Tendsto (fun n=>logs n ch.1 t k) atTop (𝓝 (L ch k t)))
    (hLc : ∀ ch k,ContinuousOn (L ch k) (jointInterior ch.2 arc))
    (hMc : ∀ ch k,ContinuousOn (M ch k) (jointInterior ch.2 arc))
    (hexp : ∀ ch k t,t∈jointInterior ch.2 arc →
      Complex.exp (L ch k t)=(if flip ch k then -1 else 1)*Complex.exp (M ch k t))
    (hM : ∀ ch k t,M ch k t=targetLogs (sortMapExt ch.2 t) (reindex ch k))
    (γ : JointIndex d j b e→ℝ) (hγ : ∀ i,0<γ i) (C : ℝ)
    (hint : ∀ n u,IntegrableOn (fun t=>jointCellKernel (p n) u m q powers z l (logs n u t) t)
      (rawRegion d j b u ×ˢ exteriorRegion arc) (jointMeasure d j b e))
    (hbound : ∀ n u (σ : Shuffle d j u),
      ∀ᵐ t ∂(jointMeasure d j b e).restrict (shuffleChamber (b:=b) σ ×ˢ exteriorRegion arc),
      ‖jointCellKernel (p n) u m q powers z l (logs n u t) t‖ ≤
        C*∏ i,(joinParams d j b e t i*(1-joinParams d j b e t i))^min 0 (γ i-1)) :
    Tendsto (fun n=>∑ u,∫ t in rawRegion d j b u ×ˢ exteriorRegion arc,
      jointCellKernel (p n) u m q powers z l (logs n u t) t ∂jointMeasure d j b e)
      atTop (𝓝 (exchangeCoefficient (fun ch=>jointSamplePhase powers ch (L ch) (M ch))*
        ∫ t in targetRegion d j b ×ˢ exteriorRegion arc,
          jointTargetKernel x R B m q powers z l (targetLogs t) t ∂jointMeasure d j b e)) := by
  apply joint_partial_exchange_limit arc _ _ _ γ hγ C hint hbound
  intro u σ
  filter_upwards [jointInterior_ae σ arc] with t ht
  let ch : ChamberIndex d j := ⟨u,σ⟩
  have H := jointCellKernel_chamber_limit p x R B hx hR hB he hr ch arc m q t ht
    powers (flip ch) z l (fun n=>logs n u t) (L ch) (M ch)
    (hL ch t ht) (hxy ch t ht) (hLc ch) (hMc ch) (hexp ch)
  have Hlogs : (fun k=>M ch k t)=targetLogs (sortMapExt ch.2 t) ∘ reindex ch := by
    funext k
    exact hM ch k t
  unfold jointTargetKernel at H
  rw [Hlogs,branchWeight_relabel _ _ _ (hreindex ch)] at H
  exact H

end FullDCT


section ReflectionRelabel

/-- Unit-interval reflection preserves the actual parameter length
measure. It is used only for the backward traversal parameters,
whose complex tangents retain their original sign. -/
def unitReflect : ℝ ≃ᵐ ℝ :=
  (MeasurableEquiv.neg ℝ).trans (MeasurableEquiv.addRight 1)

theorem unitReflect_apply (t : ℝ) : unitReflect t=1-t := by
  change -t+1=1-t
  ring

theorem unitReflect_preimage :
    unitReflect ⁻¹' Ioo (0:ℝ) 1=Ioo 0 1 := by
  ext t
  simp only [Set.mem_preimage,unitReflect_apply,Set.mem_Ioo]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem unitReflect_preserves :
    MeasurePreserving unitReflect (volume.restrict (Ioo (0:ℝ) 1))
      (volume.restrict (Ioo (0:ℝ) 1)) := by
  have Hneg : MeasurePreserving (fun t : ℝ=>-t) volume volume :=
    ⟨measurable_neg,by simpa using (Real.map_volume_mul_left (a:=(-1:ℝ)) (by norm_num))⟩
  have H : MeasurePreserving unitReflect (volume : Measure ℝ) volume :=
    (measurePreserving_add_right volume (1:ℝ)).comp Hneg
  have G := H.restrict_preimage (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))
  rwa [unitReflect_preimage] at G

def jointReverse {d j b e : ℕ} (u : Fin (j+1)) : JointIndex d j b e→Prop
  | Sum.inl (Sum.inl i) => group d j u i=2
  | _ => False

instance {d j b e : ℕ} (u : Fin (j+1)) : DecidablePred (jointReverse (d:=d) (b:=b) (e:=e) u) :=
  fun _=>Classical.propDecidable _

def reflectJoint {d j b e : ℕ} (u : Fin (j+1)) :
    (JointIndex d j b e→ℝ) ≃ᵐ (JointIndex d j b e→ℝ) := by
  classical
  exact MeasurableEquiv.piCongrRight
    (fun i=>if jointReverse u i then unitReflect else MeasurableEquiv.refl ℝ)

theorem reflectJoint_apply {d j b e : ℕ} (u : Fin (j+1))
    (t : JointIndex d j b e→ℝ) (i : JointIndex d j b e) :
    reflectJoint u t i=(if jointReverse u i then 1-t i else t i) := by
  classical
  unfold reflectJoint
  by_cases h : jointReverse u i
  · simp [MeasurableEquiv.piCongrRight,h,unitReflect_apply]
  · simp [MeasurableEquiv.piCongrRight,h]

theorem reflectJoint_preserves {d j b e : ℕ} (u : Fin (j+1)) :
    MeasurePreserving (reflectJoint (d:=d) (b:=b) (e:=e) u)
      (chartMeasure (JointIndex d j b e)) (chartMeasure (JointIndex d j b e)) := by
  classical
  apply measurePreserving_pi
  intro i
  by_cases h : jointReverse u i
  · simpa [h] using unitReflect_preserves
  · simpa [h] using MeasurePreserving.id (volume.restrict (Ioo (0:ℝ) 1))

/-- Arbitrary literal slot bijection followed by reflection exactly
of return variables and the split into adjacent/exterior coordinates. -/
def cellToJoint {n d j b e : ℕ} (ξ : Fin n≃JointIndex d j b e)
    (u : Fin (j+1)) : (Fin n→ℝ) ≃ᵐ JointChart d j b e :=
  (MeasurableEquiv.piCongrLeft (fun _=>ℝ) ξ).trans
    ((reflectJoint u).trans (joinParams d j b e).symm)

theorem chartMeasure_fin (n : ℕ) : chartMeasure (Fin n)=cubeMeasure n := rfl

theorem cellToJoint_preserves {n d j b e : ℕ} (ξ : Fin n≃JointIndex d j b e)
    (u : Fin (j+1)) : MeasurePreserving (cellToJoint ξ u) (cubeMeasure n)
      (jointMeasure d j b e) := by
  exact ((joinParams_preserves d j b e).symm).comp
    ((reflectJoint_preserves u).comp (measurePreserving_piCongrLeft
      (fun _ : JointIndex d j b e=>volume.restrict (Ioo (0:ℝ) 1)) ξ))

theorem cellToJoint_apply {n d j b e : ℕ} (ξ : Fin n≃JointIndex d j b e)
    (u : Fin (j+1)) (t : Fin n→ℝ) (i : Fin n) :
    joinParams d j b e (cellToJoint ξ u t) (ξ i) =
      (if jointReverse u (ξ i) then 1-t i else t i) := by
  classical
  have H := MeasurableEquiv.piCongrLeft_apply_apply ξ (β:=fun _=>ℝ) t i
  simp only [cellToJoint,MeasurableEquiv.trans_apply,MeasurableEquiv.apply_symm_apply]
  rw [reflectJoint_apply,H]

/-- Which actual final-stage contour piece a split variable belongs
to. The unchanged exterior arcs are untouched. -/
def jointSlot {d j b e : ℕ} (u : Fin (j+1)) (arc : Fin e→E) :
    JointIndex d j b e→Slot E
  | Sum.inl (Sum.inl i) => if group d j u i=0 then Sum.inr none
      else if group d j u i=1 then Sum.inl .low else Sum.inl .up
  | Sum.inl (Sum.inr _) => Sum.inl .tail
  | Sum.inr i => Sum.inr (some (arc i))

def jointBefore {d j b e : ℕ} (u : Fin (j+1)) (arc : Fin e→E) :
    JointIndex d j b e→JointIndex d j b e→Prop
  | Sum.inl (Sum.inl i), Sum.inl (Sum.inl k) => i<k ∧ group d j u i=group d j u k
  | Sum.inl (Sum.inr i), Sum.inl (Sum.inr k) => i<k
  | Sum.inr i,Sum.inr k => i<k ∧ arc i=arc k
  | _,_ => False

theorem jointBefore_reverse_same {d j b e : ℕ} (u : Fin (j+1)) (arc : Fin e→E)
    {i k : JointIndex d j b e} (h : jointBefore u arc i k) :
    jointReverse u i ↔ jointReverse u k := by
  cases i with
  | inl i =>
    cases i with
    | inl i =>
      cases k with
      | inl k =>
        cases k with
        | inl k => exact congrArg (fun g : Fin 3=>g=2) h.2 |>.to_iff
        | inr k => exact h.elim
      | inr k => exact h.elim
    | inr i =>
      cases k with
      | inl k => cases k <;> first | exact h.elim | rfl
      | inr k => exact h.elim
  | inr i =>
    cases k with
    | inl k => cases k <;> exact h.elim
    | inr k => rfl

theorem jointRaw_order_iff {d j b e : ℕ} (u : Fin (j+1)) (arc : Fin e→E)
    (t : JointChart d j b e) :
    t∈rawRegion d j b u ×ˢ exteriorRegion arc ↔
    (∀ i : Fin e,t.2 i∈Ioo (0:ℝ) 1) ∧
      ∀ i k,jointBefore u arc i k→joinParams d j b e t i<joinParams d j b e t k := by
  constructor
  · intro H
    refine ⟨H.2.1,?_⟩
    intro i k hik
    cases i with
    | inl i =>
      cases i with
      | inl i =>
        cases k with
        | inl k =>
          cases k with
          | inl k => exact H.1.1 i k hik.1 hik.2
          | inr k => exact hik.elim
        | inr k => exact hik.elim
      | inr i =>
        cases k with
        | inl k =>
          cases k with
          | inl k => exact hik.elim
          | inr k => exact H.1.2 hik
        | inr k => exact hik.elim
    | inr i =>
      cases k with
      | inl k => cases k <;> exact hik.elim
      | inr k => exact H.2.2 i k hik
  · rintro ⟨hunit,H⟩
    refine ⟨⟨?_,?_⟩,hunit,?_⟩
    · intro i k hik hg
      exact H (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl k)) ⟨hik,hg⟩
    · intro i k hik
      exact H (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr k)) hik
    · intro i k hik
      exact H (Sum.inr i) (Sum.inr k) hik

/-- The concrete finite order compatibility of the original cell.
The map ξ puts the original A variables, outward/return variables
and tail variables in their new labels. Return ordering is reversed
and all straight exterior groups preserve order. -/
def cellOrderCompatibility {n d j b e : ℕ}
    (slots : Fin n→Slot E) (ξ : Fin n≃JointIndex d j b e)
    (u : Fin (j+1)) (arc : Fin e→E) : Prop :=
  (∀ i,slots i=jointSlot u arc (ξ i)) ∧
  ∀ i k : JointIndex d j b e,
    mixedCellOrder slots (ξ.symm i) (ξ.symm k) ↔
      if jointReverse u i then jointBefore u arc k i else jointBefore u arc i k

/-- The actual coordinate transform, whenever the finite source-index
order compatibility holds, takes the full unit local cell to the
raw joint region with its return orientation reversed. -/
theorem cellToJoint_order {n d j b e : ℕ}
    (slots : Fin n→Slot E) (ξ : Fin n≃JointIndex d j b e)
    (u : Fin (j+1)) (arc : Fin e→E)
    (hcompat : cellOrderCompatibility slots ξ u arc)
    (t : Fin n→ℝ) (ht : ∀ i,t i∈Ioo (0:ℝ) 1) :
    t∈unitChamber (mixedCellOrder slots) ↔
      cellToJoint ξ u t∈rawRegion d j b u ×ˢ exteriorRegion arc := by
  classical
  have Happ (i : JointIndex d j b e) :
      joinParams d j b e (cellToJoint ξ u t) i =
        (if jointReverse u i then 1-t (ξ.symm i) else t (ξ.symm i)) := by
    simpa using cellToJoint_apply ξ u t (ξ.symm i)
  have Hext : ∀ i : Fin e,(cellToJoint ξ u t).2 i∈Ioo (0:ℝ) 1 := by
    intro i
    have H := Happ (Sum.inr i)
    change (cellToJoint ξ u t).2 i=_ at H
    simp [jointReverse] at H
    rw [H]
    exact ht _
  rw [jointRaw_order_iff]
  constructor
  · intro H
    refine ⟨Hext,?_⟩
    intro i k hik
    have Hsame := jointBefore_reverse_same u arc hik
    rw [Happ,Happ]
    by_cases hi : jointReverse u i
    · have hk := Hsame.mp hi
      have HP := (hcompat.2 k i).mpr (by simp [hk,hik])
      have E := H.2 _ _ HP
      simp only [hi,hk,if_true]
      linarith
    · have hk : ¬jointReverse u k := fun h=>hi (Hsame.mpr h)
      have HP := (hcompat.2 i k).mpr (by simp [hi,hik])
      simpa [hi,hk] using H.2 _ _ HP
  · rintro ⟨_,H⟩
    refine ⟨ht,?_⟩
    intro i k hik
    have HP := (hcompat.2 (ξ i) (ξ k)).mp (by simpa using hik)
    by_cases hi : jointReverse u (ξ i)
    · have Hbefore : jointBefore u arc (ξ k) (ξ i) := by simpa [hi] using HP
      have hk := (jointBefore_reverse_same u arc Hbefore).mpr hi
      have E := H _ _ Hbefore
      rw [cellToJoint_apply,cellToJoint_apply,if_pos hk,if_pos hi] at E
      linarith
    · have Hbefore : jointBefore u arc (ξ i) (ξ k) := by simpa [hi] using HP
      have hk : ¬jointReverse u (ξ k) := fun h=>hi ((jointBefore_reverse_same u arc Hbefore).mpr h)
      have E := H _ _ Hbefore
      rwa [cellToJoint_apply,cellToJoint_apply,if_neg hi,if_neg hk] at E

end ReflectionRelabel


section CellKernelIdentification
open TypeAAV.ActualRadial AVCheck.ActualHorizontalTransport

variable {p : ExchangeParams} {E : Type*} [Fintype E] [DecidableEq E]
variable (S : p.GrowthStage E) (hfinal : S.τ=1)
include hfinal

theorem finalStage_path (j : Piece) (t : ℝ) : S.path j t=p.piece j t := by
  simp [ExchangeParams.GrowthStage.path,scale,hfinal]

theorem finalStage_tangent (j : Piece) (t : ℝ) :
    S.tangent j t=p.tangent j t := by
  simp [ExchangeParams.GrowthStage.tangent,scale,hfinal]

/-- Actual transformed source cell positions equal the literal
final-stage piece positions. The return reflection is used once. -/
theorem cellToJoint_points {n d j b e : ℕ} (slots : Fin n→Slot E)
    (ξ : Fin n≃JointIndex d j b e) (u : Fin (j+1)) (arc : Fin e→E)
    (hc : cellOrderCompatibility slots ξ u arc) (t : Fin n→ℝ)
    (i : JointIndex d j b e) :
    jointCellPoints p u (S.slope ∘ arc) (S.length ∘ arc) (cellToJoint ξ u t) i =
      S.slotPath (slots (ξ.symm i)) (t (ξ.symm i)) := by
  classical
  have H : slots (ξ.symm i)=jointSlot u arc i := by simpa using hc.1 (ξ.symm i)
  have P : joinParams d j b e (cellToJoint ξ u t) i =
      if jointReverse u i then 1-t (ξ.symm i) else t (ξ.symm i) := by
    simpa using cellToJoint_apply ξ u t (ξ.symm i)
  rw [H]
  cases i with
  | inl i =>
    cases i with
    | inl i =>
      change (cellToJoint ξ u t).1 (Sum.inl i)=_ at P
      by_cases h0 : group d j u i=0
      · simp [jointCellPoints,adjacentCellPoints,jointSlot,h0,jointReverse,slotPath,
          straightSlope,straightLength,h0] at P ⊢
        rw [P]
      · by_cases h1 : group d j u i=1
        · simp [jointCellPoints,adjacentCellPoints,jointSlot,h0,h1,jointReverse,slotPath,
            finalStage_path S hfinal,ExchangeParams.piece] at P ⊢
          rw [P]
        · have h2 : group d j u i=2 := by
            have H0 : (group d j u i).val≠0 := fun h=>h0 (Fin.ext h)
            have H1 : (group d j u i).val≠1 := fun h=>h1 (Fin.ext h)
            have H2 := (group d j u i).isLt
            apply Fin.ext
            omega
          simp [jointCellPoints,adjacentCellPoints,jointSlot,h0,h1,h2,jointReverse,slotPath,
            finalStage_path S hfinal,ExchangeParams.piece] at P ⊢
          rw [P]
          congr 1
          ring
    | inr i =>
      change (cellToJoint ξ u t).1 (Sum.inr i)=_ at P
      simp [jointCellPoints,adjacentCellPoints,jointSlot,jointReverse,slotPath,
        finalStage_path S hfinal,ExchangeParams.piece] at P ⊢
      rw [P]
  | inr i =>
    change (cellToJoint ξ u t).2 i=_ at P
    simp [jointCellPoints,jointSlot,jointReverse,slotPath,straightSlope,straightLength] at P ⊢
    rw [P]

/-- The actual tangents coincide as well: the original return tangent
has not been replaced by a positive derivative. -/
theorem cellToJoint_tangents {n d j b e : ℕ} (slots : Fin n→Slot E)
    (ξ : Fin n≃JointIndex d j b e) (u : Fin (j+1)) (arc : Fin e→E)
    (hc : cellOrderCompatibility slots ξ u arc) (t : Fin n→ℝ)
    (i : JointIndex d j b e) :
    jointCellTangents p u (S.slope ∘ arc) (S.length ∘ arc) (cellToJoint ξ u t) i =
      S.slotTangent (slots (ξ.symm i)) (t (ξ.symm i)) := by
  classical
  have H : slots (ξ.symm i)=jointSlot u arc i := by simpa using hc.1 (ξ.symm i)
  rw [H]
  cases i with
  | inl i =>
    cases i with
    | inl i =>
      by_cases h0 : group d j u i=0
      · simp [jointCellTangents,adjacentCellTangents,jointSlot,h0,slotTangent,straightSlope,straightLength]
      · by_cases h1 : group d j u i=1
        · simp [jointCellTangents,adjacentCellTangents,jointSlot,h0,h1,slotTangent,
            finalStage_tangent S hfinal,ExchangeParams.tangent]
        · simp [jointCellTangents,adjacentCellTangents,jointSlot,h0,h1,slotTangent,
            finalStage_tangent S hfinal,ExchangeParams.tangent]
    | inr i =>
      simp [jointCellTangents,adjacentCellTangents,jointSlot,slotTangent,
        finalStage_tangent S hfinal,ExchangeParams.tangent]
  | inr i =>
    simp [jointCellTangents,jointSlot,slotTangent,straightSlope,straightLength]

omit hfinal

/-- Reindexing of the complete symmetric rational average by an
arbitrary equivalence of the actual variable-label sets. -/
theorem kernelAverage_equiv {A A' I : Type*} [Fintype A] [Fintype A']
    [DecidableEq A] [DecidableEq A'] [DecidableEq I]
    (ξ : A≃A') (x : I→ℂ) (y : A'→ℂ) (l : A'→I) :
    kernelAverage x (y ∘ ξ) (l ∘ ξ)=kernelAverage x y l := by
  unfold kernelAverage kernelSum
  have hc := Fintype.card_congr ξ.permCongr
  rw [hc]
  congr 1
  apply Fintype.sum_equiv ξ.permCongr
  intro σ
  unfold permKernel kernel
  apply Fintype.prod_equiv ξ
  intro i
  simp [Equiv.permCongr,Function.comp_def]

/-- Literal joint transported product of all puncture and pair logs;
pair labels are carried by the same actual slot equivalence. -/
def cellPairs {n d j b e : ℕ} (ξ : Fin n≃JointIndex d j b e)
    (pairs : Finset (Fin n×Fin n)) : Finset (JointIndex d j b e×JointIndex d j b e) :=
  pairs.map (Equiv.prodCongr ξ ξ).toEmbedding

theorem cellPairs_mem {n d j b e : ℕ} (ξ : Fin n≃JointIndex d j b e)
    (pairs : Finset (Fin n×Fin n)) (i k : JointIndex d j b e) :
    (i,k)∈cellPairs ξ pairs ↔ (ξ.symm i,ξ.symm k)∈pairs := by
  unfold cellPairs
  rw [Finset.mem_map]
  constructor
  · rintro ⟨p,hp,h⟩
    have E := congrArg (Equiv.prodCongr ξ ξ).symm h
    have E' : p=(ξ.symm i,ξ.symm k) := by
      rcases p with ⟨a,b⟩
      simpa [Equiv.prodCongr,Prod.map] using E
    exact E' ▸ hp
  · intro h
    exact ⟨(ξ.symm i,ξ.symm k),h,by simp⟩

theorem branchWeight_cellPairs {n d j b e : ℕ} {I : Type*}
    [Fintype I]
    (ξ : Fin n≃JointIndex d j b e) (pairs : Finset (Fin n×Fin n)) (c : ℝ)
    (L : Fin n→I→ℂ) (LP : Fin n×Fin n→ℂ) :
    branchWeight (actualFactorPowers (I:=I) (cellPairs ξ pairs) c)
      (actualFactorLogs (cellPairs ξ pairs) (fun i k=>L (ξ.symm i) k)
        (fun p=>LP (ξ.symm p.1,ξ.symm p.2))) =
    Complex.exp ((c:ℂ)*periodLogSum L pairs LP) := by
  classical
  unfold branchWeight actualFactorPowers actualFactorLogs periodLogSum
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp only [Sum.elim_inl,Sum.elim_inr]
  rw [Finset.univ_eq_attach (cellPairs ξ pairs),
    Finset.prod_attach (cellPairs ξ pairs) (fun p=>Complex.exp (((2*c:ℝ):ℂ)*LP (ξ.symm p.1,ξ.symm p.2)))]
  rw [cellPairs,Finset.prod_map]
  simp only [Equiv.coe_toEmbedding,Equiv.prodCongr_apply,Equiv.symm_apply_apply]
  have HE : (∏ i : JointIndex d j b e,∏ k,Complex.exp ((c:ℂ)*L (ξ.symm i) k)) =
      ∏ i : Fin n,∏ k,Complex.exp ((c:ℂ)*L i k) := by
    apply Fintype.prod_equiv ξ.symm
    intro i
    rfl
  rw [HE,mul_add,Complex.exp_add]
  have Ep : (∏ p∈pairs, Complex.exp (((2*c:ℝ):ℂ)*LP (ξ.symm (Prod.map ξ ξ p).1,ξ.symm (Prod.map ξ ξ p).2))) =
      ∏ p∈pairs,Complex.exp (((2*c:ℝ):ℂ)*LP p) := by
    apply Finset.prod_congr rfl
    rintro ⟨i,k⟩ _
    simp [Prod.map]
  rw [Ep]
  simp_rw [← Complex.exp_sum]
  congr 1 <;> congr 1 <;> simp only [← Finset.mul_sum,Complex.ofReal_mul,Complex.ofReal_ofNat] <;> ring

end CellKernelIdentification


section LiteralJointIntegral
open TypeAAV.ActualRadial AVCheck.ActualHorizontalTransport

theorem chart_measure_ae_unit {A : Type*} [Fintype A] :
    ∀ᵐ t ∂chartMeasure A, ∀ i,t i∈Ioo (0:ℝ) 1 := by
  let S : Set (A→ℝ) := Set.univ.pi (fun _=>Ioo (0:ℝ) 1)
  have HS : MeasurableSet S := MeasurableSet.univ_pi (fun _=>measurableSet_Ioo)
  have H : ∀ᵐ t ∂chartMeasure A,t∈S := by
    rw [chartMeasure,← Measure.restrict_pi_pi (fun _ : A=>volume)]
    exact ae_restrict_mem HS
  exact H.mono (fun _ h i=>h i (Set.mem_univ _))

variable {p : ExchangeParams} {E : Type*} [Fintype E] [DecidableEq E]
variable (S : p.GrowthStage E) (hfinal : S.τ=1)
include hfinal

/-- The literal local branch sheet pulled back by the actual joint
coordinate equivalence. -/
def pulledJointLogs {n d j b e : ℕ}
    (labels : Fin n→ArcLabel E) (k : cellOf S labels)
    (ξ : Fin n≃JointIndex d j b e) (u : Fin (j+1))
    (pairs : Finset (Fin n×Fin n))
    (L : (Fin n→ℝ)→Fin n→StagePuncture E→ℂ)
    (LP : (Fin n→ℝ)→(Fin n×Fin n)→ℂ)
    (t : JointChart d j b e) :
    PeriodFactors (I:=StagePuncture E) (cellPairs ξ pairs)→ℂ :=
  actualFactorLogs (cellPairs ξ pairs)
    (fun i k' => L (cellTranslate k ((cellToJoint ξ u).symm t)) (ξ.symm i) k')
    (fun ij=>LP (cellTranslate k ((cellToJoint ξ u).symm t)) (ξ.symm ij.1,ξ.symm ij.2))

/-- Literal local global-weighted integrand averaged over its actual
row permutations equals the full joint kernel after the proven
coordinate change. -/
theorem localAveragedKernel_eq_joint {n d j b e : ℕ}
    (labels : Fin n→ArcLabel E) (k : cellOf S labels)
    (ξ : Fin n≃JointIndex d j b e) (u : Fin (j+1)) (arc : Fin e→E)
    (hc : cellOrderCompatibility (slotOf S labels k) ξ u arc)
    (label : Fin n→StagePuncture E)
    (pairs : Finset (Fin n×Fin n))
    (L : (Fin n→ℝ)→Fin n→StagePuncture E→ℂ)
    (LP : (Fin n→ℝ)→(Fin n×Fin n)→ℂ) (c : ℝ)
    (t : Fin n→ℝ) (ht : ∀ i,t i∈Ioo (0:ℝ) 1) :
    ((n.factorial:ℂ)⁻¹)*∑ π : Equiv.Perm (Fin n),
      globalWeightedKernel S labels (label ∘ π) pairs L LP (c:ℂ) (cellTranslate k t) =
    jointCellKernel p u (S.slope ∘ arc) (S.length ∘ arc)
      (actualFactorPowers (I:=StagePuncture E) (cellPairs ξ pairs) c) S.puncture
      (label ∘ ξ.symm) (pulledJointLogs S labels k ξ u pairs L LP (cellToJoint ξ u t))
      (cellToJoint ξ u t) := by
  classical
  let T := cellTranslate k t
  let y := fun i => S.slotPath (slotOf S labels k i) (t i)
  let tang := fun i => S.slotTangent (slotOf S labels k i) (t i)
  let W := Complex.exp ((c:ℂ)*periodLogSum (L T) pairs (LP T))
  have HD : globalPunctureDistance S labels T = fun i j=>y i-S.puncture j := by
    funext i j
    unfold globalPunctureDistance T y
    rw [arcPath_at_cellTranslate S labels k t i (ht i)]
  have HT : (∏ i,arcTangent S (labels i) (T i))=∏ i,tang i := by
    apply Finset.prod_congr rfl
    intro i _
    exact arcTangent_at_cellTranslate S labels k t i (ht i)
  have HE (π : Equiv.Perm (Fin n)) :
      globalWeightedKernel S labels (label ∘ π) pairs L LP (c:ℂ) T =
        (∏ i,tang i)*permKernel S.puncture y label π*W := by
    unfold globalWeightedKernel weightedExp
    rw [HT,HD]
    rfl
  change ((n.factorial:ℂ)⁻¹)*∑ π : Equiv.Perm (Fin n),globalWeightedKernel S labels (label ∘ π) pairs L LP (c:ℂ) T=_
  simp_rw [HE]
  rw [← Finset.sum_mul,← Finset.mul_sum]
  have Hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℂ)=(n.factorial:ℂ) := by
    rw [Fintype.card_perm,Fintype.card_fin]
  have Havg : ((n.factorial:ℂ)⁻¹)*(((∏ i,tang i)*(∑ π : Equiv.Perm (Fin n),
      permKernel S.puncture y label π))*W) =
      W*kernelAverage S.puncture y label*(∏ i,tang i) := by
    unfold kernelAverage kernelSum
    rw [Hcard,div_eq_mul_inv]
    ring
  rw [Havg]
  unfold jointCellKernel pulledJointLogs
  rw [MeasurableEquiv.symm_apply_apply,branchWeight_cellPairs ξ pairs c (L T) (LP T)]
  have Hy : jointCellPoints p u (S.slope ∘ arc) (S.length ∘ arc) (cellToJoint ξ u t) ∘ ξ=y := by
    funext i
    have H := cellToJoint_points S hfinal (slotOf S labels k) ξ u arc hc t (ξ i)
    simpa [Function.comp_def,y] using H
  have Ht : (∏ i,jointCellTangents p u (S.slope ∘ arc) (S.length ∘ arc) (cellToJoint ξ u t) i)=
      ∏ i,tang i := by
    apply Fintype.prod_equiv ξ.symm
    intro i
    exact cellToJoint_tangents S hfinal (slotOf S labels k) ξ u arc hc t i
  have Hk := kernelAverage_equiv ξ S.puncture
    (jointCellPoints p u (S.slope ∘ arc) (S.length ∘ arc) (cellToJoint ξ u t)) (label ∘ ξ.symm)
  rw [Hy,show (label ∘ ξ.symm) ∘ ξ=label by funext i; simp] at Hk
  change W*kernelAverage S.puncture y label*(∏ i,tang i)=_
  rw [← Hk,Ht]

/-- Exact equality of the literal surviving cell integral and the
full joint chart integral, with actual pulled-back logarithms. -/
theorem localAveragedCellIntegral_eq_joint {n d j b e : ℕ}
    (labels : Fin n→ArcLabel E) (k : cellOf S labels)
    (ξ : Fin n≃JointIndex d j b e) (u : Fin (j+1)) (arc : Fin e→E)
    (hc : cellOrderCompatibility (slotOf S labels k) ξ u arc)
    (label : Fin n→StagePuncture E)
    (pairs : Finset (Fin n×Fin n))
    (L : (Fin n→ℝ)→Fin n→StagePuncture E→ℂ)
    (LP : (Fin n→ℝ)→(Fin n×Fin n)→ℂ) (c : ℝ)
    (hInt : ∀ π : Equiv.Perm (Fin n),IntegrableOn
      (fun t=>globalWeightedKernel S labels (label ∘ π) pairs L LP (c:ℂ) (cellTranslate k t))
      (unitChamber (mixedCellOrder (slotOf S labels k))) (cubeMeasure n)) :
    localAveragedCellIntegral S labels label pairs L LP (c:ℂ) k =
      ∫ t in rawRegion d j b u ×ˢ exteriorRegion arc,
        jointCellKernel p u (S.slope ∘ arc) (S.length ∘ arc)
          (actualFactorPowers (I:=StagePuncture E) (cellPairs ξ pairs) c) S.puncture
          (label ∘ ξ.symm) (pulledJointLogs S labels k ξ u pairs L LP t) t
            ∂jointMeasure d j b e := by
  classical
  let K := fun t : JointChart d j b e=>jointCellKernel p u (S.slope ∘ arc) (S.length ∘ arc)
    (actualFactorPowers (I:=StagePuncture E) (cellPairs ξ pairs) c) S.puncture
    (label ∘ ξ.symm) (pulledJointLogs S labels k ξ u pairs L LP t) t
  let R := rawRegion d j b u ×ˢ exteriorRegion arc
  let U := unitChamber (mixedCellOrder (slotOf S labels k))
  have Hmeas : MeasurableSet R := (measurable_rawRegion d j b u).prod (exteriorRegion_measurable arc)
  have Htrans := (cellToJoint_preserves ξ u).restrict_preimage Hmeas
  have Hae : U=ᶠ[ae (cubeMeasure n)] (cellToJoint ξ u ⁻¹' R) := by
    rw [← chartMeasure_fin]
    filter_upwards [chart_measure_ae_unit (A:=Fin n)] with t ht
    exact propext (cellToJoint_order _ ξ u arc hc t ht)
  unfold localAveragedCellIntegral
  rw [← integral_finset_sum _ (fun π _=>hInt π),← integral_const_mul]
  calc
    _ = ∫ t in U,K (cellToJoint ξ u t) ∂cubeMeasure n := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (show ∀ᵐ t ∂cubeMeasure n,∀ i,t i∈Ioo (0:ℝ) 1 by
        exact chart_measure_ae_unit (A:=Fin n))] with t ht
      exact localAveragedKernel_eq_joint S hfinal labels k ξ u arc hc label pairs L LP c t ht
    _ = ∫ t in cellToJoint ξ u ⁻¹' R,K (cellToJoint ξ u t) ∂cubeMeasure n :=
      setIntegral_congr_set Hae
    _ = _ := Htrans.integral_comp' K

end LiteralJointIntegral


section CanonicalTarget
open TypeAAV.ActualRadial
open AVCheck.ActualPeriodBasis AVCheck.ActualPeriodBasisBridge
open AVCheck.ActualPeriodIndependence AVCheck.ActualPeriodDilation
open AVCheck.ActualCanonicalEndpoint AVCheck.ActualCanonicalAnalytic
open AVCheck.ActualSymmetricWeights AVCheck.ActualHorizontalTransport
open AVCheck.ActualTransportODE

def jointToCanonical {n d j b e : ℕ} (ξ : Fin n≃JointIndex d j b e) :
    JointChart d j b e≃ᵐ(Fin n→ℝ) :=
  (joinParams d j b e).trans (MeasurableEquiv.piCongrLeft (fun _=>ℝ) ξ.symm)

theorem jointToCanonical_preserves {n d j b e : ℕ} (ξ : Fin n≃JointIndex d j b e) :
    MeasurePreserving (jointToCanonical ξ) (jointMeasure d j b e) (cubeMeasure n) :=
  (measurePreserving_piCongrLeft
    (fun _ : Fin n=>volume.restrict (Ioo (0:ℝ) 1)) ξ.symm).comp
    (joinParams_preserves d j b e)

theorem jointToCanonical_apply {n d j b e : ℕ} (ξ : Fin n≃JointIndex d j b e)
    (t : JointChart d j b e) (i : Fin n) :
    jointToCanonical ξ t i=joinParams d j b e t (ξ i) := by
  have H := MeasurableEquiv.piCongrLeft_apply_apply ξ.symm (β:=fun _=>ℝ)
    (joinParams d j b e t) (ξ i)
  simpa [jointToCanonical] using H

def jointTargetArc {d j b e L : ℕ} (A B : Fin L) (arc : Fin e→Fin L) :
    JointIndex d j b e→Fin L
  | Sum.inl (Sum.inl _) => A
  | Sum.inl (Sum.inr _) => B
  | Sum.inr i => arc i

def jointTargetBefore {d j b e L : ℕ} (arc : Fin e→Fin L) :
    JointIndex d j b e→JointIndex d j b e→Prop
  | Sum.inl (Sum.inl i),Sum.inl (Sum.inl k) => i<k
  | Sum.inl (Sum.inr i),Sum.inl (Sum.inr k) => i<k
  | Sum.inr i,Sum.inr k => i<k ∧ arc i=arc k
  | _,_ => False

/-- The canonical target assignment contains d+j entries on A, b
entries on B, and all original exterior entries. Its increasing
labels are related by the slot bijection. -/
def targetOrderCompatibility {n d j b e L : ℕ}
    (ξ : Fin n≃JointIndex d j b e) (A B : Fin L) (arc : Fin e→Fin L)
    (assignment : Fin n→Fin L) : Prop :=
  (∀ i,assignment i=jointTargetArc A B arc (ξ i)) ∧
  ∀ i k,assignment i=assignment k ∧ i<k ↔ jointTargetBefore arc (ξ i) (ξ k)

theorem jointTargetRegion_order_iff {d j b e L : ℕ} (arc : Fin e→Fin L)
    (t : JointChart d j b e) :
    t∈targetRegion d j b ×ˢ exteriorRegion arc ↔
      (∀ i : Fin e,t.2 i∈Ioo (0:ℝ) 1) ∧
        ∀ i k,jointTargetBefore arc i k→joinParams d j b e t i<joinParams d j b e t k := by
  constructor
  · intro H
    refine ⟨H.2.1,?_⟩
    intro i k hik
    cases i with
    | inl i =>
      cases i with
      | inl i =>
        cases k with
        | inl k =>
          cases k with
          | inl k => exact H.1.1 hik
          | inr k => exact hik.elim
        | inr k => exact hik.elim
      | inr i =>
        cases k with
        | inl k =>
          cases k with
          | inl k => exact hik.elim
          | inr k => exact H.1.2 hik
        | inr k => exact hik.elim
    | inr i =>
      cases k with
      | inl k => cases k <;> exact hik.elim
      | inr k => exact H.2.2 i k hik
  · rintro ⟨ht,H⟩
    refine ⟨⟨?_,?_⟩,ht,?_⟩
    · intro i k hik
      exact H (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl k)) hik
    · intro i k hik
      exact H (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr k)) hik
    · intro i k hik
      exact H (Sum.inr i) (Sum.inr k) hik

/-- The two full target integration domains agree in actual
coordinates, modulo the unit-box boundary already of zero measure. -/
theorem canonicalTarget_region_eq_ae {n d j b e L : ℕ}
    (ξ : Fin n≃JointIndex d j b e) (A B : Fin L) (arc : Fin e→Fin L)
    (assignment : Fin n→Fin L) (hc : targetOrderCompatibility ξ A B arc assignment) :
    targetRegion d j b ×ˢ exteriorRegion arc =ᶠ[ae (jointMeasure d j b e)]
      jointToCanonical ξ ⁻¹' orderedRayChamber assignment := by
  have Hunit : ∀ᵐ t ∂jointMeasure d j b e, ∀ i,joinParams d j b e t i∈Ioo (0:ℝ) 1 := by
    exact (joinParams_preserves d j b e).quasiMeasurePreserving.ae chart_measure_ae_unit
  filter_upwards [Hunit] with t ht
  apply propext
  change t∈targetRegion d j b ×ˢ exteriorRegion arc ↔ jointToCanonical ξ t∈orderedRayChamber assignment
  rw [jointTargetRegion_order_iff]
  constructor
  · rintro ⟨_,H⟩
    change jointToCanonical ξ t∈orderedRayChamber assignment
    refine ⟨fun i=>?_,?_⟩
    · rw [jointToCanonical_apply]
      exact ht _
    · intro i k hik
      rw [jointToCanonical_apply,jointToCanonical_apply]
      exact H _ _ ((hc.2 i k).mp hik)
  · intro H
    change jointToCanonical ξ t∈orderedRayChamber assignment at H
    refine ⟨fun i=>ht (Sum.inr i),?_⟩
    intro i k hik
    have HO := (hc.2 (ξ.symm i) (ξ.symm k)).mpr (by simpa using hik)
    have HP := H.2 _ _ HO
    simpa [jointToCanonical_apply] using HP

/-- Pull every genuine canonical puncture and pair log to the full
joint chart by the actual target slot permutation. -/
def canonicalJointLogs {n d j b e L : ℕ}
    (ξ : Fin n≃JointIndex d j b e)
    (a : Fin L→ℂ) (ha : ∀ i,‖a i‖=1) (hinj : Function.Injective a)
    (assignment : Fin n→Fin L) (r : Fin L→ℝ)
    (t : JointChart d j b e) :
    PeriodFactors (I:=Fin (L+1)) (cellPairs ξ (innerPairs n))→ℂ := by
  classical
  let S := canonicalRaySheet a ha hinj assignment
  let v := jointToCanonical ξ t
  exact actualFactorLogs (cellPairs ξ (innerPairs n))
    (fun i k=>S.logs r v (Sum.inl (ξ.symm i,k)))
    (fun ij=>if h : (ξ.symm ij.1,ξ.symm ij.2)∈innerPairs n then
      S.logs r v (Sum.inr (Sum.inl ⟨(ξ.symm ij.1,ξ.symm ij.2),h⟩)) else 0)

/-- Actual canonical target geometry comes from its straight endpoint
vector and the count-preserving slot correspondence. The full
canonical averaged weighted integral equals the corresponding
joint target kernel, not merely an assumed scalar basis entry. -/
theorem canonical_target_integrand_eq {n d j b e L : ℕ}
    (ξ : Fin n≃JointIndex d j b e) (A B : Fin L) (arc : Fin e→Fin L)
    (a : Fin L→ℂ) (ha : ∀ i,‖a i‖=1) (hinj : Function.Injective a)
    (assignment : Fin n→Fin L) (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (hcompat : targetOrderCompatibility ξ A B arc assignment)
    (x R slopeB : ℝ) (m q : Fin e→ℝ)
    (hgeo : ∀ i,rayEndpoints a r (jointTargetArc A B arc i)=
      jointTargetTangents (d:=d) (j:=j) (b:=b) x R slopeB m q i)
    (label : Fin n→Fin (L+1)) (c : ℝ)
    (t : JointChart d j b e) (ht : jointToCanonical ξ t∈orderedRayChamber assignment) :
    jointTargetKernel x R slopeB m q
      (actualFactorPowers (I:=Fin (L+1)) (cellPairs ξ (innerPairs n)) c)
      (puncturePoint (rayEndpoints a r)) (label ∘ ξ.symm)
      (canonicalJointLogs ξ a ha hinj assignment r t) t =
    weightedExp (averagedParameterAmplitude (canonicalRaySheet a ha hinj assignment) label r
      (jointToCanonical ξ t))
      (parameterLog (canonicalRaySheet a ha hinj assignment) r (jointToCanonical ξ t)) (c:ℂ) := by
  classical
  let S := canonicalRaySheet a ha hinj assignment
  let v := jointToCanonical ξ t
  let z := puncturePoint (rayEndpoints a r)
  let y := straightPoint (rayEndpoints a r) assignment v
  let tang := fun i=>rayEndpoints a r (assignment i)
  let LL := fun i k=>S.logs r v (Sum.inl (i,k))
  let LP := fun p : Fin n×Fin n=>if h:p∈innerPairs n then S.logs r v (Sum.inr (Sum.inl ⟨p,h⟩)) else 0
  let W := Complex.exp ((c:ℂ)*periodLogSum LL (innerPairs n) LP)
  have Hgeo (i : Fin n) : tang i=jointTargetTangents (d:=d) (j:=j) (b:=b) x R slopeB m q (ξ i) := by
    exact (congrArg (rayEndpoints a r) (hcompat.1 i)).trans (hgeo (ξ i))
  have Hy : jointTargetPoints x R slopeB m q t ∘ ξ=y := by
    funext i
    change jointTargetPoints x R slopeB m q t (ξ i)=_
    unfold y straightPoint v
    rw [jointToCanonical_apply,← show tang i=rayEndpoints a r (assignment i) from rfl,Hgeo i]
    generalize ξ i = j'
    cases j' with
    | inl j' => cases j' <;>
        simp [jointTargetPoints,jointTargetTangents,physicalPoints,targetTangent,joinParams_inl] <;> ring
    | inr j' => simp [jointTargetPoints,jointTargetTangents,ray,joinParams_inr] <;> push_cast <;> ring
  have Ht : (∏ i,jointTargetTangents (d:=d) (j:=j) (b:=b) x R slopeB m q i)=∏ i,tang i := by
    apply Fintype.prod_equiv ξ.symm
    intro i
    simpa using (Hgeo (ξ.symm i)).symm
  have Hk := kernelAverage_equiv ξ z (jointTargetPoints x R slopeB m q t) (label ∘ ξ.symm)
  rw [Hy,show (label ∘ ξ.symm) ∘ ξ=label by funext i; simp] at Hk
  rw [averagedParameterAmplitude_weightedExp]
  simp_rw [← actualRayKernel_parameter]
  have HE (π : Equiv.Perm (Fin n)) :
    actualRayKernel S (fun _=>c) (label ∘ π) c r v =
      (∏ i,tang i)*permKernel z y label π*W := by
    rw [actualRayKernel_eq_periodKernel S (fun _=>c) (label ∘ π) c hr ht]
    simp_rw [factorDifference_puncture_eq,straightDiff,periodKernel_as_weightedExp]
    unfold weightedExp permKernel kernel rationalPoleProduct TypeAAV.Radial.P W LL LP tang rayEndpoints
    dsimp [y,z,v,rayEndpoints]
    change (∏ i,(y i-z (label (π i)))⁻¹)*W*(∏ i,tang i)=
      (∏ i,tang i)*(∏ i,(y i-z (label (π i)))⁻¹)*W
    ring
  change _=((n.factorial:ℂ)⁻¹)*∑ π : Equiv.Perm (Fin n),actualRayKernel S (fun _=>c) (label ∘ π) c r v
  simp_rw [HE]
  rw [← Finset.sum_mul,← Finset.mul_sum]
  have Hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℂ)=(n.factorial:ℂ) := by
    rw [Fintype.card_perm,Fintype.card_fin]
  unfold jointTargetKernel canonicalJointLogs
  change branchWeight _ (actualFactorLogs (cellPairs ξ (innerPairs n))
    (fun i k=>LL (ξ.symm i) k) (fun p=>LP (ξ.symm p.1,ξ.symm p.2)))*_ * _ = _
  rw [branchWeight_cellPairs ξ (innerPairs n) c LL LP,Ht,← Hk]
  change W*kernelAverage z y label*(∏ i,tang i)=_
  unfold kernelAverage kernelSum
  rw [Hcard,div_eq_mul_inv]
  ring

theorem canonical_target_integral_eq {n d j b e L : ℕ}
    (ξ : Fin n≃JointIndex d j b e) (A B : Fin L) (arc : Fin e→Fin L)
    (a : Fin L→ℂ) (ha : ∀ i,‖a i‖=1) (hinj : Function.Injective a)
    (assignment : Fin n→Fin L) (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (hcompat : targetOrderCompatibility ξ A B arc assignment)
    (x R slopeB : ℝ) (m q : Fin e→ℝ)
    (hgeo : ∀ i,rayEndpoints a r (jointTargetArc A B arc i)=
      jointTargetTangents (d:=d) (j:=j) (b:=b) x R slopeB m q i)
    (label : Fin n→Fin (L+1)) (c : ℝ) :
    (∫ t in targetRegion d j b ×ˢ exteriorRegion arc,
      jointTargetKernel x R slopeB m q
        (actualFactorPowers (I:=Fin (L+1)) (cellPairs ξ (innerPairs n)) c)
        (puncturePoint (rayEndpoints a r)) (label ∘ ξ.symm)
        (canonicalJointLogs ξ a ha hinj assignment r t) t ∂jointMeasure d j b e) =
      ∫ t in orderedRayChamber assignment,
        weightedExp (averagedParameterAmplitude (canonicalRaySheet a ha hinj assignment) label r t)
          (parameterLog (canonicalRaySheet a ha hinj assignment) r t) (c:ℂ) ∂cubeMeasure n := by
  rw [setIntegral_congr_set (canonicalTarget_region_eq_ae ξ A B arc assignment hcompat)]
  let K := fun t=>weightedExp
    (averagedParameterAmplitude (canonicalRaySheet a ha hinj assignment) label r t)
    (parameterLog (canonicalRaySheet a ha hinj assignment) r t) (c:ℂ)
  have H := (jointToCanonical_preserves ξ).restrict_preimage (orderedRayChamber_open assignment).measurableSet
  rw [← H.integral_comp' K]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem ((orderedRayChamber_open assignment).measurableSet.preimage
    (jointToCanonical ξ).measurable)] with t ht
  exact canonical_target_integrand_eq ξ A B arc a ha hinj assignment r hr hcompat x R slopeB m q hgeo label c t ht

end CanonicalTarget


section CanonicalBasisBridge
open AVCheck.Uniqueness AVCheck.ActualCanonicalEndpoint AVCheck.ActualCanonicalBasis
open AVCheck.ActualPeriodBasis AVCheck.ActualPeriodBasisBridge AVCheck.ActualPeriodIndependence
open AVCheck.ActualPeriodDilation AVCheck.ActualSymmetricWeights AVCheck.ActualHighExchangePath
open AVCheck.ActualTransportODE
local instance (L k : ℕ) : DecidableEq (Uniqueness.Composition L k) := Classical.decEq _

/-- Exact occupancies of the target joint arc assignment, including
every unchanged exterior variable. -/
theorem jointTargetArc_count {d j b e L : ℕ} (A B k : Fin L) (arc : Fin e→Fin L) :
    (Finset.univ.filter (fun i : JointIndex d j b e=>jointTargetArc A B arc i=k)).card =
      (if A=k then d+j else 0)+(if B=k then b else 0)+
        (Finset.univ.filter (fun i=>arc i=k)).card := by
  classical
  rw [Finset.card_filter,Finset.card_filter,Fintype.sum_sum_type (fun i : JointIndex d j b e=>
    if jointTargetArc A B arc i=k then 1 else 0)]
  rw [Fintype.sum_sum_type (fun i : Fin (d+j) ⊕ Fin b=>
    if jointTargetArc A B arc (Sum.inl i)=k then 1 else 0)]
  simp only [jointTargetArc,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  split_ifs <;> simp

/-- Literal target occupancy is unchanged by the canonical slot
bijection, so the target column uses its true composition. -/
theorem targetOrderCompatibility_count {n d j b e L : ℕ}
    (ξ : Fin n≃JointIndex d j b e) (A B k : Fin L) (arc : Fin e→Fin L)
    (assignment : Fin n→Fin L) (hc : targetOrderCompatibility ξ A B arc assignment) :
    (Finset.univ.filter (fun i=>assignment i=k)).card =
      (if A=k then d+j else 0)+(if B=k then b else 0)+
        (Finset.univ.filter (fun i=>arc i=k)).card := by
  rw [← jointTargetArc_count (d:=d) (j:=j) (b:=b) A B k arc]
  simp_rw [Finset.card_filter]
  apply Fintype.sum_equiv ξ
  intro i
  rw [hc.1 i]

/-- The actual joint target integral is the genuine canonical
period-basis column, not an independent target scalar. -/
theorem canonical_target_integral_basisUnit {d j b e : ℕ}
    (L k : ℕ) (ξ : Fin (k+1)≃JointIndex d j b e)
    (A B : Fin L) (arc : Fin e→Fin L)
    (a : Fin L→ℂ) (ha : ∀ i,‖a i‖=1) (hinj : Function.Injective a)
    (r : Fin L→ℝ) (hr : r∈positiveRadii L) (c : ℝ) (hc : 0<c)
    (hdet : (canonicalPeriodMatrix L (k+1) a ha hinj (fun _=>c) c r).det≠0)
    (y : Composition L (k+1))
    (hcompat : targetOrderCompatibility ξ A B arc (sortedRayAssignment y))
    (x R slopeB : ℝ) (m q : Fin e→ℝ)
    (hgeo : ∀ i,rayEndpoints a r (jointTargetArc A B arc i)=
      jointTargetTangents (d:=d) (j:=j) (b:=b) x R slopeB m q i)
    (β : Occ (L+1) (k+1)) :
    (∫ t in targetRegion d j b ×ˢ exteriorRegion arc,
      jointTargetKernel x R slopeB m q
        (actualFactorPowers (I:=Fin (L+1)) (cellPairs ξ (innerPairs (k+1))) c)
        (puncturePoint (rayEndpoints a r)) (representative β ∘ ξ.symm)
        (canonicalJointLogs ξ a ha hinj (sortedRayAssignment y) r t) t ∂jointMeasure d j b e) =
    (actualCanonicalPeriodBasis L k a ha hinj r hr c hc hdet (supportedUnit y)).val β := by
  rw [canonical_target_integral_eq ξ A B arc a ha hinj (sortedRayAssignment y) r hr hcompat
    x R slopeB m q hgeo (representative β) c]
  exact congrFun (canonicalWeightedEndpoint_basisUnit L k a ha hinj r hr c hc hdet y) β

end CanonicalBasisBridge

section FullCellSum
open AVCheck.Uniqueness AVCheck.ActualHighExchangePath
variable {E : Type*} [Fintype E] [DecidableEq E] {n a : ℕ}

/-- Actual cell integrals as functions of the cut count, with the
appropriate actual final-stage geometry and branch logs for each
epsilon. -/
def actualPiecePeriod (p : ℕ→ExchangeParams) (S : ∀ n,(p n).GrowthStage E)
    (h : ∀ n,(S n).active=Piece.tail) (labels : Fin n→ArcLabel E)
    (e : LongEnumeration labels a) (label : Fin n→StagePuncture E)
    (pairs : Finset (Fin n×Fin n))
    (L : ℕ→(Fin n→ℝ)→Fin n→StagePuncture E→ℂ)
    (LP : ℕ→(Fin n→ℝ)→(Fin n×Fin n)→ℂ) (c : ℝ)
    (f : PieceAssignment a) (N : ℕ) : ℂ :=
  localAveragedCellIntegral (S N) labels label pairs (L N) (LP N) (c:ℂ)
    (assignmentToCell (S N) (h N) labels e f)

def survivingPiecePartial {a : ℕ} (F : PieceAssignment a→ℕ→ℂ)
    (j : Fin (a+1)) (n : ℕ) : ℂ :=
  ∑ u : Fin (j.val+1),F ((survivingPieceAssignmentEquiv a).symm ⟨j,u⟩).val n

def disappearingPieceTotal {a : ℕ} (F : PieceAssignment a→ℕ→ℂ) (n : ℕ) : ℂ := by
  classical
  exact ∑ f∈Finset.univ.filter (fun f : PieceAssignment a=>
    ¬∀ i,f.val i≠1 ∧ f.val i≠3),F f n

theorem actual_full_cell_sum (p : ℕ→ExchangeParams) (S : ∀ n,(p n).GrowthStage E)
    (h : ∀ n,(S n).active=Piece.tail) (labels : Fin n→ArcLabel E)
    (e : LongEnumeration labels a) (label : Fin n→StagePuncture E)
    (pairs : Finset (Fin n×Fin n))
    (L : ℕ→(Fin n→ℝ)→Fin n→StagePuncture E→ℂ)
    (LP : ℕ→(Fin n→ℝ)→(Fin n×Fin n)→ℂ) (c : ℝ)
    (N : ℕ) :
    globalAveragedCellPeriod (S N) labels label pairs (L N) (LP N) (c:ℂ) =
      disappearingPieceTotal (actualPiecePeriod p S h labels e label pairs L LP c) N+
      ∑ j,survivingPiecePartial (actualPiecePeriod p S h labels e label pairs L LP c) j N := by
  rw [globalAveragedCellPeriod_piece_sum (S N) (h N) labels e]
  change (∑ f,actualPiecePeriod p S h labels e label pairs L LP c f N)=_
  rw [piece_sum_alive]
  unfold disappearingPieceTotal survivingPiecePartial
  rw [Fintype.sum_sigma,add_comm]

theorem disappearingPieceTotal_vanishes {a : ℕ} (F : PieceAssignment a→ℕ→ℂ)
    (hvan : ∀ f, (¬∀ i,f.val i≠1 ∧ f.val i≠3) → Tendsto (F f) atTop (𝓝 0)) :
    Tendsto (disappearingPieceTotal F) atTop (𝓝 0) := by
  classical
  unfold disappearingPieceTotal
  simpa using tendsto_finset_sum
    (Finset.univ.filter (fun f : PieceAssignment a=>¬∀ i,f.val i≠1 ∧ f.val i≠3))
      (fun f hf=>hvan f (Finset.mem_filter.mp hf).2)

/-- Global endpoint chamber data assembled from the **literal**
five-piece integral. The partial limits are the proved joint DCT
limits and each discarded sector vanishes by a shrinking-variable
bound. The only constant-split premise is actual fixed-endpoint
transport of the original global integral. -/
def endpointChamberLimit_from_literal_cells {N s : ℕ} {Row : Type*}
    (columns : supported (K:=ℂ) N s→ₗ[ℂ](Row→ℂ))
    (ph : PhaseFamily) (pre post : List ℕ) (d : ℕ)
    (hv : Valid N s (pair pre post a d)) (β : Row) (source : ℂ)
    (p : ℕ→ExchangeParams) (S : ∀ n,(p n).GrowthStage E)
    (h : ∀ n,(S n).active=Piece.tail) (labels : Fin n→ArcLabel E)
    (e : LongEnumeration labels a) (label : Fin n→StagePuncture E)
    (pairs : Finset (Fin n×Fin n))
    (L : ℕ→(Fin n→ℝ)→Fin n→StagePuncture E→ℂ)
    (LP : ℕ→(Fin n→ℝ)→(Fin n×Fin n)→ℂ) (c : ℝ)
    (hconst : ∀ N,source=globalAveragedCellPeriod (S N) labels label pairs (L N) (LP N) (c:ℂ))
    (hvan : ∀ f, (¬∀ i,f.val i≠1 ∧ f.val i≠3) →
      Tendsto (actualPiecePeriod p S h labels e label pairs L LP c f) atTop (𝓝 0))
    (hsurv : ∀ j,Tendsto
      (survivingPiecePartial (actualPiecePeriod p S h labels e label pairs L LP c) j) atTop
        (𝓝 (exchangeCoefficient (ph pre post a d j.val)*
          targetColumnValue columns pre post a d hv β (d+j.val)))) :
    EndpointChamberLimit columns ph pre post a d hv β source where
  partials := survivingPiecePartial (actualPiecePeriod p S h labels e label pairs L LP c)
  disappearing := disappearingPieceTotal (actualPiecePeriod p S h labels e label pairs L LP c)
  vanishes := disappearingPieceTotal_vanishes _ hvan
  constant_split := fun N=>(hconst N).trans
    (actual_full_cell_sum p S h labels e label pairs L LP c N)
  surviving_limit := hsurv

end FullCellSum


section FixedEndpointAssembly
open AVCheck.Uniqueness AVCheck.ActualEpsilonMotion AVCheck.ActualEpsilonMotion.EpsilonFamily
open AVCheck.ActualEpsilonFlux AVCheck.ActualEpsilonEndpoint
open AVCheck.ActualHorizontalTransport AVCheck.ActualMovingHorizontal

/-- The actual fixed-endpoint epsilon deformation supplies the constant
source split directly. There is no remaining constancy premise:
the surviving limits and disappearing terms are the literal cells
of the actual epsilon family. -/
def endpointChamberLimit_from_epsilon_cells {E : Type*} [Fintype E] [DecidableEq E]
    {n a N s : ℕ} {Row : Type*}
    (columns : supported (K:=ℂ) N s→ₗ[ℂ](Row→ℂ))
    (ph : PhaseFamily) (pre post : List ℕ) (d : ℕ)
    (hv : Valid N s (pair pre post a d)) (β : Row)
    (F : EpsilonFamily E) (labels : Fin (n+1)→ArcLabel E)
    (e : LongEnumeration labels a) (label : Fin (n+1)→StagePuncture E)
    (L : (ℝ×(Fin (n+1)→ℝ))→Fin (n+1)→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin (n+1)→ℝ))→(Fin (n+1)×Fin (n+1)→ℂ))
    (src : EpsilonLogSource F labels L LP)
    (eps : ℕ→ℝ) (he : ∀ n,eps n∈F.interval)
    (e0 : ℝ) (he0 : e0∈F.interval) (c : ℝ) (hc : 0<c)
    (hvan : ∀ f, (¬∀ i,f.val i≠1 ∧ f.val i≠3) →
      Tendsto (actualPiecePeriod (fun n=>F.params (eps n) (he n))
        (fun n=>F.stage (eps n) (he n)) (fun _=>rfl) labels e label (orderedPairs (n+1))
        (fun n t=>L (eps n,t)) (fun n t=>LP (eps n,t)) c f) atTop (𝓝 0))
    (hsurv : ∀ j,Tendsto (survivingPiecePartial
      (actualPiecePeriod (fun n=>F.params (eps n) (he n))
        (fun n=>F.stage (eps n) (he n)) (fun _=>rfl) labels e label (orderedPairs (n+1))
        (fun n t=>L (eps n,t)) (fun n t=>LP (eps n,t)) c) j) atTop
        (𝓝 (exchangeCoefficient (ph pre post a d j.val)*
          targetColumnValue columns pre post a d hv β (d+j.val)))) :
    EndpointChamberLimit columns ph pre post a d hv β
      (epsilonComplexPeriod F labels L LP e0 he0 label (c:ℂ)) :=
  endpointChamberLimit_from_literal_cells columns ph pre post d hv β
    (epsilonComplexPeriod F labels L LP e0 he0 label (c:ℂ))
    (fun n=>F.params (eps n) (he n)) (fun n=>F.stage (eps n) (he n))
    (fun _=>rfl) labels e label (orderedPairs (n+1))
    (fun n t=>L (eps n,t)) (fun n t=>LP (eps n,t)) c
    (fun n=>actual_epsilon_period_constant F labels L LP src e0 (eps n) he0 (he n)
      label (c:ℂ) (by simpa [rightHalfPlane] using hc)) hvan hsurv

end FixedEndpointAssembly


section OrderedTargetExists

/-- Finite fibres of equal occupancy admit the unique increasing
matching. This constructs the actual order-compatible slot bijection
without assuming a matching of individual variables. -/
theorem ordered_label_equiv {A B I : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [LinearOrder A] [LinearOrder B] [DecidableEq I]
    (f : A→I) (g : B→I)
    (h : ∀ k,(Finset.univ.filter (fun i=>f i=k)).card=
      (Finset.univ.filter (fun i=>g i=k)).card) :
    ∃ ξ : A≃B, (∀ i,f i=g (ξ i)) ∧
      ∀ i k,f i=f k → (i<k ↔ ξ i<ξ k) := by
  classical
  let U (k : I) := Finset.univ.filter (fun i=>f i=k)
  let V (k : I) := Finset.univ.filter (fun i=>g i=k)
  let O (k : I) : {i : A // f i=k} ≃o {i : B // g i=k} :=
    (OrderIso.setCongr _ _ (by ext i; change f i=k ↔ i∈U k; simp [U])).trans
      (((U k).orderIsoOfFin rfl).symm.trans ((V k).orderIsoOfFin (h k).symm)) |>.trans
        (OrderIso.setCongr _ _ (by ext i; change i∈V k ↔ g i=k; simp [V]))
  let ξ := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight (fun k=>(O k).toEquiv)).trans (Equiv.sigmaFiberEquiv g))
  have E (i : A) : ξ i=(O (f i) ⟨i,rfl⟩).val := rfl
  refine ⟨ξ,fun i=>by rw [E]; exact (O (f i) ⟨i,rfl⟩).property.symm,?_⟩
  intro i k hk
  rw [E,E]
  have E2 (v : I) (h : f i=v) : (O (f i) ⟨i,rfl⟩).val=(O v ⟨i,h⟩).val := by
    subst v
    rfl
  rw [E2 (f k) hk]
  change (⟨i,hk⟩ : {i : A // f i=f k}) < ⟨k,rfl⟩ ↔
    (O (f k)) ⟨i,hk⟩ < (O (f k)) ⟨k,rfl⟩
  exact (O (f k)).lt_iff_lt.symm

def jointKey {d j b e : ℕ} : JointIndex d j b e→ℕ
  | Sum.inl (Sum.inl i) => i.val
  | Sum.inl (Sum.inr i) => d+j+i.val
  | Sum.inr i => d+j+b+i.val

theorem jointKey_injective {d j b e : ℕ} : Function.Injective (@jointKey d j b e) := by
  intro i k h
  cases i with
  | inl i =>
    cases i with
    | inl i =>
      cases k with
      | inl k =>
        cases k with
        | inl k => exact congrArg Sum.inl (congrArg Sum.inl (Fin.ext h))
        | inr k => have hi:=i.isLt; change i.val=d+j+k.val at h; omega
      | inr k => have hi:=i.isLt; change i.val=d+j+b+k.val at h; omega
    | inr i =>
      cases k with
      | inl k =>
        cases k with
        | inl k => have hk:=k.isLt; change d+j+i.val=k.val at h; omega
        | inr k => apply congrArg Sum.inl; apply congrArg Sum.inr; apply Fin.ext
                   change d+j+i.val=d+j+k.val at h; omega
      | inr k => have hi:=i.isLt; change d+j+i.val=d+j+b+k.val at h; omega
  | inr i =>
    cases k with
    | inl k =>
      cases k with
      | inl k => have hk:=k.isLt; change d+j+b+i.val=k.val at h; omega
      | inr k => have hk:=k.isLt; change d+j+b+i.val=d+j+k.val at h; omega
    | inr k => apply congrArg Sum.inr; apply Fin.ext
               change d+j+b+i.val=d+j+b+k.val at h; omega

/-- For equal target labels, increasing numeric joint indices are
exactly the appropriate ordered-simplex relation. -/
theorem jointTargetBefore_key_iff {d j b e L : ℕ}
    (A B : Fin L) (arc : Fin e→Fin L) (hAB : A≠B)
    (hext : ∀ i,arc i≠A ∧ arc i≠B) (i k : JointIndex d j b e)
    (h : jointTargetArc A B arc i=jointTargetArc A B arc k) :
    jointKey i<jointKey k ↔ jointTargetBefore arc i k := by
  cases i with
  | inl i =>
    cases i with
    | inl i =>
      cases k with
      | inl k =>
        cases k with
        | inl k => rfl
        | inr k => exact (hAB h).elim
      | inr k => exact ((hext k).1 h.symm).elim
    | inr i =>
      cases k with
      | inl k =>
        cases k with
        | inl k => exact (hAB h.symm).elim
        | inr k => simp [jointKey,jointTargetBefore]
      | inr k => exact ((hext k).2 h.symm).elim
  | inr i =>
    cases k with
    | inl k =>
      cases k with
      | inl k => exact ((hext i).1 h).elim
      | inr k => exact ((hext i).2 h).elim
    | inr k => simp [jointKey,jointTargetBefore,show arc i=arc k from h]

/-- Actual target relabelling exists from the exact target occupancy
counts and distinct ray labels alone. -/
theorem targetOrderCompatibility_exists {n d j b e L : ℕ}
    (A B : Fin L) (arc : Fin e→Fin L) (assignment : Fin n→Fin L)
    (hAB : A≠B) (hext : ∀ i,arc i≠A ∧ arc i≠B)
    (hcount : ∀ k,(Finset.univ.filter (fun i=>assignment i=k)).card =
      (if A=k then d+j else 0)+(if B=k then b else 0)+(Finset.univ.filter (fun i=>arc i=k)).card) :
    ∃ ξ : Fin n≃JointIndex d j b e,targetOrderCompatibility ξ A B arc assignment := by
  classical
  letI : LinearOrder (JointIndex d j b e) := LinearOrder.lift' jointKey jointKey_injective
  obtain ⟨ξ,hlabel,horder⟩ := ordered_label_equiv assignment (jointTargetArc A B arc)
    (fun k=>(hcount k).trans (jointTargetArc_count (d:=d) (j:=j) (b:=b) A B k arc).symm)
  refine ⟨ξ,hlabel,?_⟩
  intro i k
  constructor
  · rintro ⟨hf,hlt⟩
    have H : jointTargetArc A B arc (ξ i)=jointTargetArc A B arc (ξ k) := by rwa [← hlabel,← hlabel]
    exact (jointTargetBefore_key_iff A B arc hAB hext _ _ H).mp ((horder i k hf).mp hlt)
  · intro hb
    have H : jointTargetArc A B arc (ξ i)=jointTargetArc A B arc (ξ k) := by
      cases hi : ξ i with
      | inl ii =>
        cases ii <;> cases hk : ξ k <;> simp [hi,hk,jointTargetBefore,jointTargetArc] at hb ⊢ <;>
          rename_i oo <;> cases oo <;> simp_all [jointTargetBefore,jointTargetArc]
      | inr ii =>
        cases hk : ξ k with
        | inl kk => cases kk <;> simp_all [jointTargetBefore,jointTargetArc]
        | inr kk =>
          simp only [hi,hk,jointTargetBefore] at hb
          exact hb.2
    have hf : assignment i=assignment k := by rw [hlabel,hlabel,H]
    exact ⟨hf,(horder i k hf).mpr ((jointTargetBefore_key_iff A B arc hAB hext _ _ H).mpr hb)⟩

end OrderedTargetExists

end AVCheck.ActualExchangeGlobalLimit
