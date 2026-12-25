import AVCheck.ActualMovingContour
import AVCheck.ActualExchangeChambers
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Finite parameter cells and coherent logarithm sheets for the moving star

The global parameter on a concatenation of m smooth pieces is the interval
(0,m). Each piece has unit parameter length. Thus passage to the literal
piece parameters is a translation, not an unproved Jacobian formula.
We decompose the ordered domain modulo the finite null union of integer
corner faces. Subsequent sections choose and glue actual log sheets.
-/
noncomputable section
open Complex Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AVCheck.ActualMovingCells
open AVCheck.ActualContourTransport
open AVCheck.ActualHorizontalTransport
open AVCheck.ActualMovingContour
open AVCheck.ActualPeriods
set_option maxHeartbeats 1000000

section FiniteDecomposition

abbrev CellIndex {n : ℕ} (M : Fin n→ℕ) := ∀ i, Fin (M i)

def globalChamber {n : ℕ} (M : Fin n→ℕ) (ord : Fin n→Fin n→Prop) : Set (Fin n→ℝ) :=
  {t | (∀ i, t i∈Ioo (0:ℝ) (M i:ℝ)) ∧ ∀ i j, ord i j → t i<t j}

def pieceBox {n : ℕ} {M : Fin n→ℕ} (k : CellIndex M) : Set (Fin n→ℝ) :=
  {t | ∀ i, t i∈Ioo ((k i).val:ℝ) ((k i).val+1:ℝ)}

def globalCell {n : ℕ} {M : Fin n→ℕ} (ord : Fin n→Fin n→Prop) (k : CellIndex M) :=
  globalChamber M ord ∩ pieceBox k

def localOrder {n : ℕ} {M : Fin n→ℕ} (ord : Fin n→Fin n→Prop) (k : CellIndex M)
    (i j : Fin n) := ord i j ∧ (k i).val=(k j).val

def admissibleCell {n : ℕ} {M : Fin n→ℕ} (ord : Fin n→Fin n→Prop) (k : CellIndex M) : Prop :=
  ∀ i j, ord i j → (k i).val≤(k j).val

noncomputable instance admissibleCellDecidable {n : ℕ} {M : Fin n→ℕ} (ord : Fin n→Fin n→Prop) (k : CellIndex M) :
    Decidable (admissibleCell ord k) := Classical.propDecidable _

def cellTranslate {n : ℕ} {M : Fin n→ℕ} (k : CellIndex M) : (Fin n→ℝ) ≃ᵐ (Fin n→ℝ) :=
  MeasurableEquiv.addRight (fun i => ((k i).val:ℝ))

@[simp] theorem cellTranslate_apply {n : ℕ} {M : Fin n→ℕ} (k : CellIndex M) (t : Fin n→ℝ)
    (i : Fin n) : cellTranslate k t i=t i+(k i).val := rfl

theorem cellTranslate_measurePreserving {n : ℕ} {M : Fin n→ℕ} (k : CellIndex M) :
    MeasurePreserving (cellTranslate k) volume volume :=
  measurePreserving_add_right _ _

theorem globalChamber_measurable {n : ℕ} (M : Fin n→ℕ) (ord : Fin n→Fin n→Prop) :
    MeasurableSet (globalChamber M ord) := by
  classical
  have E : globalChamber M ord =
      (⋂ i, {t | t i∈Ioo (0:ℝ) (M i:ℝ)}) ∩
      (⋂ i, ⋂ j, if ord i j then {t | t i<t j} else Set.univ) := by
    ext t
    simp only [globalChamber,mem_setOf_eq,mem_inter_iff,mem_iInter]
    constructor
    · rintro ⟨hu,h⟩
      refine ⟨hu,fun i j => ?_⟩
      by_cases he : ord i j
      · simpa [he] using h i j he
      · simp [he]
    · rintro ⟨hu,h⟩
      exact ⟨hu,fun i j he => by simpa [he] using h i j⟩
  rw [E]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i =>
    (continuous_apply i).measurable measurableSet_Ioo) ?_
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  split_ifs
  · exact measurableSet_lt (continuous_apply i).measurable (continuous_apply j).measurable
  · exact MeasurableSet.univ

theorem pieceBox_measurable {n : ℕ} {M : Fin n→ℕ} (k : CellIndex M) : MeasurableSet (pieceBox k) := by
  have E : pieceBox k=⋂ i, {t | t i ∈ Ioo ((k i).val:ℝ) ((k i).val+1:ℝ)} := by
    ext t; simp [pieceBox]
  rw [E]
  exact MeasurableSet.iInter fun i => (continuous_apply i).measurable measurableSet_Ioo

theorem globalCell_measurable {n : ℕ} {M : Fin n→ℕ} (ord : Fin n→Fin n→Prop) (k : CellIndex M) :
    MeasurableSet (globalCell ord k) := (globalChamber_measurable M ord).inter (pieceBox_measurable k)

/-- Integer unit cells cannot overlap, including in a mixed family
where some variables live on a straight ray (one piece). -/
theorem integer_box_unique {n : ℕ} {M : Fin n→ℕ} {k l : CellIndex M} {t : Fin n→ℝ}
    (hk : t∈pieceBox k) (hl : t∈pieceBox l) : k=l := by
  funext i
  apply Fin.ext
  by_contra h
  rcases lt_or_gt_of_ne h with hlt|hlt
  · have H : ((k i).val:ℝ)+1 ≤ (l i).val := by exact_mod_cast Nat.succ_le_of_lt hlt
    have H1 := (hk i).2
    have H2 := (hl i).1
    linarith
  · have H : ((l i).val:ℝ)+1 ≤ (k i).val := by exact_mod_cast Nat.succ_le_of_lt hlt
    have H1 := (hl i).2
    have H2 := (hk i).1
    linarith

theorem globalCell_disjoint {n : ℕ} {M : Fin n→ℕ} (ord : Fin n→Fin n→Prop) :
    Pairwise (Function.onFun Disjoint (globalCell (M:=M) ord)) := by
  intro k l hne
  change Disjoint (globalCell ord k) (globalCell ord l)
  rw [Set.disjoint_left]
  intro t ht hs
  exact hne (integer_box_unique ht.2 hs.2)

/-- Every coordinate value away from the integer corner faces belongs to
its actual unit cell, given by its floor. -/
theorem globalChamber_has_pieceBox {n : ℕ} {M : Fin n→ℕ} {ord : Fin n→Fin n→Prop}
    {t : Fin n→ℝ} (ht : t∈globalChamber M ord) (hcorner : ∀ i (j : Fin (M i)), t i ≠ (j.val:ℝ)) :
    ∃ k : CellIndex M, t∈globalCell ord k := by
  let k : CellIndex M := fun i => ⟨⌊t i⌋₊,(Nat.floor_lt (ht.1 i).1.le).2 (ht.1 i).2⟩
  refine ⟨k,ht,fun i => ?_⟩
  exact ⟨lt_of_le_of_ne (Nat.floor_le (ht.1 i).1.le) (Ne.symm (hcorner i (k i))),Nat.lt_floor_add_one _⟩

/-- Coordinate corner faces have zero Lebesgue measure, by the exact
product formula (one factor is a real singleton of measure zero). -/
theorem coordinate_face_null {n : ℕ} (i : Fin n) (a : ℝ) :
    (volume : Measure (Fin n→ℝ)) {t | t i=a}=0 := by
  classical
  let box : Fin n→Set ℝ := fun j => if j=i then {a} else Set.univ
  have E : {t : Fin n→ℝ | t i=a}=Set.univ.pi box := by
    ext t
    constructor
    · intro ht
      intro j _
      by_cases h : j=i
      · subst j; simpa [box] using ht
      · simp [box,h]
    · intro ht
      have H := ht i (Set.mem_univ _)
      simpa [box] using H
  rw [E,volume_pi,Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [box])

theorem ae_not_on_piece_corners {n : ℕ} (M : Fin n→ℕ) :
    ∀ᵐ t ∂(volume : Measure (Fin n→ℝ)), ∀ i (j : Fin (M i)), t i≠(j.val:ℝ) := by
  rw [Filter.eventually_all]
  intro i
  rw [Filter.eventually_all]
  intro j
  rw [ae_iff]
  simpa using coordinate_face_null i (j.val:ℝ)

/-- Exact finite cell partition, modulo integer coordinate faces of zero
measure. -/
theorem globalCell_partition_ae {n : ℕ} (M : Fin n→ℕ) (ord : Fin n→Fin n→Prop) :
    globalChamber M ord =ᶠ[ae (volume : Measure (Fin n→ℝ))] ⋃ k : CellIndex M, globalCell ord k := by
  filter_upwards [ae_not_on_piece_corners M] with t ht
  apply propext
  constructor
  · intro h
    obtain ⟨k,hk⟩ := globalChamber_has_pieceBox h ht
    exact mem_iUnion.mpr ⟨k,hk⟩
  · intro h
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    exact hk.1

/-- Exact pullback of a global cell. On admissible piece assignments all
orders across distinct pieces hold automatically, whereas the orders
within a piece are precisely the local ordered simplices. -/
theorem cellTranslate_preimage {n : ℕ} {M : Fin n→ℕ} (ord : Fin n→Fin n→Prop)
    (k : CellIndex M) :
    cellTranslate k ⁻¹' globalCell ord k =
      if admissibleCell ord k then unitChamber (localOrder ord k) else ∅ := by
  classical
  by_cases H : admissibleCell ord k
  · rw [if_pos H]
    ext t
    constructor
    · rintro ⟨hG,hB⟩
      constructor
      · intro i
        have B := hB i
        rw [cellTranslate_apply] at B
        exact ⟨by linarith [B.1],by linarith [B.2]⟩
      · intro i j h
        have e := hG.2 i j h.1
        rw [cellTranslate_apply,cellTranslate_apply,h.2] at e
        linarith
    · rintro ⟨ht,hord⟩
      have HB : cellTranslate k t ∈ pieceBox k := by
        intro i
        rw [cellTranslate_apply]
        exact ⟨by linarith [(ht i).1],by linarith [(ht i).2]⟩
      refine ⟨⟨fun i => ?_,fun i j hij => ?_⟩,HB⟩
      · rw [cellTranslate_apply]
        have hi : ((k i).val:ℝ)+1 ≤ M i := by exact_mod_cast (k i).isLt
        exact ⟨by linarith [(ht i).1,show 0≤((k i).val:ℝ) by positivity],by linarith [(ht i).2]⟩
      · rw [cellTranslate_apply,cellTranslate_apply]
        have he := H i j hij
        rcases lt_or_eq_of_le he with he|he
        · have E : ((k i).val:ℝ)+1 ≤ (k j).val := by exact_mod_cast Nat.succ_le_of_lt he
          linarith [(ht i).2,(ht j).1]
        · have hh := hord i j ⟨hij,he⟩
          rw [he]
          linarith
  · rw [if_neg H]
    ext t
    constructor
    · rintro ⟨hG,hB⟩
      exfalso
      apply H
      intro i j hij
      by_contra hc
      have hc' : (k j).val < (k i).val := lt_of_not_ge hc
      have E : ((k j).val:ℝ)+1 ≤ (k i).val := by exact_mod_cast Nat.succ_le_of_lt hc'
      have B1 := (hB i).1
      have B2 := (hB j).2
      have e := hG.2 i j hij
      linarith
    · simp

/-- On a unit ordered chamber Lebesgue measure restricted to the chamber
equals the product of the restricted unit interval measures, as used in
the previous actual kernel modules. -/
theorem cubeMeasure_restrict_unitChamber {n : ℕ} (ord : Fin n→Fin n→Prop) :
    (cubeMeasure n).restrict (unitChamber ord) =
      (volume : Measure (Fin n→ℝ)).restrict (unitChamber ord) := by
  have E : cubeMeasure n =
      (volume : Measure (Fin n→ℝ)).restrict (Set.univ.pi fun _ => Ioo (0:ℝ) 1) := by
    rw [cubeMeasure,volume_pi,Measure.restrict_pi_pi]
  rw [E,Measure.restrict_restrict (unitChamber_measurable ord),inter_eq_left.mpr]
  intro t ht i _
  exact ht.1 i

/-- Literal translation to local piece parameters; no Jacobian factor.
Admissibility is the only new combinatorial constraint. -/
theorem integral_cell_translate {n : ℕ} {M : Fin n→ℕ} (ord : Fin n→Fin n→Prop)
    (k : CellIndex M) (f : (Fin n→ℝ)→ℂ) (hk : admissibleCell ord k) :
    (∫ t in globalCell ord k, f t) =
      ∫ u in unitChamber (localOrder ord k), f (cellTranslate k u) ∂(cubeMeasure n) := by
  have H := (cellTranslate_measurePreserving k).restrict_preimage (globalCell_measurable ord k)
  rw [cellTranslate_preimage ord k,if_pos hk] at H
  rw [cubeMeasure_restrict_unitChamber]
  exact (H.integral_comp' f).symm

theorem inadmissibleCell_empty {n : ℕ} {M : Fin n→ℕ} (ord : Fin n→Fin n→Prop)
    (k : CellIndex M) (hk : ¬admissibleCell ord k) : globalCell ord k=∅ := by
  have E := cellTranslate_preimage ord k
  rw [if_neg hk] at E
  ext t
  constructor
  · intro ht
    obtain ⟨u,hu⟩ := (cellTranslate k).surjective t
    have H : u∈cellTranslate k ⁻¹' globalCell ord k := by change cellTranslate k u ∈ globalCell ord k; rwa [hu]
    rwa [E] at H
  · simp

/-- The actual full ordered integral equals the finite sum over translated,
admissible piece cells, using exactly the ordinary local product measure.
The only removed sets are the zero-measure integer corner hyperplanes. -/
theorem ordered_integral_piece_decomposition {n : ℕ} (M : Fin n→ℕ) (ord : Fin n→Fin n→Prop)
    (f : (Fin n→ℝ)→ℂ) (hf : IntegrableOn f (globalChamber M ord)) :
    (∫ t in globalChamber M ord, f t) = ∑ k : CellIndex M,
      if admissibleCell ord k then
        ∫ u in unitChamber (localOrder ord k), f (cellTranslate k u) ∂(cubeMeasure n)
      else 0 := by
  classical
  rw [setIntegral_congr_set (globalCell_partition_ae M ord)]
  rw [integral_fintype_iUnion (globalCell_measurable ord) (globalCell_disjoint ord)
    (fun k => hf.mono_set inter_subset_left)]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : admissibleCell ord k
  · rw [if_pos hk,integral_cell_translate ord k f hk]
  · rw [if_neg hk,inadmissibleCell_empty ord k hk,Measure.restrict_empty,integral_zero_measure]

end FiniteDecomposition

section LiteralStar
open ExchangeParams GrowthStage

/-- Inverse of the numeric traversal index of the five actual pieces. -/
def pieceAt : ℕ→Piece
  | 0 => .low
  | 1 => .circ
  | 2 => .up
  | 3 => .connect
  | _ => .tail

theorem pieceAt_number (j : Piece) : pieceAt (pieceNumber j)=j := by cases j <;> rfl
theorem pieceNumber_le_four (j : Piece) : pieceNumber j≤4 := by cases j <;> decide
theorem pieceNumber_pieceAt {k : ℕ} (hk : k≤4) : pieceNumber (pieceAt k)=k := by
  interval_cases k <;> rfl

/-- Lε is one arc; the other arc labels distinguish A (none) and
the remaining externally separated straight rays. -/
abbrev ArcLabel (E : Type*) := Option (Option E)

namespace GrowthStage
variable {p : ExchangeParams} {E : Type*} [DecidableEq E] (S : p.GrowthStage E)

/-- Number of currently available smooth pieces. The active piece is
the final one; every completed earlier piece has length-one parameter. -/
def arcPieces : ArcLabel E→ℕ
  | none => pieceNumber S.active+1
  | some _ => 1

theorem arcPieces_pos (a : ArcLabel E) : 0<(arcPieces S) a := by cases a <;> simp [arcPieces]
def slotAt (_S : p.GrowthStage E) (a : ArcLabel E) (k : ℕ) : Slot E :=
  match a with
  | none => Sum.inl (pieceAt k)
  | some o => Sum.inr o

theorem slotAt_valid (a : ArcLabel E) {k : ℕ} (hk : k<(arcPieces S) a) :
    S.slotValid ((slotAt S) a k) := by
  cases a with
  | none =>
    have H : k≤pieceNumber S.active := Nat.lt_succ_iff.mp hk
    change pieceNumber (pieceAt k)≤pieceNumber S.active
    rw [pieceNumber_pieceAt (H.trans (pieceNumber_le_four _))]
    exact H
  | some a => trivial

/-- Endpoint-clamped floor index: terminal endpoint belongs to the last
piece with local parameter 1; all internal joints belong to the next
piece with local parameter 0. -/
def arcIndex (a : ArcLabel E) (u : ℝ) : ℕ :=
  min ⌊u⌋₊ ((arcPieces S) a-1)

def arcLocal (a : ArcLabel E) (u : ℝ) : ℝ := u-(arcIndex S) a u

def arcPath (a : ArcLabel E) (u : ℝ) : ℂ :=
  S.slotPath ((slotAt S) a ((arcIndex S) a u)) ((arcLocal S) a u)

def arcTangent (a : ArcLabel E) (u : ℝ) : ℂ :=
  S.slotTangent ((slotAt S) a ((arcIndex S) a u)) ((arcLocal S) a u)

def arcVelocity (a : ArcLabel E) (u : ℝ) : ℂ :=
  S.movingVelocity ((slotAt S) a ((arcIndex S) a u)) S.τ ((arcLocal S) a u)

theorem arcIndex_valid (a : ArcLabel E) (u : ℝ) : (arcIndex S) a u<(arcPieces S) a :=
  (min_le_right _ _).trans_lt (Nat.sub_lt ((arcPieces_pos S) _) (by decide))

theorem arcIndex_on_cell (a : ArcLabel E) {k : ℕ} (hk : k<(arcPieces S) a)
    {u : ℝ} (hu : u∈Ico (k:ℝ) (k+1:ℝ)) : (arcIndex S) a u=k := by
  have h0 : 0≤u := (Nat.cast_nonneg k).trans hu.1
  rw [arcIndex,(Nat.floor_eq_iff h0).mpr hu,min_eq_left]
  omega

theorem arcIndex_at_joint (a : ArcLabel E) {k : ℕ} (hk : k<(arcPieces S) a) :
    (arcIndex S) a (k+1:ℝ)=min (k+1) ((arcPieces S) a-1) := by
  have E : (k+1:ℝ)=((k+1:ℕ):ℝ) := by push_cast; ring
  rw [arcIndex,E,Nat.floor_natCast]

theorem arcPath_on_cell (a : ArcLabel E) {k : ℕ} (hk : k<(arcPieces S) a)
    {u : ℝ} (hu : u∈Ico (k:ℝ) (k+1:ℝ)) :
    (arcPath S) a u=S.slotPath ((slotAt S) a k) (u-k) := by
  simp [arcPath,arcLocal,(arcIndex_on_cell S) a hk hu]

theorem arcTangent_on_cell (a : ArcLabel E) {k : ℕ} (hk : k<(arcPieces S) a)
    {u : ℝ} (hu : u∈Ico (k:ℝ) (k+1:ℝ)) :
    (arcTangent S) a u=S.slotTangent ((slotAt S) a k) (u-k) := by
  simp [arcTangent,arcLocal,(arcIndex_on_cell S) a hk hu]

theorem arcVelocity_on_cell (a : ArcLabel E) {k : ℕ} (hk : k<(arcPieces S) a)
    {u : ℝ} (hu : u∈Ico (k:ℝ) (k+1:ℝ)) :
    (arcVelocity S) a u=S.movingVelocity ((slotAt S) a k) S.τ (u-k) := by
  simp [arcVelocity,arcLocal,(arcIndex_on_cell S) a hk hu]

theorem pieceAt_joint (k : ℕ) (hk : k<4) :
    p.piece (pieceAt k) 1=p.piece (pieceAt (k+1)) 0 := by
  interval_cases k
  · exact p.lower_one_circle_zero
  · exact p.circle_one_upper_zero
  · exact p.upper_one_connector_zero
  · exact p.connector_one_tail_zero

/-- Adjacent actual segments agree at the corner. The completed piece's
velocity is zero; the growing piece's left endpoint velocity is also
exactly zero, giving the flux compatibility data. -/
theorem slotPath_joint (a : ArcLabel E) {k : ℕ} (hk : k+1<(arcPieces S) a) :
    S.slotPath ((slotAt S) a k) 1=S.slotPath ((slotAt S) a (k+1)) 0 := by
  cases a with
  | none =>
    have H : k+1≤pieceNumber S.active := Nat.lt_succ_iff.mp hk
    have H4 : pieceNumber S.active≤4 := pieceNumber_le_four _
    have Hk : k<4 := by omega
    have hne : pieceAt k≠S.active := by
      intro e
      have e' := congrArg pieceNumber e
      rw [pieceNumber_pieceAt (by omega)] at e'
      omega
    simp [slotPath,slotAt,path,scale,hne,pieceAt_joint (p:=p) k Hk]
  | some a => simp [arcPieces] at hk

theorem slotVelocity_joint (a : ArcLabel E) {k : ℕ} (hk : k+1<(arcPieces S) a) :
    S.movingVelocity ((slotAt S) a k) S.τ 1=S.movingVelocity ((slotAt S) a (k+1)) S.τ 0 := by
  rw [moving_left_velocity]
  cases a with
  | none =>
    have H : k+1≤pieceNumber S.active := Nat.lt_succ_iff.mp hk
    have H4 : pieceNumber S.active≤4 := pieceNumber_le_four _
    have hne : pieceAt k≠S.active := by
      intro e
      have e' := congrArg pieceNumber e
      rw [pieceNumber_pieceAt (by omega)] at e'
      omega
    simp [movingVelocity,slotAt,hne]
  | some a => simp [arcPieces] at hk

/-- At every closed piece, including both corner values, the global
path agrees with the literal local chart. -/
theorem arcPath_on_closed_cell (a : ArcLabel E) {k : ℕ} (hk : k<(arcPieces S) a)
    {u : ℝ} (hu : u∈Icc (k:ℝ) (k+1:ℝ)) :
    (arcPath S) a u=S.slotPath ((slotAt S) a k) (u-k) := by
  rcases lt_or_eq_of_le hu.2 with H|H
  · exact (arcPath_on_cell S) a hk ⟨hu.1,H⟩
  · subst u
    rw [arcPath,arcLocal,(arcIndex_at_joint S) a hk]
    by_cases hl : k+1<(arcPieces S) a
    · have E : min (k+1) ((arcPieces S) a-1)=k+1 := min_eq_left (by omega)
      rw [E]
      push_cast
      simp only [sub_self]
      have He : (k:ℝ)+1-k=1 := by ring
      rw [He,(slotPath_joint S) a hl]
    · have E : min (k+1) ((arcPieces S) a-1)=k := by omega
      rw [E]

theorem arcVelocity_on_closed_cell (a : ArcLabel E) {k : ℕ} (hk : k<(arcPieces S) a)
    {u : ℝ} (hu : u∈Icc (k:ℝ) (k+1:ℝ)) :
    (arcVelocity S) a u=S.movingVelocity ((slotAt S) a k) S.τ (u-k) := by
  rcases lt_or_eq_of_le hu.2 with H|H
  · exact (arcVelocity_on_cell S) a hk ⟨hu.1,H⟩
  · subst u
    rw [arcVelocity,arcLocal,(arcIndex_at_joint S) a hk]
    by_cases hl : k+1<(arcPieces S) a
    · have E : min (k+1) ((arcPieces S) a-1)=k+1 := min_eq_left (by omega)
      rw [E]
      push_cast
      simp only [sub_self]
      have He : (k:ℝ)+1-k=1 := by ring
      rw [He,(slotVelocity_joint S) a hl]
    · have E : min (k+1) ((arcPieces S) a-1)=k := by omega
      rw [E]

end GrowthStage

/-- Continuous functions on finitely many successive closed intervals
are continuous on their entire union, when they are the restrictions of
one actual global function. -/
theorem continuousOn_unit_piece_union {X : Type*} [TopologicalSpace X] (f : ℝ→X)
    (m : ℕ) (h : ∀ k < m, ContinuousOn f (Icc (k:ℝ) (k+1:ℝ))) :
    ContinuousOn f (Icc (0:ℝ) (m:ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have E : Icc (0:ℝ) (↑(m+1):ℝ)=Icc 0 (m:ℝ) ∪ Icc (m:ℝ) ((m:ℝ)+1) := by
      push_cast
      ext x
      simp only [mem_Icc,mem_union]
      constructor
      · rintro ⟨hx,hy⟩
        rcases le_total x (m:ℝ) with h|h
        · exact Or.inl ⟨hx,h⟩
        · exact Or.inr ⟨h,hy⟩
      · rintro (⟨hx,hy⟩|⟨hx,hy⟩) <;> constructor <;> linarith [show 0≤(m:ℝ) by positivity]
    rw [E]
    exact (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))).union_isClosed isClosed_Icc isClosed_Icc
      (h m (Nat.lt_succ_self m))

namespace GrowthStage
variable {p : ExchangeParams} {E : Type*} [DecidableEq E] (S : p.GrowthStage E)

theorem arcPath_continuousOn (a : ArcLabel E) :
    ContinuousOn ((arcPath S) a) (Icc (0:ℝ) ((arcPieces S) a:ℝ)) := by
  apply continuousOn_unit_piece_union
  intro k hk
  exact (((S.slotPath_continuous ((slotAt S) a k)).comp (continuous_id.sub continuous_const)).continuousOn).congr
    (fun u hu => (arcPath_on_closed_cell S) a hk hu)

theorem movingVelocity_continuous_u (j : Slot E) (τ : ℝ) :
    Continuous (fun u => S.movingVelocity j τ u) :=
  continuous_iff_continuousAt.mpr (fun u => (S.movingMixed_u j τ u).continuousAt)

theorem arcVelocity_continuousOn (a : ArcLabel E) :
    ContinuousOn ((arcVelocity S) a) (Icc (0:ℝ) ((arcPieces S) a:ℝ)) := by
  apply continuousOn_unit_piece_union
  intro k hk
  exact ((((movingVelocity_continuous_u S) ((slotAt S) a k) S.τ).comp
    (continuous_id.sub continuous_const)).continuousOn).congr
    (fun u hu => (arcVelocity_on_closed_cell S) a hk hu)

/-- An assignment of actual arc labels to integration variables. These
coordinates are globally ordered on each entire arc; local ordering is
exactly the previous mixed-cell ordering by slot. -/
def arcOrder {n : ℕ} (a : Fin n→ArcLabel E) (i j : Fin n) : Prop :=
  i<j ∧ a i=a j

abbrev cellOf {n : ℕ} (a : Fin n→ArcLabel E) := CellIndex (fun i => (arcPieces S) (a i))

def slotOf {n : ℕ} (a : Fin n→ArcLabel E) (k : (cellOf S) a) (i : Fin n) :=
  (slotAt S) (a i) (k i).val

theorem slotOf_valid {n : ℕ} (a : Fin n→ArcLabel E) (k : (cellOf S) a) (i : Fin n) :
    S.slotValid ((slotOf S) a k i) := (slotAt_valid S) _ (k i).isLt

theorem slotAt_injective_indices {a b : ArcLabel E} {k l : ℕ} (hk : k<(arcPieces S) a) (hl : l<(arcPieces S) b)
    (h : (slotAt S) a k=(slotAt S) b l) : a=b ∧ k=l := by
  cases a with
  | none =>
    cases b with
    | none =>
      have H : pieceAt k=pieceAt l := Sum.inl.inj h
      have H' := congrArg pieceNumber H
      rw [pieceNumber_pieceAt (by have := pieceNumber_le_four S.active; simp [arcPieces] at hk; omega),
        pieceNumber_pieceAt (by have := pieceNumber_le_four S.active; simp [arcPieces] at hl; omega)] at H'
      exact ⟨rfl,H'⟩
    | some b => cases h
  | some a =>
    cases b with
    | none => cases h
    | some b =>
      have H := Sum.inr.inj h
      subst b
      simp [arcPieces] at hk hl
      exact ⟨rfl,by omega⟩

theorem localOrder_eq_mixed {n : ℕ} (a : Fin n→ArcLabel E) (k : (cellOf S) a) :
    localOrder (arcOrder a) k=mixedCellOrder ((slotOf S) a k) := by
  funext i j
  apply propext
  constructor
  · rintro ⟨⟨hij,ha⟩,hk⟩
    exact ⟨hij,by simp [slotOf,ha,hk]⟩
  · rintro ⟨hij,he⟩
    have H := (slotAt_injective_indices S) (k i).isLt (k j).isLt he
    exact ⟨⟨hij,H.1⟩,H.2⟩

theorem admissible_slot_ordered {n : ℕ} (a : Fin n→ArcLabel E) (k : (cellOf S) a)
    (h : admissibleCell (arcOrder a) k) (i j : Fin n) (hij : i<j) :
    slotOrdered ((slotOf S) a k i) ((slotOf S) a k j) := by
  cases hi : a i <;> cases hj : a j <;> simp [slotOrdered,slotOf,slotAt,hi,hj]
  have hi' : (k i).val≤pieceNumber S.active := by
    have H : (k i).val < arcPieces S (a i) := (k i).isLt; rw [hi,arcPieces] at H; omega
  have hj' : (k j).val≤pieceNumber S.active := by
    have H : (k j).val < arcPieces S (a j) := (k j).isLt; rw [hj,arcPieces] at H; omega
  rw [pieceNumber_pieceAt (hi'.trans (pieceNumber_le_four _)),
    pieceNumber_pieceAt (hj'.trans (pieceNumber_le_four _))]
  exact h i j ⟨hij,hi.trans hj.symm⟩

theorem arcPath_at_cellTranslate {n : ℕ} (a : Fin n→ArcLabel E) (k : (cellOf S) a)
    (t : Fin n→ℝ) (i : Fin n) (hi : t i∈Ioo (0:ℝ) 1) :
    (arcPath S) (a i) (cellTranslate k t i)=S.slotPath ((slotOf S) a k i) (t i) := by
  have H : cellTranslate k t i ∈ Ico ((k i).val:ℝ) ((k i).val+1:ℝ) := by
    rw [cellTranslate_apply]
    exact ⟨by linarith [hi.1],by linarith [hi.2]⟩
  rw [(arcPath_on_cell S) _ (k i).isLt H,cellTranslate_apply,add_sub_cancel_right]
  rfl

theorem arcTangent_at_cellTranslate {n : ℕ} (a : Fin n→ArcLabel E) (k : (cellOf S) a)
    (t : Fin n→ℝ) (i : Fin n) (hi : t i∈Ioo (0:ℝ) 1) :
    (arcTangent S) (a i) (cellTranslate k t i)=S.slotTangent ((slotOf S) a k i) (t i) := by
  have H : cellTranslate k t i ∈ Ico ((k i).val:ℝ) ((k i).val+1:ℝ) := by
    rw [cellTranslate_apply]
    exact ⟨by linarith [hi.1],by linarith [hi.2]⟩
  rw [(arcTangent_on_cell S) _ (k i).isLt H,cellTranslate_apply,add_sub_cancel_right]
  rfl

/-- The actual global integral decomposes into the genuine local cells of
the literal moving star. This form is convenient for row kernels,
retaining the c-dependent branch factors as part of the global integrand. -/
theorem actual_star_integral_decomposition {n : ℕ} (a : Fin n→ArcLabel E)
    (f : (Fin n→ℝ)→ℂ)
    (hf : IntegrableOn f (globalChamber (fun i => (arcPieces S) (a i)) (arcOrder a))) :
    (∫ t in globalChamber (fun i => (arcPieces S) (a i)) (arcOrder a), f t) =
      ∑ k : (cellOf S) a, if admissibleCell (arcOrder a) k then
        ∫ t in unitChamber (mixedCellOrder ((slotOf S) a k)), f (cellTranslate k t) ∂(cubeMeasure n)
      else 0 := by
  rw [ordered_integral_piece_decomposition _ _ f hf]
  apply Finset.sum_congr rfl
  intro k _
  rw [(localOrder_eq_mixed S)]

end GrowthStage
end LiteralStar


section GlobalLogLift

/-- Additive sheet shift accumulated across consecutive real corners.
Each increment is the difference of the two raw lifts at the same
physical path point. -/
def cornerShift (raw : ℕ→ℝ→ℂ) (initial : ℂ) (k : ℕ) : ℂ :=
  initial-raw 0 0 + ∑ j∈Finset.range k, (raw j (j+1:ℝ)-raw (j+1) (j+1:ℝ))

theorem cornerShift_succ (raw : ℕ→ℝ→ℂ) (initial : ℂ) (k : ℕ) :
    cornerShift raw initial (k+1)=cornerShift raw initial k+
      raw k (k+1:ℝ)-raw (k+1) (k+1:ℝ) := by
  rw [cornerShift,Finset.sum_range_succ,cornerShift]
  ring

/-- Canonical globally defined index for consecutive closed intervals. -/
def unitPieceIndex (m : ℕ) (u : ℝ) : ℕ := min ⌊u⌋₊ (m-1)

theorem unitPieceIndex_on_halfopen {m k : ℕ} (hk : k<m) {u : ℝ}
    (hu : u∈Ico (k:ℝ) (k+1:ℝ)) :
    unitPieceIndex m u=k := by
  rw [unitPieceIndex,(Nat.floor_eq_iff ((Nat.cast_nonneg k).trans hu.1)).mpr hu,min_eq_left]
  omega

theorem unitPieceIndex_joint {m k : ℕ} : unitPieceIndex m (k+1:ℝ)=min (k+1) (m-1) := by
  have E : (k+1:ℝ)=((k+1:ℕ):ℝ) := by push_cast; ring
  rw [unitPieceIndex,E,Nat.floor_natCast]

def stitchedLog (m : ℕ) (raw : ℕ→ℝ→ℂ) (initial : ℂ) (u : ℝ) : ℂ :=
  raw (unitPieceIndex m u) u+cornerShift raw initial (unitPieceIndex m u)

/-- The stitched lift agrees on every closed interval, including at
the joint, with the raw local lift plus its accumulated sheet shift. -/
theorem stitchedLog_on_piece {m k : ℕ} (hk : k<m)
    (raw : ℕ→ℝ→ℂ) (initial : ℂ) {u : ℝ} (hu : u∈Icc (k:ℝ) (k+1:ℝ)) :
    stitchedLog m raw initial u = raw k u+cornerShift raw initial k := by
  rcases lt_or_eq_of_le hu.2 with h|h
  · rw [stitchedLog,unitPieceIndex_on_halfopen hk ⟨hu.1,h⟩]
  · subst u
    rw [stitchedLog,unitPieceIndex_joint]
    by_cases hl : k+1<m
    · have E : min (k+1) (m-1)=k+1 := min_eq_left (by omega)
      rw [E,cornerShift_succ]
      ring
    · have E : min (k+1) (m-1)=k := by omega
      rw [E]

/-- All accumulated shifts exponentiate to 1 when the local logarithms
refer to one path and the initial sheet is legitimate. -/
theorem cornerShift_exp {m : ℕ} (raw : ℕ→ℝ→ℂ) (f : ℝ→ℂ) (initial : ℂ)
    (hm : 0<m) (hinit : Complex.exp initial=f 0)
    (hraw : ∀ k < m, ∀ u∈Icc (k:ℝ) (k+1:ℝ), Complex.exp (raw k u)=f u) :
    ∀ k < m, Complex.exp (cornerShift raw initial k)=1 := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [cornerShift,Finset.sum_range_zero,add_zero,Complex.exp_sub,hinit,
      hraw 0 hm 0 (by norm_num)]
    have hne := Complex.exp_ne_zero (raw 0 0)
    rw [hraw 0 hm 0 (by norm_num)] at hne
    exact div_self hne
  | succ k ih =>
    intro hk
    have hprev : k<m := by omega
    have h1 := hraw k hprev ((k:ℝ)+1) (by constructor <;> linarith)
    have h2 := hraw (k+1) hk ((k:ℝ)+1) (by push_cast; constructor <;> linarith)
    have hne := Complex.exp_ne_zero (raw (k+1) ((k:ℝ)+1))
    rw [h2] at hne
    rw [cornerShift_succ,Complex.exp_sub,Complex.exp_add,ih hprev,one_mul,h1,h2,div_self hne]

/-- Stitched logarithm on an arbitrary finite union of consecutive unit
intervals, verified directly including both terminal endpoints. -/
theorem stitchedLog_is_lift {m : ℕ} (raw : ℕ→ℝ→ℂ) (f : ℝ→ℂ) (initial : ℂ)
    (hm : 0<m) (hinit : Complex.exp initial=f 0)
    (hcont : ∀ k < m, ContinuousOn (raw k) (Icc (k:ℝ) (k+1:ℝ)))
    (hraw : ∀ k < m, ∀ u∈Icc (k:ℝ) (k+1:ℝ), Complex.exp (raw k u)=f u) :
    ContinuousOn (stitchedLog m raw initial) (Icc 0 (m:ℝ)) ∧
      (∀ u∈Icc 0 (m:ℝ), Complex.exp (stitchedLog m raw initial u)=f u) ∧
      stitchedLog m raw initial 0=initial := by
  refine ⟨?_,?_,?_⟩
  · apply continuousOn_unit_piece_union
    intro k hk
    exact ((hcont k hk).add continuousOn_const).congr (fun u hu => stitchedLog_on_piece hk raw initial hu)
  · intro u hu
    let k := unitPieceIndex m u
    have hk : k<m := (min_le_right _ _).trans_lt (Nat.sub_lt hm (by decide))
    have hfu : (k:ℝ)≤u := by
      have H : (k:ℝ) ≤ (⌊u⌋₊:ℝ) := by exact_mod_cast (min_le_left ⌊u⌋₊ (m-1))
      exact H.trans (Nat.floor_le hu.1)
    have hfl : u≤(k:ℝ)+1 := by
      rcases le_total ⌊ u⌋₊ (m-1) with h|h
      · change u≤((min ⌊u⌋₊ (m-1):ℕ):ℝ)+1
        rw [min_eq_left h]; exact (Nat.lt_floor_add_one _).le
      · change u≤((min ⌊u⌋₊ (m-1):ℕ):ℝ)+1
        rw [min_eq_right h]
        have E : ((m-1:ℕ):ℝ)+1=m := by exact_mod_cast (Nat.sub_add_cancel (by omega : 1≤m))
        rw [E]; exact hu.2
    rw [stitchedLog_on_piece hk raw initial ⟨hfu,hfl⟩,Complex.exp_add,hraw k hk u ⟨hfu,hfl⟩,
      cornerShift_exp raw f initial hm hinit hraw k hk,mul_one]
  · rw [stitchedLog_on_piece hm raw initial (show (0:ℝ)∈Icc ((0:ℕ):ℝ) (↑(0:ℕ)+1) by norm_num)]
    simp [cornerShift]

/-- Every continuous nonvanishing path in ℂ has a continuous logarithm
lift. This uses a finite, uniform-continuity subdivision, principal
logarithms in near-one charts, and the already proved exact corner
stitching. No covering-map result is assumed. -/
theorem exists_log_lift_unit_interval (f : ℝ→ℂ) (initial : ℂ)
    (hcont : ContinuousOn f (Icc (0:ℝ) 1))
    (hnonzero : ∀ u∈Icc (0:ℝ) 1, f u≠0)
    (hinit : Complex.exp initial=f 0) :
    ∃ L : ℝ→ℂ, ContinuousOn L (Icc 0 1) ∧
      (∀ u∈Icc (0:ℝ) 1, Complex.exp (L u)=f u) ∧ L 0=initial := by
  obtain ⟨s,hs,hsmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (0:ℝ) 1).Nonempty from ⟨0,by norm_num⟩) hcont.norm
  let d := ‖f s‖
  have hd : 0<d := norm_pos_iff.mpr (hnonzero s hs)
  have hdist : ∀ u∈Icc (0:ℝ) 1, d≤‖f u‖ := fun u hu => hsmin hu
  obtain ⟨δ,hδ,Hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont) d hd
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt hδ
  let m := N+1
  have hm : 0<m := Nat.zero_lt_succ N
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hstep : 1/(m:ℝ)<δ := by simpa [m,Nat.cast_add,Nat.cast_one] using hN
  let g : ℝ→ℂ := fun u => f (u/(m:ℝ))
  have Hmaps : MapsTo (fun u : ℝ => u/(m:ℝ)) (Icc 0 (m:ℝ)) (Icc 0 1) := by
    intro u hu
    exact ⟨div_nonneg hu.1 hmR.le,(div_le_iff₀ hmR).2 (by simpa using hu.2)⟩
  have hg : ContinuousOn g (Icc 0 (m:ℝ)) :=
    hcont.comp' (continuous_id.div_const _).continuousOn Hmaps
  have hgz : ∀ u∈Icc 0 (m:ℝ), g u≠0 := fun u hu => hnonzero _ (Hmaps hu)
  have Hsub : ∀ k < m, Icc (k:ℝ) (k+1:ℝ) ⊆ Icc 0 (m:ℝ) := by
    intro k hk u hu
    exact ⟨(Nat.cast_nonneg k).trans hu.1,hu.2.trans (by exact_mod_cast Nat.succ_le_of_lt hk)⟩
  let raw (k : ℕ) (u : ℝ) := Complex.log ((g k)⁻¹*g u)-Complex.log ((g k)⁻¹)
  have Hrot : ∀ k < m, (g k)⁻¹≠0 := by
    intro k hk
    exact inv_ne_zero (hgz k (Hsub k hk ⟨le_rfl,by linarith⟩))
  have Hslit : ∀ k < m, ∀ u∈Icc (k:ℝ) (k+1:ℝ), (g k)⁻¹*g u∈Complex.slitPlane := by
    intro k hk u hu
    have hku : (k:ℝ)∈Icc 0 (m:ℝ) := Hsub k hk ⟨le_rfl,by linarith⟩
    have Hdu : dist (u/(m:ℝ)) ((k:ℝ)/(m:ℝ)) < δ := by
      rw [Real.dist_eq,← sub_div,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hu.1) hmR.le)]
      exact ((div_le_div_of_nonneg_right (by linarith [hu.2] : u-(k:ℝ)≤1) hmR.le)).trans_lt hstep
    have Hdiff : ‖g u-g k‖<d := Hδ _ (Hmaps (Hsub k hk hu)) _ (Hmaps hku) Hdu
    have hgn : 0<‖g k‖ := norm_pos_iff.mpr (hgz k hku)
    have E : (g k)⁻¹*g u-1=(g k)⁻¹*(g u-g k) := by
      field_simp [hgz k hku]
    have Hnorm : ‖(g k)⁻¹*g u-1‖<1 := by
      rw [E,norm_mul,norm_inv,← div_eq_inv_mul]
      exact (div_lt_iff₀ hgn).2 (by simpa using Hdiff.trans_le (hdist _ (Hmaps hku)))
    have H := Complex.mem_slitPlane_of_norm_lt_one Hnorm
    have e : 1+((g k)⁻¹*g u-1)=(g k)⁻¹*g u := by ring
    rwa [e] at H
  have Hrcont : ∀ k < m, ContinuousOn (raw k) (Icc (k:ℝ) (k+1:ℝ)) := by
    intro k hk
    exact ((continuousOn_const.mul (hg.mono (Hsub k hk))).clog (Hslit k hk)).sub continuousOn_const
  have Hrexp : ∀ k < m, ∀ u∈Icc (k:ℝ) (k+1:ℝ), Complex.exp (raw k u)=g u := by
    intro k hk u hu
    unfold raw
    rw [Complex.exp_sub,Complex.exp_log (Complex.slitPlane_ne_zero (Hslit k hk u hu)),
      Complex.exp_log (Hrot k hk)]
    field_simp [hgz k (Hsub k hk ⟨le_rfl,by linarith⟩)]
  have hginit : Complex.exp initial=g 0 := by simpa [g] using hinit
  obtain ⟨HLcont,HLexp,HL0⟩ := stitchedLog_is_lift raw g initial hm hginit Hrcont Hrexp
  let L := fun u : ℝ => stitchedLog m raw initial ((m:ℝ)*u)
  have Hmaps' : MapsTo (fun u : ℝ => (m:ℝ)*u) (Icc 0 1) (Icc 0 (m:ℝ)) := by
    intro u hu
    exact ⟨mul_nonneg hmR.le hu.1,by simpa using mul_le_mul_of_nonneg_left hu.2 hmR.le⟩
  refine ⟨L, HLcont.comp' (continuous_const.mul continuous_id).continuousOn Hmaps',?_,?_⟩
  · intro u hu
    rw [show L u=stitchedLog m raw initial ((m:ℝ)*u) from rfl,HLexp _ (Hmaps' hu)]
    unfold g
    congr 1
    field_simp [hmR.ne']
  · simpa [L] using HL0

end GlobalLogLift


section ConvexLogLift

/-- A global continuous logarithm on a convex parameter domain for an
arbitrary specified initial sheet. The construction is by straight
radial paths from one base point, not by assuming a global lift.
Continuity in the endpoint uses compactness of the path interval and
uniqueness of a logarithm lift with fixed starting value. -/
theorem exists_log_lift_convex {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul ℝ X]
    {s : Set X} (hs : Convex ℝ s) (f : X→ℂ) (hf : ContinuousOn f s)
    (hnonzero : ∀ x∈s, f x≠0) {base : X} (hbase : base∈s) (initial : ℂ)
    (hinit : Complex.exp initial=f base) :
    ∃ L : X→ℂ, ContinuousOn L s ∧ (∀ x∈s, Complex.exp (L x)=f x) ∧ L base=initial := by
  classical
  let T := Icc (0:ℝ) 1
  let g (x : s) (u : ℝ) : ℂ := f ((1-u)•base+u•(x:X))
  have hmap : ∀ x : s, MapsTo (fun u : ℝ => (1-u)•base+u•(x:X)) T s := by
    intro x u hu
    exact hs hbase x.2 (sub_nonneg.mpr hu.2) hu.1 (by ring)
  have hg : ∀ x : s, ContinuousOn (g x) T := by
    intro x
    exact hf.comp' (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).continuousOn (hmap x)
  have hgz : ∀ x : s, ∀ u∈T, g x u≠0 := fun x u hu => hnonzero _ (hmap x hu)
  have hgzero : ∀ x : s, g x 0=f base := by intro x; simp [g]
  have hgone : ∀ x : s, g x 1=f x := by intro x; simp [g]
  have HL : ∀ x : s, ∃ L : ℝ→ℂ, ContinuousOn L T ∧
      (∀ u∈T, Complex.exp (L u)=g x u) ∧ L 0=initial :=
    fun x => exists_log_lift_unit_interval (g x) initial (hg x) (hgz x)
      (by rw [hgzero]; exact hinit)
  choose lifts hLcont hLexp hLzero using HL
  let W : s→ℂ := fun x => lifts x 1
  have h1 : (1:ℝ)∈T := by norm_num [T]
  have h0 : (0:ℝ)∈T := by norm_num [T]
  have HWexp : ∀ x : s, Complex.exp (W x)=f x := fun x =>
    (hLexp x 1 h1).trans (hgone x)
  let b : s := ⟨base,hbase⟩
  have HWbase : W b=initial := by
    have E : ∀ u∈T, g b u=f base := by
      intro u _
      have H : (1-u)•base+u•base=base := by rw [← add_smul,sub_add_cancel,one_smul]
      simp [g,b,H]
    have H := logarithm_lift_difference_const (lifts b) (fun _ => initial) (hLcont b)
      continuousOn_const (fun u hu => (hLexp b u hu).trans ((E u hu).trans hinit.symm)) h1 h0
    change W b-initial=lifts b 0-initial at H
    rw [hLzero,sub_self] at H
    exact sub_eq_zero.mp H
  -- Joint continuity on the product of the convex domain with the compact
  -- path-parameter interval.
  let G : s×T→ℂ := fun z => g z.1 (z.2:ℝ)
  have Hline : Continuous (fun z : s×T => (1-(z.2:ℝ))•base+(z.2:ℝ)•(z.1:X)) :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul continuous_const).add
      ((continuous_subtype_val.comp continuous_snd).smul (continuous_subtype_val.comp continuous_fst))
  have HG : Continuous G :=
    hf.restrict.comp (Hline.subtype_mk (fun z => hmap z.1 z.2.2))
  have HGz : ∀ z, G z≠0 := fun z => hgz z.1 _ z.2.2
  haveI : CompactSpace T := isCompact_iff_compactSpace.mp isCompact_Icc
  have HWcont : Continuous W := by
    apply continuous_iff_continuousAt.mpr
    intro x0
    let R (x : s) (u : ℝ) : ℂ := g x u/g x0 u
    have Hsmall : ∀ᶠ x in 𝓝 x0, ∀ u∈T, ‖R x u-1‖<1 := by
      have HP : ∀ y : T, y∈(univ:Set T) →
          ∀ᶠ z : s×T in 𝓝 (x0,y), ‖G z/G (x0,z.2)-1‖<1 := by
        intro y _
        have Hc : ContinuousAt (fun z : s×T => G z/G (x0,z.2)) (x0,y) :=
          HG.continuousAt.div (HG.continuousAt.comp (continuousAt_const.prodMk continuousAt_snd)) (HGz _)
        have Hn : ContinuousAt (fun z : s×T => ‖G z/G (x0,z.2)-1‖) (x0,y) :=
          (Hc.sub continuousAt_const).norm
        have Hzero : ‖G (x0,y)/G (x0,y)-1‖=0 := by rw [div_self (HGz _),sub_self,norm_zero]
        exact Hn.tendsto.eventually (eventually_lt_nhds (by rw [Hzero]; norm_num))
      have HH : ∀ᶠ x : s in 𝓝 x0, ∀ y∈(univ:Set T), ‖G (x,y)/G (x0,y)-1‖<1 :=
        (isCompact_univ (X:=T)).eventually_forall_of_forall_eventually HP
      filter_upwards [HH] with x hx
      intro u hu
      exact hx (⟨u,hu⟩ : T) (mem_univ _)
    have Hloc : (fun x : s => W x0+Complex.log (f x/f x0)) =ᶠ[𝓝 x0] W := by
      filter_upwards [Hsmall] with x hx
      have Hratio : ContinuousOn (R x) T :=
        (hg x).div (hg x0) (hgz x0)
      have Hslit : ∀ u∈T, R x u∈Complex.slitPlane := by
        intro u hu
        have H := Complex.mem_slitPlane_of_norm_lt_one (hx u hu)
        have E : 1+(R x u-1)=R x u := by ring
        rwa [E] at H
      let A : ℝ→ℂ := fun u => lifts x0 u+Complex.log (R x u)
      have HAcont : ContinuousOn A T := (hLcont x0).add (Hratio.clog Hslit)
      have HAexp : ∀ u∈T, Complex.exp (A u)=g x u := by
        intro u hu
        rw [show A u=lifts x0 u+Complex.log (R x u) from rfl,Complex.exp_add,hLexp x0 u hu,
          Complex.exp_log (Complex.slitPlane_ne_zero (Hslit u hu))]
        unfold R
        field_simp [hgz x0 u hu]
      have HA0 : A 0=initial := by
        rw [show A 0=lifts x0 0+Complex.log (R x 0) from rfl,hLzero]
        have E : R x 0=1 := by unfold R; rw [hgzero,hgzero,div_self (hnonzero base hbase)]
        rw [E,Complex.log_one,add_zero]
      have H := logarithm_lift_difference_const (lifts x) A (hLcont x) HAcont
        (fun u hu => (hLexp x u hu).trans (HAexp u hu).symm) h1 h0
      rw [hLzero,HA0,sub_self] at H
      have E := sub_eq_zero.mp H
      change W x0+Complex.log (f x/f x0)=W x
      have HAone : A 1=W x0+Complex.log (f x/f x0) := by simp [A,R,W,hgone]
      rw [← HAone]
      exact E.symm
    have HR : ContinuousAt (fun x : s => f x/f x0) x0 :=
      hf.restrict.continuousAt.div continuousAt_const (hnonzero x0 x0.2)
    have Hslit : f x0/f x0∈Complex.slitPlane := by rw [div_self (hnonzero x0 x0.2)]; exact Complex.one_mem_slitPlane
    exact (continuousAt_const.add (HR.clog Hslit)).congr Hloc
  let L : X→ℂ := fun x => if hx : x∈s then W ⟨x,hx⟩ else 0
  refine ⟨L,?_,fun x hx => ?_,?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    have E : s.restrict L=W := by funext x; simp [L]
    rw [E]; exact HWcont
  · simpa [L,hx] using HWexp ⟨x,hx⟩
  · simpa [L,hbase,b] using HWbase

/-- Even without specifying a base point, a nonvanishing continuous
function on a convex set has a global continuous logarithm. Empty domains
are handled separately. -/
theorem exists_log_lift_convex_any {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul ℝ X]
    {s : Set X} (hs : Convex ℝ s) (f : X→ℂ) (hf : ContinuousOn f s)
    (hnonzero : ∀ x∈s, f x≠0) :
    ∃ L : X→ℂ, ContinuousOn L s ∧ ∀ x∈s, Complex.exp (L x)=f x := by
  by_cases he : s.Nonempty
  · obtain ⟨base,hbase⟩ := he
    obtain ⟨L,hL,Hexp,_⟩ := exists_log_lift_convex hs f hf hnonzero hbase (Complex.log (f base))
      (Complex.exp_log (hnonzero base hbase))
    exact ⟨L,hL,Hexp⟩
  · have E : s=∅ := Set.not_nonempty_iff_eq_empty.mp he
    subst s
    exact ⟨fun _=>0,by simp⟩

end ConvexLogLift


section GlobalNoncollision
open ExchangeParams GrowthStage

/-- The larger ordered chamber remains convex: inequalities are linear,
irrespective of how many pieces occur on each arc. -/
theorem globalChamber_convex {n : ℕ} (M : Fin n→ℕ) (ord : Fin n→Fin n→Prop) :
    Convex ℝ (globalChamber M ord) := by
  intro u hu v hv a b ha hb hab
  constructor
  · intro i
    change a*u i+b*v i∈Ioo 0 (M i:ℝ)
    constructor
    · exact strict_positive_combo ha hb hab (hu.1 i).1 (hv.1 i).1
    · have H := strict_positive_combo ha hb hab (sub_pos.mpr (hu.1 i).2) (sub_pos.mpr (hv.1 i).2)
      nlinarith
  · intro i j hij
    change a*u i+b*v i < a*u j+b*v j
    have H := strict_positive_combo ha hb hab (sub_pos.mpr (hu.2 i j hij)) (sub_pos.mpr (hv.2 i j hij))
    linarith

namespace GrowthStage
variable {p : ExchangeParams} {E : Type*} [DecidableEq E] (S : p.GrowthStage E)

theorem arcLocal_closed (a : ArcLabel E) {u : ℝ} (hu : u∈Icc (0:ℝ) (arcPieces S a:ℝ)) :
    arcLocal S a u∈Icc (0:ℝ) 1 := by
  let k := arcIndex S a u
  have hk : k<arcPieces S a := arcIndex_valid S a u
  have H : (k:ℝ) ≤ (⌊u⌋₊:ℝ) := by exact_mod_cast (min_le_left ⌊u⌋₊ (arcPieces S a-1))
  have Hku := H.trans (Nat.floor_le hu.1)
  change u-(k:ℝ)∈Icc 0 1
  refine ⟨sub_nonneg.mpr Hku,?_⟩
  rcases le_total ⌊u⌋₊ (arcPieces S a-1) with h|h
  · change u-((min ⌊u⌋₊ (arcPieces S a-1):ℕ):ℝ)≤1
    rw [min_eq_left h]
    linarith [Nat.lt_floor_add_one u]
  · change u-((min ⌊u⌋₊ (arcPieces S a-1):ℕ):ℝ)≤1
    rw [min_eq_right h]
    have E : ((arcPieces S a-1:ℕ):ℝ)+1=(arcPieces S a:ℝ) := by
      exact_mod_cast (Nat.sub_add_cancel (arcPieces_pos S a))
    linarith [hu.2]

theorem scale_local_closed (j : Piece) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    S.scale j*u∈Icc (0:ℝ) 1 := by
  refine ⟨mul_nonneg (S.scale_pos j).le hu.1,?_⟩
  have H := mul_le_mul_of_nonneg_left hu.2 (S.scale_pos j).le
  have H' : S.scale j*u≤S.scale j := by simpa using H
  exact H'.trans (S.scale_le_one j)

theorem arcPath_straight (o : Option E) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    arcPath S (some o) u=ray (S.straightSlope o) (S.straightLength o*u) := by
  have H := arcPath_on_closed_cell S (some o) (k:=0) (by simp [arcPieces])
    (by simpa using hu)
  simpa [slotAt,slotPath] using H

theorem arcPath_none_zero : arcPath S none 0=0 := by
  have H := arcPath_on_closed_cell S none (k:=0) (arcPieces_pos S none) (u:=0) (by norm_num)
  simpa [slotAt,slotPath,path,pieceAt,piece] using H

theorem arcPath_none_terminal : arcPath S none (arcPieces S none:ℝ)=S.tip := by
  have hk : pieceNumber S.active<arcPieces S none := Nat.lt_succ_self _
  have hmem : (arcPieces S none:ℝ)∈Icc (pieceNumber S.active:ℝ) ((pieceNumber S.active:ℝ)+1) := by
    simp [arcPieces]
  have H := arcPath_on_closed_cell S none hk hmem
  rw [H]
  simp [arcPieces,slotAt,slotPath,pieceAt_number,path,scale,tip]

/-- The globally concatenated Lε is injective on its entire closed
parameter interval. The only cross-piece equality is a common corner;
the two local endpoints correspond to the same global parameter. -/
theorem arcPath_none_injective : Set.InjOn (arcPath S none) (Icc (0:ℝ) (arcPieces S none:ℝ)) := by
  intro u hu v hv E
  let k := arcIndex S none u
  let l := arcIndex S none v
  let x := arcLocal S none u
  let y := arcLocal S none v
  have hk : k≤pieceNumber S.active := Nat.lt_succ_iff.mp (arcIndex_valid S none u)
  have hl : l≤pieceNumber S.active := Nat.lt_succ_iff.mp (arcIndex_valid S none v)
  have hk4 := hk.trans (pieceNumber_le_four S.active)
  have hl4 := hl.trans (pieceNumber_le_four S.active)
  have hx := arcLocal_closed S none hu
  have hy := arcLocal_closed S none hv
  change x∈Icc 0 1 at hx
  change y∈Icc 0 1 at hy
  have hE : p.piece (pieceAt k) (S.scale (pieceAt k)*x)=
      p.piece (pieceAt l) (S.scale (pieceAt l)*y) := E
  by_cases he : k=l
  · have H := p.piece_injective (pieceAt k) (scale_local_closed S _ hx)
      (scale_local_closed S _ hy) (by simpa [he] using hE)
    have Hxy := mul_left_cancel₀ (S.scale_pos (pieceAt l)).ne' H
    change u-(k:ℝ)=v-(l:ℝ) at Hxy
    rw [he] at Hxy
    linarith
  · rcases lt_or_gt_of_ne he with hkl|hlk
    · have Hnum : pieceNumber (pieceAt k)<pieceNumber (pieceAt l) := by
        rw [pieceNumber_pieceAt hk4,pieceNumber_pieceAt hl4]; exact hkl
      obtain ⟨Hadj,Hx,Hy⟩ := p.ordered_piece_intersection _ _ Hnum
        (scale_local_closed S _ hx) (scale_local_closed S _ hy) hE
      rw [pieceNumber_pieceAt hk4,pieceNumber_pieceAt hl4] at Hadj
      have Hxy : y=0 := (mul_eq_zero.mp Hy).resolve_left (S.scale_pos _).ne'
      have Hxx : x=1 := by
        have H := mul_le_mul_of_nonneg_right (S.scale_le_one (pieceAt k)) hx.1
        rw [Hx,one_mul] at H
        linarith [hx.2]
      have He' : (k:ℝ)+1=(l:ℝ) := by exact_mod_cast Hadj
      change u-(k:ℝ)=1 at Hxx
      change v-(l:ℝ)=0 at Hxy
      linarith
    · have Hnum : pieceNumber (pieceAt l)<pieceNumber (pieceAt k) := by
        rw [pieceNumber_pieceAt hk4,pieceNumber_pieceAt hl4]; exact hlk
      obtain ⟨Hadj,Hy,Hx⟩ := p.ordered_piece_intersection _ _ Hnum
        (scale_local_closed S _ hy) (scale_local_closed S _ hx) hE.symm
      rw [pieceNumber_pieceAt hk4,pieceNumber_pieceAt hl4] at Hadj
      have Hxx : x=0 := (mul_eq_zero.mp Hx).resolve_left (S.scale_pos _).ne'
      have Hyy : y=1 := by
        have H := mul_le_mul_of_nonneg_right (S.scale_le_one (pieceAt l)) hy.1
        rw [Hy,one_mul] at H
        linarith [hy.2]
      have He' : (l:ℝ)+1=(k:ℝ) := by exact_mod_cast Hadj
      change u-(k:ℝ)=0 at Hxx
      change v-(l:ℝ)=1 at Hyy
      linarith

theorem arcPath_injective (a : ArcLabel E) :
    Set.InjOn (arcPath S a) (Icc (0:ℝ) (arcPieces S a:ℝ)) := by
  cases a with
  | none => exact arcPath_none_injective S
  | some o =>
    intro u hu v hv E
    have hu' : u∈Icc (0:ℝ) 1 := by simpa [arcPieces] using hu
    have hv' : v∈Icc (0:ℝ) 1 := by simpa [arcPieces] using hv
    rw [arcPath_straight S o hu',arcPath_straight S o hv'] at E
    exact mul_left_cancel₀ (S.straightLength_pos o).ne' (ray_injective _ E)

/-- The true concatenated exchanged arc misses every other straight ray
at every positive parameter on that straight ray. -/
theorem arcPath_none_straight_disjoint (o : Option E) {u v : ℝ}
    (hu : u∈Icc (0:ℝ) (arcPieces S none:ℝ)) (hv : v∈Ioc (0:ℝ) 1) :
    arcPath S none u≠arcPath S (some o) v := by
  have hv' : v∈Icc (0:ℝ) 1 := ⟨hv.1.le,hv.2⟩
  rw [arcPath_straight S o hv']
  let j := pieceAt (arcIndex S none u)
  have H := scale_local_closed S j (arcLocal_closed S none hu)
  change p.piece j (S.scale j*arcLocal S none u)≠ray (S.straightSlope o) (S.straightLength o*v)
  cases o with
  | none =>
    apply p.horizontal_ray_disjoint j H
    exact ⟨mul_pos p.x_pos hv.1,by simpa using mul_le_mul_of_nonneg_left hv.2 p.x_pos.le⟩
  | some e => exact p.other_ray_disjoint j H (mul_pos (S.length_pos e) hv.1) (S.external e)

theorem distinct_arcs_disjoint {a b : ArcLabel E} (hab : a≠b) {u v : ℝ}
    (hu : u∈Ioc (0:ℝ) (arcPieces S a:ℝ)) (hv : v∈Ioc (0:ℝ) (arcPieces S b:ℝ)) :
    arcPath S a u≠arcPath S b v := by
  cases a with
  | none =>
    cases b with
    | none => contradiction
    | some o => exact arcPath_none_straight_disjoint S o ⟨hu.1.le,hu.2⟩ (by simpa [arcPieces] using hv)
  | some o =>
    cases b with
    | none => exact (arcPath_none_straight_disjoint S o ⟨hv.1.le,hv.2⟩ (by simpa [arcPieces] using hu)).symm
    | some q =>
      have hu' : u∈Ioc (0:ℝ) 1 := by simpa [arcPieces] using hu
      have hv' : v∈Ioc (0:ℝ) 1 := by simpa [arcPieces] using hv
      rw [arcPath_straight S o ⟨hu'.1.le,hu'.2⟩,arcPath_straight S q ⟨hv'.1.le,hv'.2⟩]
      exact distinct_ray_disjoint (S.straightSlope_injective.ne (fun h => hab (congrArg some h)))
        (mul_pos (S.straightLength_pos o) hu'.1)

theorem arcPath_zero (a : ArcLabel E) : arcPath S a 0=0 := by
  cases a with
  | none => exact arcPath_none_zero S
  | some o => rw [arcPath_straight S o (by norm_num),mul_zero,ray_zero]

/-- Every actual puncture except zero is the terminal point of exactly
one actual arc. -/
def endpointArc : StagePuncture E→ArcLabel E
  | Sum.inl _ => none
  | Sum.inr o => some o

theorem puncture_endpoint (q : StagePuncture E) (hq : q≠Sum.inl false) :
    S.puncture q=arcPath S (endpointArc q) (arcPieces S (endpointArc q):ℝ) := by
  cases q with
  | inl q =>
    cases q
    · contradiction
    · exact (arcPath_none_terminal S).symm
  | inr o =>
    cases o <;> simp [endpointArc,arcPieces,arcPath_straight S _ (show (1:ℝ)∈Icc 0 1 by norm_num),
      puncture,straightSlope,straightLength]

/-- All actual global puncture differences are nonzero in the chamber,
including on internal corner parameter faces. -/
theorem arcPath_avoids_puncture (a : ArcLabel E) (q : StagePuncture E)
    {u : ℝ} (hu : u∈Ioo (0:ℝ) (arcPieces S a:ℝ)) : arcPath S a u≠S.puncture q := by
  by_cases hq : q=Sum.inl false
  · subst q
    intro H
    have h : arcPath S a u=arcPath S a 0 := H.trans (arcPath_zero S a).symm
    have H0 : (0:ℝ)∈Icc 0 (arcPieces S a:ℝ) := ⟨le_rfl,Nat.cast_nonneg _⟩
    have H' := arcPath_injective S a ⟨hu.1.le,hu.2.le⟩ H0 h
    linarith [hu.1]
  · rw [puncture_endpoint S q hq]
    by_cases ha : a=endpointArc q
    · subst a
      intro H
      have H1 : (arcPieces S (endpointArc q):ℝ)∈Icc (0:ℝ) (arcPieces S (endpointArc q):ℝ) :=
        ⟨Nat.cast_nonneg _,le_rfl⟩
      have H' := arcPath_injective S _ ⟨hu.1.le,hu.2.le⟩ H1 H
      linarith [hu.2]
    · exact distinct_arcs_disjoint S ha ⟨hu.1,hu.2.le⟩
        ⟨by exact_mod_cast arcPieces_pos S (endpointArc q),le_rfl⟩

/-- Actual global pair differences are nonzero on the same true
ordered chamber, even when some integration coordinates are corners. -/
theorem global_pair_nonzero {n : ℕ} (a : Fin n→ArcLabel E)
    {t : Fin n→ℝ} (ht : t∈globalChamber (fun i => arcPieces S (a i)) (arcOrder a))
    {i j : Fin n} (hij : i<j) :
    arcPath S (a i) (t i)≠arcPath S (a j) (t j) := by
  by_cases h : a i=a j
  · intro E
    have Horder := ht.2 i j ⟨hij,h⟩
    have Hu : t i∈Icc 0 (arcPieces S (a i):ℝ) := ⟨(ht.1 i).1.le,(ht.1 i).2.le⟩
    have Hv : t j∈Icc 0 (arcPieces S (a i):ℝ) := by rw [h]; exact ⟨(ht.1 j).1.le,(ht.1 j).2.le⟩
    rw [← h] at E
    have H := arcPath_injective S (a i) Hu Hv E
    linarith
  · exact distinct_arcs_disjoint S h ⟨(ht.1 i).1,(ht.1 i).2.le⟩ ⟨(ht.1 j).1,(ht.1 j).2.le⟩

theorem global_path_continuousOn {n : ℕ} (a : Fin n→ArcLabel E) (i : Fin n) :
    ContinuousOn (fun t => arcPath S (a i) (t i))
      (globalChamber (fun i => arcPieces S (a i)) (arcOrder a)) :=
  (arcPath_continuousOn S (a i)).comp' (continuous_apply i).continuousOn (fun t ht =>
    ⟨(ht.1 i).1.le,(ht.1 i).2.le⟩)

end GrowthStage
end GlobalNoncollision


section CoherentActualSheets
open ExchangeParams GrowthStage AVCheck.ActualExchangeChambers

theorem unitChamber_contains_orderedPoint {n : ℕ} (ord : Fin n→Fin n→Prop)
    (hord : ∀ i j, ord i j → i<j) :
    orderedPoint ∈ unitChamber ord :=
  ⟨orderedPoint_mem,fun i j hij => orderedPoint_strict (hord i j hij)⟩

theorem closure_unitChamber_unitBox {n : ℕ} (ord : Fin n→Fin n→Prop) :
    closure (unitChamber ord) ⊆ {t : Fin n→ℝ | ∀ i, t i∈Icc (0:ℝ) 1} := by
  have E : {t : Fin n→ℝ | ∀ i, t i∈Icc (0:ℝ) 1}=⋂ i, {t | t i∈Icc (0:ℝ) 1} := by
    ext t; simp
  apply closure_minimal
  · intro t ht i; exact ⟨(ht.1 i).1.le,(ht.1 i).2.le⟩
  · rw [E]
    exact isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)

theorem cellTranslate_continuous {n : ℕ} {M : Fin n→ℕ} (k : CellIndex M) :
    Continuous (cellTranslate k) := continuous_id.add continuous_const

/-- Local rotations remain in the slit plane at every nonzero boundary
value of a cell: Re≥0 extends by continuity. This avoids an invalid use
of a principal log across its negative-real cut at a corner. -/
theorem slitPlane_on_closure_of_halfplane {X : Type*} [TopologicalSpace X]
    {s : Set X} (F : X→ℂ) (rot : ℂ) (hF : Continuous F) (hrot : rot≠0)
    (hpos : ∀ u∈s, 0<(rot*F u).re) {u : X} (hu : u∈closure s) (hne : F u≠0) :
    rot*F u∈Complex.slitPlane := by
  have Hclosed : IsClosed {x : X | 0≤(rot*F x).re} :=
    isClosed_le continuous_const (Complex.continuous_re.comp (continuous_const.mul hF))
  have H : 0≤(rot*F u).re :=
    closure_minimal (fun x hx => (hpos x hx).le) Hclosed hu
  rcases lt_or_eq_of_le H with hp|he
  · exact Or.inl hp
  · right
    intro hi
    have Hzero : rot*F u=0 := Complex.ext (by simpa using he.symm) (by simpa using hi)
    exact mul_ne_zero hrot hne Hzero

/-- A global sheet on a convex chamber differs from a local rotated sheet
by exactly a constant logarithmic period. Equality continues up to
noncollision corner points where the rotation remains in its slit plane. -/
theorem local_sheet_constant_and_boundary {X : Type*} [TopologicalSpace X]
    [AddCommGroup X] [Module ℝ X] [ContinuousAdd X] [ContinuousSMul ℝ X]
    {s U : Set X} (hs : Convex ℝ s) (hsU : s⊆U) (F L : X→ℂ) (rot : ℂ)
    (hF : Continuous F) (hL : ContinuousOn L U)
    (hpos : ∀ u∈s, 0<(rot*F u).re)
    (hexp : ∀ u∈U, Complex.exp (L u)=F u)
    (hne : ∀ u∈U, F u≠0) {sample : X} (hsample : sample∈s) :
    ∃ shift : ℂ, Complex.exp shift=1 ∧
      ∀ u∈closure s ∩ U, L u=halfplaneLog rot (F u)+shift := by
  have hrot : rot≠0 := by
    intro E
    have H := hpos sample hsample
    rw [E,zero_mul,Complex.zero_re] at H
    exact lt_irrefl _ H
  let raw : X→ℂ := fun u => halfplaneLog rot (F u)
  let shift := L sample-raw sample
  have Hrawexp : ∀ u∈s, Complex.exp (raw u)=F u :=
    fun u hu => halfplaneLog_exp hrot (hpos u hu)
  have Hshift : Complex.exp shift=1 := by
    rw [show shift=L sample-raw sample from rfl,Complex.exp_sub,hexp sample (hsU hsample),
      Hrawexp sample hsample,div_self (hne sample (hsU hsample))]
  have Hrawcont : ContinuousOn raw s :=
    halfplaneLog_continuousOn s F rot hF.continuousOn hpos
  have Hlocal : EqOn L (fun u => raw u+shift) s := by
    intro u hu
    have E := log_branch_difference_convex hs L raw (hL.mono hsU) Hrawcont
      (fun t ht => (hexp t (hsU ht)).trans (Hrawexp t ht).symm) hu hsample
    unfold shift
    linear_combination E
  let D := closure s ∩ U
  have Hrawclosed : ContinuousOn raw D :=
    ((continuousOn_const.mul hF.continuousOn).clog
      (fun u hu => slitPlane_on_closure_of_halfplane F rot hF hrot hpos hu.1 (hne u hu.2))).sub continuousOn_const
  exact ⟨shift,Hshift,Hlocal.of_subset_closure (hL.mono inter_subset_right)
    (Hrawclosed.add continuousOn_const) (fun u hu => ⟨subset_closure hu,hsU hu⟩) inter_subset_left⟩

namespace GrowthStage
variable {p : ExchangeParams} {E : Type*} [DecidableEq E] (S : p.GrowthStage E)

def globalPunctureDistance {n : ℕ} (a : Fin n→ArcLabel E)
    (t : Fin n→ℝ) (i : Fin n) (q : StagePuncture E) :=
  arcPath S (a i) (t i)-S.puncture q

def globalPairDistance {n : ℕ} (a : Fin n→ArcLabel E)
    (t : Fin n→ℝ) (q : Fin n×Fin n) :=
  arcPath S (a q.1) (t q.1)-arcPath S (a q.2) (t q.2)

/-- All actual global puncture and pair logs exist on the complete
ordered chamber, including every internal corner. The proof invokes the
constructive convex log-lift theorem above. -/
theorem global_period_log_sheets {n : ℕ} (a : Fin n→ArcLabel E)
    (pairs : Finset (Fin n×Fin n)) (hpairs : ∀ q∈pairs, q.1<q.2) :
    let G := globalChamber (fun i => arcPieces S (a i)) (arcOrder a)
    ∃ L : (Fin n→ℝ)→Fin n→StagePuncture E→ℂ,
    ∃ LP : (Fin n→ℝ)→(Fin n×Fin n)→ℂ,
      (∀ i j, ContinuousOn (fun t => L t i j) G) ∧
      (∀ q∈pairs, ContinuousOn (fun t => LP t q) G) ∧
      (∀ t∈G, ∀ i j, Complex.exp (L t i j)=globalPunctureDistance S a t i j) ∧
      (∀ t∈G, ∀ q∈pairs, Complex.exp (LP t q)=globalPairDistance S a t q) := by
  classical
  let G := globalChamber (fun i => arcPieces S (a i)) (arcOrder a)
  have Hcv : Convex ℝ G := globalChamber_convex _ _
  have HP : ∀ i j, ∃ L : (Fin n→ℝ)→ℂ, ContinuousOn L G ∧
      ∀ t∈G, Complex.exp (L t)=globalPunctureDistance S a t i j := by
    intro i j
    exact exists_log_lift_convex_any Hcv _
      ((global_path_continuousOn S a i).sub continuousOn_const)
      (fun t ht => sub_ne_zero.mpr (arcPath_avoids_puncture S (a i) j (ht.1 i)))
  have HQ : ∀ q : Fin n×Fin n, ∃ L : (Fin n→ℝ)→ℂ,
      q∈pairs → ContinuousOn L G ∧ ∀ t∈G, Complex.exp (L t)=globalPairDistance S a t q := by
    intro q
    by_cases hq : q∈pairs
    · obtain ⟨L,HL,HE⟩ := exists_log_lift_convex_any Hcv _
        ((global_path_continuousOn S a q.1).sub (global_path_continuousOn S a q.2))
        (fun t ht => sub_ne_zero.mpr (global_pair_nonzero S a ht (hpairs q hq)))
      exact ⟨L,fun _ => ⟨HL,HE⟩⟩
    · exact ⟨fun _ => 0,fun h => (hq h).elim⟩
  choose L hL hExp using HP
  choose LP hLP using HQ
  exact ⟨fun t i j => L i j t,fun t q => LP q t,hL,fun q hq => (hLP q hq).1,
    fun t ht i j => hExp i j t ht,fun t ht q hq => (hLP q hq).2 t ht⟩

/-- A translated **closed** cell argument uses the same actual path
value, including at any noncollision corner. -/
theorem arcPath_closed_translate {n : ℕ} (a : Fin n→ArcLabel E) (k : cellOf S a)
    (t : Fin n→ℝ) (i : Fin n) (hi : t i∈Icc (0:ℝ) 1) :
    arcPath S (a i) (cellTranslate k t i)=S.slotPath (slotOf S a k i) (t i) := by
  have H : cellTranslate k t i∈Icc ((k i).val:ℝ) ((k i).val+1:ℝ) := by
    rw [cellTranslate_apply]
    exact ⟨by linarith [hi.1],by linarith [hi.2]⟩
  rw [arcPath_on_closed_cell S _ (k i).isLt H,cellTranslate_apply,add_sub_cancel_right]
  rfl

theorem arcVelocity_closed_translate {n : ℕ} (a : Fin n→ArcLabel E) (k : cellOf S a)
    (t : Fin n→ℝ) (i : Fin n) (hi : t i∈Icc (0:ℝ) 1) :
    arcVelocity S (a i) (cellTranslate k t i)=S.movingVelocity (slotOf S a k i) S.τ (t i) := by
  have H : cellTranslate k t i∈Icc ((k i).val:ℝ) ((k i).val+1:ℝ) := by
    rw [cellTranslate_apply]
    exact ⟨by linarith [hi.1],by linarith [hi.2]⟩
  rw [arcVelocity_on_closed_cell S _ (k i).isLt H,cellTranslate_apply,add_sub_cancel_right]
  rfl

def localPunctureDistance {n : ℕ} (a : Fin n→ArcLabel E) (k : cellOf S a)
    (t : Fin n→ℝ) (i : Fin n) (q : StagePuncture E) :=
  S.slotPath (slotOf S a k i) (t i)-S.puncture q

def localPairDistance {n : ℕ} (a : Fin n→ArcLabel E) (k : cellOf S a)
    (t : Fin n→ℝ) (q : Fin n×Fin n) :=
  S.slotPath (slotOf S a k q.1) (t q.1)-S.slotPath (slotOf S a k q.2) (t q.2)

/-- Noncollision closure of a genuine cell: includes all internal piece
joins which still lie in the strict global ordered chamber. -/
def cellBoundaryDomain {n : ℕ} (a : Fin n→ArcLabel E) (k : cellOf S a) :=
  closure (unitChamber (mixedCellOrder (slotOf S a k))) ∩
    cellTranslate k ⁻¹' globalChamber (fun i => arcPieces S (a i)) (arcOrder a)

theorem openCell_subset_boundaryDomain {n : ℕ} (a : Fin n→ArcLabel E) (k : cellOf S a)
    (hk : admissibleCell (arcOrder a) k) :
    unitChamber (mixedCellOrder (slotOf S a k)) ⊆ cellBoundaryDomain S a k := by
  intro t ht
  refine ⟨subset_closure ht,?_⟩
  have E := cellTranslate_preimage (arcOrder a) k
  rw [if_pos hk,localOrder_eq_mixed S] at E
  rw [← E] at ht
  exact ht.1

theorem localPuncture_eq_global_boundary {n : ℕ} (a : Fin n→ArcLabel E) (k : cellOf S a)
    (t : Fin n→ℝ) (ht : t∈cellBoundaryDomain S a k) (i : Fin n) (q : StagePuncture E) :
    localPunctureDistance S a k t i q=globalPunctureDistance S a (cellTranslate k t) i q := by
  rw [localPunctureDistance,globalPunctureDistance,
    arcPath_closed_translate S a k t i (closure_unitChamber_unitBox _ ht.1 i)]

theorem localPair_eq_global_boundary {n : ℕ} (a : Fin n→ArcLabel E) (k : cellOf S a)
    (t : Fin n→ℝ) (ht : t∈cellBoundaryDomain S a k) (q : Fin n×Fin n) :
    localPairDistance S a k t q=globalPairDistance S a (cellTranslate k t) q := by
  rw [localPairDistance,globalPairDistance,
    arcPath_closed_translate S a k t q.1 (closure_unitChamber_unitBox _ ht.1 q.1),
    arcPath_closed_translate S a k t q.2 (closure_unitChamber_unitBox _ ht.1 q.2)]

/-- One global sheet gives constant shifts on every cell, simultaneously,
with equality also on the entire noncollision closure of each cell.
Consequently the adjacent-cell branch values agree at every admissible
shared corner, and the arbitrary constant-sheet hypothesis of R5's
local analytic period theorem is now instantiated. -/
theorem global_sheet_shifts {n : ℕ} (a : Fin n→ArcLabel E)
    (pairs : Finset (Fin n×Fin n)) (hpairs : ∀ q∈pairs, q.1<q.2)
    (L : (Fin n→ℝ)→Fin n→StagePuncture E→ℂ)
    (LP : (Fin n→ℝ)→(Fin n×Fin n)→ℂ)
    (hL : ∀ i j, ContinuousOn (fun t => L t i j) (globalChamber (fun i => arcPieces S (a i)) (arcOrder a)))
    (hLP : ∀ q∈pairs, ContinuousOn (fun t => LP t q) (globalChamber (fun i => arcPieces S (a i)) (arcOrder a)))
    (hexp : ∀ t∈globalChamber (fun i => arcPieces S (a i)) (arcOrder a), ∀ i j,
      Complex.exp (L t i j)=globalPunctureDistance S a t i j)
    (hexpp : ∀ t∈globalChamber (fun i => arcPieces S (a i)) (arcOrder a), ∀ q∈pairs,
      Complex.exp (LP t q)=globalPairDistance S a t q)
    (k : cellOf S a) (hk : admissibleCell (arcOrder a) k) :
    ∃ sp : Fin n→StagePuncture E→ℂ, ∃ sq : (Fin n×Fin n)→ℂ,
      (∀ i j, Complex.exp (sp i j)=1) ∧ (∀ q∈pairs, Complex.exp (sq q)=1) ∧
      (∀ t∈cellBoundaryDomain S a k, ∀ i j,
        L (cellTranslate k t) i j=halfplaneLog (S.slotPunctureRotation (slotOf S a k i) j)
          (localPunctureDistance S a k t i j)+sp i j) ∧
      (∀ t∈cellBoundaryDomain S a k, ∀ q∈pairs,
        LP (cellTranslate k t) q=halfplaneLog (S.slotPairRotation (slotOf S a k q.1) (slotOf S a k q.2))
          (localPairDistance S a k t q)+sq q) := by
  classical
  let C := unitChamber (mixedCellOrder (slotOf S a k))
  let U := cellBoundaryDomain S a k
  have Hsub : C⊆U := openCell_subset_boundaryDomain S a k hk
  have Hsubset : U⊆closure C := inter_subset_left
  have Hcv : Convex ℝ C := unitChamber_convex _
  have Hsample : orderedPoint∈C := unitChamber_contains_orderedPoint _ (fun i j h => h.1)
  have HP : ∀ i j, ∃ sp:ℂ, Complex.exp sp=1 ∧ ∀ t∈U,
      L (cellTranslate k t) i j=halfplaneLog (S.slotPunctureRotation (slotOf S a k i) j)
        (localPunctureDistance S a k t i j)+sp := by
    intro i j
    have Hne : ∀ t∈U, localPunctureDistance S a k t i j≠0 := by
      intro t ht
      rw [localPuncture_eq_global_boundary S a k t ht]
      exact sub_ne_zero.mpr (arcPath_avoids_puncture S (a i) j (ht.2.1 i))
    obtain ⟨shift,hs,Heq⟩ := local_sheet_constant_and_boundary (s:=C) (U:=U) Hcv Hsub
      (fun t => localPunctureDistance S a k t i j) (fun t => L (cellTranslate k t) i j)
      (S.slotPunctureRotation (slotOf S a k i) j)
      (((S.slotPath_continuous _).comp (continuous_apply i)).sub continuous_const)
      ((hL i j).comp' (cellTranslate_continuous k).continuousOn (fun t ht => ht.2))
      (fun t ht => S.slotPunctureRotation_positive _ (slotOf_valid S a k i) j (ht.1 i))
      (fun t ht => (hexp _ ht.2 i j).trans (localPuncture_eq_global_boundary S a k t ht i j).symm)
      Hne Hsample
    exact ⟨shift,hs,fun t ht => Heq t ⟨Hsubset ht,ht⟩⟩
  have HQ : ∀ q : Fin n×Fin n, ∃ sq:ℂ, q∈pairs →
      Complex.exp sq=1 ∧ ∀ t∈U,
      LP (cellTranslate k t) q=halfplaneLog (S.slotPairRotation (slotOf S a k q.1) (slotOf S a k q.2))
        (localPairDistance S a k t q)+sq := by
    intro q
    by_cases hq : q∈pairs
    · have Hne : ∀ t∈U, localPairDistance S a k t q≠0 := by
        intro t ht
        rw [localPair_eq_global_boundary S a k t ht]
        exact sub_ne_zero.mpr (global_pair_nonzero S a ht.2 (hpairs q hq))
      obtain ⟨shift,hs,Heq⟩ := local_sheet_constant_and_boundary (s:=C) (U:=U) Hcv Hsub
        (fun t => localPairDistance S a k t q) (fun t => LP (cellTranslate k t) q)
        (S.slotPairRotation (slotOf S a k q.1) (slotOf S a k q.2))
        (((S.slotPath_continuous _).comp (continuous_apply q.1)).sub
          ((S.slotPath_continuous _).comp (continuous_apply q.2)))
        ((hLP q hq).comp' (cellTranslate_continuous k).continuousOn (fun t ht => ht.2))
        (fun t ht => S.slotPairRotation_positive _ _ (admissible_slot_ordered S a k hk _ _ (hpairs q hq))
          (ht.1 q.1) (ht.1 q.2) (fun e => ht.2 _ _ ⟨hpairs q hq,e⟩))
        (fun t ht => (hexpp _ ht.2 q hq).trans (localPair_eq_global_boundary S a k t ht q).symm)
        Hne Hsample
      exact ⟨shift,fun _ => ⟨hs,fun t ht => Heq t ⟨Hsubset ht,ht⟩⟩⟩
    · exact ⟨0,fun h => (hq h).elim⟩
  choose sp hsp hEq using HP
  choose sq hsq using HQ
  exact ⟨sp,sq,hsp,fun q hq => (hsq q hq).1,fun t ht i j => hEq i j t ht,
    fun t ht q hq => (hsq q hq).2 t ht⟩

end GrowthStage
end CoherentActualSheets


section TimeDependentGlobalSheets
open ExchangeParams GrowthStage
namespace GrowthStage
variable {p : ExchangeParams} {E : Type*} [DecidableEq E] (S : p.GrowthStage E)

/-- Change only the active length, keeping the entire stage's piece
structure, ray labels and fixed external endpoints unchanged. -/
def stageAtTime (τ : ℝ) (hτ : τ∈Ioc (0:ℝ) 1) : p.GrowthStage E :=
  {S with τ:=τ, hτ:=hτ}

def movingArcPath (a : ArcLabel E) (τ u : ℝ) : ℂ :=
  S.movingPath (slotAt S a (arcIndex S a u)) τ (arcLocal S a u)
def movingArcVelocity (a : ArcLabel E) (τ u : ℝ) : ℂ :=
  S.movingVelocity (slotAt S a (arcIndex S a u)) τ (arcLocal S a u)
def movingArcTangent (a : ArcLabel E) (τ u : ℝ) : ℂ :=
  S.movingTangent (slotAt S a (arcIndex S a u)) τ (arcLocal S a u)

theorem arcPieces_stageAtTime (a : ArcLabel E) (τ : ℝ) (hτ : τ∈Ioc (0:ℝ) 1) :
    arcPieces (stageAtTime S τ hτ) a=arcPieces S a := by cases a <;> rfl

theorem slotPath_stageAtTime (j : Slot E) (τ u : ℝ) (hτ : τ∈Ioc (0:ℝ) 1) :
    (stageAtTime S τ hτ).slotPath j u=S.movingPath j τ u := by
  cases j with
  | inl j =>
    by_cases h : j=S.active <;>
      simp [stageAtTime,slotPath,path,scale,movingPath,h,grow]
  | inr o => simp [slotPath,stageAtTime,movingPath,straightSlope,straightLength]

theorem movingArcPath_stageAtTime (a : ArcLabel E) (τ u : ℝ) (hτ : τ∈Ioc (0:ℝ) 1) :
    movingArcPath S a τ u=arcPath (stageAtTime S τ hτ) a u := by
  have E : arcIndex (stageAtTime S τ hτ) a u=arcIndex S a u := by
    unfold arcIndex; rw [arcPieces_stageAtTime]
  simp only [movingArcPath,arcPath,arcLocal,E]
  rw [← slotPath_stageAtTime S _ τ _ hτ]
  rfl

theorem puncture_stageAtTime (q : StagePuncture E) (τ : ℝ) (hτ : τ∈Ioc (0:ℝ) 1) :
    (stageAtTime S τ hτ).puncture q=S.movingPuncture q τ := by
  cases q with
  | inl b => cases b <;> rfl
  | inr o => cases o <;> rfl

/-- The actual corner positions coincide for every real growth parameter,
including the degenerate length-zero endpoint. -/
theorem movingSlot_joint (a : ArcLabel E) {k : ℕ} (hk : k+1<arcPieces S a) (τ : ℝ) :
    S.movingPath (slotAt S a k) τ 1=S.movingPath (slotAt S a (k+1)) τ 0 := by
  cases a with
  | none =>
    have H : k+1≤pieceNumber S.active := Nat.lt_succ_iff.mp hk
    have H4 : pieceNumber S.active≤4 := pieceNumber_le_four _
    have Hk : k<4 := by omega
    have hne : pieceAt k≠S.active := by
      intro e
      have E := congrArg pieceNumber e
      rw [pieceNumber_pieceAt (by omega)] at E
      omega
    by_cases hnext : pieceAt (k+1)=S.active
    · simp [movingPath,slotAt,slotPath,path,scale,hne,hnext,grow_zero_left,pieceAt_joint (p:=p) k Hk]
    · simp [movingPath,slotAt,slotPath,path,scale,hne,hnext,pieceAt_joint (p:=p) k Hk]
  | some a => simp [arcPieces] at hk

theorem movingArcPath_on_closed_cell (a : ArcLabel E) {k : ℕ} (hk : k<arcPieces S a)
    (τ : ℝ) {u : ℝ} (hu : u∈Icc (k:ℝ) (k+1:ℝ)) :
    movingArcPath S a τ u=S.movingPath (slotAt S a k) τ (u-k) := by
  rcases lt_or_eq_of_le hu.2 with H|H
  · simp [movingArcPath,arcLocal,arcIndex_on_cell S a hk ⟨hu.1,H⟩]
  · subst u
    rw [movingArcPath,arcLocal,arcIndex_at_joint S a hk]
    by_cases hl : k+1<arcPieces S a
    · have E : min (k+1) (arcPieces S a-1)=k+1 := min_eq_left (by omega)
      rw [E]
      push_cast
      simp only [sub_self]
      have He : (k:ℝ)+1-k=1 := by ring
      rw [He,movingSlot_joint S a hl τ]
    · have E : min (k+1) (arcPieces S a-1)=k := by omega
      rw [E]

theorem movingPath_joint_continuous (j : Slot E) :
    Continuous (fun z : ℝ×ℝ => S.movingPath j z.1 z.2) := by
  by_cases h : j=Sum.inl S.active
  · simpa [movingPath,h,grow] using (p.continuous_piece S.active).comp
      (continuous_fst.mul continuous_snd)
  · simpa [movingPath,h] using (S.slotPath_continuous j).comp continuous_snd

/-- Simultaneous time/parameter continuity of the actual concatenated
moving path, with its genuine internal joints. -/
theorem movingArcPath_joint_continuous (a : ArcLabel E) :
    ContinuousOn (fun z : ℝ×ℝ => movingArcPath S a z.1 z.2)
      (univ ×ˢ Icc (0:ℝ) (arcPieces S a:ℝ)) := by
  let F := fun z : ℝ×ℝ => movingArcPath S a z.1 z.2
  let m := arcPieces S a
  have Hpiece : ∀ k < m, ContinuousOn F (univ ×ˢ Icc (k:ℝ) (k+1:ℝ)) := by
    intro k hk
    exact ((movingPath_joint_continuous S (slotAt S a k)).comp
      (continuous_fst.prodMk (continuous_snd.sub continuous_const))).continuousOn.congr
        (fun z hz => movingArcPath_on_closed_cell S a hk z.1 hz.2)
  have H : ∀ M ≤ m, ContinuousOn F (univ ×ˢ Icc (0:ℝ) (M:ℝ)) := by
    intro M hM
    induction M with
    | zero =>
      have Hsub : (univ:Set ℝ)×ˢ Icc (0:ℝ) ((0:ℕ):ℝ) ⊆ univ×ˢ Icc (0:ℝ) (0+1:ℝ) := by
        intro z hz
        have H0 : z.2=0 := by simpa using hz.2
        exact ⟨mem_univ _,by simp [H0]⟩
      apply (Hpiece 0 (arcPieces_pos S a)).mono
      simpa using Hsub
    | succ j ih =>
      have E : (univ:Set ℝ)×ˢ Icc (0:ℝ) (↑(j+1):ℝ) =
          (univ×ˢ Icc 0 (j:ℝ))∪(univ×ˢ Icc (j:ℝ) ((j:ℝ)+1)) := by
        push_cast
        ext z
        simp only [mem_prod,mem_univ,true_and,mem_Icc,mem_union]
        constructor
        · rintro ⟨h0,h1⟩
          rcases le_total z.2 (j:ℝ) with h|h
          · exact Or.inl ⟨h0,h⟩
          · exact Or.inr ⟨h,h1⟩
        · rintro (⟨h0,h1⟩|⟨h0,h1⟩) <;> constructor <;> linarith [show 0≤(j:ℝ) by positivity]
      rw [E]
      exact (ih (Nat.le_of_succ_le hM)).union_isClosed (isClosed_univ.prod isClosed_Icc)
        (isClosed_univ.prod isClosed_Icc) (Hpiece j (Nat.lt_of_succ_le hM))
  exact H m le_rfl

def timeDomain {n : ℕ} (a : Fin n→ArcLabel E) : Set (ℝ×(Fin n→ℝ)) :=
  Ioc (0:ℝ) 1 ×ˢ globalChamber (fun i => arcPieces S (a i)) (arcOrder a)

theorem timeDomain_convex {n : ℕ} (a : Fin n→ArcLabel E) : Convex ℝ (timeDomain S a) :=
  (convex_Ioc _ _).prod (globalChamber_convex _ _)

def movingGlobalPunctureDistance {n : ℕ} (a : Fin n→ArcLabel E)
    (z : ℝ×(Fin n→ℝ)) (i : Fin n) (q : StagePuncture E) :=
  movingArcPath S (a i) z.1 (z.2 i)-S.movingPuncture q z.1
def movingGlobalPairDistance {n : ℕ} (a : Fin n→ArcLabel E)
    (z : ℝ×(Fin n→ℝ)) (q : Fin n×Fin n) :=
  movingArcPath S (a q.1) z.1 (z.2 q.1)-movingArcPath S (a q.2) z.1 (z.2 q.2)

theorem movingGlobalPath_continuousOn {n : ℕ} (a : Fin n→ArcLabel E) (i : Fin n) :
    ContinuousOn (fun z : ℝ×(Fin n→ℝ) => movingArcPath S (a i) z.1 (z.2 i)) (timeDomain S a) := by
  let P : (ℝ×(Fin n→ℝ))→ℝ×ℝ := fun z => (z.1,z.2 i)
  have hP : Continuous P := continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)
  have HM : MapsTo P (timeDomain S a) (univ×ˢ Icc (0:ℝ) (arcPieces S (a i):ℝ)) := by
    intro z hz
    exact ⟨mem_univ _,⟨(hz.2.1 i).1.le,(hz.2.1 i).2.le⟩⟩
  exact (movingArcPath_joint_continuous S (a i)).comp' hP.continuousOn HM

theorem stageAtTime_globalChamber {n : ℕ} (a : Fin n→ArcLabel E) {z : ℝ×(Fin n→ℝ)}
    (hz : z∈timeDomain S a) :
    z.2∈globalChamber (fun i => arcPieces (stageAtTime S z.1 hz.1) (a i)) (arcOrder a) := by
  have H := hz.2
  constructor
  · intro i
    change z.2 i∈Ioo (0:ℝ) (arcPieces (stageAtTime S z.1 hz.1) (a i):ℝ)
    rw [arcPieces_stageAtTime]
    exact H.1 i
  · exact H.2

theorem movingGlobalPuncture_nonzero {n : ℕ} (a : Fin n→ArcLabel E) {z : ℝ×(Fin n→ℝ)}
    (hz : z∈timeDomain S a) (i : Fin n) (q : StagePuncture E) :
    movingGlobalPunctureDistance S a z i q≠0 := by
  unfold movingGlobalPunctureDistance
  rw [movingArcPath_stageAtTime S _ _ _ hz.1,← puncture_stageAtTime S _ _ hz.1]
  exact sub_ne_zero.mpr (arcPath_avoids_puncture (stageAtTime S z.1 hz.1) (a i) q
    ((stageAtTime_globalChamber S a hz).1 i))

theorem movingGlobalPair_nonzero {n : ℕ} (a : Fin n→ArcLabel E) {z : ℝ×(Fin n→ℝ)}
    (hz : z∈timeDomain S a) (q : Fin n×Fin n) (hq : q.1<q.2) :
    movingGlobalPairDistance S a z q≠0 := by
  unfold movingGlobalPairDistance
  rw [movingArcPath_stageAtTime S _ _ _ hz.1,movingArcPath_stageAtTime S _ _ _ hz.1]
  exact sub_ne_zero.mpr (global_pair_nonzero (stageAtTime S z.1 hz.1) a (stageAtTime_globalChamber S a hz) hq)

/-- Global logarithm sheets joint in growth time τ and all ordered
integration coordinates. The entire positive-time stage is convex;
nonzero physical differences have been proved at every point. Thus
the actual moving sheet can be chosen coherently in time as well as
across all noncollision internal corners. -/
theorem moving_global_period_log_sheets {n : ℕ} (a : Fin n→ArcLabel E)
    (pairs : Finset (Fin n×Fin n)) (hpairs : ∀ q∈pairs, q.1<q.2) :
    ∃ L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ,
    ∃ LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ,
      (∀ i j, ContinuousOn (fun z => L z i j) (timeDomain S a)) ∧
      (∀ q∈pairs, ContinuousOn (fun z => LP z q) (timeDomain S a)) ∧
      (∀ z∈timeDomain S a, ∀ i j, Complex.exp (L z i j)=movingGlobalPunctureDistance S a z i j) ∧
      (∀ z∈timeDomain S a, ∀ q∈pairs, Complex.exp (LP z q)=movingGlobalPairDistance S a z q) := by
  classical
  have HP : ∀ i j, ∃ L : (ℝ×(Fin n→ℝ))→ℂ, ContinuousOn L (timeDomain S a) ∧
      ∀ z∈timeDomain S a, Complex.exp (L z)=movingGlobalPunctureDistance S a z i j := by
    intro i j
    exact exists_log_lift_convex_any (timeDomain_convex S a) _
      ((movingGlobalPath_continuousOn S a i).sub
        ((S.movingPuncture_continuous j).comp continuous_fst).continuousOn)
      (fun z hz => movingGlobalPuncture_nonzero S a hz i j)
  have HQ : ∀ q : Fin n×Fin n, ∃ L : (ℝ×(Fin n→ℝ))→ℂ,
      q∈pairs → ContinuousOn L (timeDomain S a) ∧ ∀ z∈timeDomain S a,
      Complex.exp (L z)=movingGlobalPairDistance S a z q := by
    intro q
    by_cases hq : q∈pairs
    · obtain ⟨L,HL,HE⟩ := exists_log_lift_convex_any (timeDomain_convex S a) _
        ((movingGlobalPath_continuousOn S a q.1).sub (movingGlobalPath_continuousOn S a q.2))
        (fun z hz => movingGlobalPair_nonzero S a hz q (hpairs q hq))
      exact ⟨L,fun _ => ⟨HL,HE⟩⟩
    · exact ⟨fun _ => 0,fun h => (hq h).elim⟩
  choose L hL hE using HP
  choose LP hLP using HQ
  exact ⟨fun z i j => L i j z,fun z q => LP q z,hL,fun q hq => (hLP q hq).1,
    fun z hz i j => hE i j z hz,fun z hz q hq => (hLP q hq).2 z hz⟩

end GrowthStage
end TimeDependentGlobalSheets


section ConcreteCornerMatching
open ExchangeParams GrowthStage
namespace GrowthStage
variable {p : ExchangeParams} {E : Type*} [DecidableEq E] (S : p.GrowthStage E)

/-- A true internal corner between consecutive parameter pieces of one
coordinate, with all other coordinates held fixed. The translated
physical parameters are literally identical. -/
theorem adjacent_cell_translate_equal {n : ℕ} (a : Fin n→ArcLabel E)
    (k l : cellOf S a) (i : Fin n) (u v : Fin n→ℝ)
    (hstep : (k i).val+1=(l i).val) (hu : u i=1) (hv : v i=0)
    (hother : ∀ j≠i, (k j).val=(l j).val ∧ u j=v j) :
    cellTranslate k u=cellTranslate l v := by
  funext j
  rw [cellTranslate_apply,cellTranslate_apply]
  by_cases h : j=i
  · subst j
    rw [hu,hv]
    have E : ((k i).val:ℝ)+1=(l i).val := by exact_mod_cast hstep
    linarith
  · obtain ⟨hK,hU⟩ := hother j h
    rw [hK,hU]

/-- Every input needed by the actual contour flux except the branch sheets
matches across internal corner faces. Own tangent is intentionally not
assumed equal: it is absent from the corresponding coordinate primitive. -/
theorem adjacent_cell_geometry_matches {n : ℕ} (a : Fin n→ArcLabel E)
    (k l : cellOf S a) (i : Fin n) (u v : Fin n→ℝ)
    (hu : u∈cellBoundaryDomain S a k) (hv : v∈cellBoundaryDomain S a l)
    (he : cellTranslate k u=cellTranslate l v)
    (hother : ∀ j≠i, (k j).val=(l j).val ∧ u j=v j) :
    (∀ j, S.slotPath (slotOf S a k j) (u j)=S.slotPath (slotOf S a l j) (v j)) ∧
    S.movingVelocity (slotOf S a k i) S.τ (u i)=S.movingVelocity (slotOf S a l i) S.τ (v i) ∧
    (∀ j≠i, S.slotTangent (slotOf S a k j) (u j)=S.slotTangent (slotOf S a l j) (v j)) := by
  have Hu := closure_unitChamber_unitBox _ hu.1
  have Hv := closure_unitChamber_unitBox _ hv.1
  constructor
  · intro j
    rw [← arcPath_closed_translate S a k u j (Hu j),
      ← arcPath_closed_translate S a l v j (Hv j),he]
  · constructor
    · rw [← arcVelocity_closed_translate S a k u i (Hu i),
        ← arcVelocity_closed_translate S a l v i (Hv i),he]
    · intro j hj
      obtain ⟨Hk,Hu⟩ := hother j hj
      simp only [slotOf,Hk,Hu]

/-- In particular, the actually selected logarithm values match across
a shared noncollision face: both are the same global sheet evaluated at
the same translated coordinates, not independently chosen local branches. -/
theorem adjacent_cell_log_matches {n : ℕ} (a : Fin n→ArcLabel E)
    (pairs : Finset (Fin n×Fin n))
    (k l : cellOf S a) (u v : Fin n→ℝ)
    (hu : u∈cellBoundaryDomain S a k) (hv : v∈cellBoundaryDomain S a l)
    (he : cellTranslate k u=cellTranslate l v)
    (L : (Fin n→ℝ)→Fin n→StagePuncture E→ℂ) (LP : (Fin n→ℝ)→(Fin n×Fin n)→ℂ)
    (spk spl : Fin n→StagePuncture E→ℂ) (sqk sql : (Fin n×Fin n)→ℂ)
    (hLk : ∀ t∈cellBoundaryDomain S a k, ∀ i j,
      L (cellTranslate k t) i j=halfplaneLog (S.slotPunctureRotation (slotOf S a k i) j)
        (localPunctureDistance S a k t i j)+spk i j)
    (hLl : ∀ t∈cellBoundaryDomain S a l, ∀ i j,
      L (cellTranslate l t) i j=halfplaneLog (S.slotPunctureRotation (slotOf S a l i) j)
        (localPunctureDistance S a l t i j)+spl i j)
    (hLPk : ∀ t∈cellBoundaryDomain S a k, ∀ q∈pairs,
      LP (cellTranslate k t) q=halfplaneLog (S.slotPairRotation (slotOf S a k q.1) (slotOf S a k q.2))
        (localPairDistance S a k t q)+sqk q)
    (hLPl : ∀ t∈cellBoundaryDomain S a l, ∀ q∈pairs,
      LP (cellTranslate l t) q=halfplaneLog (S.slotPairRotation (slotOf S a l q.1) (slotOf S a l q.2))
        (localPairDistance S a l t q)+sql q) :
    (∀ i j, halfplaneLog (S.slotPunctureRotation (slotOf S a k i) j)
      (localPunctureDistance S a k u i j)+spk i j =
      halfplaneLog (S.slotPunctureRotation (slotOf S a l i) j)
      (localPunctureDistance S a l v i j)+spl i j) ∧
    (∀ q∈pairs, halfplaneLog (S.slotPairRotation (slotOf S a k q.1) (slotOf S a k q.2))
      (localPairDistance S a k u q)+sqk q =
      halfplaneLog (S.slotPairRotation (slotOf S a l q.1) (slotOf S a l q.2))
      (localPairDistance S a l v q)+sql q) := by
  constructor
  · intro i j
    rw [← hLk u hu i j,he,hLl v hv i j]
  · intro q hq
    rw [← hLPk u hu q hq,he,hLPl v hv q hq]

end GrowthStage
end ConcreteCornerMatching


section FiniteBoundaryCancellation

/-- Delete-integrate one coordinate of the finite piece assignment:
the remaining assignment lives in the dependent product of the
remaining coordinates' available pieces. -/
abbrev OtherCell {n : ℕ} (M : Fin (n+1)→ℕ) (i : Fin (n+1)) :=
  ∀ j : Fin n, Fin (M (i.succAbove j))

/-- Exact telescoping cancellation over one full coordinate's finite
piece assignment. Lower/upper are already integrated face values.
An inadmissible or empty face may be assigned the value zero. Internal
neighbor equality is the only premise besides the true exterior
endpoint zeros. -/
theorem finite_coordinate_boundary_cancel {n : ℕ} (M : Fin (n+1)→ℕ) (i : Fin (n+1))
    (hM : 0<M i)
    (lower upper : CellIndex M→ℂ)
    (hfirst : ∀ v : OtherCell M i, lower (i.insertNth (α:=fun j => Fin (M j)) ⟨0,hM⟩ v)=0)
    (hlast : ∀ v : OtherCell M i, upper (i.insertNth (α:=fun j => Fin (M j))
      ⟨M i-1,Nat.sub_lt hM (by decide)⟩ v)=0)
    (hjoin : ∀ v : OtherCell M i, ∀ k : ℕ, ∀ hk : k+1<M i,
      upper (i.insertNth (α:=fun j => Fin (M j)) ⟨k,by omega⟩ v) =
        lower (i.insertNth (α:=fun j => Fin (M j)) ⟨k+1,hk⟩ v)) :
    ∑ k : CellIndex M, (upper k-lower k)=0 := by
  classical
  let e := (Fin.insertNthEquiv (fun j => Fin (M j)) i)
  have E : (∑ k : CellIndex M, (upper k-lower k)) =
      ∑ z : Fin (M i)×OtherCell M i,
        (upper (i.insertNth (α:=fun j => Fin (M j)) z.1 z.2)-
          lower (i.insertNth (α:=fun j => Fin (M j)) z.1 z.2)) := by
    exact (e.sum_comp (fun k => upper k-lower k)).symm
  rw [E,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro v _
  let m := M i
  let left (k : ℕ) := if hk : k<m then lower (i.insertNth (α:=fun j => Fin (M j)) ⟨k,hk⟩ v) else 0
  let right (k : ℕ) := if hk : k<m then upper (i.insertNth (α:=fun j => Fin (M j)) ⟨k,hk⟩ v) else 0
  have Hjoin : ∀ k < m, right k=left (k+1) := by
    intro k hk
    by_cases hnext : k+1<m
    · simp only [right,left,dif_pos hk,dif_pos hnext]
      exact hjoin v k hnext
    · have E : k=m-1 := by omega
      subst k
      simp [right,left,hk,hnext,hlast,m]
  have Hfirst : left 0=0 := by simp [left,m,hM,hfirst]
  have Hlast : left m=0 := by simp [left]
  have H := corner_boundary_cancellation m left right Hjoin
  rw [Hfirst,Hlast,sub_self] at H
  have H2 : (∑ j : Fin m, (right j.val-left j.val))=0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => right k-left k) m]
    exact H
  exact (Finset.sum_congr rfl (fun j _ => by simp [right,left,m,j.isLt])).trans H2

end FiniteBoundaryCancellation

end AVCheck.ActualMovingCells
