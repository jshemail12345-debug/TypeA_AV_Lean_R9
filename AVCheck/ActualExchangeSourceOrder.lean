import AVCheck.ActualExchangeGlobalLimit
import AVCheck.ActualStraightJoins
/-!
# Source slot order for the actual five-piece exchange
The return pass is matched in reverse traversal order. Other fibres
are matched in their original increasing order.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AVCheck.ActualExchangeSourceOrder
open AVCheck.ActualExchangeChambers AVCheck.ActualExchangeGlobalLimit
open AVCheck.ActualMovingContour AVCheck.ActualMovingCells
open AVCheck.ActualMovingContour.ExchangeParams
open AVCheck.ActualMovingContour.ExchangeParams.GrowthStage
open AVCheck.ActualMovingCells.GrowthStage
open AVCheck.ActualContourTransport AVCheck.ActualPeriods
set_option maxHeartbeats 1500000

section SourceOrder
variable {E : Type*} [DecidableEq E]
variable {d j b e n : ℕ}

theorem jointKey_lt (i : JointIndex d j b e) : jointKey i < d+j+b+e := by
  rcases i with (i|i)|i <;> simp only [jointKey] <;> have h := i.isLt <;> omega

/-- A numerical key that orders each original source slot correctly.
Only return coordinates have the opposite key order. -/
def sourceJointKey (u : Fin (j+1)) (i : JointIndex d j b e) : ℕ :=
  if jointReverse u i then d+j+b+e+(d+j+b+e-jointKey i) else jointKey i

theorem sourceJointKey_injective (u : Fin (j+1)) :
    Function.Injective (@sourceJointKey d j b e u) := by
  intro i k h
  have hi := jointKey_lt i
  have hk := jointKey_lt k
  apply jointKey_injective
  unfold sourceJointKey at h
  split_ifs at h <;> omega

theorem groupSlot_injective (E : Type*) :
    Function.Injective (fun g : Fin 3 =>
      if g=0 then (Sum.inr none : Slot E)
      else if g=1 then Sum.inl Piece.low else Sum.inl Piece.up) := by
  intro i k h
  fin_cases i <;> fin_cases k <;> simp_all

theorem jointBefore_slot_eq (u : Fin (j+1)) (arc : Fin e→E)
    {i k : JointIndex d j b e} (h : jointBefore u arc i k) :
    jointSlot u arc i=jointSlot u arc k := by
  rcases i with (i|i)|i <;> rcases k with (k|k)|k <;>
    simp [jointBefore,jointSlot] at h ⊢ <;> try exact h.elim
  · rw [h.2]
  · exact h.2

theorem jointBefore_key_iff (u : Fin (j+1)) (arc : Fin e→E)
    (i k : JointIndex d j b e) (h : jointSlot u arc i=jointSlot u arc k) :
    jointKey i<jointKey k ↔ jointBefore u arc i k := by
  rcases i with (i|i)|i <;> rcases k with (k|k)|k
  · have hg : group d j u i=group d j u k := groupSlot_injective E h
    simp [jointKey,jointBefore,hg]
  · change (if group d j u i=0 then Sum.inr none else
      if group d j u i=1 then Sum.inl Piece.low else Sum.inl Piece.up) =
      (Sum.inl Piece.tail : Slot E) at h
    split_ifs at h <;> simp at h
  · change (if group d j u i=0 then Sum.inr none else
      if group d j u i=1 then Sum.inl Piece.low else Sum.inl Piece.up) =
      (Sum.inr (some (arc k)) : Slot E) at h
    split_ifs at h <;> simp at h
  · symm at h
    change (if group d j u k=0 then Sum.inr none else
      if group d j u k=1 then Sum.inl Piece.low else Sum.inl Piece.up) =
      (Sum.inl Piece.tail : Slot E) at h
    split_ifs at h <;> simp at h
  · simp [jointKey,jointBefore]
  · contradiction
  · symm at h
    change (if group d j u k=0 then Sum.inr none else
      if group d j u k=1 then Sum.inl Piece.low else Sum.inl Piece.up) =
      (Sum.inr (some (arc i)) : Slot E) at h
    split_ifs at h <;> simp at h
  · contradiction
  · have ha : arc i=arc k := by simpa [jointSlot] using h
    simp [jointKey,jointBefore,ha]

theorem jointReverse_slot_iff (u : Fin (j+1)) (arc : Fin e→E)
    (i : JointIndex d j b e) : jointReverse u i ↔
    jointSlot u arc i=Sum.inl Piece.up := by
  rcases i with (i|i)|i
  · change group d j u i=2 ↔ _
    change _ ↔ (if group d j u i=0 then Sum.inr none else
      if group d j u i=1 then Sum.inl Piece.low else Sum.inl Piece.up)
      = (Sum.inl Piece.up : Slot E)
    generalize group d j u i = g
    fin_cases g <;> simp
  · simp [jointReverse,jointSlot]
  · simp [jointReverse,jointSlot]

theorem sourceJointKey_order_iff (u : Fin (j+1)) (arc : Fin e→E)
    (i k : JointIndex d j b e) (h : jointSlot u arc i=jointSlot u arc k) :
    sourceJointKey u i < sourceJointKey u k ↔
      if jointReverse u i then jointBefore u arc k i else jointBefore u arc i k := by
  have same : jointReverse u i ↔ jointReverse u k := by
    rw [jointReverse_slot_iff u arc i,jointReverse_slot_iff u arc k,h]
  by_cases hi : jointReverse u i
  · have hk := same.mp hi
    simp only [sourceJointKey,hi,hk,if_true,←jointBefore_key_iff u arc k i h.symm]
    have hi' := jointKey_lt i
    have hk' := jointKey_lt k
    omega
  · have hk : ¬jointReverse u k := fun H=>hi (same.mpr H)
    simpa [sourceJointKey,hi,hk] using jointBefore_key_iff u arc i k h

/-- Existence of the correct source map from literal slot occupancies.
The source has opposite order on the return slot; the numeric key
ensures this without imposing an additional ordering premise. -/
theorem cellOrderCompatibility_exists (slots : Fin n→Slot E)
    (u : Fin (j+1)) (arc : Fin e→E)
    (hcount : ∀ k,(Finset.univ.filter (fun i=>slots i=k)).card =
      (Finset.univ.filter (fun i : JointIndex d j b e=>jointSlot u arc i=k)).card) :
    ∃ ξ : Fin n≃JointIndex d j b e,cellOrderCompatibility slots ξ u arc := by
  classical
  letI : LinearOrder (JointIndex d j b e) :=
    LinearOrder.lift' (sourceJointKey u) (sourceJointKey_injective u)
  obtain ⟨ξ,hlabel,horder⟩ := ordered_label_equiv slots (jointSlot u arc) hcount
  refine ⟨ξ,hlabel,?_⟩
  intro i k
  have hi := hlabel (ξ.symm i)
  have hk := hlabel (ξ.symm k)
  simp only [Equiv.apply_symm_apply] at hi hk
  have eqiff : slots (ξ.symm i)=slots (ξ.symm k) ↔
      jointSlot u arc i=jointSlot u arc k := by rw [hi,hk]
  constructor
  · rintro ⟨hlt,he⟩
    have H := eqiff.mp he
    have hkey := (horder (ξ.symm i) (ξ.symm k) he).mp hlt
    simp only [Equiv.apply_symm_apply] at hkey
    exact (sourceJointKey_order_iff u arc i k H).mp hkey
  · intro H
    have he : jointSlot u arc i=jointSlot u arc k := by
      split_ifs at H with hr
      · exact (jointBefore_slot_eq u arc H).symm
      · exact jointBefore_slot_eq u arc H
    have he' := eqiff.mpr he
    have hkey := (sourceJointKey_order_iff u arc i k he).mpr H
    refine ⟨(horder (ξ.symm i) (ξ.symm k) he').mpr ?_,he'⟩
    simpa only [Equiv.apply_symm_apply] using hkey

end SourceOrder

section Counts

theorem card_band_fin (N lo hi : ℕ) (h : hi≤N) (hle : lo≤hi) :
    (Finset.univ.filter (fun i : Fin N=>lo ≤ i.val ∧ i.val<hi)).card=hi-lo := by
  let U := Finset.univ.filter (fun i : Fin N=>i.val<hi)
  let V := Finset.univ.filter (fun i : Fin N=>i.val<lo)
  have hVU : V ⊆ U := by
    intro i hi'
    simpa [U,V] using (lt_of_lt_of_le ((Finset.mem_filter.mp hi').2) hle)
  have E : Finset.univ.filter (fun i : Fin N=>lo ≤ i.val ∧ i.val<hi)=U \ V := by
    ext i
    simp [U,V]
    omega
  rw [E,Finset.card_sdiff hVU]
  rw [show U.card=hi from card_prefix_fin N hi h,
      show V.card=lo from card_prefix_fin N lo (hle.trans h)]

theorem group_zero_iff {d j : ℕ} (u : Fin (j+1)) (i : Fin (d+j)) :
    group d j u i=0 ↔ i.val<d := by
  unfold group
  split_ifs <;> simp_all

theorem group_one_iff {d j : ℕ} (u : Fin (j+1)) (i : Fin (d+j)) :
    group d j u i=1 ↔ d ≤ i.val ∧ i.val<d+u.val := by
  unfold group
  split_ifs <;> simp_all <;> omega

theorem group_two_iff {d j : ℕ} (u : Fin (j+1)) (i : Fin (d+j)) :
    group d j u i=2 ↔ d+u.val ≤ i.val := by
  unfold group
  split_ifs <;> simp_all <;> omega

theorem group_zero_count (d j : ℕ) (u : Fin (j+1)) :
    (Finset.univ.filter (fun i : Fin (d+j)=>group d j u i=0)).card=d := by
  simp_rw [group_zero_iff]
  exact card_prefix_fin (d+j) d (by omega)

theorem group_one_count (d j : ℕ) (u : Fin (j+1)) :
    (Finset.univ.filter (fun i : Fin (d+j)=>group d j u i=1)).card=u.val := by
  simp_rw [group_one_iff]
  have hu := u.isLt
  rw [card_band_fin (d+j) d (d+u.val) (by omega) (by omega)]
  omega

theorem group_two_count (d j : ℕ) (u : Fin (j+1)) :
    (Finset.univ.filter (fun i : Fin (d+j)=>group d j u i=2)).card=j-u.val := by
  simp_rw [group_two_iff]
  have hu := u.isLt
  have H := card_band_fin (d+j) (d+u.val) (d+j) (by omega) (by omega)
  simp only [Fin.isLt,and_true] at H
  rw [H]
  omega

/-- Exact count of all six possible source types, including unchanged
external arcs. -/
theorem jointSlot_count {E : Type*} [DecidableEq E] {d j b e : ℕ}
    (u : Fin (j+1)) (arc : Fin e→E) (q : Slot E) :
    (Finset.univ.filter (fun i : JointIndex d j b e=>jointSlot u arc i=q)).card =
      (if q=Sum.inr none then d else 0)+
      (if q=Sum.inl Piece.low then u.val else 0)+
      (if q=Sum.inl Piece.up then j-u.val else 0)+
      (if q=Sum.inl Piece.tail then b else 0)+
      (Finset.univ.filter (fun i=>Sum.inr (some (arc i))=q)).card := by
  classical
  have H0 (i : Fin (d+j)) : jointSlot u arc (Sum.inl (Sum.inl i) : JointIndex d j b e)
      = Sum.inr none ↔ group d j u i=0 := by
    simp only [jointSlot]
    split_ifs <;> simp_all
  have H1 (i : Fin (d+j)) : jointSlot u arc (Sum.inl (Sum.inl i) : JointIndex d j b e)
      = Sum.inl Piece.low ↔ group d j u i=1 := by
    simp only [jointSlot]
    split_ifs <;> simp_all
  have H2 (i : Fin (d+j)) : jointSlot u arc (Sum.inl (Sum.inl i) : JointIndex d j b e)
      = Sum.inl Piece.up ↔ group d j u i=2 :=
    (jointReverse_slot_iff u arc (Sum.inl (Sum.inl i) : JointIndex d j b e)).symm
  rw [Finset.card_filter,Fintype.sum_sum_type (fun i : JointIndex d j b e=>
    if jointSlot u arc i=q then 1 else 0)]
  rw [Fintype.sum_sum_type (fun i : Fin (d+j) ⊕ Fin b=>
    if jointSlot u arc (Sum.inl i)=q then 1 else 0)]
  rw [←Finset.card_filter,←Finset.card_filter,←Finset.card_filter]
  change (Finset.univ.filter (fun i : Fin (d+j)=>
      jointSlot u arc (Sum.inl (Sum.inl i) : JointIndex d j b e)=q)).card +
    (Finset.univ.filter (fun i : Fin b=>Sum.inl Piece.tail=q)).card +
    (Finset.univ.filter (fun i : Fin e=>Sum.inr (some (arc i))=q)).card = _
  congr 1
  rcases q with p|o
  · cases p
    · simp_rw [H1]; simp [group_one_count]
    · have H (i : Fin (d+j)) : jointSlot u arc (Sum.inl (Sum.inl i) : JointIndex d j b e) ≠ Sum.inl Piece.circ := by
        simp only [jointSlot]; split_ifs <;> simp
      simp [H]
    · simp_rw [H2]; simp [group_two_count]
    · have H (i : Fin (d+j)) : jointSlot u arc (Sum.inl (Sum.inl i) : JointIndex d j b e) ≠ Sum.inl Piece.connect := by
        simp only [jointSlot]; split_ifs <;> simp
      simp [H]
    · have H (i : Fin (d+j)) : jointSlot u arc (Sum.inl (Sum.inl i) : JointIndex d j b e) ≠ Sum.inl Piece.tail := by
        simp only [jointSlot]; split_ifs <;> simp
      simp [H]
  · cases o
    · simp_rw [H0]; simp [group_zero_count]
    · rename_i x
      have H (i : Fin (d+j)) : jointSlot u arc (Sum.inl (Sum.inl i) : JointIndex d j b e) ≠ Sum.inr (some x) := by
        simp only [jointSlot]; split_ifs <;> simp
      simp [H]

/-- Counting through a literal fibre enumeration loses no original
indices. -/
theorem count_equiv_subtype {A B : Type*} [Fintype A] [Fintype B]
    (P Q : B→Prop) [DecidablePred P] [DecidablePred Q]
    (en : A≃{i : B // P i}) (hQ : ∀ i,Q i→P i) :
    (Finset.univ.filter Q).card =
      (Finset.univ.filter (fun r : A=>Q (en r).val)).card := by
  rw [←Fintype.card_subtype,←Fintype.card_subtype]
  exact Fintype.card_congr ({
    toFun i := ⟨en.symm ⟨i.val,hQ i.val i.property⟩,by simpa using i.property⟩
    invFun r := ⟨(en r.val).val,r.property⟩
    left_inv i := by ext; simp
    right_inv r := by ext; simp
  } : {i : B // Q i} ≃ {r : A // Q (en r).val})

end Counts

section ActualCut

/-- The piece assignment indexed by the actual (j,u) survivor. -/
def survivorAssignment {a : ℕ} (s : LongSplit a) : PieceAssignment a :=
  ((survivingPieceAssignmentEquiv a).symm s).val

theorem survivorAssignment_apply {a : ℕ} (s : LongSplit a) (i : Fin a) :
    (survivorAssignment s).val i =
      if i.val<s.2.val then 0 else if i.val<s.1.val then 2 else 4 := by
  change pieceOfCuts ((aliveFiveSplitEquiv a).symm s).val i = _
  have h3 : ¬ (3 : Fin 4).val<2 := by decide
  simp [pieceOfCuts,aliveFiveSplitEquiv,h3]
  split_ifs <;> rfl

variable {E : Type*} [Fintype E] [DecidableEq E]
variable {p : ExchangeParams} (S : p.GrowthStage E) {n a : ℕ}
variable (h : S.active=Piece.tail) (labels : Fin n→ArcLabel E)
variable (en : LongEnumeration labels a) (s : LongSplit a)

/-- The original chamber slot at a long-arc variable is exactly the
piece determined by the two surviving cut positions. -/
theorem actualSurvivorSlot_long (r : Fin a) :
    slotOf S labels (assignmentToCell S h labels en (survivorAssignment s)) (en r).val =
      if r.val<s.2.val then Sum.inl Piece.low
      else if r.val<s.1.val then Sum.inl Piece.up else Sum.inl Piece.tail := by
  simp [slotOf,assignmentToCell,(en r).property,slotAt,survivorAssignment_apply]
  split_ifs <;> rfl

theorem actualSurvivorSlot_straight (i : Fin n) (o : Option E) (hi : labels i=some o) :
    slotOf S labels (assignmentToCell S h labels en (survivorAssignment s)) i=Sum.inr o := by
  simp [slotOf,slotAt,hi]

theorem actualSurvivorSlot_inl_imp (i : Fin n) (q : Piece)
    (hi : slotOf S labels (assignmentToCell S h labels en (survivorAssignment s)) i=Sum.inl q) :
    labels i=none := by
  cases H : labels i with
  | none => rfl
  | some o => simp [slotOf,slotAt,H] at hi

theorem actualSurvivorSlot_inr_iff (i : Fin n) (o : Option E) :
    slotOf S labels (assignmentToCell S h labels en (survivorAssignment s)) i=Sum.inr o
      ↔ labels i=some o := by
  cases H : labels i <;> simp [slotOf,slotAt,H]

theorem actualSurvivorSlot_count_long (q : Piece) :
    (Finset.univ.filter (fun i => slotOf S labels
      (assignmentToCell S h labels en (survivorAssignment s)) i=Sum.inl q)).card =
      (if q=Piece.low then s.2.val else 0)+
      (if q=Piece.up then s.1.val-s.2.val else 0)+
      (if q=Piece.tail then a-s.1.val else 0) := by
  classical
  rw [count_equiv_subtype (fun i=>labels i=none) _
      en.toEquiv (fun i hi=>actualSurvivorSlot_inl_imp S h labels en s i q hi)]
  change (Finset.univ.filter (fun r : Fin a=>slotOf S labels
    (assignmentToCell S h labels en (survivorAssignment s)) (en r).val=Sum.inl q)).card = _
  simp_rw [actualSurvivorSlot_long S h labels en s]
  have h1 := s.1.isLt
  have h2 := s.2.isLt
  cases q
  · have H (i : Fin a) : (if i.val<s.2.val then (Sum.inl Piece.low : Slot E)
        else if i.val<s.1.val then Sum.inl Piece.up else Sum.inl Piece.tail)=Sum.inl Piece.low
        ↔ i.val<s.2.val := by split_ifs <;> simp_all
    simp_rw [H]
    simp [card_prefix_fin a s.2.val (by omega)]
  · have H (i : Fin a) : (if i.val<s.2.val then (Sum.inl Piece.low : Slot E)
        else if i.val<s.1.val then Sum.inl Piece.up else Sum.inl Piece.tail)≠Sum.inl Piece.circ := by
      split_ifs <;> simp
    simp [H]
  · have H (i : Fin a) : (if i.val<s.2.val then (Sum.inl Piece.low : Slot E)
        else if i.val<s.1.val then Sum.inl Piece.up else Sum.inl Piece.tail)=Sum.inl Piece.up
        ↔ s.2.val ≤ i.val ∧ i.val<s.1.val := by split_ifs <;> simp_all <;> omega
    simp_rw [H]
    simp [card_band_fin a s.2.val s.1.val (by omega) (by omega)]
  · have H (i : Fin a) : (if i.val<s.2.val then (Sum.inl Piece.low : Slot E)
        else if i.val<s.1.val then Sum.inl Piece.up else Sum.inl Piece.tail)≠Sum.inl Piece.connect := by
      split_ifs <;> simp
    simp [H]
  · have H (i : Fin a) : (if i.val<s.2.val then (Sum.inl Piece.low : Slot E)
        else if i.val<s.1.val then Sum.inl Piece.up else Sum.inl Piece.tail)=Sum.inl Piece.tail
        ↔ s.1.val ≤ i.val := by split_ifs <;> simp_all <;> omega
    simp_rw [H]
    have G := card_band_fin a s.1.val a (by omega) (by omega)
    simp only [Fin.isLt,and_true] at G
    simp [G]

end ActualCut

section StaticSource
variable {E : Type*} [Fintype E] [DecidableEq E] {n a : ℕ}

/-- Source slot labels are independent of the moving stage/epsilon.
The retained straight horizontal arc has the label inr none. -/
def survivorSourceSlots (labels : Fin n→ArcLabel E)
    (en : LongEnumeration labels a) (s : LongSplit a) (i : Fin n) : Slot E :=
  if hi : labels i=none then
    let r := en.symm ⟨i,hi⟩
    if r.val<s.2.val then Sum.inl Piece.low
    else if r.val<s.1.val then Sum.inl Piece.up else Sum.inl Piece.tail
  else Sum.inr ((labels i).getD none)

theorem survivorSourceSlots_long (labels : Fin n→ArcLabel E)
    (en : LongEnumeration labels a) (s : LongSplit a) (r : Fin a) :
    survivorSourceSlots labels en s (en r).val =
      if r.val<s.2.val then Sum.inl Piece.low
      else if r.val<s.1.val then Sum.inl Piece.up else Sum.inl Piece.tail := by
  simp [survivorSourceSlots,(en r).property]

theorem survivorSourceSlots_inl_imp (labels : Fin n→ArcLabel E)
    (en : LongEnumeration labels a) (s : LongSplit a) (i : Fin n) (q : Piece)
    (hi : survivorSourceSlots labels en s i=Sum.inl q) : labels i=none := by
  by_contra H
  simp [survivorSourceSlots,H] at hi

theorem survivorSourceSlots_inr_iff (labels : Fin n→ArcLabel E)
    (en : LongEnumeration labels a) (s : LongSplit a) (i : Fin n) (o : Option E) :
    survivorSourceSlots labels en s i=Sum.inr o ↔ labels i=some o := by
  cases H : labels i
  · simp only [survivorSourceSlots,H,dif_pos rfl]
    split_ifs <;> simp
  · simp [survivorSourceSlots,H]

theorem actualSurvivorSlot_static {p : ExchangeParams} (S : p.GrowthStage E)
    (h : S.active=Piece.tail) (labels : Fin n→ArcLabel E)
    (en : LongEnumeration labels a) (s : LongSplit a) :
    slotOf S labels (assignmentToCell S h labels en (survivorAssignment s)) =
      survivorSourceSlots labels en s := by
  funext i
  cases H : labels i
  · let r := en.symm ⟨i,H⟩
    have hr : (en r).val=i := congrArg Subtype.val (en.apply_symm_apply ⟨i,H⟩)
    rw [←hr,actualSurvivorSlot_long S h labels en s,survivorSourceSlots_long]
  · have hs := actualSurvivorSlot_straight S h labels en s i _ H
    rw [hs]
    exact (survivorSourceSlots_inr_iff labels en s i _).mpr H |>.symm

theorem survivorSourceSlots_count_long (labels : Fin n→ArcLabel E)
    (en : LongEnumeration labels a) (s : LongSplit a) (q : Piece) :
    (Finset.univ.filter (fun i => survivorSourceSlots labels en s i=Sum.inl q)).card =
      (if q=Piece.low then s.2.val else 0)+
      (if q=Piece.up then s.1.val-s.2.val else 0)+
      (if q=Piece.tail then a-s.1.val else 0) := by
  classical
  rw [count_equiv_subtype (fun i=>labels i=none) _
      en.toEquiv (fun i hi=>survivorSourceSlots_inl_imp labels en s i q hi)]
  change (Finset.univ.filter (fun r : Fin a=>survivorSourceSlots labels en s (en r).val=Sum.inl q)).card = _
  simp_rw [survivorSourceSlots_long]
  have h1 := s.1.isLt
  have h2 := s.2.isLt
  cases q
  · have H (i : Fin a) : (if i.val<s.2.val then (Sum.inl Piece.low : Slot E)
        else if i.val<s.1.val then Sum.inl Piece.up else Sum.inl Piece.tail)=Sum.inl Piece.low
        ↔ i.val<s.2.val := by split_ifs <;> simp_all
    simp_rw [H]
    simp [card_prefix_fin a s.2.val (by omega)]
  · have H (i : Fin a) : (if i.val<s.2.val then (Sum.inl Piece.low : Slot E)
        else if i.val<s.1.val then Sum.inl Piece.up else Sum.inl Piece.tail)≠Sum.inl Piece.circ := by
      split_ifs <;> simp
    simp [H]
  · have H (i : Fin a) : (if i.val<s.2.val then (Sum.inl Piece.low : Slot E)
        else if i.val<s.1.val then Sum.inl Piece.up else Sum.inl Piece.tail)=Sum.inl Piece.up
        ↔ s.2.val ≤ i.val ∧ i.val<s.1.val := by split_ifs <;> simp_all <;> omega
    simp_rw [H]
    simp [card_band_fin a s.2.val s.1.val (by omega) (by omega)]
  · have H (i : Fin a) : (if i.val<s.2.val then (Sum.inl Piece.low : Slot E)
        else if i.val<s.1.val then Sum.inl Piece.up else Sum.inl Piece.tail)≠Sum.inl Piece.connect := by
      split_ifs <;> simp
    simp [H]
  · have H (i : Fin a) : (if i.val<s.2.val then (Sum.inl Piece.low : Slot E)
        else if i.val<s.1.val then Sum.inl Piece.up else Sum.inl Piece.tail)=Sum.inl Piece.tail
        ↔ s.1.val ≤ i.val := by split_ifs <;> simp_all <;> omega
    simp_rw [H]
    have G := card_band_fin a s.1.val a (by omega) (by omega)
    simp only [Fin.isLt,and_true] at G
    simp [G]

/-- All exact source counts in the literal surviving cut. -/
theorem survivorSourceSlots_count (labels : Fin n→ArcLabel E)
    (en : LongEnumeration labels a) (s : LongSplit a) {d e : ℕ}
    (arc : Fin e→E)
    (hd : (Finset.univ.filter (fun i=>labels i=some none)).card=d)
    (he : ∀ x,(Finset.univ.filter (fun i=>labels i=some (some x))).card=
      (Finset.univ.filter (fun i=>arc i=x)).card)
    (q : Slot E) :
    (Finset.univ.filter (fun i=>survivorSourceSlots labels en s i=q)).card =
      (Finset.univ.filter (fun i : JointIndex d s.1.val (a-s.1.val) e=>jointSlot s.2 arc i=q)).card := by
  classical
  rw [jointSlot_count]
  cases q with
  | inl q =>
    rw [survivorSourceSlots_count_long]
    cases q <;> simp
  | inr o =>
    simp_rw [survivorSourceSlots_inr_iff]
    cases o with
    | none => simpa using hd
    | some x => simpa using he x

theorem survivorOrder_exists (labels : Fin n→ArcLabel E)
    (en : LongEnumeration labels a) (s : LongSplit a) {d e : ℕ}
    (arc : Fin e→E)
    (hd : (Finset.univ.filter (fun i=>labels i=some none)).card=d)
    (he : ∀ x,(Finset.univ.filter (fun i=>labels i=some (some x))).card=
      (Finset.univ.filter (fun i=>arc i=x)).card) :
    ∃ ξ : Fin n≃JointIndex d s.1.val (a-s.1.val) e,
      cellOrderCompatibility (survivorSourceSlots labels en s) ξ s.2 arc :=
  cellOrderCompatibility_exists _ _ _ (survivorSourceSlots_count labels en s arc hd he)

/-- A single source map independent of the sequence parameter. -/
def survivorOrderEquiv (labels : Fin n→ArcLabel E)
    (en : LongEnumeration labels a) (s : LongSplit a) {d e : ℕ}
    (arc : Fin e→E)
    (hd : (Finset.univ.filter (fun i=>labels i=some none)).card=d)
    (he : ∀ x,(Finset.univ.filter (fun i=>labels i=some (some x))).card=
      (Finset.univ.filter (fun i=>arc i=x)).card) :
      Fin n≃JointIndex d s.1.val (a-s.1.val) e :=
  Classical.choose (survivorOrder_exists labels en s arc hd he)

theorem survivorOrderEquiv_compatible (labels : Fin n→ArcLabel E)
    (en : LongEnumeration labels a) (s : LongSplit a) {d e : ℕ}
    (arc : Fin e→E)
    (hd : (Finset.univ.filter (fun i=>labels i=some none)).card=d)
    (he : ∀ x,(Finset.univ.filter (fun i=>labels i=some (some x))).card=
      (Finset.univ.filter (fun i=>arc i=x)).card) :
    cellOrderCompatibility (survivorSourceSlots labels en s)
      (survivorOrderEquiv labels en s arc hd he) s.2 arc :=
  Classical.choose_spec (survivorOrder_exists labels en s arc hd he)

theorem actualSurvivorOrderEquiv_compatible {p : ExchangeParams} (S : p.GrowthStage E)
    (h : S.active=Piece.tail) (labels : Fin n→ArcLabel E)
    (en : LongEnumeration labels a) (s : LongSplit a) {d e : ℕ}
    (arc : Fin e→E)
    (hd : (Finset.univ.filter (fun i=>labels i=some none)).card=d)
    (he : ∀ x,(Finset.univ.filter (fun i=>labels i=some (some x))).card=
      (Finset.univ.filter (fun i=>arc i=x)).card) :
    cellOrderCompatibility (slotOf S labels (assignmentToCell S h labels en (survivorAssignment s)))
      (survivorOrderEquiv labels en s arc hd he) s.2 arc := by
  rw [actualSurvivorSlot_static]
  exact survivorOrderEquiv_compatible labels en s arc hd he

end StaticSource

section SourceMeasure
variable {E : Type*} [DecidableEq E] {n d j b e : ℕ}

/-- The actual chamber measure is taken to the full joint chart
measure; no Jacobian sign is introduced by the reversed return
coordinate, while its complex contour tangent is unchanged. -/
theorem cellToJoint_measurePreserving_restrict
    (slots : Fin n→Slot E) (ξ : Fin n≃JointIndex d j b e)
    (u : Fin (j+1)) (arc : Fin e→E)
    (hc : cellOrderCompatibility slots ξ u arc) :
    MeasurePreserving (cellToJoint ξ u)
      ((cubeMeasure n).restrict (unitChamber (mixedCellOrder slots)))
      ((jointMeasure d j b e).restrict (rawRegion d j b u ×ˢ exteriorRegion arc)) := by
  let R := rawRegion d j b u ×ˢ exteriorRegion arc
  let U := unitChamber (mixedCellOrder slots)
  have Hmeas : MeasurableSet R := (measurable_rawRegion d j b u).prod (exteriorRegion_measurable arc)
  have Htrans := (cellToJoint_preserves ξ u).restrict_preimage Hmeas
  have Hae : U=ᶠ[ae (cubeMeasure n)] (cellToJoint ξ u ⁻¹' R) := by
    rw [← chartMeasure_fin]
    filter_upwards [chart_measure_ae_unit (A:=Fin n)] with t ht
    exact propext (cellToJoint_order _ ξ u arc hc t ht)
  rw [Measure.restrict_congr_set Hae]
  exact Htrans

end SourceMeasure

section Unique
variable {E : Type*} {n d j b e : ℕ}

/-- The ordered slot matching is unique, even if several variables
occupy the same exterior ray. -/
theorem cellOrderCompatibility_unique (slots : Fin n→Slot E)
    (ξ ζ : Fin n≃JointIndex d j b e) (u : Fin (j+1)) (arc : Fin e→E)
    (hc : cellOrderCompatibility slots ξ u arc)
    (hz : cellOrderCompatibility slots ζ u arc) : ξ=ζ := by
  classical
  let σ := ξ.trans ζ.symm
  have hSlot (i : Fin n) : slots (σ i)=slots i := by
    change slots (ζ.symm (ξ i))=slots i
    rw [hz.1,hc.1,Equiv.apply_symm_apply]
  have hSlotInv (i : Fin n) : slots (σ.symm i)=slots i := by
    simpa only [Equiv.apply_symm_apply] using (hSlot (σ.symm i)).symm
  have Hord (i k : Fin n) : mixedCellOrder slots i k ↔ mixedCellOrder slots (σ i) (σ k) := by
    have H := (hc.2 (ξ i) (ξ k)).trans (hz.2 (ξ i) (ξ k)).symm
    simpa [σ] using H
  have hfix (q : Slot E) :
      ∀ i : {i : Fin n // slots i=q}, σ i.val=i.val := by
    let F : {i : Fin n // slots i=q} ≃ {i : Fin n // slots i=q} := {
      toFun i := ⟨σ i.val,(hSlot i.val).trans i.property⟩
      invFun i := ⟨σ.symm i.val,(hSlotInv i.val).trans i.property⟩
      left_inv i := by apply Subtype.ext; exact σ.symm_apply_apply i.val
      right_inv i := by apply Subtype.ext; exact σ.apply_symm_apply i.val
    }
    have Hmono : StrictMono F := by
      intro i k hik
      have hsame : slots i.val=slots k.val := i.property.trans k.property.symm
      exact ((Hord i.val k.val).mp ⟨hik,hsame⟩).1
    let O := Hmono.orderIsoOfSurjective F F.surjective
    have HO : O=OrderIso.refl _ := Subsingleton.elim _ _
    intro i
    exact congrArg (fun o : {i : Fin n // slots i=q} ≃o _ => (o i).val) HO
  apply Equiv.ext
  intro i
  have H := hfix (slots i) ⟨i,rfl⟩
  exact ζ.symm_apply_eq.mp H

end Unique

section Singleton
variable {E : Type*} [Fintype E] [DecidableEq E] {n a e : ℕ}

/-- The two surviving j=1 cuts, with one moving variable and
no retained A variable. -/
def singletonSurvivor (a : ℕ) (ha : 1≤a) (u : Fin 2) : LongSplit a :=
  ⟨⟨1,by omega⟩,u⟩

/-- Relabel just the outward and return pieces. -/
def swapPass : Slot E→Slot E
  | Sum.inl Piece.low => Sum.inl Piece.up
  | Sum.inl Piece.up => Sum.inl Piece.low
  | q => q

theorem swapPass_involutive : Function.Involutive (swapPass (E:=E)) := by
  intro q
  rcases q with p|o
  · cases p <;> rfl
  · rfl

theorem singletonSurvivorSlots_swap (labels : Fin n→ArcLabel E)
    (en : LongEnumeration labels a) (ha : 1≤a) (i : Fin n) :
    survivorSourceSlots labels en (singletonSurvivor a ha 1) i =
      swapPass (survivorSourceSlots labels en (singletonSurvivor a ha 0) i) := by
  by_cases hi : labels i=none
  · let r := en.symm ⟨i,hi⟩
    have hr : (en r).val=i := congrArg Subtype.val (en.apply_symm_apply ⟨i,hi⟩)
    rw [←hr,survivorSourceSlots_long,survivorSourceSlots_long]
    simp [singletonSurvivor]
    split_ifs <;> rfl
  · simp [survivorSourceSlots,hi,swapPass]

theorem singletonJointSlot_swap (arc : Fin e→E) (i : JointIndex 0 1 (a-1) e) :
    jointSlot (1 : Fin 2) arc i=swapPass (jointSlot (0 : Fin 2) arc i) := by
  rcases i with (i|i)|i
  · have hi : i=0 := by apply Fin.ext; have H:=i.isLt; omega
    subst i
    rfl
  · rfl
  · rfl

theorem singletonJointOrder_same (arc : Fin e→E)
    (i k : JointIndex 0 1 (a-1) e) :
    (if jointReverse (0 : Fin 2) i then jointBefore (0 : Fin 2) arc k i
      else jointBefore (0 : Fin 2) arc i k) ↔
    (if jointReverse (1 : Fin 2) i then jointBefore (1 : Fin 2) arc k i
      else jointBefore (1 : Fin 2) arc i k) := by
  rcases i with (i|i)|i <;> rcases k with (k|k)|k <;>
    simp [jointReverse,jointBefore,group]
  have hi : i=k := by apply Fin.ext; have H:=i.isLt; have K:=k.isLt; omega
  subst k
  simp

/-- The SAME source coordinate matching serves both singleton cuts,
since reversing the order of a singleton has no effect. -/
theorem singletonSurvivor_compat_same (labels : Fin n→ArcLabel E)
    (en : LongEnumeration labels a) (ha : 1≤a) (arc : Fin e→E)
    (ξ : Fin n≃JointIndex 0 1 (a-1) e)
    (hc : cellOrderCompatibility (survivorSourceSlots labels en (singletonSurvivor a ha 0)) ξ 0 arc) :
    cellOrderCompatibility (survivorSourceSlots labels en (singletonSurvivor a ha 1)) ξ 1 arc := by
  refine ⟨?_,?_⟩
  · intro i
    rw [singletonSurvivorSlots_swap,hc.1,singletonJointSlot_swap]
  · intro i k
    have H : mixedCellOrder (survivorSourceSlots labels en (singletonSurvivor a ha 1)) (ξ.symm i) (ξ.symm k)
        ↔ mixedCellOrder (survivorSourceSlots labels en (singletonSurvivor a ha 0)) (ξ.symm i) (ξ.symm k) := by
      simp only [mixedCellOrder,singletonSurvivorSlots_swap]
      exact and_congr_right (fun _=>swapPass_involutive.injective.eq_iff)
    exact H.trans ((hc.2 i k).trans (singletonJointOrder_same arc i k))

theorem singletonSurvivorEquiv_same (labels : Fin n→ArcLabel E)
    (en : LongEnumeration labels a) (ha : 1≤a) (arc : Fin e→E)
    (hd : (Finset.univ.filter (fun i=>labels i=some none)).card=0)
    (he : ∀ x,(Finset.univ.filter (fun i=>labels i=some (some x))).card=
      (Finset.univ.filter (fun i=>arc i=x)).card) :
    survivorOrderEquiv labels en (singletonSurvivor a ha 0) arc hd he =
      survivorOrderEquiv labels en (singletonSurvivor a ha 1) arc hd he := by
  apply cellOrderCompatibility_unique (survivorSourceSlots labels en (singletonSurvivor a ha 1))
    _ _ 1 arc
  · apply singletonSurvivor_compat_same
    exact survivorOrderEquiv_compatible labels en (singletonSurvivor a ha 0) arc hd he
  · exact survivorOrderEquiv_compatible labels en (singletonSurvivor a ha 1) arc hd he

end Singleton

section ExteriorEnumeration
variable {E : Type*} [Fintype E] [DecidableEq E] {n a e : ℕ}

/-- The exterior variables are exactly the original source indices
not on the retained A or moving long arcs. -/
def IsExterior (l : ArcLabel E) : Prop := l≠none ∧ l≠some none
instance (l : ArcLabel E) : Decidable (IsExterior l) :=
  inferInstanceAs (Decidable (l≠none ∧ l≠some none))

theorem exterior_iff (l : ArcLabel E) : IsExterior l ↔ ∃ x : E,l=some (some x) := by
  rcases l with _|(_|x) <;> simp [IsExterior]

abbrev ExteriorEnumeration (labels : Fin n→ArcLabel E) (e : ℕ) :=
  Fin e ≃o {i : Fin n // IsExterior (labels i)}

def exteriorEnumerationOfCard (labels : Fin n→ArcLabel E)
    (he : (Finset.univ.filter (fun i=>IsExterior (labels i))).card=e) :
    ExteriorEnumeration labels e := by
  classical
  let T := Finset.univ.filter (fun i=>IsExterior (labels i))
  exact (T.orderIsoOfFin he).trans (OrderIso.setCongr _ _ (by
    ext i
    change i∈T ↔ IsExterior (labels i)
    simp [T]))

/-- Actual unchanged exterior label extracted from its source index.
No independent exterior assignment is required. -/
def exteriorArcOfEnum (labels : Fin n→ArcLabel E)
    (ext : ExteriorEnumeration labels e) (r : Fin e) : E :=
  Classical.choose ((exterior_iff _).mp (ext r).property)

theorem exteriorArcOfEnum_spec (labels : Fin n→ArcLabel E)
    (ext : ExteriorEnumeration labels e) (r : Fin e) :
    labels (ext r).val=some (some (exteriorArcOfEnum labels ext r)) :=
  Classical.choose_spec ((exterior_iff _).mp (ext r).property)

theorem exteriorArcOfEnum_count (labels : Fin n→ArcLabel E)
    (ext : ExteriorEnumeration labels e) (x : E) :
    (Finset.univ.filter (fun i=>labels i=some (some x))).card =
      (Finset.univ.filter (fun i=>exteriorArcOfEnum labels ext i=x)).card := by
  rw [count_equiv_subtype (fun i=>IsExterior (labels i)) _
    ext.toEquiv (fun i hi=>(exterior_iff _).mpr ⟨x,hi⟩)]
  change (Finset.univ.filter (fun r : Fin e=>labels (ext r).val=some (some x))).card=_
  simp_rw [exteriorArcOfEnum_spec,Option.some.injEq]

/-- The source map can now be constructed from the original label
assignment and counts, deriving the exterior labels themselves. -/
def sourceOrderEquiv (labels : Fin n→ArcLabel E) (en : LongEnumeration labels a)
    (s : LongSplit a) (ext : ExteriorEnumeration labels e) :
    Fin n≃JointIndex ((Finset.univ.filter (fun i=>labels i=some none)).card)
      s.1.val (a-s.1.val) e :=
  survivorOrderEquiv labels en s (exteriorArcOfEnum labels ext) rfl
    (exteriorArcOfEnum_count labels ext)

theorem sourceOrderEquiv_compatible {p : ExchangeParams} (S : p.GrowthStage E)
    (h : S.active=Piece.tail) (labels : Fin n→ArcLabel E) (en : LongEnumeration labels a)
    (s : LongSplit a) (ext : ExteriorEnumeration labels e) :
    cellOrderCompatibility (slotOf S labels (assignmentToCell S h labels en (survivorAssignment s)))
      (sourceOrderEquiv labels en s ext) s.2 (exteriorArcOfEnum labels ext) :=
  actualSurvivorOrderEquiv_compatible S h labels en s _ rfl (exteriorArcOfEnum_count labels ext)

/-- The literal count-only joint coordinate transform preserves the
restricted source measure. -/
theorem sourceOrderEquiv_preserves {p : ExchangeParams} (S : p.GrowthStage E)
    (h : S.active=Piece.tail) (labels : Fin n→ArcLabel E) (en : LongEnumeration labels a)
    (s : LongSplit a) (ext : ExteriorEnumeration labels e) :
    MeasurePreserving (cellToJoint (sourceOrderEquiv labels en s ext) s.2)
      ((cubeMeasure n).restrict (unitChamber (mixedCellOrder
        (slotOf S labels (assignmentToCell S h labels en (survivorAssignment s))))))
      ((jointMeasure ((Finset.univ.filter (fun i=>labels i=some none)).card)
        s.1.val (a-s.1.val) e).restrict
          (rawRegion ((Finset.univ.filter (fun i=>labels i=some none)).card)
            s.1.val (a-s.1.val) s.2 ×ˢ exteriorRegion (exteriorArcOfEnum labels ext))) :=
  cellToJoint_measurePreserving_restrict _ _ _ _ (sourceOrderEquiv_compatible S h labels en s ext)

end ExteriorEnumeration

section CanonicalGeometry
open AVCheck.ActualEpsilonMotion AVCheck.ActualEpsilonMotion.EpsilonFamily
open AVCheck.ActualPeriodBasisBridge AVCheck.ActualPeriodDilation
open AVCheck.ActualPeriodIndependence
variable {K : ℕ}

/-- The unchanged exterior canonical rays. -/
abbrev ExchangeExterior (A B : Fin K) := {i : Fin K // i ≠ B ∧ i ≠ A}

/-- A canonical labelling identifies B with the moving long arc,
A with the retained horizontal arc, and every other ray with itself. -/
def canonicalRayLabelEquiv (A B : Fin K) (hAB : A≠B) :
    ArcLabel (ExchangeExterior A B) ≃ Fin K where
  toFun
    | none => B
    | some none => A
    | some (some i) => i.val
  invFun i := if hB : i=B then none else if hA : i=A then some none
    else some (some ⟨i,hB,hA⟩)
  left_inv l := by
    rcases l with _|(_|i) <;> simp [hAB]
    simp [i.property.1,i.property.2]
  right_inv i := by
    by_cases hB : i=B
    · simp [hB]
    · by_cases hA : i=A <;> simp [hA,hB,hAB]

theorem canonicalRayLabelEquiv_none (A B : Fin K) (hAB : A≠B) :
    canonicalRayLabelEquiv A B hAB none=B := rfl
theorem canonicalRayLabelEquiv_A (A B : Fin K) (hAB : A≠B) :
    canonicalRayLabelEquiv A B hAB (some none)=A := rfl
theorem canonicalRayLabelEquiv_ext (A B : Fin K) (hAB : A≠B)
    (i : ExchangeExterior A B) : canonicalRayLabelEquiv A B hAB (some (some i))=i.val := rfl

variable (A B : Fin K) (hAB : A≠B)
variable (F : EpsilonFamily (ExchangeExterior A B))

def exchangeLabelSlope : ArcLabel (ExchangeExterior A B)→ℝ
  | none => F.b
  | some none => 0
  | some (some i) => F.slope i

def exchangeLabelLength : ArcLabel (ExchangeExterior A B)→ℝ
  | none => F.R
  | some none => F.x
  | some (some i) => F.length i

theorem exchangeLabelLength_pos (l : ArcLabel (ExchangeExterior A B)) :
    0<exchangeLabelLength A B F l := by
  rcases l with _|(_|i)
  · exact F.δpos.trans_le F.δR
  · exact F.δpos.trans_le F.δx
  · exact F.length_pos i

theorem exchangeLabelSlope_injective : Function.Injective (exchangeLabelSlope A B F) := by
  have hb := F.δpos.trans_le F.δb
  intro i k H
  rcases i with _|(_|i) <;> rcases k with _|(_|k) <;> simp [exchangeLabelSlope] at H ⊢
  · linarith
  · rcases F.external k with hk|hk <;> linarith [F.δpos]
  · linarith
  · rcases F.external k with hk|hk <;> linarith [F.δpos]
  · rcases F.external i with hi|hi <;> linarith [F.δpos]
  · rcases F.external i with hi|hi <;> linarith [F.δpos]
  · exact F.slope_inj H

def exchangeEndpoint (i : Fin K) : ℂ :=
  ray (exchangeLabelSlope A B F ((canonicalRayLabelEquiv A B hAB).symm i))
      (exchangeLabelLength A B F ((canonicalRayLabelEquiv A B hAB).symm i))

def exchangeRadii (i : Fin K) : ℝ := ‖exchangeEndpoint A B hAB F i‖
def exchangeDirections (i : Fin K) : ℂ :=
  exchangeEndpoint A B hAB F i / (exchangeRadii A B hAB F i : ℂ)

theorem exchangeRadii_pos (i : Fin K) : 0<exchangeRadii A B hAB F i :=
  norm_pos_iff.mpr (ray_nonzero (exchangeLabelLength_pos A B F _))

theorem exchangeRadii_positive :
    exchangeRadii A B hAB F ∈ positiveRadii K :=
  exchangeRadii_pos A B hAB F

theorem exchangeDirections_unit (i : Fin K) : ‖exchangeDirections A B hAB F i‖=1 := by
  unfold exchangeDirections
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exchangeRadii_pos A B hAB F i)]
  exact div_self (exchangeRadii_pos A B hAB F i).ne'

theorem exchangeDirections_injective :
    Function.Injective (exchangeDirections A B hAB F) := by
  intro i k H
  apply (canonicalRayLabelEquiv A B hAB).symm.injective
  apply exchangeLabelSlope_injective A B F
  have re := congrArg Complex.re H
  have im := congrArg Complex.im H
  simp only [exchangeDirections,exchangeEndpoint,Complex.div_ofReal_re,Complex.div_ofReal_im,ray_re,ray_im] at re im
  have h1 := exchangeLabelLength_pos A B F ((canonicalRayLabelEquiv A B hAB).symm i)
  have h2 := exchangeLabelLength_pos A B F ((canonicalRayLabelEquiv A B hAB).symm k)
  have hi := exchangeRadii_pos A B hAB F i
  have hk := exchangeRadii_pos A B hAB F k
  rw [mul_div_assoc,mul_div_assoc,←re] at im
  exact mul_right_cancel₀ (div_pos h1 hi).ne' im

theorem exchangeEndpoint_normalized (i : Fin K) :
    rayEndpoints (exchangeDirections A B hAB F) (exchangeRadii A B hAB F) i =
      exchangeEndpoint A B hAB F i := by
  unfold rayEndpoints exchangeDirections
  rw [mul_comm,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (exchangeRadii_pos A B hAB F i).ne')]

theorem exchangeEndpoint_A :
    exchangeEndpoint A B hAB F A=(F.x:ℂ) := by
  have H : (canonicalRayLabelEquiv A B hAB).symm A=some none :=
    (canonicalRayLabelEquiv A B hAB).symm_apply_eq.mpr rfl
  simp [exchangeEndpoint,H,exchangeLabelSlope,exchangeLabelLength,ray]

theorem exchangeEndpoint_B :
    exchangeEndpoint A B hAB F B=ray F.b F.R := by
  have H : (canonicalRayLabelEquiv A B hAB).symm B=none :=
    (canonicalRayLabelEquiv A B hAB).symm_apply_eq.mpr rfl
  simp [exchangeEndpoint,H,exchangeLabelSlope,exchangeLabelLength]

theorem exchangeEndpoint_ext (i : ExchangeExterior A B) :
    exchangeEndpoint A B hAB F i.val=ray (F.slope i) (F.length i) := by
  have H : (canonicalRayLabelEquiv A B hAB).symm i.val=some (some i) :=
    (canonicalRayLabelEquiv A B hAB).symm_apply_eq.mpr rfl
  simp [exchangeEndpoint,H,exchangeLabelSlope,exchangeLabelLength]

/-- The single canonical geometry used for every value of j and
every outward/return split. -/
theorem exchangeCanonical_hgeo {d j b e : ℕ} (arc : Fin e→ExchangeExterior A B)
    (i : JointIndex d j b e) :
    rayEndpoints (exchangeDirections A B hAB F) (exchangeRadii A B hAB F)
        (jointTargetArc A B (Subtype.val ∘ arc) i) =
      jointTargetTangents (d:=d) (j:=j) (b:=b) F.x F.R F.b (F.slope∘arc) (F.length∘arc) i := by
  rw [exchangeEndpoint_normalized]
  rcases i with (i|i)|i
  · exact exchangeEndpoint_A A B hAB F
  · exact exchangeEndpoint_B A B hAB F
  · exact exchangeEndpoint_ext A B hAB F (arc i)

/-- Fixed puncture numbering: the origin is 0, and all nonzero
punctures have their literal canonical ray labels. -/
def exchangePunctureEquiv : StagePuncture (ExchangeExterior A B) ≃ Fin (K+1) where
  toFun
    | Sum.inl false => 0
    | Sum.inl true => B.succ
    | Sum.inr none => A.succ
    | Sum.inr (some exti) => exti.val.succ
  invFun := Fin.cases (Sum.inl false) (fun i =>
    match (canonicalRayLabelEquiv A B hAB).symm i with
    | none => Sum.inl true
    | some o => Sum.inr o)
  left_inv q := by
    rcases q with q|(_|q)
    · cases q <;> simp [canonicalRayLabelEquiv]
    · simp [canonicalRayLabelEquiv,hAB]
    · simp [canonicalRayLabelEquiv,q.property.1,q.property.2]
  right_inv q := by
    refine Fin.cases ?_ (fun i=>?_) q
    · rfl
    · simp only [Fin.cases_succ]
      generalize h : (canonicalRayLabelEquiv A B hAB).symm i = l
      have H := (canonicalRayLabelEquiv A B hAB).symm_apply_eq.mp h
      rcases l with _|(_|l)
      · exact congrArg Fin.succ H.symm
      · exact congrArg Fin.succ H.symm
      · exact congrArg Fin.succ H.symm

theorem exchangeCanonical_hz (q : StagePuncture (ExchangeExterior A B)) :
    puncturePoint (rayEndpoints (exchangeDirections A B hAB F) (exchangeRadii A B hAB F))
      (exchangePunctureEquiv A B hAB q)=F.xPoint q := by
  rcases q with q|(_|q)
  · cases q
    · rfl
    · exact (exchangeEndpoint_normalized A B hAB F B).trans (exchangeEndpoint_B A B hAB F)
  · exact (exchangeEndpoint_normalized A B hAB F A).trans (exchangeEndpoint_A A B hAB F) |>.trans (by simp [xPoint,ray])
  · exact (exchangeEndpoint_normalized A B hAB F q.val).trans (exchangeEndpoint_ext A B hAB F q)

theorem exchangeCanonical_hext {e : ℕ} (arc : Fin e→ExchangeExterior A B) :
    exteriorRegion (Subtype.val ∘ arc)=exteriorRegion arc := by
  ext t
  change (∀ i,t i∈Ioo (0:ℝ) 1) ∧ (∀ i j,i<j ∧ (arc i).val=(arc j).val→t i<t j) ↔ _
  simp only [Subtype.val_inj]
  rfl

end CanonicalGeometry

section PairLabels
open AVCheck.Uniqueness AVCheck.ActualSymmetricWeights AVCheck.ActualPeriodBasisBridge AVCheck.ActualExchangeLimit
variable {K n a d : ℕ} (pre post : List ℕ)
variable (hv : Valid K n (pair pre post a d))

def exchangeA : Fin K := ⟨pre.length+1,by
  have H := hv.1
  simp [pair] at H
  omega⟩

def exchangeB : Fin K := ⟨pre.length,by
  have H := hv.1
  simp [pair] at H
  omega⟩

theorem exchangeAB_ne : exchangeA pre post hv ≠ exchangeB pre post hv := by
  intro H
  have h := congrArg Fin.val H
  simp [exchangeA,exchangeB] at h

theorem pair_getD_B (pre post : List ℕ) (a d : ℕ) :
    (pair pre post a d).getD pre.length 0=a := by
  rw [pair,List.append_assoc,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega)]
  simp

theorem pair_getD_A (pre post : List ℕ) (a d : ℕ) :
    (pair pre post a d).getD (pre.length+1) 0=d := by
  rw [pair,List.append_assoc,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega)]
  simp

theorem pair_getD_exterior (pre post : List ℕ) (a d a' d' i : ℕ)
    (hi : i≠pre.length) (hi' : i≠pre.length+1) :
    (pair pre post a d).getD i 0=(pair pre post a' d').getD i 0 := by
  unfold pair
  rw [List.append_assoc,List.append_assoc]
  by_cases h : i<pre.length
  · simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left h]
  · have H : pre.length ≤ i := by omega
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right H]
    have H' : 2 ≤ i-pre.length := by omega
    simp only [List.getElem?_append_right (show [a,d].length ≤ i-pre.length from H'),
      List.getElem?_append_right (show [a',d'].length ≤ i-pre.length from H')]
    rfl

theorem sortedRayAssignment_filter_getD (x : Composition K n) (i : Fin K) :
    (Finset.univ.filter (fun j=>sortedRayAssignment x j=i)).card=x.val.getD i.val 0 := by
  rw [← Fintype.card_subtype]
  change count (sortedRayAssignment x) i=_
  rw [sortedRayAssignment_count]
  change x.val.get ⟨i.val,_⟩=_
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw [x.property.1]; exact i.isLt)]
  rfl

/-- Original canonical source column, with precise long/retained and
exterior labels from its composition. -/
def canonicalPairSourceLabels : Fin n→ArcLabel (ExchangeExterior (exchangeA pre post hv) (exchangeB pre post hv)) :=
  (canonicalRayLabelEquiv _ _ (exchangeAB_ne pre post hv)).symm ∘
    sortedRayAssignment (⟨pair pre post a d,hv⟩ : Composition K n)

theorem canonicalPairSourceLabel_count
    (l : ArcLabel (ExchangeExterior (exchangeA pre post hv) (exchangeB pre post hv))) :
    (Finset.univ.filter (fun i=>canonicalPairSourceLabels pre post hv i=l)).card =
      (pair pre post a d).getD
        ((canonicalRayLabelEquiv _ _ (exchangeAB_ne pre post hv)) l).val 0 := by
  unfold canonicalPairSourceLabels
  simp only [Function.comp_apply,Equiv.symm_apply_eq]
  exact sortedRayAssignment_filter_getD _ _

theorem canonicalPairSource_long_count :
    (Finset.univ.filter (fun i=>canonicalPairSourceLabels pre post hv i=none)).card=a := by
  rw [canonicalPairSourceLabel_count]
  exact pair_getD_B pre post a d

theorem canonicalPairSource_A_count :
    (Finset.univ.filter (fun i=>canonicalPairSourceLabels pre post hv i=some none)).card=d := by
  rw [canonicalPairSourceLabel_count]
  exact pair_getD_A pre post a d

def canonicalPairLongEnumeration :
    LongEnumeration (canonicalPairSourceLabels pre post hv) a :=
  longEnumerationOfCard _ (canonicalPairSource_long_count pre post hv)

def canonicalPairExteriorCount : ℕ :=
  (Finset.univ.filter (fun i=>IsExterior (canonicalPairSourceLabels pre post hv i))).card

def canonicalPairExteriorEnumeration :
    ExteriorEnumeration (canonicalPairSourceLabels pre post hv) (canonicalPairExteriorCount pre post hv) :=
  exteriorEnumerationOfCard _ rfl

def canonicalPairExteriorArc : Fin (canonicalPairExteriorCount pre post hv)→
      ExchangeExterior (exchangeA pre post hv) (exchangeB pre post hv) :=
  exteriorArcOfEnum _ (canonicalPairExteriorEnumeration pre post hv)

theorem canonicalPairExteriorArc_count
    (x : ExchangeExterior (exchangeA pre post hv) (exchangeB pre post hv)) :
    (Finset.univ.filter (fun i=>canonicalPairExteriorArc pre post hv i=x)).card =
       (pair pre post a d).getD x.val.val 0 := by
  unfold canonicalPairExteriorArc
  rw [←exteriorArcOfEnum_count _ (canonicalPairExteriorEnumeration pre post hv)]
  exact canonicalPairSourceLabel_count pre post hv (some (some x))

/-- Actual target composition, with the j moved long variables now on A. -/
def canonicalPairTarget (j : Fin (a+1)) : Composition K n :=
  ⟨pair pre post (a-j.val) (d+j.val),by
    have H1 := hv.1
    have H2 := hv.2
    have hj := j.isLt
    simp [Valid,pair,List.sum_append] at H1 H2 ⊢
    omega⟩

theorem canonicalPairTarget_count (j : Fin (a+1)) (k : Fin K) :
    (Finset.univ.filter (fun i=>sortedRayAssignment (canonicalPairTarget pre post hv j) i=k)).card =
      (if exchangeA pre post hv=k then d+j.val else 0)+
      (if exchangeB pre post hv=k then a-j.val else 0)+
      (Finset.univ.filter (fun i=>(canonicalPairExteriorArc pre post hv i).val=k)).card := by
  classical
  rw [sortedRayAssignment_filter_getD]
  change (pair pre post (a-j.val) (d+j.val)).getD k.val 0=_
  by_cases hA : exchangeA pre post hv=k
  · subst k
    have H (i : Fin (canonicalPairExteriorCount pre post hv)) :
        (canonicalPairExteriorArc pre post hv i).val ≠ exchangeA pre post hv :=
      (canonicalPairExteriorArc pre post hv i).property.2
    rw [show (exchangeA pre post hv).val=pre.length+1 from rfl,pair_getD_A]
    simp [exchangeAB_ne pre post hv,Ne.symm (exchangeAB_ne pre post hv),H]
  · by_cases hB : exchangeB pre post hv=k
    · subst k
      have H (i : Fin (canonicalPairExteriorCount pre post hv)) :
          (canonicalPairExteriorArc pre post hv i).val ≠ exchangeB pre post hv :=
        (canonicalPairExteriorArc pre post hv i).property.1
      rw [show (exchangeB pre post hv).val=pre.length from rfl,pair_getD_B]
      simp [hA,H]
    · let x : ExchangeExterior (exchangeA pre post hv) (exchangeB pre post hv) :=
        ⟨k,Ne.symm hB,Ne.symm hA⟩
      have H (i : Fin (canonicalPairExteriorCount pre post hv)) :
          (canonicalPairExteriorArc pre post hv i).val=k ↔ canonicalPairExteriorArc pre post hv i=x := by
        constructor
        · exact fun H=>Subtype.ext H
        · exact congrArg Subtype.val
      simp only [hA,hB,if_false,zero_add,H]
      rw [canonicalPairExteriorArc_count]
      apply pair_getD_exterior
      · exact fun H=>hB (Fin.ext H.symm)
      · exact fun H=>hA (Fin.ext H.symm)

/-- Canonical target matching follows from literal pair occupancies. -/
def canonicalPairTargetEquiv (j : Fin (a+1)) :
    Fin n≃JointIndex d j.val (a-j.val) (canonicalPairExteriorCount pre post hv) :=
  Classical.choose (targetOrderCompatibility_exists (exchangeA pre post hv) (exchangeB pre post hv)
    (Subtype.val ∘ canonicalPairExteriorArc pre post hv)
    (sortedRayAssignment (canonicalPairTarget pre post hv j))
    (exchangeAB_ne pre post hv) (fun i=>⟨(canonicalPairExteriorArc pre post hv i).property.2,(canonicalPairExteriorArc pre post hv i).property.1⟩)
    (canonicalPairTarget_count pre post hv j))

theorem canonicalPairTargetEquiv_compatible (j : Fin (a+1)) :
    targetOrderCompatibility (canonicalPairTargetEquiv pre post hv j)
      (exchangeA pre post hv) (exchangeB pre post hv)
      (Subtype.val ∘ canonicalPairExteriorArc pre post hv)
      (sortedRayAssignment (canonicalPairTarget pre post hv j)) :=
  Classical.choose_spec (targetOrderCompatibility_exists _ _ _ _
    (exchangeAB_ne pre post hv) (fun i=>⟨(canonicalPairExteriorArc pre post hv i).property.2,(canonicalPairExteriorArc pre post hv i).property.1⟩)
    (canonicalPairTarget_count pre post hv j))

def canonicalPairSourceEquiv (s : LongSplit a) :
    Fin n≃JointIndex d s.1.val (a-s.1.val) (canonicalPairExteriorCount pre post hv) :=
  survivorOrderEquiv (canonicalPairSourceLabels pre post hv) (canonicalPairLongEnumeration pre post hv)
    s (canonicalPairExteriorArc pre post hv) (canonicalPairSource_A_count pre post hv)
    (exteriorArcOfEnum_count _ (canonicalPairExteriorEnumeration pre post hv))

theorem canonicalPairSourceEquiv_compatible
    {p : ExchangeParams} (S : p.GrowthStage (ExchangeExterior (exchangeA pre post hv) (exchangeB pre post hv)))
    (h : S.active=Piece.tail) (s : LongSplit a) :
    cellOrderCompatibility (slotOf S (canonicalPairSourceLabels pre post hv)
      (assignmentToCell S h _ (canonicalPairLongEnumeration pre post hv) (survivorAssignment s)))
      (canonicalPairSourceEquiv pre post hv s) s.2 (canonicalPairExteriorArc pre post hv) :=
  actualSurvivorOrderEquiv_compatible S h _ _ _ _ (canonicalPairSource_A_count pre post hv)
    (exteriorArcOfEnum_count _ (canonicalPairExteriorEnumeration pre post hv))

theorem exchangeB_lt_A : exchangeB pre post hv < exchangeA pre post hv := by
  change pre.length<pre.length+1
  omega

theorem exchangeBA_adjacent (k : Fin K) : ¬(exchangeB pre post hv<k ∧ k<exchangeA pre post hv) := by
  change ¬(pre.length<k.val ∧ k.val<pre.length+1)
  omega

theorem canonicalPairTarget_eq_targetComposition (j : Fin (a+1)) :
    canonicalPairTarget pre post hv j =
      targetComposition pre post a d hv ⟨a-j.val,by omega⟩ := by
  apply Subtype.ext
  change pair pre post (a-j.val) (d+j.val)=pair pre post (a-j.val) (a+d-(a-j.val))
  have hj:=j.isLt
  congr 1
  omega

theorem canonicalPairSourceLabels_stage :
    canonicalPairSourceLabels pre post hv =
      AVCheck.ActualStraightJoins.stageArcLabel (exchangeB pre post hv) (exchangeA pre post hv) ∘
        sortedRayAssignment (⟨pair pre post a d,hv⟩ : Composition K n) := rfl

/-- Swapping the two labelled target rays gives precisely the
canonical target column at first occupancy d+j. -/
theorem canonicalPairTarget_swap_count (j : Fin (a+1)) (k : Fin K) :
    count (Equiv.swap (exchangeB pre post hv) (exchangeA pre post hv) ∘
      sortedRayAssignment (canonicalPairTarget pre post hv j)) k =
      count (sortedRayAssignment (targetComposition pre post a d hv
        ⟨d+j.val,by have hj:=j.isLt; omega⟩)) k := by
  unfold count
  simp only [Fintype.card_subtype,Function.comp_apply,Equiv.swap_apply_eq_iff]
  rw [sortedRayAssignment_filter_getD,sortedRayAssignment_filter_getD]
  have H : a+d-(d+j.val)=a-j.val := by have hj:=j.isLt; omega
  change (pair pre post (a-j.val) (d+j.val)).getD
      (Equiv.swap (exchangeB pre post hv) (exchangeA pre post hv) k).val 0 =
    (pair pre post (d+j.val) (a+d-(d+j.val))).getD k.val 0
  rw [H]
  by_cases hB : k=exchangeB pre post hv
  · subst k
    rw [Equiv.swap_apply_left]
    exact (pair_getD_A pre post (a-j.val) (d+j.val)).trans
      (pair_getD_B pre post (d+j.val) (a-j.val)).symm
  · by_cases hA : k=exchangeA pre post hv
    · subst k
      rw [Equiv.swap_apply_right]
      exact (pair_getD_B pre post (a-j.val) (d+j.val)).trans
        (pair_getD_A pre post (d+j.val) (a-j.val)).symm
    · rw [Equiv.swap_apply_of_ne_of_ne hB hA]
      apply pair_getD_exterior
      · exact fun H=>hB (Fin.ext H)
      · exact fun H=>hA (Fin.ext H)

/-- The actual integration-variable tuple of the swapped column is
a permutation of the canonical target tuple. -/
theorem canonicalPairTarget_swap_permutation (j : Fin (a+1)) :
    ∃ π : Equiv.Perm (Fin n),∀ i,
      sortedRayAssignment (targetComposition pre post a d hv ⟨d+j.val,by have hj:=j.isLt; omega⟩) (π i) =
      Equiv.swap (exchangeB pre post hv) (exchangeA pre post hv)
        (sortedRayAssignment (canonicalPairTarget pre post hv j) i) := by
  exact (count_eq_iff_perm _ _).mp (funext (canonicalPairTarget_swap_count pre post hv j))

end PairLabels

end AVCheck.ActualExchangeSourceOrder
