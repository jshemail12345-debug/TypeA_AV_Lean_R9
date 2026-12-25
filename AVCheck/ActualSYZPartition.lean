import AVCheck.ActualAllLevelDS

/-! The literal type A partition selection in the SYZ comparison.
The external cyclotomic/covering-duality interpretation is stated
separately from the verified arithmetic and matrix profiles. -/
namespace AVCheck.ActualSYZPartition
noncomputable section
open Set
open scoped BigOperators
open AVCheck.Geometry AVCheck.Levels AVCheck.ActualFinalAssembly
open AVCheck.ActualAllLevelDS AVCheck.ActualPeriodSourceReduction
open AVCheck.ActualGroupedGeometry AVCheck.ActualSeparatedClass

/-- All partitions of n satisfying the cyclotomic bound p are
dominated by the actual capped partition (p^m,r), with harmless
zero padding. This proves that its selection is the largest one,
not merely a partition satisfying the bound. -/
theorem cappedRows_largest_bounded (n p : ℕ) (hp : 0<p)
    (rows : List ℕ) (hs : descending rows) (ht : rows.sum=n)
    (hsize : ∀ i : Fin rows.length, rows.get i≤p) :
    ∀ j,rowPrefix rows j≤rowPrefix (cappedRows n p) j := by
  have H := (admissible_rank_iff rows n p hs ht).mp
    ((rankAt_zero_iff_block_sizes rows p).mpr hsize)
  intro j
  rw [cappedRows_prefix n p j hp]
  exact H j

theorem cappedRows_is_selected (n p : ℕ) (hp : 0<p) :
    descending (cappedRows n p) ∧ (cappedRows n p).sum=n ∧
      (∀ i : Fin (cappedRows n p).length,(cappedRows n p).get i≤p) ∧
      (∀ rows : List ℕ,descending rows → rows.sum=n →
        (∀ i : Fin rows.length,rows.get i≤p)→
        ∀ j,rowPrefix rows j≤rowPrefix (cappedRows n p) j) :=
  ⟨cappedRows_descending n p hp,cappedRows_sum n p,cappedRows_all_le n p hp,
    fun rows hs ht h=> cappedRows_largest_bounded n p hp rows hs ht h⟩

/-- The literal Bala--Carter block list, dropping the padded zero
if and only if the Euclidean remainder vanishes. -/
def selectedLeviBlocks (n p : ℕ) : List ℕ :=
  (cappedRows n p).filter (fun x=>x≠0)

theorem selectedLeviBlocks_shape (n p : ℕ) (hp : 0<p) :
    selectedLeviBlocks n p=
      List.replicate (n/p) p ++ (if n%p=0 then [] else [n%p]) := by
  unfold selectedLeviBlocks cappedRows
  rw [List.filter_append]
  simp only [List.filter_replicate, hp.ne', decide_false, Bool.not_false, if_true]
  by_cases h : n%p=0 <;> simp [h,hp.ne']

/-- Under the cited degree-q regular covering duality on each type A
Levi factor, the block partitions are exactly these literal lists.
No condition on rigidity of the orbit is introduced. -/
def coveringBlockRows (n p q : ℕ) : List (List ℕ) :=
  (selectedLeviBlocks n p).map (fun h=>cappedRows h q)

theorem coveringBlockRows_shape (n p q : ℕ) (hp : 0<p) :
    coveringBlockRows n p q =
      List.replicate (n/p) (cappedRows p q) ++
        (if n%p=0 then [] else [cappedRows (n%p) q]) := by
  rw [coveringBlockRows,selectedLeviBlocks_shape n p hp,List.map_append,List.map_replicate]
  split <;> rfl

theorem selectedLeviBlocks_numerator_one (n : ℕ) :
    selectedLeviBlocks n 1=List.replicate n 1 := by
  rw [selectedLeviBlocks_shape n 1 (by decide)]
  simp [Nat.mod_one]

theorem selectedLeviBlocks_admissible (n p : ℕ) (hn : 0<n) (h : n≤p) :
    selectedLeviBlocks n p=[n] := by
  have hp : 0<p := hn.trans_le h
  rw [selectedLeviBlocks_shape n p hp]
  by_cases he : n=p
  · subst p
    simp [Nat.div_self hp]
  · have hlt : n<p := by omega
    rw [Nat.div_eq_of_lt hlt,Nat.mod_eq_of_lt hlt,if_neg hn.ne']
    rfl

theorem coveringBlockRows_admissible (n p q : ℕ) (hn : 0<n) (h : n≤p) :
    coveringBlockRows n p q=[cappedRows n q] := by
  rw [coveringBlockRows,selectedLeviBlocks_admissible n p hn h]
  rfl

/-- The normalized profile's number of actual eigenvalue parameters
is strictly positive at every nonadmissible level. This is the
arithmetic part of the infinitely-many-orbits argument. -/
theorem nonadmissible_eigenparameter_positive (n p : ℕ) (hp : 2≤p) (hpn : p<n) :
    0<n/p+extraLabelCount (n%p)-1 := by
  have h1 : 0<n/p := Nat.div_pos hpn.le (by omega)
  have he := Nat.div_add_mod n p
  by_cases h0 : n%p=0
  · have hm : n/p≥2 := by
      by_contra h
      have hm' : n/p=1 := by omega
      rw [hm',h0,mul_one,add_zero] at he
      omega
    simp [extraLabelCount,h0]
    omega
  · simp [extraLabelCount,h0]
    omega

/-- Explicit arithmetic codimension difference, using the actual
computed generic and maximal nilpotent centralizer dimensions.
Subtraction is justified by the ambient matrix dimension. -/
theorem dimension_codimension_difference (n p q : ℕ)
    (hbound : (n/p)*centralizerClosed p q+centralizerClosed (n%p) q≤n^2) :
    ((n^2-((n/p)*centralizerClosed p q+centralizerClosed (n%p) q))+
      (n/p+extraLabelCount (n%p)-1))-
      (n^2-((n/p)*centralizerClosed p q+centralizerClosed (n%p) q))=
      n/p+extraLabelCount (n%p)-1 := by omega

end
end AVCheck.ActualSYZPartition
