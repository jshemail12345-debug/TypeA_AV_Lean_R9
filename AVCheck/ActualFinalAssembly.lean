import AVCheck.ActualSeparatedClass
import AVCheck.ActualSmallSymbol
import AVCheck.ActualHighIdentification
import AVCheck.ActualHighPrimary
import AVCheck.ActualUniversalHigh
import AVCheck.Levels
import AVCheck.ActualAdjoint

namespace AVCheck.ActualFinalAssembly
open scoped BigOperators Matrix
open AVCheck.CommonLocus AVCheck.Geometry AVCheck.ActualGroupedGeometry
open AVCheck.ActualDegeneration AVCheck.ActualSeparatedClass
open AVCheck.ActualSmallSymbol AVCheck.ActualCovariantReadout
open AVCheck.ActualBlockChoice AVCheck.ActualMatrixCertificate
open AVCheck.ActualAlternant AVCheck.ActualMultichain
set_option maxHeartbeats 2000000
noncomputable section

section SmallNecessity
variable {U : Type} [Fintype U] [DecidableEq U] {p n : ℕ}

abbrev PositiveChains (J : PrimaryData U p) :=
  {x : Σ u, Fin (J.rows u).length // 0 < (J.rows x.1).get x.2}

/-- Only nonempty Jordan chains carry coordinates. Removing padded zero
chains does not remove any basis vector. Reverse each chain so that the
upper-shift convention of the covariant theorem agrees with the lower
shift used in the geometric argument. -/
def positiveChainEquiv (J : PrimaryData U p) :
    (Σ x : PositiveChains J, Fin ((J.rows x.val.1).get x.val.2)) ≃
      PrimaryJordanIndex J where
  toFun x := ⟨x.1.val.1,x.1.val.2,x.2.rev⟩
  invFun x := ⟨⟨⟨x.1,x.2.1⟩,Nat.zero_lt_of_lt x.2.2.isLt⟩,x.2.2.rev⟩
  left_inv := by rintro ⟨⟨⟨u,j⟩,h⟩,i⟩; simp
  right_inv := by rintro ⟨u,j,i⟩; simp

def finiteChainLabelEquiv (J : PrimaryData U p) :
    Fin (Fintype.card (PositiveChains J)) ≃ PositiveChains J :=
  (Fintype.equivFin _).symm

def chainLength (J : PrimaryData U p) (i : Fin (Fintype.card (PositiveChains J))) : ℕ :=
  (J.rows ((finiteChainLabelEquiv J) i).val.1).get ((finiteChainLabelEquiv J) i).val.2

def chainPrimary (J : PrimaryData U p) (i : Fin (Fintype.card (PositiveChains J))) : U :=
  ((finiteChainLabelEquiv J) i).val.1

def finiteChainIndexEquiv (J : PrimaryData U p) :
    ChainIndex (chainLength J) ≃ PrimaryJordanIndex J :=
  (Equiv.sigmaCongr (finiteChainLabelEquiv J) (fun _ => Equiv.refl _)).trans (positiveChainEquiv J)

theorem chainLength_positive (J : PrimaryData U p) (i : Fin (Fintype.card (PositiveChains J))) :
    0 < chainLength J i := ((finiteChainLabelEquiv J) i).property

theorem reverse_shiftMatrix (k : ℕ) (u : ℂ) (i j : Fin k) :
    jordanBlock k u i.rev j.rev =
      (u • (1 : Matrix (Fin k) (Fin k) ℂ) + (shiftMatrix k 1 : Matrix (Fin k) (Fin k) ℂ)) i j := by
  have hi := Fin.val_rev i
  have hj := Fin.val_rev j
  have h : i.rev.val = j.rev.val+1 ↔ j.val = i.val+1 := by omega
  simp only [jordanBlock,lowerShift,shiftMatrix,Matrix.add_apply,Matrix.smul_apply,
    Matrix.one_apply,Fin.rev_inj,h,Matrix.of_apply]

theorem primaryJordanBlocks_crossChain (J : PrimaryData U p) (t : U→ℂ)
    (i j : PrimaryJordanIndex J)
    (h : (⟨i.1,i.2.1⟩ : Σ u, Fin (J.rows u).length) ≠ ⟨j.1,j.2.1⟩) :
    primaryJordanBlocks J t i j=0 := by
  rcases i with ⟨u,k,x⟩
  rcases j with ⟨v,l,y⟩
  by_cases huv : u=v
  · subst v
    have hkl : k≠l := fun hkl => h (by cases hkl; rfl)
    rw [primaryJordanBlocks, Matrix.blockDiagonal'_apply_eq,
      Matrix.blockDiagonal'_apply_ne _ _ _ hkl]
  · exact Matrix.blockDiagonal'_apply_ne _ _ _ huv

theorem finiteJordan_of_primary (J : PrimaryData U p) (t : U→ℂ)
    (e : ChainIndex (chainLength J) ≃ Fin n) :
    finiteJordan e (t ∘ chainPrimary J) =
      Matrix.reindex ((finiteChainIndexEquiv J).symm.trans e)
        ((finiteChainIndexEquiv J).symm.trans e) (primaryJordanBlocks J t) := by
  ext i j
  obtain ⟨⟨a,x⟩,rfl⟩ := e.surjective i
  obtain ⟨⟨b,y⟩,rfl⟩ := e.surjective j
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_trans_apply,
    Equiv.symm_apply_apply,Equiv.symm_symm]
  change finiteJordan e _ (e ⟨a,x⟩) (e ⟨b,y⟩) =
    primaryJordanBlocks J t (finiteChainIndexEquiv J ⟨a,x⟩)
      (finiteChainIndexEquiv J ⟨b,y⟩)
  by_cases hab : a=b
  · subst b
    rw [finiteJordan_sameLabel]
    change _ = primaryJordanBlocks J t
      ⟨chainPrimary J a,((finiteChainLabelEquiv J) a).val.2,x.rev⟩
      ⟨chainPrimary J a,((finiteChainLabelEquiv J) a).val.2,y.rev⟩
    rw [primaryJordanBlocks,Matrix.blockDiagonal'_apply_eq,Matrix.blockDiagonal'_apply_eq,
      reverse_shiftMatrix]
    rfl
  · rw [finiteJordan_crossLabel _ _ _ _ (by simpa [chainLabel] using hab)]
    have hne : ((finiteChainLabelEquiv J) a).val ≠
      ((finiteChainLabelEquiv J) b).val := fun h =>
      hab ((finiteChainLabelEquiv J).injective (Subtype.ext h))
    symm
    apply primaryJordanBlocks_crossChain
    exact hne

theorem chainPrimary_weight_sum (J : PrimaryData U p) (u : U)
    (f : ℕ→ℕ) (h0 : f 0=0) :
    (∑ k ∈ Finset.univ.filter (fun k => chainPrimary J k=u), f (chainLength J k)) =
      ((J.rows u).map f).sum := by
  classical
  rw [Finset.sum_filter]
  change (∑ k, if ((finiteChainLabelEquiv J) k).val.1=u then
    f ((J.rows ((finiteChainLabelEquiv J) k).val.1).get ((finiteChainLabelEquiv J) k).val.2)
    else 0)=_
  rw [Equiv.sum_comp (finiteChainLabelEquiv J) (fun k =>
    if k.val.1=u then f ((J.rows k.val.1).get k.val.2) else 0)]
  change (∑ k : PositiveChains J, _) = _
  rw [show (Finset.univ : Finset (PositiveChains J)) = Finset.univ.subtype
    (fun k : Σ v, Fin (J.rows v).length => 0 < (J.rows k.1).get k.2) by ext; simp,
    Finset.sum_subtype_eq_sum_filter (s:=Finset.univ)
    (f:=fun k : Σ v, Fin (J.rows v).length =>
      if k.1=u then f ((J.rows k.1).get k.2) else 0)]
  rw [Finset.sum_filter]
  have H (k : Σ v, Fin (J.rows v).length) :
      (if 0 < (J.rows k.1).get k.2 then (if k.1=u then
        f ((J.rows k.1).get k.2) else 0) else 0) =
        (if k.1=u then f ((J.rows k.1).get k.2) else 0) := by
    by_cases h : 0 < (J.rows k.1).get k.2
    · exact if_pos h
    · have hz : (J.rows k.1).get k.2=0 := Nat.eq_zero_of_not_pos h
      rw [if_neg h,hz,h0]; split <;> rfl
  simp_rw [H]
  rw [Fintype.sum_sigma, Finset.sum_eq_single u]
  · simp only [if_true]
    rw [← List.sum_ofFn]
    change (List.ofFn (f ∘ (J.rows u).get)).sum=_
    rw [← List.map_ofFn,List.ofFn_get]
  · intro v hv hne
    simp [hne]
  · simp

theorem primary_multiplicity (J : PrimaryData U p)
    (e : ChainIndex (chainLength J) ≃ Fin n) (u : U) :
    multiplicity (chainPrimary J ∘ chainLabel e) u = (J.rows u).sum := by
  classical
  rw [AVCheck.ActualBlockChoice.multiplicity,Finset.card_filter]
  rw [←Equiv.sum_comp e (fun i => if (chainPrimary J ∘ chainLabel e) i=u then 1 else 0)]
  simp only [Function.comp_apply,chainLabel,Equiv.symm_apply_apply]
  rw [Fintype.sum_sigma]
  have hs (k : Fin (Fintype.card (PositiveChains J))) :
      (∑ i : Fin (chainLength J k), if chainPrimary J k=u then (1:ℕ) else 0) =
        if chainPrimary J k=u then chainLength J k else 0 := by
    by_cases h : chainPrimary J k=u <;> simp [h]
  simp_rw [hs]
  rw [←Finset.sum_filter]
  simpa using chainPrimary_weight_sum J u id rfl

theorem primary_size_div (J : PrimaryData U p) (u : U) (hp : 0<p) :
    (J.rows u).sum / p=J.a u := by
  rw [J.size,Nat.mul_comm (J.a u),Nat.mul_add_div hp,Nat.div_eq_of_lt (J.remainder u),
    Nat.add_zero]

theorem primary_size_mod (J : PrimaryData U p) (u : U) :
    (J.rows u).sum % p=J.d u := by
  rw [J.size,Nat.mul_comm (J.a u),Nat.mul_add_mod,Nat.mod_eq_of_lt (J.remainder u)]

theorem covariant_orbit_zero (F : LabelTuple n → MatrixPoly n) (heq : detTwistEquivariant F)
    {A B : Matrix (Fin n) (Fin n) ℂ} (h : A∈matrixOrbit B) :
    covValue F A=0 ↔ covValue F B=0 := by
  obtain ⟨P,hP,H⟩ := h
  obtain ⟨g,rfl⟩ := hP
  have hA : A=(g : Matrix _ _ ℂ)*B*g.inv := by
    rw [←H,mul_assoc,g.val_inv,mul_one]
  rw [hA]
  exact covariant_conjugate_zero_iff F heq B g g.inv g.val_inv g.inv_val

/-- Actual small-covariant necessity on every Jordan presentation,
including padded zero rows and empty primary labels. -/
theorem actual_small_on_primary_necessity (J : PrimaryData U p) (t : U→ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : PrimaryPresentation A J t)
    (m r q : ℕ) (hp : 0<p) (hq : 0<q) (hpq : p.Coprime q) (hr : r<p)
    (hn : n=m*p+r) (hn0 : 0<n)
    (F : LabelTuple n → MatrixPoly n) (heq : detTwistEquivariant F)
    (BGS : coordinateIdeal F =
      ⨅ choices : BlockChoice m p n, choiceIdeal q ((q:ℂ)/(p:ℂ)) choices)
    (hz : covValue F A=0) : SmallCondition J m q := by
  classical
  obtain ⟨ht,f,hf⟩ := hA
  let e := orderedEnumeration ((finiteChainIndexEquiv J).trans f)
  have hf' := reindex_change_of_coordinates f ((finiteChainIndexEquiv J).symm.trans e)
    (primaryJordanBlocks J t)
  have hJ : A∈matrixOrbit (finiteJordan e (t ∘ chainPrimary J)) := by
    rw [finiteJordan_of_primary J t e]
    exact matrixOrbit_trans hf hf'
  have hzero := (covariant_orbit_zero F heq hJ).mp hz
  have ann := (covariant_zero_iff_coordinateIdeal_annihilates hn0 F heq _).mp hzero
  rw [BGS] at ann
  have hpC : (p:ℂ)≠0 := Nat.cast_ne_zero.mpr hp.ne'
  have hqC : (q:ℂ)≠0 := Nat.cast_ne_zero.mpr hq.ne'
  have hc : (p:ℂ)*((q:ℂ)/(p:ℂ))=q := by field_simp
  have H := actual_small_necessity e e (chainLength_positive J)
    (orderedEnumeration_mono _) (orderedEnumeration_mono _) (chainPrimary J) t ht
    q ((q:ℂ)/(p:ℂ)) hp hpq (div_ne_zero hqC hpC) hc r hr
    (by simpa [Nat.mul_comm] using hn) (id : BlockChoice m p n→BlockChoice m p n) ann
  dsimp only at H
  simp_rw [primary_multiplicity J e,primary_size_div J _ hp,primary_size_mod J] at H
  refine ⟨H.1,fun u=>?_⟩
  have H' := H.2.2 u
  rw [chainPrimary_weight_sum J u (fun l => l-q*J.a u) (by simp)] at H'
  exact H'

end SmallNecessity

section SmallGeometry
variable {U : Type} [Fintype U] [DecidableEq U] {p : ℕ}

/-- The residual block is unrestricted for the small covariant: on
each primary component use a principal (one-row) residual block.
The p-blocks still have capped Jordan rows. -/
def smallAlloc (J : PrimaryData U p) (q H : ℕ)
    (r : U×Fin H) (b : OriginalLabel J) : ℕ :=
  if r.1=b.1 then
    Sum.elim (fun _ => cappedRow p q r.2.val)
      (fun _ => if r.2.val=0 then J.d b.1 else 0) b.2
  else 0

theorem smallAlloc_rowTotal (J : PrimaryData U p) (q H : ℕ) (u : U) (j : Fin H) :
    rowTotal (smallAlloc J q H) (u,j)=smallOrbitRow (J.a u) p (J.d u) q j.val := by
  rw [rowTotal,Fintype.sum_sigma,Finset.sum_eq_single u]
  · rw [Fintype.sum_sum_type,smallOrbitRow]
    simp only [smallAlloc,Sum.elim_inl,Sum.elim_inr,if_pos rfl,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
    by_cases hz : J.d u=0 <;> simp [residualFlag,hz]
  · intro v hv hne
    apply Finset.sum_eq_zero
    intro b hb
    simp [smallAlloc,hne.symm]
  · simp

theorem smallAlloc_columnTotal (J : PrimaryData U p) (q H : ℕ)
    (hp : 0<p) (hq : 0<q) (hH : p≤H) (b : OriginalLabel J) :
    (∑ r,smallAlloc J q H r b)=originalLabelSize J b := by
  rw [Fintype.sum_prod_type,Finset.sum_eq_single b.1]
  · rcases b with ⟨v,k | k⟩
    · simp only [smallAlloc,if_pos rfl,if_true,Sum.elim_inl,originalLabelSize]
      rw [←sumRows_eq_finSum,capped_row_prefix]
      apply Nat.min_eq_left
      calc
        p ≤ H := hH
        _ ≤ H*q := by have := Nat.mul_le_mul_left H hq; simpa using this
    · simp only [smallAlloc,if_pos rfl,if_true,Sum.elim_inr,originalLabelSize]
      let z : Fin H := ⟨0,by omega⟩
      rw [Finset.sum_eq_single z]
      · simp [z]
      · intro j hj hne
        apply if_neg
        intro hj0
        exact hne (Fin.ext hj0)
      · simp
  · intro u hu hne
    apply Finset.sum_eq_zero
    intro j hj
    simp [smallAlloc,hne]
  · simp

def smallRows (J : PrimaryData U p) (q H : ℕ) (u : U) : List ℕ :=
  List.ofFn (fun j : Fin H => smallOrbitRow (J.a u) p (J.d u) q j.val)

theorem smallOrbitRow_antitone (a p d q : ℕ) : Antitone (smallOrbitRow a p d q) := by
  intro i j hij
  unfold smallOrbitRow
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_left _ (cappedRow_antitone p q hij)
  · split <;> split <;> omega

theorem smallRows_descending (J : PrimaryData U p) (q H : ℕ) (u : U) :
    descending (smallRows J q H u) := by
  rw [descending,smallRows,List.pairwise_ofFn]
  intro i j h
  exact smallOrbitRow_antitone _ _ _ _ h.le

theorem smallRows_sum (J : PrimaryData U p) (q H : ℕ)
    (hp : 0<p) (hq : 0<q) (hH : p≤H) (u : U) :
    (smallRows J q H u).sum=(J.rows u).sum := by
  rw [smallRows,List.sum_ofFn,←sumRows_eq_finSum,smallOrbit_row_prefix _ _ _ _ _ (by omega),J.size]
  have hmul : H≤H*q := by have := Nat.mul_le_mul_left H hq; simpa using this
  rw [Nat.min_eq_left (hH.trans hmul)]

theorem smallRows_prefix (J : PrimaryData U p) (q H : ℕ)
    (hp : 0<p) (hq : 0<q) (hH : p≤H) (u : U) (j : ℕ) :
    rowPrefix (smallRows J q H u) j=sumRows (smallOrbitRow (J.a u) p (J.d u) q) j := by
  rw [smallRows,rowPrefix_ofFn]
  have hzero : ∀ k,H≤k → smallOrbitRow (J.a u) p (J.d u) q k=0 := by
    intro k hk
    have hmul : k≤k*q := by have := Nat.mul_le_mul_left k hq; simpa using this
    have hk' : p≤k*q := hH.trans (hk.trans hmul)
    have hne : k≠0 := by omega
    simp [smallOrbitRow,cappedRow,Nat.sub_eq_zero_of_le hk',hne]
  exact (sumRows_stable_of_zero_after _ H hzero j).symm

abbrev SmallRowIndex (J : PrimaryData U p) (q H : ℕ) := RowIndex (smallAlloc J q H)

def smallAssoc (J : PrimaryData U p) (q H : ℕ) :
    SmallRowIndex J q H ≃ (Σ u,Σ j : Fin H,Fin (rowTotal (smallAlloc J q H) (u,j))) where
  toFun x := ⟨x.1.1,x.1.2,x.2⟩
  invFun x := ⟨(x.1,x.2.1),x.2.2⟩
  left_inv := by rintro ⟨⟨u,j⟩,a⟩; rfl
  right_inv := by rintro ⟨u,j,a⟩; rfl

theorem smallRows_get (J : PrimaryData U p) (q H : ℕ) (u : U) (j : Fin H) :
    (smallRows J q H u).get (finCongr (by simp [smallRows]) j) =
      rowTotal (smallAlloc J q H) (u,j) := by
  rw [smallAlloc_rowTotal]
  unfold smallRows
  rw [List.get_ofFn]
  rfl

def smallInner (J : PrimaryData U p) (q H : ℕ) (u : U) :
    (Σ j : Fin H,Fin (rowTotal (smallAlloc J q H) (u,j))) ≃ PartitionIndex (smallRows J q H u) :=
  Equiv.sigmaCongr (finCongr (by simp [smallRows]))
    (fun j => finCongr (smallRows_get J q H u j).symm)

def smallToPartition (J : PrimaryData U p) (q H : ℕ) :
    SmallRowIndex J q H ≃ (Σ u,PartitionIndex (smallRows J q H u)) :=
  (smallAssoc J q H).trans (Equiv.sigmaCongrRight (smallInner J q H))

theorem smallToPartition_apply (J : PrimaryData U p) (q H : ℕ)
    (u : U) (j : Fin H) (a : Fin (rowTotal (smallAlloc J q H) (u,j))) :
    smallToPartition J q H ⟨(u,j),a⟩ =
      ⟨u,finCongr (by simp [smallRows]) j,finCongr (smallRows_get J q H u j).symm a⟩ := rfl

theorem small_coalesced_reindex_partitions (J : PrimaryData U p) (q H : ℕ) (u : U→ℂ) :
    Matrix.reindex (smallToPartition J q H) (smallToPartition J q H)
      (coalescedJordan (smallAlloc J q H) (fun r => u r.1)) =
    Matrix.blockDiagonal' (fun v => Matrix.blockDiagonal'
      (fun j : Fin (smallRows J q H v).length => jordanBlock ((smallRows J q H v).get j) (u v))) := by
  let e := smallToPartition J q H
  ext a b
  obtain ⟨⟨⟨v,i⟩,x⟩,rfl⟩ := e.surjective a
  obtain ⟨⟨⟨w,j⟩,y⟩,rfl⟩ := e.surjective b
  change coalescedJordan (smallAlloc J q H) (fun r => u r.1)
    (e.symm (e ⟨(v,i),x⟩)) (e.symm (e ⟨(w,j),y⟩)) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  dsimp only [e]
  rw [smallToPartition_apply,smallToPartition_apply]
  unfold coalescedJordan
  by_cases h : v=w
  · subst w
    rw [Matrix.blockDiagonal'_apply_eq]
    by_cases hij : i=j
    · subst j
      rw [Matrix.blockDiagonal'_apply_eq,Matrix.blockDiagonal'_apply_eq,
        jordanBlock_apply,jordanBlock_apply]
      simp [Fin.ext_iff]
    · have h1 : (v,i)≠(v,j) := fun hh => hij (congrArg Prod.snd hh)
      have h2 : finCongr (by simp [smallRows]) i≠
          (finCongr (by simp [smallRows]) j : Fin (smallRows J q H v).length) :=
        fun hh => hij ((finCongr _).injective hh)
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ h1,Matrix.blockDiagonal'_apply_ne _ _ _ h2]
  · have h1 : (v,i)≠(w,j) := fun hh => h (congrArg Prod.fst hh)
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ h1,Matrix.blockDiagonal'_apply_ne _ _ _ h]

def smallToSized (J : PrimaryData U p) (q H : ℕ) (hp : 0<p) (hq : 0<q) (hH : p≤H) :
    SmallRowIndex J q H ≃ Σ u,Fin (J.rows u).sum :=
  (smallToPartition J q H).trans (Equiv.sigmaCongrRight
    (fun u => partitionIndexEquiv (smallRows J q H u) (J.rows u).sum
      (smallRows_sum J q H hp hq hH u)))

theorem small_coalesced_reindex_primary (J : PrimaryData U p) (q H : ℕ)
    (hp : 0<p) (hq : 0<q) (hH : p≤H) (u : U→ℂ) :
    Matrix.reindex (smallToSized J q H hp hq hH) (smallToSized J q H hp hq hH)
      (coalescedJordan (smallAlloc J q H) (fun r => u r.1)) =
    Matrix.blockDiagonal' (fun v => partitionJordanOn (smallRows J q H v) (J.rows v).sum
      (smallRows_sum J q H hp hq hH v) (u v)) := by
  rw [smallToSized,reindex_trans_apply,small_coalesced_reindex_partitions,
    reindex_blockDiagonal_sigmaCongrRight]
  rfl

theorem smallTarget_orbitClosure (source : NilpotentDominanceSource ℂ)
    (J : PrimaryData U p) (m q H : ℕ) (hp : 0<p) (hq : 0<q) (hH : p≤H)
    (u : U→ℂ) (hc : SmallCondition J m q) :
    actualPrimaryMatrix J u∈polynomialClosure (matrixOrbit
      (Matrix.reindex (smallToSized J q H hp hq hH) (smallToSized J q H hp hq hH)
        (coalescedJordan (smallAlloc J q H) (fun r => u r.1)))) := by
  rw [small_coalesced_reindex_primary]
  exact primary_blocks_lower_orbit_closure source _ _ _ (smallRows_sum J q H hp hq hH)
    (fun _ => rfl) (smallRows_descending J q H) J.sorted
    (fun v j => by
      rw [smallRows_prefix J q H hp hq hH]
      exact (small_only_partition_iff _ _ _ _ q (J.sorted v) (J.size v)).mp (hc.2 v) j) u

end SmallGeometry


section ActualSmallConverse
variable {U ρ : Type} [Fintype U] [DecidableEq U] [Fintype ρ] [DecidableEq ρ]
variable {p n : ℕ}

def reverseLocal (s : ρ→ℕ) :
    ChainIndex (s ∘ (Fintype.equivFin ρ).symm) ≃ (Σ r, Fin (s r)) :=
  Equiv.sigmaCongr (Fintype.equivFin ρ).symm (fun _ => Fin.revPerm)

def orderedLocal (s : ρ→ℕ) (k : ℕ) (h : ∑ r,s r=k) :
    ChainIndex (s ∘ (Fintype.equivFin ρ).symm) ≃ Fin k :=
  orderedEnumeration ((reverseLocal s).trans
    (Fintype.equivFinOfCardEq (by simpa [Fintype.card_sigma] using h)))

def lowerToUpper (s : ρ→ℕ) (k : ℕ) (h : ∑ r,s r=k) :
    (Σ r, Fin (s r)) ≃ Fin k :=
  (reverseLocal s).symm.trans (orderedLocal s k h)

theorem reindex_lowerToUpper (s : ρ→ℕ) (k : ℕ) (h : ∑ r,s r=k) (u : ℂ) :
    Matrix.reindex (lowerToUpper s k h) (lowerToUpper s k h)
      (Matrix.blockDiagonal' (fun r => jordanBlock (s r) u)) =
    finiteJordan (orderedLocal s k h) (fun _ => u) := by
  ext i j
  let e := orderedLocal s k h
  obtain ⟨⟨a,x⟩,rfl⟩ := e.surjective i
  obtain ⟨⟨b,y⟩,rfl⟩ := e.surjective j
  change Matrix.blockDiagonal' (fun r => jordanBlock (s r) u)
    (((reverseLocal s).symm.trans e).symm (e ⟨a,x⟩))
    (((reverseLocal s).symm.trans e).symm (e ⟨b,y⟩)) = _
  simp only [Equiv.symm_trans_apply,Equiv.symm_apply_apply,Equiv.symm_symm]
  change Matrix.blockDiagonal' (fun r => jordanBlock (s r) u)
    ⟨(Fintype.equivFin ρ).symm a,x.rev⟩ ⟨(Fintype.equivFin ρ).symm b,y.rev⟩ =
    finiteJordan e (fun _ => u) (e ⟨a,x⟩) (e ⟨b,y⟩)
  by_cases hab : a=b
  · subst b
    rw [Matrix.blockDiagonal'_apply_eq,reverse_shiftMatrix,finiteJordan_sameLabel]
    rfl
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (fun h => hab ((Fintype.equivFin ρ).symm.injective h)),
      finiteJordan_crossLabel _ _ _ _ (by simpa [chainLabel] using hab)]

theorem lowerToUpper_qpow (s : ρ→ℕ) (k : ℕ) (h : ∑ r,s r=k) (u : ℂ)
    (q : ℕ) (hq : ∀ r,s r≤q) :
    (Matrix.reindex (lowerToUpper s k h) (lowerToUpper s k h)
      (Matrix.blockDiagonal' (fun r => jordanBlock (s r) u)) -
      u • (1 : Matrix (Fin k) (Fin k) ℂ))^q=0 := by
  let e := Matrix.reindexAlgEquiv ℂ ℂ (lowerToUpper s k h)
  change (e _ - u • 1)^q=0
  rw [←map_one e,←map_smul e,←map_sub,←map_pow,←map_zero e]
  apply congrArg e
  have H : Matrix.blockDiagonal' (fun r => jordanBlock (s r) u) -
      u • (1 : Matrix (Σ r,Fin (s r)) (Σ r,Fin (s r)) ℂ) =
      Matrix.blockDiagonal' (fun r => lowerShift (K:=ℂ) (s r)) := by
    rw [←Matrix.blockDiagonal'_one,←Matrix.blockDiagonal'_smul,←Matrix.blockDiagonal'_sub]
    apply congrArg Matrix.blockDiagonal'
    funext r
    simp [jordanBlock]
  rw [H,←Matrix.blockDiagonal'_pow]
  have H0 : (fun r => lowerShift (K:=ℂ) (s r))^q=0 := by
    funext r
    exact lowerShift_pow_zero (s r) q (hq r)
  rw [H0]
  exact Matrix.blockDiagonal'_zero

def smallLabelEquiv (J : PrimaryData U p) :
    Fin (Fintype.card (OriginalLabel J)) ≃ OriginalLabel J :=
  (Fintype.equivFin _).symm

def smallLabelLengths (J : PrimaryData U p)
    (b : Fin (Fintype.card (OriginalLabel J))) : ℕ :=
  originalLabelSize J (smallLabelEquiv J b)

def pLabelEmbedding (J : PrimaryData U p) (m q : ℕ) (hc : SmallCondition J m q) :
    Fin m ↪ Fin (Fintype.card (OriginalLabel J)) := by
  let e : (Σ u,Fin (J.a u)) ≃ Fin m := Fintype.equivFinOfCardEq (by
    simpa [Fintype.card_sigma] using hc.1)
  refine ⟨fun k => (smallLabelEquiv J).symm
    ⟨(e.symm k).1,Sum.inl (e.symm k).2⟩,?_⟩
  intro a b h
  have he := (smallLabelEquiv J).symm.injective h
  apply e.symm.injective
  cases hx : e.symm a with
  | mk u i =>
    cases hy : e.symm b with
    | mk v j =>
      rw [hx,hy] at he
      cases he
      rfl

theorem pLabelEmbedding_inl (J : PrimaryData U p) (m q : ℕ) (hc : SmallCondition J m q)
    (b : Fin m) :
    ∃ i : Fin (J.a (smallLabelEquiv J (pLabelEmbedding J m q hc b)).1),
      (smallLabelEquiv J (pLabelEmbedding J m q hc b)).2 = Sum.inl i := by
  unfold pLabelEmbedding
  change ∃ i, ((smallLabelEquiv J) ((smallLabelEquiv J).symm _)).2 = Sum.inl i
  rw [Equiv.apply_symm_apply]
  exact ⟨_,rfl⟩

theorem pLabelEmbedding_size (J : PrimaryData U p) (m q : ℕ) (hc : SmallCondition J m q)
    (b : Fin m) : smallLabelLengths J (pLabelEmbedding J m q hc b)=p := by
  obtain ⟨i,hi⟩ := pLabelEmbedding_inl J m q hc b
  unfold smallLabelLengths originalLabelSize
  rw [hi]
  rfl

def smallEigenLocal (J : PrimaryData U p) (q H : ℕ) (hp : 0<p) (hq : 0<q) (hH : p≤H)
    (b : OriginalLabel J) :
    (Σ r,Fin (smallAlloc J q H r b)) ≃ Fin (originalLabelSize J b) :=
  lowerToUpper (fun r => smallAlloc J q H r b) _ (smallAlloc_columnTotal J q H hp hq hH b)

def smallEigenBlock (J : PrimaryData U p) (q H : ℕ) (hp : 0<p) (hq : 0<q) (hH : p≤H)
    (b : OriginalLabel J) (u : ℂ) : Matrix (Fin (originalLabelSize J b)) (Fin (originalLabelSize J b)) ℂ :=
  Matrix.reindex (smallEigenLocal J q H hp hq hH b) (smallEigenLocal J q H hp hq hH b)
    (Matrix.blockDiagonal' (fun r => jordanBlock (smallAlloc J q H r b) u))

theorem smallEigenBlock_diag (J : PrimaryData U p) (q H : ℕ) (hp : 0<p) (hq : 0<q) (hH : p≤H)
    (b : OriginalLabel J) (u : ℂ) (i : Fin (originalLabelSize J b)) :
    smallEigenBlock J q H hp hq hH b u i i=u := by
  unfold smallEigenBlock smallEigenLocal
  rw [reindex_lowerToUpper,finiteJordan_diag]

theorem smallEigenBlock_upper (J : PrimaryData U p) (q H : ℕ) (hp : 0<p) (hq : 0<q) (hH : p≤H)
    (b : OriginalLabel J) (u : ℂ) (i j : Fin (originalLabelSize J b)) (h : j < i) :
    smallEigenBlock J q H hp hq hH b u i j=0 := by
  unfold smallEigenBlock smallEigenLocal
  rw [reindex_lowerToUpper]
  exact finiteJordan_upper _ (orderedEnumeration_mono _) _ i j h

theorem pLabel_qpow (J : PrimaryData U p) (m q H : ℕ) (hp : 0<p) (hq : 0<q) (hH : p≤H)
    (hc : SmallCondition J m q) (b : Fin m) (u : ℂ) :
    (smallEigenBlock J q H hp hq hH (smallLabelEquiv J (pLabelEmbedding J m q hc b)) u -
      u • 1)^q=0 := by
  unfold smallEigenBlock smallEigenLocal
  apply lowerToUpper_qpow
  obtain ⟨i,hi⟩ := pLabelEmbedding_inl J m q hc b
  intro r
  unfold smallAlloc
  rw [hi]
  by_cases h : r.1=(smallLabelEquiv J (pLabelEmbedding J m q hc b)).1
  · simpa [h,cappedRow] using (Nat.min_le_left q (p-r.2.val*q))
  · simp [h]

def smallRowToLabels (J : PrimaryData U p) (q H : ℕ) (hp : 0<p) (hq : 0<q) (hH : p≤H) :
    SmallRowIndex J q H ≃ (Σ b, Fin (originalLabelSize J b)) :=
  (rowToEigen (smallAlloc J q H)).trans (Equiv.sigmaCongrRight (smallEigenLocal J q H hp hq hH))

def smallLabelBasis (J : PrimaryData U p) (q H : ℕ) (hp : 0<p) (hq : 0<q) (hH : p≤H)
    (e : SmallRowIndex J q H ≃ Fin n) : ChainIndex (smallLabelLengths J) ≃ Fin n :=
  ((Equiv.sigmaCongr (smallLabelEquiv J) (fun _ => Equiv.refl _)).trans
      (smallRowToLabels J q H hp hq hH).symm).trans e

theorem smallLabelBasis_reindex (J : PrimaryData U p) (q H : ℕ)
    (hp : 0<p) (hq : 0<q) (hH : p≤H) (e : SmallRowIndex J q H ≃ Fin n)
    (t : OriginalLabel J→ℂ) :
    finiteBlocks (smallLabelBasis J q H hp hq hH e)
      (fun b => smallEigenBlock J q H hp hq hH (smallLabelEquiv J b) (t (smallLabelEquiv J b))) =
      Matrix.reindex e e (indexedJordan t (smallAlloc J q H)) := by
  let f := smallRowToLabels J q H hp hq hH
  let eqv : ChainIndex (smallLabelLengths J) ≃ Σ b, Fin (originalLabelSize J b) :=
    Equiv.sigmaCongr (smallLabelEquiv J) (fun _ => Equiv.refl _)
  have h1 : Matrix.reindex f f (indexedJordan t (smallAlloc J q H)) =
      Matrix.blockDiagonal' (fun b => smallEigenBlock J q H hp hq hH b (t b)) := by
    dsimp only [f]
    rw [smallRowToLabels,reindex_trans_apply,indexedJordan_reindex_eigen,
      eigenGroupedJordan,reindex_blockDiagonal_sigmaCongrRight]
    rfl
  have h2 : Matrix.reindex eqv eqv (Matrix.blockDiagonal'
      (fun b => smallEigenBlock J q H hp hq hH (smallLabelEquiv J b) (t (smallLabelEquiv J b)))) =
      Matrix.blockDiagonal' (fun b => smallEigenBlock J q H hp hq hH b (t b)) := by
    ext i j
    obtain ⟨⟨a,x⟩,rfl⟩ := eqv.surjective i
    obtain ⟨⟨b,y⟩,rfl⟩ := eqv.surjective j
    simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]
    change Matrix.blockDiagonal'
      (fun b => smallEigenBlock J q H hp hq hH (smallLabelEquiv J b) (t (smallLabelEquiv J b)))
      ⟨a,x⟩ ⟨b,y⟩ =
      Matrix.blockDiagonal' (fun b => smallEigenBlock J q H hp hq hH b (t b))
      ⟨smallLabelEquiv J a,x⟩ ⟨smallLabelEquiv J b,y⟩
    by_cases h : a=b
    · subst b
      rw [Matrix.blockDiagonal'_apply_eq,Matrix.blockDiagonal'_apply_eq]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h,
        Matrix.blockDiagonal'_apply_ne _ _ _ (fun he => h ((smallLabelEquiv J).injective he))]
  unfold finiteBlocks
  rw [Matrix.reindexAlgEquiv_apply]
  change Matrix.reindex ((eqv.trans f.symm).trans e) ((eqv.trans f.symm).trans e) _ = _
  rw [reindex_trans_apply,reindex_trans_apply,h2,←h1,reindex_symm_reindex]

/-- Every genuinely separated Jordan configuration in the small-only
family is killed by the small covariant, via the checked direct-sum
annihilator theorem; no small-locus converse is assumed. -/
theorem small_indexedJordan_zero (J : PrimaryData U p) (m q H : ℕ)
    (hp : 0<p) (hq : 0<q) (hH : p≤H) (hc : SmallCondition J m q)
    (e : SmallRowIndex J q H ≃ Fin n) (t : OriginalLabel J→ℂ) (hn0 : 0<n)
    (F : LabelTuple n→MatrixPoly n) (heq : detTwistEquivariant F)
    (BGS : coordinateIdeal F =
      ⨅ choices : BlockChoice m p n, choiceIdeal q ((q:ℂ)/(p:ℂ)) choices) :
    covValue F (Matrix.reindex e e (indexedJordan t (smallAlloc J q H)))=0 := by
  rw [←smallLabelBasis_reindex J q H hp hq hH e t]
  have hpC : (p:ℂ)≠0 := Nat.cast_ne_zero.mpr hp.ne'
  have hpc : (p:ℂ)*((q:ℂ)/(p:ℂ))=q := by field_simp
  apply (covariant_zero_iff_coordinateIdeal_annihilates hn0 F heq _).mpr
  rw [BGS]
  exact actual_directSum_converse _ _
    (pLabelEmbedding J m q hc) (pLabelEmbedding_size J m q hc)
    (fun b => t (smallLabelEquiv J (pLabelEmbedding J m q hc b)))
    (fun b i=>smallEigenBlock_diag J q H hp hq hH _ _ i)
    (fun b i j hij=>smallEigenBlock_upper J q H hp hq hH _ _ i j hij)
    q hp _ hpc (fun b=>pLabel_qpow J m q H hp hq hH hc b _)

end ActualSmallConverse


section CovariantClosure
variable {n : ℕ}

def covZeroSet (F : LabelTuple n → MatrixPoly n) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | covValue F A=0}

theorem covZeroSet_closed (F : LabelTuple n→MatrixPoly n) :
    polynomialClosure (covZeroSet F) ⊆ covZeroSet F := by
  intro A hA
  funext w
  have hz := hA (F w) (fun B hB => congrFun hB w)
  exact hz

theorem covZeroSet_conj (F : LabelTuple n→MatrixPoly n) (heq : detTwistEquivariant F)
    (U : (Matrix (Fin n) (Fin n) ℂ)ˣ) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A∈covZeroSet F) :
    conjMatrix U A∈covZeroSet F := by
  change covValue F (conjMatrix U A)=0
  unfold conjMatrix
  exact (covariant_conjugate_zero_iff F heq A U.inv U.val U.inv_val U.val_inv).mpr hA

theorem covZeroSet_orbit_closed (F : LabelTuple n→MatrixPoly n) (heq : detTwistEquivariant F)
    {A B : Matrix (Fin n) (Fin n) ℂ} (h : A∈polynomialClosure (matrixOrbit B))
    (hz : B∈covZeroSet F) : A∈covZeroSet F := by
  apply covZeroSet_closed
  apply polynomialClosure_mono _ _ _ h
  intro C hC
  exact (covariant_orbit_zero F heq hC).mpr hz

theorem indexedSeparated_conj {ρ ι : Type} [Fintype ρ] [Fintype ι]
    [DecidableEq ρ] [DecidableEq ι] (m : ρ→ι→ℕ)
    (B : (Matrix (RowIndex m) (RowIndex m) ℂ)ˣ)
    (A : Matrix (RowIndex m) (RowIndex m) ℂ) (hA : A∈indexedSeparatedClass m) :
    conjMatrix B A∈indexedSeparatedClass m := by
  obtain ⟨t,ht,hJ⟩ := hA
  exact ⟨t,ht,conjMatrix_mem_orbit B hJ⟩

theorem coalescedJordan_closure {ρ ι : Type} [Fintype ρ] [Fintype ι]
    [DecidableEq ρ] [DecidableEq ι] (u c : ι→ℂ) (m : ρ→ι→ℕ) (v : ρ→ℂ)
    (hc : Function.Injective c) (h : ∀ r i,0<m r i→u i=v r) :
    coalescedJordan m v∈polynomialClosure (indexedSeparatedClass m) := by
  obtain ⟨B,hB⟩ := coalescedBasis_isUnit m v
  have H := indexedCurve_coalescence_closure u c m v hc h
  change coalescedCompanion m v∈polynomialClosure (indexedSeparatedClass m) at H
  have HC := polynomialClosure_conjugation B _ (indexedSeparated_conj m B) _ H
  have hAB := coalesced_intertwines m v
  rw [←hB] at hAB
  rw [conjMatrix_of_intertwining B _ _ hAB] at HC
  exact HC

variable {U : Type} [Fintype U] [DecidableEq U] {p : ℕ}

/-- Full small-symbol converse through a genuine companion curve and
ordinary nilpotent dominance. The residual blocks may be distributed
at different eigenvalues: no high condition has been used. -/
theorem actual_small_on_primary_converse (source : NilpotentDominanceSource ℂ)
    (J : PrimaryData U p) (t : U→ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : PrimaryPresentation A J t)
    (m q : ℕ) (hp : 0<p) (hq : 0<q) (hn0 : 0<n)
    (F : LabelTuple n → MatrixPoly n) (heq : detTwistEquivariant F)
    (BGS : coordinateIdeal F =
      ⨅ choices : BlockChoice m p n, choiceIdeal q ((q:ℂ)/(p:ℂ)) choices)
    (hs : SmallCondition J m q) : covValue F A=0 := by
  classical
  obtain ⟨ht,f,hf⟩ := hA
  let e : SmallRowIndex J q p ≃ Fin n :=
    ((smallToSized J q p hp hq le_rfl).trans (primarySizedEquiv J).symm).trans f
  have hco := coalescedJordan_closure (fun b : OriginalLabel J => t b.1)
    (labelSlopes J) (smallAlloc J q p) (fun r => t r.1)
    (labelSlopes_injective (K:=ℂ) J)
    (fun r b h => by
      by_cases eq : r.1=b.1
      · change t b.1=t r.1; rw [eq]
      · simp [smallAlloc,eq] at h)
  have hfzero : ∀ B∈indexedSeparatedClass (smallAlloc J q p),
      evalPolyMatrix (reindexEntries e) B∈covZeroSet F := by
    intro B hB
    obtain ⟨u,hu,hU⟩ := hB
    rw [evalPolyMatrix_reindex]
    have H := reindex_mem_orbit e hU
    exact (covariant_orbit_zero F heq H).mpr
      (small_indexedJordan_zero J m q p hp hq le_rfl hs e u hn0 F heq BGS)
  have H := polynomialClosure_map (reindexEntries e) _ _ hfzero _ hco
  rw [evalPolyMatrix_reindex] at H
  have hZ := covZeroSet_closed F H
  have Hd := reindex_mem_orbitClosure (((primarySizedEquiv J).symm).trans f)
    (smallTarget_orbitClosure source J m q p hp hq le_rfl t hs)
  rw [actualPrimaryMatrix_reindex,←reindex_trans_apply,←reindex_trans_apply] at Hd
  have Hd' : Matrix.reindex f f (primaryJordanBlocks J t)∈polynomialClosure
      (matrixOrbit (Matrix.reindex e e
        (coalescedJordan (smallAlloc J q p) (fun r => t r.1)))) := by
    have e₁ : (primarySizedEquiv J).trans ((primarySizedEquiv J).symm.trans f)=f := by
      ext x; simp
    have e₂ : (smallToSized J q p hp hq le_rfl).trans ((primarySizedEquiv J).symm.trans f)=e := by
      ext x; rfl
    rw [e₁,e₂] at Hd
    exact Hd
  exact (covariant_orbit_zero F heq hf).mpr (covZeroSet_orbit_closed F heq Hd' hZ)

/-- No small rank test is a premise: both directions are derived on
the actual matrix, from the exact BGS/ES polynomial ideal identity and
determinant-twisted equivariance of the symbol coordinates. -/
theorem actual_small_on_primary_iff (source : NilpotentDominanceSource ℂ)
    (J : PrimaryData U p) (t : U→ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : PrimaryPresentation A J t)
    (m r q : ℕ) (hp : 0<p) (hq : 0<q) (hpq : p.Coprime q) (hr : r<p)
    (hn : n=m*p+r) (hn0 : 0<n)
    (F : LabelTuple n → MatrixPoly n) (heq : detTwistEquivariant F)
    (BGS : coordinateIdeal F =
      ⨅ choices : BlockChoice m p n, choiceIdeal q ((q:ℂ)/(p:ℂ)) choices) :
    covValue F A=0 ↔ SmallCondition J m q :=
  ⟨actual_small_on_primary_necessity J t A hA m r q hp hq hpq hr hn hn0 F heq BGS,
    actual_small_on_primary_converse source J t A hA m q hp hq hn0 F heq BGS⟩

end CovariantClosure


section PositivePrimary
open AVCheck.ActualHighPrimary AVCheck.ActualPrimaryLocus AVCheck.ActualJordanRank
variable {U : Type} [Fintype U] [DecidableEq U] {p : ℕ}

abbrev PositivePrimary (J : PrimaryData U p) := {u : U // 0 < (J.rows u).sum}

def positivePrimaryData (J : PrimaryData U p) : PrimaryData (PositivePrimary J) p where
  rows u := J.rows u.val
  a u := J.a u.val
  d u := J.d u.val
  sorted u := J.sorted u.val
  size u := J.size u.val
  remainder u := J.remainder u.val

theorem emptyPrimary_zero (J : PrimaryData U p) (hp : 0<p) (u : U)
    (h : ¬0<(J.rows u).sum) : J.a u=0 ∧ J.d u=0 := by
  have hz : (J.rows u).sum=0 := Nat.eq_zero_of_not_pos h
  rw [J.size] at hz
  have hm : J.a u*p=0 := by omega
  exact ⟨(Nat.mul_eq_zero.mp hm).resolve_right hp.ne',by omega⟩

theorem emptyPrimary_rank_zero (J : PrimaryData U p) (u : U)
    (h : ¬0<(J.rows u).sum) (e : ℕ) : rankAt (J.rows u) e=0 := by
  apply rankAt_zero_of_rows_le
  intro a ha
  have h' := List.le_sum_of_mem ha
  omega

theorem positivePrimary_sum (J : PrimaryData U p) (f : U→ℕ)
    (h : ∀ u,¬0<(J.rows u).sum→f u=0) :
    (∑ u : PositivePrimary J,f u.val)=∑ u,f u := by
  classical
  rw [show (Finset.univ : Finset (PositivePrimary J)) =
    Finset.univ.subtype (fun u : U=>0<(J.rows u).sum) by ext; simp,
    Finset.sum_subtype_eq_sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u hu
  by_cases H : 0<(J.rows u).sum
  · exact if_pos H
  · rw [if_neg H,h u H]

theorem positivePrimary_small_iff (J : PrimaryData U p) (hp : 0<p) (m q : ℕ) :
    SmallCondition (positivePrimaryData J) m q ↔ SmallCondition J m q := by
  constructor
  · rintro ⟨ha,hr⟩
    refine ⟨?_,fun u=>?_⟩
    · rw [←positivePrimary_sum J J.a (fun u h=>(emptyPrimary_zero J hp u h).1)]
      exact ha
    · by_cases h : 0<(J.rows u).sum
      · exact hr ⟨u,h⟩
      · rw [emptyPrimary_rank_zero J u h]
        exact Nat.zero_le _
  · rintro ⟨ha,hr⟩
    refine ⟨?_,fun u=>hr u.val⟩
    change (∑ u : PositivePrimary J,J.a u.val)=m
    rw [positivePrimary_sum J J.a (fun u h=>(emptyPrimary_zero J hp u h).1),ha]

theorem positivePrimary_high_iff (J : PrimaryData U p) (hp : 0<p) (r q : ℕ) :
    HighCondition (positivePrimaryData J) r q ↔ HighCondition J r q := by
  constructor
  · rintro (hr|⟨u,hu,h⟩)
    · exact Or.inl hr
    · exact Or.inr ⟨u.val,hu,h⟩
  · rintro (hr|⟨u,hu,h⟩)
    · exact Or.inl hr
    · by_cases hr : r≤1
      · exact Or.inl hr
      · have hpos : 0<(J.rows u).sum := by
          by_contra hn
          have := (emptyPrimary_zero J hp u hn).2
          omega
        exact Or.inr ⟨⟨u,hpos⟩,hu,h⟩

/-- Literal positive-primary upper-shift coordinates, including an exact
reversal of every chain to match the lower-shift normal form in geometry. -/
def positiveJointEquiv (J : PrimaryData U p) :
    JointIndex (positivePrimaryData J) ≃ PrimaryJordanIndex J where
  toFun x := ⟨x.1.val,x.2.1,x.2.2.rev⟩
  invFun x := ⟨⟨x.1,by
      have h := List.le_sum_of_mem (List.get_mem (J.rows x.1) x.2.1)
      have hx := x.2.2.isLt
      omega⟩,x.2.1,x.2.2.rev⟩
  left_inv := by rintro ⟨⟨u,h⟩,j,x⟩; simp
  right_inv := by rintro ⟨u,j,x⟩; simp

theorem positiveJoint_reindex (J : PrimaryData U p) (t : U→ℂ) :
    Matrix.reindex (positiveJointEquiv J) (positiveJointEquiv J)
      (jointJordanMatrix (positivePrimaryData J) (fun u=>t u.val)) =
      primaryJordanBlocks J t := by
  let e := positiveJointEquiv J
  ext i j
  obtain ⟨⟨a,k,x⟩,rfl⟩ := e.surjective i
  obtain ⟨⟨b,l,y⟩,rfl⟩ := e.surjective j
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply,e]
  change jointJordanMatrix (positivePrimaryData J) (fun u=>t u.val) ⟨a,k,x⟩ ⟨b,l,y⟩ =
    primaryJordanBlocks J t ⟨a.val,k,x.rev⟩ ⟨b.val,l,y.rev⟩
  by_cases h : a=b
  · subst b
    rw [jointJordanMatrix,Matrix.blockDiagonal'_apply_eq,
      primaryJordanBlocks,Matrix.blockDiagonal'_apply_eq,Matrix.add_apply]
    by_cases hkl : k=l
    · subst l
      rw [AVCheck.ActualJordanRank.blockJordan,Matrix.blockDiagonal'_apply_eq,
        Matrix.blockDiagonal'_apply_eq,reverse_shiftMatrix]
      have hshift : AVCheck.Jordan.jordan (n:=(J.rows a.val).get k) =
          shiftMatrix (A:=ℂ) ((J.rows a.val).get k) 1 := by ext i j; rfl
      rw [hshift,Matrix.smul_apply,Matrix.one_apply,Matrix.add_apply,Matrix.smul_apply,
        Matrix.one_apply]
      have he : (⟨k,x⟩ : AVCheck.ActualJordanRank.Index ((positivePrimaryData J).rows a).get)=⟨k,y⟩ ↔ x=y := by
        constructor
        · intro h; cases h; rfl
        · rintro rfl; rfl
      simp only [he,add_comm]
    · rw [AVCheck.ActualJordanRank.blockJordan,Matrix.blockDiagonal'_apply_ne _ _ _ hkl,
        Matrix.blockDiagonal'_apply_ne _ _ _ hkl]
      have hne : (⟨k,x⟩ : AVCheck.ActualJordanRank.Index ((positivePrimaryData J).rows a).get)≠⟨l,y⟩ :=
        fun hh => hkl (congrArg Sigma.fst hh)
      simp [Matrix.smul_apply,Matrix.one_apply,hne]
  · exact (Matrix.blockDiagonal'_apply_ne _ _ _ h).trans
      (Matrix.blockDiagonal'_apply_ne _ _ _ (fun hh=>h (Subtype.ext hh))).symm

end PositivePrimary


section ActualHighCoordinates
open AVCheck.ActualHighPrimary AVCheck.ActualPrimaryLocus AVCheck.ActualJordanRank
open AVCheck.ActualHighIdentification
variable {U : Type} [Fintype U] [DecidableEq U] {p n : ℕ}

def matrixUnitEquiv {D : Type} [Fintype D] [DecidableEq D]
    (g : (Matrix D D ℂ)ˣ) : (D→ℂ) ≃ₗ[ℂ] (D→ℂ) where
  toFun := g.val.mulVec
  invFun := g.inv.mulVec
  left_inv v := by rw [Matrix.mulVec_mulVec,g.inv_val,Matrix.one_mulVec]
  right_inv v := by rw [Matrix.mulVec_mulVec,g.val_inv,Matrix.one_mulVec]
  map_add' v w := Matrix.mulVec_add _ _ _
  map_smul' c v := Matrix.mulVec_smul _ _ _

theorem unit_inverse_intertwines {D : Type} [Fintype D] [DecidableEq D]
    (g : (Matrix D D ℂ)ˣ) (A B : Matrix D D ℂ) (h : A*g.val=g.val*B) :
    g.inv*A=B*g.inv := by
  calc
    _ = (g.inv*A)*(g.val*g.inv) := by rw [g.val_inv,mul_one]
    _ = g.inv*(A*g.val)*g.inv := by simp [mul_assoc]
    _ = g.inv*(g.val*B)*g.inv := by rw [h]
    _ = _ := by rw [←mul_assoc g.inv g.val B,g.inv_val,one_mul]

theorem reindex_mulVec_comp {a b : Type} [Fintype a] [Fintype b]
    (e : a≃b) (A : Matrix a a ℂ) (v : b→ℂ) (i : a) :
    (Matrix.reindex e e A).mulVec v (e i)=A.mulVec (v ∘ e) i := by
  rw [Matrix.mulVec, dotProduct,←Equiv.sum_comp e]
  simp [Matrix.mulVec,dotProduct,Matrix.reindex_apply,Matrix.submatrix_apply]

abbrev primarySpace (J : PrimaryData U p) (u : U) :=
  AVCheck.ActualJordanRank.Index (J.rows u).get → ℂ

def literalPrimaryN (J : PrimaryData U p) (u : U) :
    Module.End ℂ (primarySpace J u) :=
  (AVCheck.ActualJordanRank.blockJordan (J.rows u).get).mulVecLin

def literalPrimaryBJ (J : PrimaryData U p) :
    JordanIdentifications J (primarySpace J) (literalPrimaryN J) where
  basis _ := LinearEquiv.refl _ _
  matrix_eq u := by
    ext v i
    rfl

def primaryCoordinates (J : PrimaryData U p) (e : JointIndex J≃Fin n)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (Fin n→ℂ) ≃ₗ[ℂ] ((u : U)→primarySpace J u) :=
  (matrixUnitEquiv g⁻¹).trans
    ((LinearEquiv.funCongrLeft ℂ ℂ e).trans (LinearEquiv.piCurry ℂ (fun _ _=>ℂ)))

theorem primaryCoordinates_apply (J : PrimaryData U p) (e : JointIndex J≃Fin n)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (w : Fin n→ℂ) (u : U)
    (i : AVCheck.ActualJordanRank.Index (J.rows u).get) :
    primaryCoordinates J e g w u i=g.inv.mulVec w (e ⟨u,i⟩) := rfl

theorem primaryCoordinates_intertwines (J : PrimaryData U p) (e : JointIndex J≃Fin n)
    (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (t : U→ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (h : A*g.val=g.val*Matrix.reindex e e (jointJordanMatrix J t)) :
    ∀ u w, primaryCoordinates J e g (A.mulVecLin w) u =
      shiftedBlock (literalPrimaryN J) t u (primaryCoordinates J e g w u) := by
  intro u w
  funext i
  rw [primaryCoordinates_apply,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,
    unit_inverse_intertwines g _ _ h,←Matrix.mulVec_mulVec,reindex_mulVec_comp,
    jointJordan_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec_assoc,Matrix.one_mulVec]
  simp only [shiftedBlock,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,
    literalPrimaryN,Matrix.mulVecLin_apply,primaryCoordinates_apply]
  rfl

/-- The high-symbol theorem now applies to the actual arbitrary matrix,
through actual primary coordinates (including removal of empty labels),
not an independent abstract operator or a supplied high-rank test. -/
theorem actual_high_on_primary_iff (J : PrimaryData U p) (t : U→ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : PrimaryPresentation A J t)
    (m r q : ℕ) (hp : 0<p) (hq : 0<q) (hc : p.Coprime q)
    (hr : 2≤r) (hrp : r<p) (hpn : p<n) (hn : n=m*p+r)
    (hs : SmallCondition J m q)
    (F : HighSymbolSource n (p-r) ((m+1)*q) p q)
    (period : HighPeriodSystem n (p-r) ((q:ℂ)/(p:ℂ)))
    (hMorris : MorrisHigh p q m r) :
    F.covariant.value A.mulVecLin=0 ↔ HighCondition J r q := by
  classical
  have htotal := primaryPresentation_total A J t hA
  rw [Fintype.card_fin,hn] at htotal
  obtain ⟨hu,f,g,hg,hint⟩ := hA
  let J' := positivePrimaryData J
  let t' : PositivePrimary J→ℂ := fun u=>t u.val
  have htu : Function.Injective t' := fun _ _ h=>Subtype.ext (hu h)
  let e : JointIndex J'≃Fin n := (positiveJointEquiv J).trans f
  have hJ : Matrix.reindex e e (jointJordanMatrix J' t') =
      Matrix.reindex f f (primaryJordanBlocks J t) := by
    unfold e J' t'
    rw [reindex_trans_apply,positiveJoint_reindex]
  obtain ⟨g',rfl⟩ := hg
  have h := primaryCoordinates_intertwines J' e g' t' A (by rwa [hJ])
  have hsize : ∀ u,(0<(J'.rows u).sum) := fun u=>u.property
  have ht' : ∑ u,(J'.rows u).sum=m*p+r := by
    change (∑ u : PositivePrimary J,(J.rows u.val).sum)=_
    rw [positivePrimary_sum J (fun u=>(J.rows u).sum) (fun _ h=>Nat.eq_zero_of_not_pos h),htotal]
  have hs' := (positivePrimary_small_iff J hp m q).mpr hs
  have hs'' := (actual_small_iff J' (primarySpace J') (literalPrimaryN J') (literalPrimaryBJ J') m q).mpr hs'
  rw [highSymbol_primary_zero_iff J' (literalPrimaryN J') (literalPrimaryBJ J')
    (primaryCoordinates J' e g') A.mulVecLin t' htu m r q hp hq hc hr hrp hpn
    h ht' hsize hs'' F period hMorris,
    actual_high_iff J' (primarySpace J') (literalPrimaryN J') (literalPrimaryBJ J') r q]
  exact positivePrimary_high_iff J hp r q

end ActualHighCoordinates


section TransposePrimary
variable {D U : Type} [Fintype D] [DecidableEq D] [Fintype U] [DecidableEq U] {p : ℕ}

theorem matrixOrbit_transpose {A B : Matrix D D ℂ} (h : A∈matrixOrbit B) :
    A.transpose∈matrixOrbit B.transpose := by
  obtain ⟨P,hP,h⟩ := h
  obtain ⟨g,rfl⟩ := hP
  refine ⟨g.inv.transpose,(Matrix.isUnit_transpose _).mpr g⁻¹.isUnit,?_⟩
  have H := congrArg Matrix.transpose (unit_inverse_intertwines g A B h)
  simpa only [Matrix.transpose_mul] using H

def reversePrimary (J : PrimaryData U p) : PrimaryJordanIndex J≃PrimaryJordanIndex J :=
  Equiv.sigmaCongrRight (fun _=>Equiv.sigmaCongrRight (fun _=>Fin.revPerm))

theorem primaryJordanBlocks_transpose (J : PrimaryData U p) (t : U→ℂ) :
    (primaryJordanBlocks J t).transpose =
      Matrix.reindex (reversePrimary J) (reversePrimary J) (primaryJordanBlocks J t) := by
  ext i j
  rcases i with ⟨a,k,x⟩
  rcases j with ⟨b,l,y⟩
  change primaryJordanBlocks J t ⟨b,l,y⟩ ⟨a,k,x⟩ =
    primaryJordanBlocks J t ⟨a,k,x.rev⟩ ⟨b,l,y.rev⟩
  by_cases h : a=b
  · subst b
    rw [primaryJordanBlocks,Matrix.blockDiagonal'_apply_eq,Matrix.blockDiagonal'_apply_eq]
    by_cases hkl : k=l
    · subst l
      rw [Matrix.blockDiagonal'_apply_eq,Matrix.blockDiagonal'_apply_eq,reverse_shiftMatrix]
      simp only [jordanBlock,lowerShift,shiftMatrix,Matrix.add_apply,Matrix.smul_apply,
        Matrix.one_apply,Matrix.of_apply]
      have hxy : y=x ↔ x=y := eq_comm
      simp only [hxy]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hkl),Matrix.blockDiagonal'_apply_ne _ _ _ hkl]
  · rw [primaryJordanBlocks,Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm h),
      Matrix.blockDiagonal'_apply_ne _ _ _ h]

theorem transpose_primaryPresentation (A : Matrix D D ℂ) (J : PrimaryData U p) (t : U→ℂ)
    (h : PrimaryPresentation A J t) : PrimaryPresentation A.transpose J t := by
  obtain ⟨ht,e,hE⟩ := h
  refine ⟨ht,(reversePrimary J).trans e,?_⟩
  have H := matrixOrbit_transpose hE
  rw [Matrix.transpose_reindex,primaryJordanBlocks_transpose,←reindex_trans_apply] at H
  exact H

end TransposePrimary

section SourceAssembly
open AVCheck.ActualHighIdentification AVCheck.ActualSymmetricWeights
open AVCheck.Symbols AVCheck.Certificate
variable {D M : Type} [Fintype D] [DecidableEq D] [AddCommGroup M] [Module ℂ M]
variable {n : ℕ}

/-- Transport the actual matrix-coordinate polynomial along a literal
coordinate index equivalence. -/
def pullbackFin (e : D≃Fin n) : MatrixPoly n →ₐ[ℂ] MvPolynomial (D×D) ℂ :=
  MvPolynomial.rename (fun ij => (e.symm ij.1,e.symm ij.2))

theorem pullbackFin_eval (e : D≃Fin n) (A : Matrix D D ℂ) (P : MatrixPoly n) :
    MvPolynomial.eval (matPoint A) (pullbackFin e P)=
      MvPolynomial.eval (matPoint (Matrix.reindex e e A)) P := by
  rw [pullbackFin,MvPolynomial.eval_rename]
  rfl

/-- The mixed dual generator is represented by transposing its
argument, exactly as in the manuscript. -/
def orientedMatrix (transpose : Bool) (A : Matrix (Fin n) (Fin n) ℂ) :=
  if transpose then A.transpose else A

def orientedPullback (e : D≃Fin n) (transpose : Bool)
    (P : MatrixPoly n) : MvPolynomial (D×D) ℂ :=
  pullbackFin e (if transpose then MvPolynomial.rename Prod.swap P else P)

theorem orientedPullback_eval (e : D≃Fin n) (b : Bool) (A : Matrix D D ℂ) (P : MatrixPoly n) :
    MvPolynomial.eval (matPoint A) (orientedPullback e b P)=
      MvPolynomial.eval (matPoint (orientedMatrix b (Matrix.reindex e e A))) P := by
  cases b with
  | false => exact pullbackFin_eval e A P
  | true =>
    unfold orientedPullback orientedMatrix
    simp only [Bool.true_eq,if_true]
    rw [pullbackFin_eval,MvPolynomial.eval_rename]
    rfl

theorem oriented_primaryPresentation {U : Type} [Fintype U] [DecidableEq U] {p : ℕ}
    (b : Bool) (A : Matrix (Fin n) (Fin n) ℂ) (J : PrimaryData U p) (t : U→ℂ)
    (h : PrimaryPresentation A J t) :
    PrimaryPresentation (orientedMatrix b A) J t := by
  cases b
  · exact h
  · exact transpose_primaryPresentation A J t h

theorem span_eval_zero_iff {ι : Type} (z : ι→ℂ) (S : Set (MvPolynomial ι ℂ)) :
    (∀ f∈Submodule.span ℂ S,MvPolynomial.eval z f=0) ↔ ∀ f∈S,MvPolynomial.eval z f=0 := by
  constructor
  · intro H f hf
    exact H f (Submodule.subset_span hf)
  · intro H f hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact H x hx
    | zero => simp
    | add x y hx hy ihx ihy => rw [map_add,ihx,ihy,add_zero]
    | smul c x hx ih => rw [Algebra.smul_def,map_mul,ih,mul_zero]

theorem seedZero_span_transport (π : M→ₗ[ℂ] MvPolynomial (D×D) ℂ) (S : Set M)
    (Q : Set (MvPolynomial (D×D) ℂ))
    (hspan : Submodule.span ℂ (π '' S)=Submodule.span ℂ Q)
    (A : Matrix D D ℂ) :
    A∈matrixSeedZero π S ↔ ∀ f∈Q,MvPolynomial.eval (matPoint A) f=0 := by
  change (∀ v∈S,MvPolynomial.eval (matPoint A) (π v)=0) ↔ _
  have H : (∀ v∈S,MvPolynomial.eval (matPoint A) (π v)=0) ↔
      (∀ f∈π '' S,MvPolynomial.eval (matPoint A) f=0) := by
    constructor
    · rintro h _ ⟨v,hv,rfl⟩; exact h v hv
    · intro h v hv; exact h _ ⟨v,hv,rfl⟩
  rw [H,←span_eval_zero_iff, hspan,span_eval_zero_iff]

theorem smallSeedZero_iff (e : D≃Fin n)
    (π : M→ₗ[ℂ] MvPolynomial (D×D) ℂ) (S : Set M)
    (F : LabelTuple n→MatrixPoly n)
    (hspan : Submodule.span ℂ (π '' S)=
      Submodule.span ℂ (Set.range (fun w=>pullbackFin e (F w))))
    (A : Matrix D D ℂ) :
    A∈matrixSeedZero π S ↔ covValue F (Matrix.reindex e e A)=0 := by
  rw [seedZero_span_transport π S _ hspan]
  constructor
  · intro h
    funext w
    change MvPolynomial.eval (matPoint (Matrix.reindex e e A)) (F w)=0
    rw [←pullbackFin_eval]
    exact h _ ⟨w,rfl⟩
  · rintro h _ ⟨w,rfl⟩
    rw [pullbackFin_eval]
    exact congrFun h w

theorem highSeedZero_iff {s : ℕ} (e : D≃Fin n)
    (π : M→ₗ[ℂ] MvPolynomial (D×D) ℂ) (T : Set M)
    (F : HighPolynomialCovariant n s)
    (hspan : Submodule.span ℂ (π '' T)=
      Submodule.span ℂ (Set.range (fun ij : Occ n s×Occ n s =>
        pullbackFin e (F.polynomial ij.1 ij.2))))
    (A : Matrix D D ℂ) :
    A∈matrixSeedZero π T ↔ F.value (Matrix.reindex e e A).mulVecLin=0 := by
  rw [seedZero_span_transport π T _ hspan]
  have H (i j : Occ n s) :
      MvPolynomial.eval (matPoint A) (pullbackFin e (F.polynomial i j)) =
        highEntry (F.value (Matrix.reindex e e A).mulVecLin) i j := by
    rw [pullbackFin_eval]
    have hs := F.evaluation (Matrix.reindex e e A).mulVecLin i j
    rw [←Matrix.toLin'_apply',LinearMap.toMatrix'_toLin',Matrix.toLin'_apply'] at hs
    exact hs
  constructor
  · intro h
    apply highEntry_ext
    intro i j
    rw [highEntry_zero,←H]
    exact h _ ⟨(i,j),rfl⟩
  · rintro h _ ⟨⟨i,j⟩,rfl⟩
    rw [H,h,highEntry_zero]

theorem absentSeedZero (π : M→ₗ[ℂ] MvPolynomial (D×D) ℂ) (T : Set M)
    (hspan : Submodule.span ℂ (π '' T)=⊥) (A : Matrix D D ℂ) :
    A∈matrixSeedZero π T := by
  intro v hv
  have h : π v ∈ Submodule.span ℂ (π '' T) := Submodule.subset_span ⟨v,hv,rfl⟩
  rw [hspan,Submodule.mem_bot] at h
  rw [h,map_zero]

theorem reindex_primaryPresentation {U : Type} [Fintype U] [DecidableEq U] {p : ℕ}
    (e : D≃Fin n) (A : Matrix D D ℂ) (J : PrimaryData U p) (u : U→ℂ)
    (h : PrimaryPresentation A J u) :
    PrimaryPresentation (Matrix.reindex e e A) J u := by
  obtain ⟨ht,f,hf⟩ := h
  refine ⟨ht,f.trans e,?_⟩
  rw [reindex_trans_apply]
  exact reindex_mem_orbit e hf

/-- Concrete source of the small generator: the horizontal projected
space of its coefficients identifies with this actual tensor covariant
(Jin/ES/AJM), whose diagonal ideal has the exact BGS presentation.
No zero-locus or Jordan-rank theorem appears among the inputs. -/
structure SmallSymbolSource (e : D≃Fin n) (p m q : ℕ)
    (π : M→ₗ[ℂ] MvPolynomial (D×D) ℂ) (S : Set M) where
  labels : Type
  nonempty : Nonempty labels
  transposeArgument : labels→Bool
  covariant : labels→LabelTuple n→MatrixPoly n
  equivariant : ∀ i, detTwistEquivariant (covariant i)
  esIdeal : Ideal (DiagPoly n)
  es : ∀ i, permutedIdeal (principalDiagonal (covariant i))=esIdeal
  bgs : esIdeal =
    ⨅ choices : BlockChoice m p n, choiceIdeal q ((q:ℂ)/(p:ℂ)) choices
  symbolSpan : Submodule.span ℂ (π '' S)=Submodule.span ℂ
    (Set.range (fun iw : labels×LabelTuple n=>orientedPullback e (transposeArgument iw.1) (covariant iw.1 iw.2)))

/-- Handles both the single and multiple small generators, whose
determinant-twisted tensors all generate the same diagonal ideal. -/
theorem smallFamilySeedZero_iff (e : D≃Fin n) (p m q : ℕ)
    (π : M→ₗ[ℂ] MvPolynomial (D×D) ℂ) (S : Set M)
    (src : SmallSymbolSource e p m q π S) (A : Matrix D D ℂ) :
    A∈matrixSeedZero π S ↔ ∀ i, covValue (src.covariant i) (orientedMatrix (src.transposeArgument i) (Matrix.reindex e e A))=0 := by
  rw [seedZero_span_transport π S _ src.symbolSpan]
  constructor
  · intro h i
    funext w
    change MvPolynomial.eval (matPoint (orientedMatrix (src.transposeArgument i) (Matrix.reindex e e A))) (src.covariant i w)=0
    rw [←orientedPullback_eval]
    exact h _ ⟨(i,w),rfl⟩
  · rintro h _ ⟨⟨i,w⟩,rfl⟩
    rw [orientedPullback_eval]
    exact congrFun (h i) w

/-- The high source is absent in the one-generator cases r=0,1.
Otherwise its exact polynomial coordinates are those of the actual
homogeneous radial covariant; source analytic inputs are separate. -/
inductive HighGeneratorSource (e : D≃Fin n) (p m r q : ℕ)
    (π : M→ₗ[ℂ] MvPolynomial (D×D) ℂ) (T : Set M)
  | absent (hr : r≤1) (symbolSpan : Submodule.span ℂ (π '' T)=⊥)
  | present (hr : 2≤r) (F : HighSymbolSource n (p-r) ((m+1)*q) p q)
      (period : HighPeriodSystem n (p-r) ((q:ℂ)/(p:ℂ)))
      (morris : MorrisHigh p q m r)
      (symbolSpan : Submodule.span ℂ (π '' T)=
        Submodule.span ℂ (Set.range (fun ij : Occ n (p-r+1)×Occ n (p-r+1) =>
          pullbackFin e (F.covariant.polynomial ij.1 ij.2))))

/-- Both R4 MatrixSymbolTests are derived from the literal symbol sources
and the verified inner proof, on every actual matrix presentation.
The source assumptions no longer contain either rank criterion. -/
theorem actual_matrixSymbolTests (source : NilpotentDominanceSource ℂ)
    (e : D≃Fin n) (p m r q : ℕ) (hp : 0<p) (hq : 0<q) (hc : p.Coprime q)
    (hr : r<p) (hpn : p<n) (hn : n=m*p+r)
    (π : M→ₗ[ℂ] MvPolynomial (D×D) ℂ) (S T : Set M)
    (small : SmallSymbolSource e p m q π S) (high : HighGeneratorSource e p m r q π T) :
    MatrixSymbolTests p m r q π S T := by
  constructor
  · intro U instF instD A J u hA
    rw [smallFamilySeedZero_iff e p m q π S small]
    have H (i : small.labels) : covValue (small.covariant i)
        (orientedMatrix (small.transposeArgument i) (Matrix.reindex e e A))=0 ↔
        SmallCondition J m q :=
      actual_small_on_primary_iff source J u _
        (oriented_primaryPresentation _ _ J u (reindex_primaryPresentation e A J u hA))
        m r q hp hq hc hr hn (by omega) (small.covariant i) (small.equivariant i)
        ((coordinateIdeal_eq_permutedIdeal _ (small.equivariant i)).trans
          ((small.es i).trans small.bgs))
    exact ⟨fun h=>(H (Classical.choice small.nonempty)).mp (h _),
      fun hs i=>(H i).mpr hs⟩
  · intro U instF instD A J u hA hs
    cases high with
    | absent hr' hspan =>
      constructor
      · intro _; exact Or.inl hr'
      · intro _; exact absentSeedZero π T hspan A
    | present hr' F period HM hspan =>
      rw [highSeedZero_iff e π T F.covariant hspan]
      exact actual_high_on_primary_iff J u _ (reindex_primaryPresentation e A J u hA)
        m r q hp hq hc hr' hr hpn hn hs F period HM

end SourceAssembly


section FinalAssociatedVariety
open AVCheck.Symbols AVCheck.Certificate
variable {D M : Type} [Fintype D] [DecidableEq D] [AddCommGroup M] [Module ℂ M]
variable {n : ℕ}

theorem primaryPresentation_reindex {E U : Type} [Fintype E] [DecidableEq E]
    [Fintype U] [DecidableEq U] {p : ℕ}
    (e : D≃E) (A : Matrix D D ℂ) (J : PrimaryData U p) (u : U→ℂ)
    (h : PrimaryPresentation A J u) :
    PrimaryPresentation (Matrix.reindex e e A) J u := by
  obtain ⟨ht,f,hf⟩ := h
  refine ⟨ht,f.trans e,?_⟩
  rw [reindex_trans_apply]
  exact reindex_mem_orbit e hf

def fixedClassOn (p q m r H : ℕ) (e : FixedProfileIndex p q m r H≃D) :
    Set (Matrix D D ℂ) :=
  (fun A=>Matrix.reindex e e A) '' (fixedTraceZeroSeparatedClass (K:=ℂ) p q m r H)

theorem fixedClassOn_traceZero (p q m r H : ℕ) (e : FixedProfileIndex p q m r H≃D) :
    fixedClassOn p q m r H e ⊆ traceZeroMatrices := by
  rintro A ⟨B,hB,rfl⟩
  change Matrix.trace (Matrix.reindex e e B)=0
  rw [trace_reindex_equiv]
  exact hB.1

/-- Ordinary complex Jordan normal form is the sole remaining source
for choosing the actual primary presentation of an arbitrary matrix. -/
structure JordanNormalFormSource (D : Type) [Fintype D] [DecidableEq D] (p : ℕ) where
  labels : Matrix D D ℂ→Type
  finite : ∀ A,Fintype (labels A)
  decidable : ∀ A,DecidableEq (labels A)
  data : ∀ A,PrimaryData (labels A) p
  eigenvalue : ∀ A,labels A→ℂ
  normalForm : ∀ A,A∈traceZeroMatrices→
    @PrimaryPresentation (labels A) D (decidable A) _ _ p A (data A) (eigenvalue A)

/-- The two actual seed zero sets give the class closure on arbitrary
matrix coordinates. No artificial ambient gl_n current action is
needed; the affine representation-theoretic source will be attached
only on the trace-zero locus below. -/
theorem actual_seed_common_locus (source : NilpotentDominanceSource ℂ)
    (p q m r H : ℕ) (hr : r<p) (hq : 0<q) (hH : p≤H) (hm : 0<m)
    (e : FixedProfileIndex p q m r H≃D)
    (π : M→ₗ[ℂ] MvPolynomial (D×D) ℂ) (S T : Set M)
    (reads : MatrixSymbolTests p m r q π S T)
    (NF : JordanNormalFormSource D p) :
    matrixSeedZero π (S∪T)∩traceZeroMatrices =
      polynomialClosure (fixedClassOn p q m r H e) := by
  letI : ∀ A,Fintype (NF.labels A) := NF.finite
  letI : ∀ A,DecidableEq (NF.labels A) := NF.decidable
  apply Set.Subset.antisymm
  · rw [matrixSeedZero_union]
    rintro A ⟨⟨hs,hh⟩,hz⟩
    let J := NF.data A
    let t := NF.eigenvalue A
    have hp := NF.normalForm A hz
    have hsmall := (reads.small (NF.labels A) A J t hp).mp hs
    have hhigh := (reads.high (NF.labels A) A J t hp hsmall).mp hh
    have htotal := primaryPresentation_total A J t hp
    rw [Fintype.card_congr e.symm,fixedProfileIndex_card p q m r H hr hq hH] at htotal
    have hc := (common_zero_conditions_iff J m r q hq htotal).mp ⟨hsmall,hhigh⟩
    have htrace := primaryPresentation_trace hp
    change Matrix.trace A=0 at hz
    rw [hz] at htrace
    letI : Nonempty (AllocatedIndex J q H) :=
      allocatedIndex_nonempty J m r q H hq hH (by omega) hm htotal
    have hAf := primaryPresentation_reindex e.symm A J t hp
    have Hc := primaryData_actual_fixedMatrix_reverse_inclusion source J m r q H hq hH t
      htotal hc htrace.symm _ (primaryPresentation_implies_fixedTarget_orbit J m r q H hq hH htotal hc t _ hAf)
    have HH := polynomialClosure_map (reindexEntries e)
      (fixedTraceZeroSeparatedClass (K:=ℂ) p q m r H) (fixedClassOn p q m r H e)
      (fun B hB=>by rw [evalPolyMatrix_reindex]; exact ⟨B,hB,rfl⟩) _ Hc
    rw [evalPolyMatrix_reindex] at HH
    have Hr := reindex_symm_reindex (K:=ℂ) e.symm A
    exact Hr ▸ HH
  · intro A hA
    refine ⟨closure_subset_matrixSeedZero π (S∪T) _ ?_ hA,
      closure_traceZero _ (fixedClassOn_traceZero p q m r H e) hA⟩
    rw [matrixSeedZero_union]
    rintro B ⟨C,hC,rfl⟩
    obtain ⟨t,hp⟩ := fixedTraceZeroClass_primaryPresentation p q m r H hr hq hH C hC
    let J := fixedPrimaryData p q m r H hr hq hH
    have hA' := primaryPresentation_reindex e C J t hp
    have hs : SmallCondition J m q := fixedPrimary_small p q m r H hr hq hH
    exact ⟨(reads.small (FixedLabel m r) _ J t hA').mpr hs,
      (reads.high (FixedLabel m r) _ J t hA' hs).mpr
        (fixedPrimary_high p q m r H hr hq hH)⟩

/-- Exact PBW symbol projection conditions on the trace-zero space.
Index ι may be the true basis of sl_n, so no fictitious additional
scalar current or off-locus polynomial identity is required. -/
structure TraceZeroCurrentSource (ι : Type) (action : ℕ→ι→M→ₗ[ℂ] M)
    (π : M→ₗ[ℂ] MvPolynomial (D×D) ℂ) where
  coordinate : ι→MvPolynomial (D×D) ℂ
  first : ∀ A∈(traceZeroMatrices : Set (Matrix D D ℂ)),∀ i v,
    MvPolynomial.eval (matPoint A) (π (action 0 i v)) =
      MvPolynomial.eval (matPoint A) (coordinate i) * MvPolynomial.eval (matPoint A) (π v)
  lower : ∀ A∈(traceZeroMatrices : Set (Matrix D D ℂ)),∀ j i v,
    MvPolynomial.eval (matPoint A) (π (action (j+1) i v))=0

/-- The quotient variety itself is read from the projected maximal
graded ideal, rather than being assumed to equal either symbol locus. -/
def projectedStateVariety (π : M→ₗ[ℂ] MvPolynomial (D×D) ℂ) (R : Submodule ℂ M) :
    Set (Matrix D D ℂ) := matrixSeedZero π (R : Set M)∩traceZeroMatrices

theorem projectedGenerated_seed (ι : Type) (action : ℕ→ι→M→ₗ[ℂ] M)
    (π : M→ₗ[ℂ] MvPolynomial (D×D) ℂ) (S : Set M)
    (currents : TraceZeroCurrentSource ι action π) :
    projectedStateVariety π (negativeGenerated action S) =
      matrixSeedZero π S∩traceZeroMatrices := by
  ext A
  constructor
  · rintro ⟨h,hz⟩
    exact ⟨fun v hv=>h v (seed_mem_negativeGenerated action S hv),hz⟩
  · rintro ⟨hs,hz⟩
    refine ⟨fun v hv=>?_,hz⟩
    have hw (w : List (ℕ×ι)) (u : M) (hu : u∈S) :
        MvPolynomial.eval (matPoint A) (π (applyWord action w u))=0 := by
      induction w with
      | nil => exact hs u hu
      | cons a w ih =>
        rcases a with ⟨j,i⟩
        cases j with
        | zero => rw [applyWord,currents.first A hz,ih,mul_zero]
        | succ j => exact currents.lower A hz j i _
    change v∈Submodule.span ℂ (wordSet action S) at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨w,u,hu,rfl⟩ := hv
      exact hw w u hu
    | zero => simp
    | add x y hx hy ihx ihy => rw [map_add,map_add,ihx,ihy,add_zero]
    | smul c x hx ih => rw [map_smul,Algebra.smul_def,map_mul,ih,mul_zero]

/-- Main new branch, with Jin generation as the maximal-ideal source,
PBW evaluated current rules, actual symbol coordinates and the explicit
ES/BGS/AJM/radial period/Morris sources. Neither small/high rank reads
nor the decomposition-class recognition are assumptions. -/
theorem actual_nonadmissible_associatedVariety (source : NilpotentDominanceSource ℂ)
    (e : D≃Fin n) (p q m r H : ℕ) (hp : 2≤p) (hq : 0<q) (hc : p.Coprime q)
    (hr : r<p) (hpn : p<n) (hn : n=m*p+r) (hH : p≤H)
    (profile : FixedProfileIndex p q m r H≃D)
    (ι : Type) (action : ℕ→ι→M→ₗ[ℂ] M)
    (π : M→ₗ[ℂ] MvPolynomial (D×D) ℂ) (S T : Set M)
    (R : Submodule ℂ M) (jinGeneration : R=negativeGenerated action (S∪T))
    (currents : TraceZeroCurrentSource ι action π)
    (small : SmallSymbolSource e p m q π S) (high : HighGeneratorSource e p m r q π T)
    (NF : JordanNormalFormSource D p) :
    projectedStateVariety π R = polynomialClosure (fixedClassOn p q m r H profile) := by
  have hm : 0<m := by
    by_contra h
    have h0 : m=0 := Nat.eq_zero_of_not_pos h
    simp [h0] at hn
    omega
  rw [jinGeneration,projectedGenerated_seed ι action π _ currents]
  exact actual_seed_common_locus source p q m r H hr hq hH hm profile π S T
    (actual_matrixSymbolTests source e p m r q (by omega) hq hc hr hpn hn π S T small high) NF

end FinalAssociatedVariety


section KnownActualLevels
open AVCheck.Levels AVCheck.Certificate AVCheck.ActualAdjoint AVCheck.ActualJordanRank
variable {n : ℕ}

def nilpotentCone (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | IsNilpotent A}

def admissibleAdCone (n q : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | IsNilpotent A ∧ ∀ B : Matrix (Fin n) (Fin n) ℂ, Matrix.trace B=0 →
      (AVCheck.Jordan.adEnd A ^ (2*q)) B=0}

def admissibleOrbit (n q : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  polynomialClosure (matrixOrbit (partitionJordanOn (cappedRows n q) n
    (cappedRows_sum n q) (0:ℂ)))

/-- Standard ordinary nilpotent Jordan normal form, separate from the
Gerstenhaber orbit-closure source and the VOA theorems. -/
def NilpotentJordanSource (n : ℕ) : Prop :=
  ∀ A : Matrix (Fin n) (Fin n) ℂ, IsNilpotent A →
    ∃ (rows : List ℕ) (hs : rows.sum=n), descending rows ∧
      A∈matrixOrbit (partitionJordanOn rows n hs (0:ℂ))

def reversePartition (rows : List ℕ) : PartitionIndex rows≃PartitionIndex rows :=
  Equiv.sigmaCongrRight (fun _=>Fin.revPerm)

theorem partitionJordan_upper (rows : List ℕ) (n : ℕ) (hs : rows.sum=n) :
    partitionJordanOn rows n hs (0:ℂ) =
      Matrix.reindex ((reversePartition rows).trans (partitionIndexEquiv rows n hs))
        ((reversePartition rows).trans (partitionIndexEquiv rows n hs))
        (AVCheck.ActualJordanRank.blockJordan rows.get) := by
  rw [reindex_trans_apply,partitionJordanOn]
  apply congrArg (Matrix.reindex (partitionIndexEquiv rows n hs) (partitionIndexEquiv rows n hs))
  ext i j
  rcases i with ⟨k,x⟩
  rcases j with ⟨l,y⟩
  change Matrix.blockDiagonal' (fun r=>jordanBlock (rows.get r) (0:ℂ)) ⟨k,x⟩ ⟨l,y⟩ =
    AVCheck.ActualJordanRank.blockJordan rows.get ⟨k,x.rev⟩ ⟨l,y.rev⟩
  by_cases h : k=l
  · subst l
    rw [Matrix.blockDiagonal'_apply_eq,AVCheck.ActualJordanRank.blockJordan,Matrix.blockDiagonal'_apply_eq]
    have H := reverse_shiftMatrix (rows.get k) 0 x.rev y.rev
    rw [Fin.rev_rev,Fin.rev_rev,zero_smul,zero_add] at H
    exact H
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h,AVCheck.ActualJordanRank.blockJordan,
      Matrix.blockDiagonal'_apply_ne _ _ _ h]

theorem jordanOrbit_power_ad_iff (rows : List ℕ) (hs : rows.sum=n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A∈matrixOrbit (partitionJordanOn rows n hs (0:ℂ)))
    (q : ℕ) (hq : 0<q) :
    (A^q=0 ↔ ∀ i : Fin rows.length, rows.get i≤q) ∧
    ((∀ B : Matrix (Fin n) (Fin n) ℂ, Matrix.trace B=0 →
        (AVCheck.Jordan.adEnd A ^ (2*q)) B=0) ↔ ∀ i : Fin rows.length,rows.get i≤q) := by
  rw [partitionJordan_upper] at hA
  obtain ⟨g,hg,H⟩ := hA
  obtain ⟨U,rfl⟩ := hg
  let e := (reversePartition rows).trans (partitionIndexEquiv rows n hs)
  let E := (Matrix.reindexAlgEquiv ℂ ℂ e).toRingEquiv.trans (unitConjugation U)
  have hJordan : A=E (AVCheck.ActualJordanRank.blockJordan rows.get) := by
    change A=U.val*Matrix.reindex e e (AVCheck.ActualJordanRank.blockJordan rows.get)*U.inv
    rw [←H,mul_assoc,U.val_inv,mul_one]
  have htr (B : Matrix (PartitionIndex rows) (PartitionIndex rows) ℂ) : Matrix.trace (E B)=Matrix.trace B := by
    change Matrix.trace (unitConjugation U ((Matrix.reindexAlgEquiv ℂ ℂ e) B))=_
    rw [unitConjugation_trace,ActualAdjoint.reindex_trace]
  refine ⟨?_,admissible_actual_matrix_iff rows.get E htr A hJordan q hq⟩
  rw [hJordan,←map_pow,←map_zero E,E.injective.eq_iff,blockJordan_pow_zero_iff]

theorem matrixPowZero_closed (n q : ℕ) :
    polynomialClosure ({A : Matrix (Fin n) (Fin n) ℂ | A^q=0}) ⊆ {A | A^q=0} := by
  intro A hA
  ext i j
  have H (B : Matrix (Fin n) (Fin n) ℂ) :
      matrixEval B ((genericMatrix ℂ (Fin n)^q) i j)=(B^q) i j := by
    have hh : evalPolyMatrix (genericMatrix ℂ (Fin n)^q) B=B^q := by
      clear hA A i j
      induction q with
      | zero =>
        simp only [pow_zero,evalPolyMatrix]
        exact Matrix.map_one _ (map_zero _) (map_one _)
      | succ q ih =>
        rw [pow_succ,pow_succ]
        unfold evalPolyMatrix
        rw [Matrix.map_mul]
        change evalPolyMatrix (genericMatrix ℂ (Fin n)^q) B *
          evalPolyMatrix (genericMatrix ℂ (Fin n)) B=_
        rw [ih,evalPolyMatrix_generic]
    exact congrFun (congrFun hh i) j
  rw [←H]
  exact hA _ (fun B hB=>by rw [H]; exact congrFun (congrFun hB i) j)

theorem cappedRows_all_le (n q : ℕ) (hq : 0<q) (i : Fin (cappedRows n q).length) :
    (cappedRows n q).get i≤q := by
  have h := List.get_mem (cappedRows n q) i
  change (cappedRows n q).get i∈List.replicate (n/q) q ++ [n%q] at h
  rw [List.mem_append] at h
  rcases h with h|h
  · rw [(List.mem_replicate.mp h).2]
  · have h' : (cappedRows n q).get i=n%q := by simpa using h
    rw [h']
    exact (Nat.mod_lt _ hq).le

theorem admissibleOrbit_eq_adCone (source : NilpotentDominanceSource ℂ)
    (NF : NilpotentJordanSource n) (q : ℕ) (hq : 0<q) :
    admissibleOrbit n q=admissibleAdCone n q := by
  have eqPow : admissibleOrbit n q={A : Matrix (Fin n) (Fin n) ℂ | A^q=0} := by
    apply Set.Subset.antisymm
    · apply Set.Subset.trans _ (matrixPowZero_closed n q)
      apply polynomialClosure_mono
      intro A hA
      exact (jordanOrbit_power_ad_iff (cappedRows n q) (cappedRows_sum n q)
        A hA q hq).1.mpr (cappedRows_all_le n q hq)
    · intro A hA
      obtain ⟨rows,hs,hdesc,hOrb⟩ := NF A ⟨q,hA⟩
      have H : ∀ i : Fin rows.length,rows.get i≤q :=
        (jordanOrbit_power_ad_iff rows hs A hOrb q hq).1.mp hA
      have H' : ∀ a∈rows,a≤q := by
        intro a ha
        obtain ⟨i,hi⟩ := List.mem_iff_get.mp ha
        rw [←hi]
        exact H i
      have hdom : ∀ j, rowPrefix rows j≤rowPrefix (cappedRows n q) j := by
        intro j
        rw [cappedRows_prefix n q j hq]
        exact (admissible_rank_iff rows n q hdesc hs).mp (rankAt_zero_of_rows_le rows q H') j
      have hh := source n (cappedRows n q) rows (cappedRows_sum n q) hs
        (cappedRows_descending n q hq) hdesc hdom
      have hclosure := orbitClosure_subset_invariant_closure
        (matrixOrbit (partitionJordanOn (cappedRows n q) n (cappedRows_sum n q) (0:ℂ)))
        (fun U B hB=>conjMatrix_mem_orbit U hB) _ hh
      exact hclosure (subset_polynomialClosure _ hOrb)
  rw [eqPow]
  ext A
  constructor
  · intro hA
    have hn : IsNilpotent A := ⟨q,hA⟩
    obtain ⟨rows,hs,hdesc,hOrb⟩ := NF A hn
    exact ⟨hn,(jordanOrbit_power_ad_iff rows hs A hOrb q hq).2.mpr
      ((jordanOrbit_power_ad_iff rows hs A hOrb q hq).1.mp hA)⟩
  · rintro ⟨hn,had⟩
    obtain ⟨rows,hs,hdesc,hOrb⟩ := NF A hn
    exact (jordanOrbit_power_ad_iff rows hs A hOrb q hq).1.mpr
      ((jordanOrbit_power_ad_iff rows hs A hOrb q hq).2.mp had)

/-- Literal known-level source theorems: GK/PBW, FG at the critical
level, and Arakawa's adjoint nilpotence description. The latter is
converted into its advertised partition orbit by the checked algebra. -/
structure KnownActualLevelSource (n : ℕ) (AV : ℂ→Set (Matrix (Fin n) (Fin n) ℂ)) : Prop where
  generic : ∀ z,¬NonnegativeRationalShift z→AV z=traceZeroMatrices
  critical : AV 0=nilpotentCone n
  numeratorOne : ∀ z q,NormalizedShift z 1 q→AV z=traceZeroMatrices
  admissible : ∀ z p q,n≤p→NormalizedShift z p q→AV z=admissibleAdCone n q

theorem knownLevels_of_actual (n : ℕ) (AV : ℂ→Set (Matrix (Fin n) (Fin n) ℂ))
    (source : NilpotentDominanceSource ℂ) (NF : NilpotentJordanSource n)
    (known : KnownActualLevelSource n AV) :
    KnownLevels n AV traceZeroMatrices (nilpotentCone n) (admissibleOrbit n) where
  generic := known.generic
  critical := known.critical
  numeratorOne := known.numeratorOne
  admissible z p q hp h := (known.admissible z p q hp h).trans
    (admissibleOrbit_eq_adCone source NF q h.1).symm

end KnownActualLevels


section NormalizedAllLevels
open AVCheck.Symbols AVCheck.Levels AVCheck.Certificate
open AVCheck.ActualHighIdentification

def normalizedProfile (n p q : ℕ) (hp : 0<p) (hq : 0<q) :
    FixedProfileIndex p q (n/p) (n%p) p ≃ Fin n :=
  Fintype.equivFinOfCardEq (by
    rw [fixedProfileIndex_card p q (n/p) (n%p) p (Nat.mod_lt _ hp) hq le_rfl,
      Nat.mul_comm, Nat.div_add_mod])

/-- The literal normalized decomposition-class closure, using the
Euclidean quotient and remainder, with no arbitrary target set. -/
def nonAdmissibleOrbit (n p q : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  if h : 0<p ∧ 0<q then
    polynomialClosure (fixedClassOn p q (n/p) (n%p) p (normalizedProfile n p q h.1 h.2))
  else ∅

/-- The VOA-specific datum is explicitly a source, not silently
identified with the checked polynomial model. Generation, projected
states, the concrete symbol spaces and ordinary normal form are kept
as separate fields. -/
structure NonAdmissibleActualSource (n p q : ℕ) (AV : Set (Matrix (Fin n) (Fin n) ℂ)) where
  States : Type
  [group : AddCommGroup States]
  [module : Module ℂ States]
  currentIndex : Type
  action : ℕ→currentIndex→States→ₗ[ℂ] States
  projection : States→ₗ[ℂ] MvPolynomial (Fin n×Fin n) ℂ
  maximalIdeal : Submodule ℂ States
  smallSeeds : Set States
  highSeeds : Set States
  jin : maximalIdeal=negativeGenerated action (smallSeeds∪highSeeds)
  pbw : TraceZeroCurrentSource currentIndex action projection
  associatedVariety : AV=projectedStateVariety projection maximalIdeal
  small : SmallSymbolSource (Equiv.refl (Fin n)) p (n/p) q projection smallSeeds
  high : HighGeneratorSource (Equiv.refl (Fin n)) p (n/p) (n%p) q projection highSeeds
  normalForm : JordanNormalFormSource (Fin n) p

theorem normalized_nonadmissible_actual (source : NilpotentDominanceSource ℂ)
    (n p q : ℕ) (hp : 2≤p) (hpn : p<n) (hq : 0<q) (hc : p.Coprime q)
    (AV : Set (Matrix (Fin n) (Fin n) ℂ)) (src : NonAdmissibleActualSource n p q AV) :
    AV=nonAdmissibleOrbit n p q := by
  letI := src.group
  letI := src.module
  rw [src.associatedVariety,nonAdmissibleOrbit,dif_pos ⟨by omega,hq⟩]
  exact actual_nonadmissible_associatedVariety source (Equiv.refl (Fin n))
    p q (n/p) (n%p) p hp hq hc (Nat.mod_lt _ (by omega)) hpn
    (by rw [Nat.mul_comm,Nat.div_add_mod]) le_rfl (normalizedProfile n p q (by omega) hq)
    src.currentIndex src.action src.projection src.smallSeeds src.highSeeds src.maximalIdeal
    src.jin src.pbw src.small src.high src.normalForm

/-- Main theorem for every complex shifted level, with all targets
constructed as literal matrix varieties and no nonadmissible branch
equality assumed. The listed VOA/analytic source data remain explicit. -/
theorem actual_all_levels (n : ℕ) (AV : ℂ→Set (Matrix (Fin n) (Fin n) ℂ))
    (source : NilpotentDominanceSource ℂ) (NF : NilpotentJordanSource n)
    (known : KnownActualLevelSource n AV)
    (nonadm : ∀ z p q,2≤p→p<n→NormalizedShift z p q→NonAdmissibleActualSource n p q (AV z))
    (z : ℂ) :
    AV z=branchPrediction traceZeroMatrices (nilpotentCone n) (admissibleOrbit n)
      (nonAdmissibleOrbit n) (branchOf n z) := by
  apply all_levels_conditional_assembly n AV traceZeroMatrices (nilpotentCone n)
    (admissibleOrbit n) (nonAdmissibleOrbit n) (knownLevels_of_actual n AV source NF known)
  intro z p q hp hpn H
  exact normalized_nonadmissible_actual source n p q hp hpn H.1 H.2.1 _ (nonadm z p q hp hpn H)

/-- Actual nilpotent membership, and hence the paper's DS nonvanishing
corollary when using the exact external Arakawa reduction theorem. -/
theorem normalized_ds_nonzero_iff (source : NilpotentDominanceSource ℂ)
    (n p q : ℕ) (hp : 2≤p) (hpn : p<n) (hq : 0<q) (hc : p.Coprime q)
    (AV : Set (Matrix (Fin n) (Fin n) ℂ)) (src : NonAdmissibleActualSource n p q AV)
    (rows : List ℕ) (hs : descending rows) (ht : rows.sum=n)
    (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A∈matrixOrbit (partitionJordanOn rows n ht (0:ℂ)))
    (DSnonzero : Prop) (arakawa : DSnonzero ↔ A∈AV) :
    DSnonzero ↔ ∀ j,rowPrefix rows j≤rowPrefix (mergedOrbitRows p (n%p) q (n/p)) j := by
  letI := src.group
  letI := src.module
  have hr := Nat.mod_lt n (by omega : 0<p)
  have hn : n=n/p*p+n%p := by rw [Nat.mul_comm,Nat.div_add_mod]
  have ht' : rows.sum=n/p*p+n%p := ht.trans hn
  let J := singleNilpotentData rows (n/p) p (n%p) hr hs ht'
  have hpres : PrimaryPresentation A J (fun _=>0) :=
    nilpotentPresentation_of_jordan_orbit A rows (n/p) p (n%p) hr hs ht'
      (partitionIndexEquiv rows n ht) hA
  have htrace : A∈traceZeroMatrices := by
    change Matrix.trace A=0
    rw [primaryPresentation_trace hpres]
    simp
  have reads := actual_matrixSymbolTests source (Equiv.refl (Fin n)) p (n/p) (n%p) q
    (by omega) hq hc hr hpn hn src.projection src.smallSeeds src.highSeeds src.small src.high
  rw [arakawa,src.associatedVariety,src.jin,projectedGenerated_seed _ _ _ _ src.pbw,
    matrixSeedZero_union,←singleNilpotent_tests_iff_dominance rows (n/p) p (n%p) q hr hq hs ht']
  constructor
  · rintro ⟨⟨hsm,hhi⟩,hz⟩
    have H := (reads.small Unit A J (fun _=>0) hpres).mp hsm
    exact ⟨H,(reads.high Unit A J (fun _=>0) hpres H).mp hhi⟩
  · rintro ⟨hsm,hhi⟩
    exact ⟨⟨(reads.small Unit A J (fun _=>0) hpres).mpr hsm,
      (reads.high Unit A J (fun _=>0) hpres hsm).mpr hhi⟩,htrace⟩


theorem normalized_principal_ds_iff (source : NilpotentDominanceSource ℂ)
    (n p q : ℕ) (hp : 2≤p) (hpn : p<n) (hq : 0<q) (hc : p.Coprime q)
    (AV : Set (Matrix (Fin n) (Fin n) ℂ)) (src : NonAdmissibleActualSource n p q AV)
    (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A∈matrixOrbit (partitionJordanOn [n] n (by simp) (0:ℂ)))
    (DSnonzero : Prop) (arakawa : DSnonzero ↔ A∈AV) :
    DSnonzero ↔ p≤q := by
  rw [normalized_ds_nonzero_iff source n p q hp hpn hq hc AV src [n]
    (by simp [descending]) (by simp) A hA DSnonzero arakawa]
  simp_rw [mergedOrbitRows_prefix _ _ _ _ _ hq]
  rw [principal_dominance_iff n p q (n/p) (n%p) (by omega)
    (Nat.mod_lt _ (by omega)) (by rw [Nat.mul_comm,Nat.div_add_mod]),
    Nat.min_eq_left hpn.le]

theorem normalized_nilpotentIntersection (source : NilpotentDominanceSource ℂ)
    (n p q : ℕ) (NF : NilpotentJordanSource n) (hp : 2≤p) (hpn : p<n) (hq : 0<q) (hc : p.Coprime q)
    (AV : Set (Matrix (Fin n) (Fin n) ℂ)) (src : NonAdmissibleActualSource n p q AV)
    (ht : (mergedOrbitRows p (n%p) q (n/p)).sum=n) :
    AV∩nilpotentCone n=polynomialClosure (matrixOrbit
      (partitionJordanOn (mergedOrbitRows p (n%p) q (n/p)) n ht (0:ℂ))) := by
  letI := src.group
  letI := src.module
  let la := mergedOrbitRows p (n%p) q (n/p)
  let B := partitionJordanOn la n ht (0:ℂ)
  have hdesc : descending la := mergedOrbitRows_descending _ _ _ _ hq
  have hOrb : matrixOrbit B ⊆ AV := by
    intro A hA
    exact (normalized_ds_nonzero_iff source n p q hp hpn hq hc AV src la hdesc ht A hA
      (A∈AV) Iff.rfl).mpr (fun _=>le_rfl)
  apply Set.Subset.antisymm
  · rintro A ⟨hAV,hNil⟩
    obtain ⟨rows,hs,desc,hA⟩ := NF A hNil
    have hdom := (normalized_ds_nonzero_iff source n p q hp hpn hq hc AV src rows desc hs
      A hA (A∈AV) Iff.rfl).mp hAV
    have H := source n la rows ht hs hdesc desc hdom
    exact orbitClosure_subset_invariant_closure (matrixOrbit B)
      (fun U C hC=>conjMatrix_mem_orbit U hC) _ H (subset_polynomialClosure _ hA)
  · intro A hA
    have hn : A^n=0 := by
      apply matrixPowZero_closed n n
      apply polynomialClosure_mono _ _ _ hA
      intro C hC
      exact (jordanOrbit_power_ad_iff la ht C hC n (by omega)).1.mpr
        (fun i=>by rw [←ht]; exact List.le_sum_of_mem (List.get_mem la i))
    refine ⟨?_,⟨n,hn⟩⟩
    have H := polynomialClosure_mono _ _ hOrb hA
    rw [src.associatedVariety] at H ⊢
    exact ⟨closure_subset_matrixSeedZero src.projection _ _ (fun _ h=>h.1) H,
      closure_traceZero _ (fun _ h=>h.2) H⟩

end NormalizedAllLevels


end
end AVCheck.ActualFinalAssembly
