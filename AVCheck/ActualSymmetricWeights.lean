import AVCheck.ActualUniversalHigh
import AVCheck.Uniqueness
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Actual occupancy weight coordinates on the symmetric tensor power.
The dimension count is derived from the literal permutation-invariant
tensor subspace rather than assumed as a numerical identity. -/

namespace AVCheck.ActualSymmetricWeights
noncomputable section
open scoped BigOperators
open AVCheck.ActualSymmetric AVCheck.ActualUniversalHigh AVCheck.Uniqueness
variable {n s : ℕ}

def count (x : Fin s→Fin n) (i : Fin n) : ℕ :=
  Fintype.card {j : Fin s // x j=i}

theorem count_sum (x : Fin s→Fin n) : ∑ i,count x i=s := by
  calc
    _ = Fintype.card (Σ i : Fin n, {j : Fin s // x j=i}) := by rw [Fintype.card_sigma]; rfl
    _ = Fintype.card (Fin s) := Fintype.card_congr (Equiv.sigmaFiberEquiv x)
    _ = s := Fintype.card_fin s

theorem count_comp (x : Fin s→Fin n) (π : Equiv.Perm (Fin s)) (i : Fin n) :
    count (fun j=>x (π j)) i=count x i := by
  unfold count
  apply Fintype.card_congr
  exact { toFun := fun j=>⟨π j,j.property⟩
          invFun := fun j=>⟨π.symm j,by simpa using j.property⟩
          left_inv := fun j=>Subtype.ext (π.symm_apply_apply j)
          right_inv := fun j=>Subtype.ext (π.apply_symm_apply j) }

/-- Two actual tuple indices lie in the same tensor-permutation orbit
if and only if every occupation number agrees. -/
theorem count_eq_iff_perm (x y : Fin s→Fin n) :
    count x=count y ↔ ∃ π : Equiv.Perm (Fin s), ∀ j,y (π j)=x j := by
  constructor
  · intro h
    let E (i : Fin n) : {j : Fin s // x j=i} ≃ {j : Fin s // y j=i} :=
      Fintype.equivOfCardEq (congrFun h i)
    exact ⟨Equiv.ofFiberEquiv E,Equiv.ofFiberEquiv_map E⟩
  · rintro ⟨π,h⟩
    have he : x=fun j=>y (π j) := funext fun j=>(h j).symm
    rw [he]
    exact funext (count_comp y π)

/-- The true set of occupation weights of total size s. -/
def Occ (n s : ℕ) := {a : Fin n→ℕ // ∑ i,a i=s}

def occurrence (x : Fin s→Fin n) : Occ n s := ⟨count x,count_sum x⟩

theorem occurrence_comp (x : Fin s→Fin n) (π : Equiv.Perm (Fin s)) :
    occurrence (fun i=>x (π i))=occurrence x :=
  Subtype.ext (funext (count_comp x π))

def occCompositionEquiv (n s : ℕ) : Occ n s ≃ Composition n s where
  toFun a := ⟨List.ofFn a.val,by
    constructor
    · simp
    · rw [List.sum_ofFn]; exact a.property⟩
  invFun a := ⟨fun i => a.val.get ⟨i.val,by rw [a.property.1];exact i.isLt⟩, by
    have h : List.ofFn (fun i : Fin n=>a.val.get ⟨i.val,by rw [a.property.1];exact i.isLt⟩)=a.val := by
      apply List.ext_get
      · simp [a.property.1]
      · intro k hk1 hk2
        simp
    rw [←List.sum_ofFn,h]
    exact a.property.2⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    simp
  right_inv a := by
    apply Subtype.ext
    apply List.ext_get
    · simp [a.property.1]
    · intro k hk1 hk2
      simp

instance occFintype (n s : ℕ) : Fintype (Occ n s) :=
  Fintype.ofEquiv (Composition n s) (occCompositionEquiv n s).symm

theorem occ_card (n s : ℕ) : Fintype.card (Occ n s)=(n+s-1).choose s := by
  rw [Fintype.card_congr (occCompositionEquiv n s),card_composition]

/-- Choose a representative elementary tuple of each genuine
occupation, by the dependent block union with the prescribed sizes. -/
abbrev occIndex (a : Occ n s) := Σ i : Fin n, Fin (a.val i)

def occIndexEquiv (a : Occ n s) : Fin s ≃ occIndex a :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_sigma]
    simpa using a.property.symm)

def representative (a : Occ n s) : Fin s→Fin n := fun j=>(occIndexEquiv a j).1

theorem representative_count (a : Occ n s) (i : Fin n) :
    count (representative a) i=a.val i := by
  unfold count
  rw [←Fintype.card_fin (a.val i)]
  apply Fintype.card_congr
  let e := occIndexEquiv a
  let E : {j : Fin s // representative a j=i} ≃ {w : occIndex a // w.1=i} :=
    e.subtypeEquiv (fun j=>Iff.rfl)
  let F : {w : occIndex a // w.1=i} ≃ Fin (a.val i) :=
    { toFun := fun w=>Fin.cast (congrArg a.val w.property) w.val.2
      invFun := fun j=>⟨⟨i,j⟩,rfl⟩
      left_inv := by rintro ⟨⟨k,v⟩,h⟩; change k=i at h; subst k; rfl
      right_inv := fun _=>rfl }
  exact E.trans F

theorem representative_occurrence (a : Occ n s) : occurrence (representative a)=a :=
  Subtype.ext (funext (representative_count a))

theorem symmetric_tensor_coordinate_occ (v : symmetricSubspace ℂ n s)
    (x y : Fin s→Fin n) (h : occurrence x=occurrence y) :
    tensorCoord x v.val=tensorCoord y v.val := by
  have he : count y=count x := congrArg Subtype.val h.symm
  obtain ⟨π,hπ⟩ := (count_eq_iff_perm y x).mp he
  have eq : y=fun i=>x (π i) := funext fun i=>(hπ i).symm
  rw [show tensorCoord y v.val=tensorCoord (fun i=>x (π i)) v.val by rw [←eq]]
  rw [←tensorCoord_permute, v.property π]

/-- True occupancy coordinates, obtained by sending a symmetric
tensor to a representative coordinate in each permutation orbit. -/
def weightRead : symmetricSubspace ℂ n s →ₗ[ℂ] (Occ n s→ℂ) where
  toFun v a := tensorCoord (representative a) v.val
  map_add' v w := by funext a; exact map_add _ _ _
  map_smul' c v := by funext a; exact map_smul _ _ _

def weightWrite (f : Occ n s→ℂ) : symmetricSubspace ℂ n s :=
  ⟨fromCoords (fun x=>f (occurrence x)),by
    rw [symmetric_mem_iff_coords_invariant]
    intro π x
    have he := LinearMap.congr_fun allCoords_fromCoords (fun x=>f (occurrence x))
    have h1 := congrFun he (fun i=>x (π i))
    have h2 := congrFun he x
    change tensorCoord (fun i=>x (π i)) _=f (occurrence (fun i=>x (π i))) at h1
    change tensorCoord x _=f (occurrence x) at h2
    rw [h1,h2,occurrence_comp]⟩

theorem weightRead_write (f : Occ n s→ℂ) : weightRead (weightWrite f)=f := by
  funext a
  change tensorCoord (representative a) (fromCoords (fun x=>f (occurrence x)))=f a
  have he := congrFun (LinearMap.congr_fun allCoords_fromCoords (fun x=>f (occurrence x))) (representative a)
  change tensorCoord (representative a) _=f (occurrence (representative a)) at he
  rw [he,representative_occurrence]

theorem weightRead_injective : Function.Injective (weightRead (n:=n) (s:=s)) := by
  intro v w h
  apply Subtype.ext
  apply (tensorCoordinates (K:=ℂ)).injective
  funext x
  simp only [tensorCoordinates_apply]
  rw [symmetric_tensor_coordinate_occ v x (representative (occurrence x)) (by rw [representative_occurrence]),
      symmetric_tensor_coordinate_occ w x (representative (occurrence x)) (by rw [representative_occurrence])]
  exact congrFun h (occurrence x)

/-- An actual linear coordinate equivalence for Sym^s V, with one
basis vector for each occupation. -/
def occupancyEquiv : symmetricSubspace ℂ n s ≃ₗ[ℂ] (Occ n s→ℂ) :=
  LinearEquiv.ofBijective weightRead ⟨weightRead_injective,fun f=>⟨weightWrite f,weightRead_write f⟩⟩

theorem symmetric_finrank : Module.finrank ℂ (symmetricSubspace ℂ n s)=(n+s-1).choose s := by
  rw [(occupancyEquiv (n:=n) (s:=s)).finrank_eq,Module.finrank_pi,occ_card]


section Torus

def diagonalChange (t : Fin n→ℂ) (ht : ∀ i,t i≠0) :
    (Fin n→ℂ) ≃ₗ[ℂ] (Fin n→ℂ) where
  toFun v i := t i*v i
  invFun v i := (t i)⁻¹*v i
  left_inv v := by funext i; simp [←mul_assoc,inv_mul_cancel₀ (ht i)]
  right_inv v := by funext i; simp [←mul_assoc,mul_inv_cancel₀ (ht i)]
  map_add' v w := by funext i; simp [mul_add]
  map_smul' c v := by funext i; simp [mul_comm c,mul_assoc]

def weightCharacter (t : Fin n→ℂ) (a : Occ n s) : ℂ := ∏ i,t i^(a.val i)

theorem tuple_character (t : Fin n→ℂ) (x : Fin s→Fin n) :
    (∏ j,t (x j))=weightCharacter t (occurrence x) := by
  rw [←Equiv.prod_comp (Equiv.sigmaFiberEquiv x) (fun j=>t (x j)),Fintype.prod_sigma]
  unfold weightCharacter occurrence
  apply Finset.prod_congr rfl
  intro i hi
  change (∏ j : {j : Fin s // x j=i},t (x j))=t i^count x i
  simp [fun j : {j : Fin s // x j=i} => j.property,count]

theorem tensorCoord_diagonalChange (t : Fin n→ℂ) (ht : ∀ i,t i≠0)
    (v : Tensor ℂ n s) (x : Fin s→Fin n) :
    tensorCoord x (tensorChange (diagonalChange t ht) v) =
      (∏ j,t (x j))*tensorCoord x v := by
  have he : (tensorCoord x).comp (tensorChange (s:=s) (diagonalChange t ht)).toLinearMap =
      (∏ j,t (x j)) • tensorCoord x := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro f
    simp only [LinearMap.compMultilinearMap_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
      tensorChange,PiTensorProduct.congr_tprod,tensorCoord_tprod,LinearMap.smul_apply,smul_eq_mul]
    change (∏ i, t (x i)*f i (x i)) = _
    rw [Finset.prod_mul_distrib]
  exact LinearMap.congr_fun he v

theorem weightRead_diagonalChange (t : Fin n→ℂ) (ht : ∀ i,t i≠0)
    (v : symmetricSubspace ℂ n s) (a : Occ n s) :
    weightRead (symmetricChange (diagonalChange t ht) v) a =
      weightCharacter t a*weightRead v a := by
  change tensorCoord (representative a) (tensorChange (diagonalChange t ht) v.val)=_
  rw [tensorCoord_diagonalChange,tuple_character,representative_occurrence]
  rfl

/-- Actual torus characters of two different occupations can be
separated by a single diagonal matrix whose entries are 1 or 2. -/
theorem distinct_weights_separated (a b : Occ n s) (hne : a≠b) :
    ∃ t : Fin n→ℂ, (∀ i,t i≠0) ∧ weightCharacter t a≠weightCharacter t b := by
  have h : ∃ i,a.val i≠b.val i := by
    by_contra! h
    apply hne
    exact Subtype.ext (funext h)
  obtain ⟨i,hi⟩ := h
  let t : Fin n→ℂ := fun j=>if j=i then 2 else 1
  refine ⟨t,?_,?_⟩
  · intro j
    unfold t
    split_ifs <;> norm_num
  · have he (c : Occ n s) : weightCharacter t c=(2:ℂ)^(c.val i) := by
      unfold weightCharacter
      rw [Finset.prod_eq_single i]
      · simp [t]
      · intro b hb hbi
        simp [t,hbi]
      · simp
    rw [he,he]
    intro hh
    apply hi
    have hh' : (2:ℕ)^(a.val i)=2^(b.val i) := by exact_mod_cast hh
    exact Nat.pow_right_injective (by decide : 1<2) hh'

def weightDiagonal (f : Occ n s→ℂ) : Module.End ℂ (Occ n s→ℂ) where
  toFun v a := f a*v a
  map_add' v w := by funext a; simp [mul_add]
  map_smul' c v := by funext a; simp [mul_comm c,mul_assoc]

/-- A genuine zero-weight endomorphism of the actual symmetric power:
commutes with all invertible diagonal matrices. -/
def zeroWeightEnd (n s : ℕ) : Submodule ℂ (Module.End ℂ (symmetricSubspace ℂ n s)) where
  carrier := {F | ∀ t : Fin n→ℂ, ∀ ht : ∀ i,t i≠0, ∀ v,
    F (symmetricChange (diagonalChange t ht) v)=symmetricChange (diagonalChange t ht) (F v)}
  zero_mem' := by intro t ht v; simp
  add_mem' := by
    intro F G hF hG t ht v
    change F _ + G _ = _
    rw [hF t ht v,hG t ht v,LinearMap.add_apply,map_add]
  smul_mem' := by
    intro c F hF t ht v
    change c•F _ = _
    rw [hF t ht v,LinearMap.smul_apply,map_smul]

def coordinateEnd (F : Module.End ℂ (symmetricSubspace ℂ n s)) :
    Module.End ℂ (Occ n s→ℂ) := occupancyEquiv.conjRingEquiv F

theorem coordinateEnd_eval (F : Module.End ℂ (symmetricSubspace ℂ n s)) (v : Occ n s→ℂ) :
    coordinateEnd F v=weightRead (F (occupancyEquiv.symm v)) := rfl

theorem occupancyEquiv_apply_read (v : symmetricSubspace ℂ n s) : occupancyEquiv v=weightRead v := rfl

theorem coordinateEnd_commute (F : zeroWeightEnd n s) (t : Fin n→ℂ)
    (ht : ∀ i,t i≠0) (v : Occ n s→ℂ) :
    coordinateEnd F.val (weightDiagonal (weightCharacter t) v)=
      weightDiagonal (weightCharacter t) (coordinateEnd F.val v) := by
  let w := (occupancyEquiv (n:=n) (s:=s)).symm v
  have h : occupancyEquiv (symmetricChange (diagonalChange t ht) w)=
      weightDiagonal (weightCharacter t) v := by
    funext a
    rw [occupancyEquiv_apply_read,weightRead_diagonalChange]
    congr 1
    change occupancyEquiv w a=v a
    rw [LinearEquiv.apply_symm_apply]
  rw [←h,coordinateEnd_eval]
  change weightRead (F.val ((occupancyEquiv (n:=n) (s:=s)).symm (occupancyEquiv
    (symmetricChange (diagonalChange t ht) w)))) = _
  rw [LinearEquiv.symm_apply_apply,F.property t ht w]
  funext a
  rw [weightRead_diagonalChange]
  rfl

def occUnit (a : Occ n s) : Occ n s→ℂ := by
  classical
  exact fun b=>if b=a then 1 else 0

theorem weightDiagonal_occUnit (f : Occ n s→ℂ) (a : Occ n s) :
    weightDiagonal f (occUnit a)=f a•occUnit a := by
  classical
  funext b
  by_cases h : b=a <;> simp [weightDiagonal,occUnit,h]

/-- An actual zero-weight endomorphism has no off-diagonal
matrix coefficients, by separation of the literal torus characters. -/
theorem coordinateEnd_offdiag (F : zeroWeightEnd n s) (a b : Occ n s) (h : a≠b) :
    coordinateEnd F.val (occUnit b) a=0 := by
  obtain ⟨t,ht,he⟩ := distinct_weights_separated a b h
  have E := coordinateEnd_commute F t ht (occUnit b)
  rw [weightDiagonal_occUnit,map_smul] at E
  have H := congrFun E a
  change weightCharacter t b * coordinateEnd F.val (occUnit b) a =
    weightCharacter t a * coordinateEnd F.val (occUnit b) a at H
  have hz : (weightCharacter t a-weightCharacter t b)*coordinateEnd F.val (occUnit b) a=0 := by
    linear_combination -H
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr he)

theorem occUnit_expansion (v : Occ n s→ℂ) : (∑ a,v a•occUnit a)=v := by
  classical
  funext b
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,occUnit]
  rw [Finset.sum_eq_single b]
  · simp
  · intro a ha hab
    simp [Ne.symm hab]
  · simp

def zeroWeightCoords (F : zeroWeightEnd n s) : Occ n s→ℂ :=
  fun a=>coordinateEnd F.val (occUnit a) a

theorem coordinateEnd_zeroWeight_diagonal (F : zeroWeightEnd n s) :
    coordinateEnd F.val=weightDiagonal (zeroWeightCoords F) := by
  ext v a : 2
  conv_lhs => rw [←occUnit_expansion v,map_sum]
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · change v a * coordinateEnd F.val (occUnit a) a =
      zeroWeightCoords F a * v a
    rw [zeroWeightCoords,mul_comm]
  · intro b hb hne
    rw [coordinateEnd_offdiag F a b (Ne.symm hne),mul_zero]
  · simp

/-- Conversely, every diagonal coordinate operator commutes with the
literal diagonal torus on the actual symmetric power. -/
def zeroWeightFromCoords (f : Occ n s→ℂ) : zeroWeightEnd n s :=
  ⟨(occupancyEquiv (n:=n) (s:=s)).conjRingEquiv.symm (weightDiagonal f),by
    intro t ht v
    apply weightRead_injective
    funext a
    have hw (w : symmetricSubspace ℂ n s) :
        weightRead (((occupancyEquiv (n:=n) (s:=s)).conjRingEquiv.symm (weightDiagonal f)) w) a =
          f a*weightRead w a := by
      change occupancyEquiv (occupancyEquiv.symm (weightDiagonal f (occupancyEquiv w))) a=_
      rw [LinearEquiv.apply_symm_apply]
      rfl
    rw [hw,weightRead_diagonalChange,weightRead_diagonalChange,hw]
    ring⟩

def zeroWeightRead : zeroWeightEnd n s →ₗ[ℂ] (Occ n s→ℂ) where
  toFun := zeroWeightCoords
  map_add' F G := by
    funext a
    change weightRead ((F.val+G.val) (occupancyEquiv.symm (occUnit a))) a=_
    rw [LinearMap.add_apply,map_add]
    rfl
  map_smul' c F := by
    funext a
    change weightRead ((c•F.val) (occupancyEquiv.symm (occUnit a))) a=_
    rw [LinearMap.smul_apply,map_smul]
    rfl

theorem zeroWeightRead_injective : Function.Injective (zeroWeightRead (n:=n) (s:=s)) := by
  intro F G h
  apply Subtype.ext
  apply (occupancyEquiv (n:=n) (s:=s)).conjRingEquiv.injective
  change coordinateEnd F.val=coordinateEnd G.val
  rw [coordinateEnd_zeroWeight_diagonal,coordinateEnd_zeroWeight_diagonal]
  exact congrArg weightDiagonal h

theorem zeroWeightRead_surjective : Function.Surjective (zeroWeightRead (n:=n) (s:=s)) := by
  intro f
  refine ⟨zeroWeightFromCoords f,?_⟩
  funext a
  change coordinateEnd (zeroWeightFromCoords f).val (occUnit a) a=f a
  unfold coordinateEnd zeroWeightFromCoords
  simp [weightDiagonal,occUnit]

def zeroWeightEquiv : zeroWeightEnd n s ≃ₗ[ℂ] (Occ n s→ℂ) :=
  LinearEquiv.ofBijective zeroWeightRead ⟨zeroWeightRead_injective,zeroWeightRead_surjective⟩

/-- The exact zero-weight dimension of the actual endomorphism
representation, not merely an abstract stars-and-bars count. -/
theorem actual_zeroWeight_finrank : Module.finrank ℂ (zeroWeightEnd n s)=(n+s-1).choose s := by
  rw [(zeroWeightEquiv (n:=n) (s:=s)).finrank_eq,Module.finrank_pi,occ_card]

end Torus

end
end AVCheck.ActualSymmetricWeights
