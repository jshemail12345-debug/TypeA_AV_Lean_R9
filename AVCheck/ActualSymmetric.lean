import AVCheck.High
import Mathlib.LinearAlgebra.PiTensorProduct
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Pi

/-! The high symbol acts on the actual indexed tensor product of the
    defining representation. Tensor coordinates here are linear
    functionals on Mathlib's tensor module, not a surrogate. -/

namespace AVCheck.ActualSymmetric

open scoped BigOperators
open Finset AVCheck.High
variable {K : Type*} [Field K]

abbrev V (K : Type*) (n : ℕ) := Fin n → K

abbrev Tensor (K : Type*) [Field K] (n s : ℕ) :=
  PiTensorProduct K (fun _ : Fin s => V K n)

/-- The product coordinate functional on the actual tensor module. -/
noncomputable def tensorCoord {n s : ℕ} (coords : Fin s → Fin n) :
    Tensor K n s →ₗ[K] K :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra K (Fin s) K).compLinearMap
      (fun i => LinearMap.proj (coords i)))

@[simp] theorem tensorCoord_tprod {n s : ℕ}
    (coords : Fin s → Fin n) (v : Fin s → V K n) :
    tensorCoord coords (PiTensorProduct.tprod K v) = ∏ i, v i (coords i) := by
  simp [tensorCoord, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]

noncomputable def purePower {n s : ℕ} (v : V K n) : Tensor K n s :=
  PiTensorProduct.tprod K (fun _ : Fin s => v)

/-- The product of the factor operators in (high-G-matrix), constructed
    as the actual tensor product map. -/
noncomputable def factorOperator {n s D : ℕ} (B : ℕ → Module.End K (V K n))
    (a : Fin s → Fin (s*D+1)) : Module.End K (Tensor K n s) :=
  PiTensorProduct.map (fun i => B (a i).val)

/-- The finite expression (high-G-matrix) on the full tensor product. -/
noncomputable def highOperator {n s D : ℕ} (B : ℕ → Module.End K (V K n))
    (mom : (Fin s → Fin (s*D+1)) → K) : Module.End K (Tensor K n s) :=
  ∑ a ∈ multiIndices s D, mom a • factorOperator B a

theorem highOperator_tprod {n s D : ℕ}
    (B : ℕ → Module.End K (V K n)) (mom : (Fin s → Fin (s*D+1)) → K)
    (v : Fin s → V K n) :
    highOperator B mom (PiTensorProduct.tprod K v) =
      ∑ a ∈ multiIndices s D, mom a •
        PiTensorProduct.tprod K (fun i => B (a i).val (v i)) := by
  simp [highOperator, factorOperator, LinearMap.sum_apply]

/-- Coordinate of the actual tensor product map on a pure power agrees
    with the finite coefficient expression already checked in High.lean. -/
theorem highOperator_pure_coord {n s D : ℕ}
    (B : ℕ → Module.End K (V K n)) (mom : (Fin s → Fin (s*D+1)) → K)
    (v : V K n) (coords : Fin s → Fin n) :
    tensorCoord coords (highOperator B mom (purePower (s:=s) v)) =
      symbolCoordinate B mom v coords := by
  rw [purePower, highOperator_tprod, map_sum]
  simp [symbolCoordinate, smul_eq_mul]

/-- Rotation/permutation of tensor factors in the genuine indexed tensor
    product, not just the induced coordinate permutation. -/
noncomputable def permute {n s : ℕ} (π : Equiv.Perm (Fin s)) :
    Tensor K n s ≃ₗ[K] Tensor K n s :=
  PiTensorProduct.reindex K (fun _ : Fin s => V K n) π

def indexPerm {s D : ℕ} (π : Equiv.Perm (Fin s)) :
    Equiv.Perm (Fin s → Fin (s*D+1)) where
  toFun a := fun i => a (π.symm i)
  invFun a := fun i => a (π i)
  left_inv a := by funext i; simp
  right_inv a := by funext i; simp

@[simp] theorem indexPerm_apply {s D : ℕ} (π : Equiv.Perm (Fin s))
    (a : Fin s → Fin (s*D+1)) (i : Fin s) :
    indexPerm π a i = a (π.symm i) := rfl

@[simp] theorem indexPerm_mem {s D : ℕ} (π : Equiv.Perm (Fin s))
    (a : Fin s → Fin (s*D+1)) :
    indexPerm π a ∈ multiIndices s D ↔ a ∈ multiIndices s D := by
  simp only [mem_multiIndices, indexPerm_apply]
  rw [Equiv.sum_comp π.symm (fun j => (a j).val)]

theorem sum_indexPerm {s D : ℕ} {E : Type*} [AddCommMonoid E]
    (π : Equiv.Perm (Fin s)) (f : (Fin s → Fin (s*D+1)) → E) :
    (∑ a ∈ multiIndices s D, f (indexPerm π a)) =
    (∑ a ∈ multiIndices s D, f a) := by
  exact Finset.sum_equiv (indexPerm π) (fun a => (indexPerm_mem π a).symm)
    (fun _ _ => rfl)

theorem factorOperator_permute {n s D : ℕ}
    (B : ℕ → Module.End K (V K n)) (a : Fin s → Fin (s*D+1))
    (π : Equiv.Perm (Fin s)) (t : Tensor K n s) :
    permute π (factorOperator B a t) =
      factorOperator B (indexPerm π a) (permute π t) := by
  exact (PiTensorProduct.map_reindex (fun i => B (a i).val) π t).symm

/-- Symmetry of the circular moments implies the full operator commutes
    with every tensor-factor permutation. -/
theorem highOperator_permute {n s D : ℕ}
    (B : ℕ → Module.End K (V K n)) (mom : (Fin s → Fin (s*D+1)) → K)
    (hmom : ∀ π a, mom (indexPerm π a) = mom a)
    (π : Equiv.Perm (Fin s)) (t : Tensor K n s) :
    permute π (highOperator B mom t) = highOperator B mom (permute π t) := by
  simp only [highOperator, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    factorOperator_permute]
  calc
    _ = ∑ a ∈ multiIndices s D, mom (indexPerm π a) •
          factorOperator B (indexPerm π a) (permute π t) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [hmom π a]
    _ = _ := sum_indexPerm π (fun a => mom a • factorOperator B a (permute π t))

/-- The invariant-subspace realization of Sym^s(V) used in the paper. -/
def symmetricSubspace (K : Type*) [Field K] (n s : ℕ) : Submodule K (Tensor K n s) where
  carrier := {t | ∀ π : Equiv.Perm (Fin s), permute π t = t}
  zero_mem' := by intro π; simp
  add_mem' := by
    intro x y hx hy π
    simp only [Set.mem_setOf_eq] at hx hy
    simp [hx π, hy π]
  smul_mem' := by
    intro c x hx π
    simp only [Set.mem_setOf_eq] at hx
    simp [hx π]

@[simp] theorem mem_symmetricSubspace {n s : ℕ} (t : Tensor K n s) :
    t ∈ symmetricSubspace K n s ↔ ∀ π : Equiv.Perm (Fin s), permute π t = t := Iff.rfl

theorem purePower_mem {n s : ℕ} (v : V K n) :
    purePower (s:=s) v ∈ symmetricSubspace K n s := by
  rw [mem_symmetricSubspace]
  intro π
  simp [purePower, permute]

theorem highOperator_preserves_symmetric {n s D : ℕ}
    (B : ℕ → Module.End K (V K n)) (mom : (Fin s → Fin (s*D+1)) → K)
    (hmom : ∀ π a, mom (indexPerm π a) = mom a)
    (t : Tensor K n s) (h : t ∈ symmetricSubspace K n s) :
    highOperator B mom t ∈ symmetricSubspace K n s := by
  rw [mem_symmetricSubspace] at h ⊢
  intro π
  rw [highOperator_permute B mom hmom, h π]

/-- The actual endomorphism of the symmetric invariant subspace. -/
noncomputable def symmetricHigh {n s D : ℕ}
    (B : ℕ → Module.End K (V K n)) (mom : (Fin s → Fin (s*D+1)) → K)
    (hmom : ∀ π a, mom (indexPerm π a) = mom a) :
    Module.End K (symmetricSubspace K n s) where
  toFun t := ⟨highOperator B mom t.val, highOperator_preserves_symmetric B mom hmom t.val t.property⟩
  map_add' x y := by apply Subtype.ext; exact (highOperator B mom).map_add x.val y.val
  map_smul' c x := by apply Subtype.ext; exact (highOperator B mom).map_smul c x.val

theorem factorOperator_zero_of_factor {n s D : ℕ}
    (B : ℕ → Module.End K (V K n)) (a : Fin s → Fin (s*D+1))
    (i : Fin s) (h : B (a i).val = 0) :
    factorOperator B a = 0 := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  simp only [factorOperator, LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod,
    LinearMap.zero_apply]
  exact (PiTensorProduct.tprod K).map_coord_zero i (by simp [h])

/-- If B_D=0, recurrence and the total-degree constraint make the
    operator identically zero even on the full tensor power. -/
theorem highOperator_zero_of_BD {n s D : ℕ} (hs : 0 < s)
    (T : Module.End K (V K n)) (B : ℕ → Module.End K (V K n))
    (mom : (Fin s → Fin (s*D+1)) → K)
    (hrec : ∀ j, B (D+j) = T^j*B D) (hBD : B D = 0) :
    highOperator B mom = 0 := by
  unfold highOperator
  apply Finset.sum_eq_zero
  intro a ha
  obtain ⟨i,hi⟩ := multiIndices_exists_ge hs a ha
  have hfac : B (a i).val = 0 := by
    rw [show (a i).val = D+((a i).val-D) by omega, hrec, hBD, mul_zero]
  rw [factorOperator_zero_of_factor B a i hfac, smul_zero]

/-- Full symmetric-power detection, with the actual invariant-subspace
    endomorphism on the left and the matrix factor on the right. -/
theorem symmetricHigh_zero_iff {n s D : ℕ} (hs : 0 < s)
    (T : Module.End K (V K n)) (B : ℕ → Module.End K (V K n))
    (mom : (Fin s → Fin (s*D+1)) → K)
    (hmom : ∀ π a, mom (indexPerm π a) = mom a)
    (hrec : ∀ j, B (D+j) = T^j*B D)
    (hcomm : Commute T (B D)) (hkill : ∃ j, T^j*B D = 0)
    (hnorm : mom (constantIndex s D hs) = 1) :
    symmetricHigh B mom hmom = 0 ↔ B D = 0 := by
  constructor
  · intro h
    apply (symbolCoordinate_vanish_iff hs T B mom hrec hcomm hkill hnorm).mp
    intro v coords
    let t : symmetricSubspace K n s := ⟨purePower v,purePower_mem v⟩
    have h' := LinearMap.congr_fun h t
    have hz : highOperator B mom (purePower (s:=s) v) = 0 :=
      congrArg Subtype.val h'
    rw [← highOperator_pure_coord, hz, map_zero]
  · intro hBD
    apply LinearMap.ext
    intro t
    apply Subtype.ext
    change highOperator B mom t.val = 0
    rw [highOperator_zero_of_BD hs T B mom hrec hBD, LinearMap.zero_apply]

/-- The exact characteristic-root factor criterion now for the actual
    symmetric-power endomorphism. -/
theorem symmetricHigh_characteristic_zero_iff {n s D : ℕ} (hs : 0 < s)
    (T : Module.End K (V K n)) (roots : List K) (hD : roots.length ≤ D)
    (mom : (Fin s → Fin (s*D+1)) → K)
    (hmom : ∀ π a, mom (indexPerm π a) = mom a)
    (hkill : ∃ j, T^j*B (rootCoeff roots) T D = 0)
    (hnorm : mom (constantIndex s D hs) = 1) :
    symmetricHigh (B (rootCoeff roots) T) mom hmom = 0 ↔
      T^(D-roots.length) *
      (roots.map (fun u => T-u•(1 : Module.End K (V K n)))).prod = 0 := by
  rw [symmetricHigh_zero_iff hs T _ mom hmom
      (fun j => B_recurrence (rootCoeff roots) T D j
        (fun k hk => rootCoeff_support roots k (by omega)))
      (B_commute _ _ _) hkill hnorm, B_rootCoeff_general T roots D hD]

/-! Diagonal evaluation in actual standard elementary tensors and
    their symmetrizations. -/

def diagonalEnd {n : ℕ} (x : V K n) : Module.End K (V K n) where
  toFun v := fun i => x i * v i
  map_add' v w := by funext i; exact mul_add _ _ _
  map_smul' c v := by
    funext i
    change x i * (c*v i) = c*(x i*v i)
    ring

@[simp] theorem diagonalEnd_apply {n : ℕ} (x v : V K n) (i : Fin n) :
    diagonalEnd x v i = x i*v i := rfl

/-- Actual scalar readout of each B_i on a diagonal matrix. -/
theorem B_diagonal_apply {n : ℕ} (H : ℕ → K) (x v : V K n)
    (i : ℕ) (j : Fin n) :
    B H (diagonalEnd x) i v j = B H (x j) i * v j := by
  induction i with
  | zero =>
    simp [B_zero, smul_eq_mul]
  | succ i ih =>
    rw [B_succ, B_succ]
    simp only [LinearMap.add_apply, Module.End.mul_apply,
      diagonalEnd_apply, LinearMap.smul_apply, Module.End.one_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, ih]
    ring

def standardVector {n : ℕ} (j : Fin n) : V K n :=
  fun i => if i=j then 1 else 0

@[simp] theorem standardVector_apply {n : ℕ} (i j : Fin n) :
    standardVector (K:=K) j i = (if i=j then 1 else 0) := rfl

theorem B_diagonal_standard {n : ℕ} (H : ℕ → K) (x : V K n)
    (i : ℕ) (j : Fin n) :
    B H (diagonalEnd x) i (standardVector j) =
      B H (x j) i • standardVector j := by
  funext k
  rw [B_diagonal_apply]
  by_cases h : k=j <;> simp [standardVector,h,smul_eq_mul]

noncomputable def elementaryTensor {n s : ℕ} (coords : Fin s → Fin n) :
    Tensor K n s :=
  PiTensorProduct.tprod K (fun i => standardVector (coords i))

/-- Tensor coordinate functionals are exact Kronecker delta functionals
    on the elementary tensor vectors. -/
theorem tensorCoord_elementary {n s : ℕ} (row col : Fin s → Fin n) :
    tensorCoord (K:=K) row (elementaryTensor col) =
      if row=col then 1 else 0 := by
  classical
  rw [elementaryTensor, tensorCoord_tprod]
  by_cases h : row=col
  · subst row; simp
  · have hne : ∃ i, row i ≠ col i := by
      by_contra hn
      apply h
      funext i
      by_contra hi
      exact hn ⟨i,hi⟩
    obtain ⟨i,hi⟩ := hne
    rw [if_neg h, Finset.prod_eq_zero (Finset.mem_univ i)]
    simp [hi]

/-- Finite standard-coordinate expansion in the defining module. -/
theorem standardVector_expansion {n : ℕ} (v : V K n) :
    (∑ j : Fin n, v j • standardVector j) = v := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, standardVector_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [Ne.symm hji]
  · intro h
    exact False.elim (h (Finset.mem_univ i))

/-- Every genuine pure tensor expands in the elementary tensor vectors,
    by multilinearity over all finite factors. -/
theorem elementaryTensor_expansion_tprod {n s : ℕ} (v : Fin s → V K n) :
    PiTensorProduct.tprod K v =
      ∑ coords : Fin s → Fin n,
        (∏ i, v i (coords i)) • elementaryTensor coords := by
  classical
  conv_lhs =>
    rw [show v = (fun i => ∑ j : Fin n, v i j • standardVector j) from
      funext (fun i => (standardVector_expansion (v i)).symm)]
  rw [(PiTensorProduct.tprod K).map_sum]
  simp only [MultilinearMap.map_smul_univ, elementaryTensor]

/-- All elementary tensor coordinate functionals together. -/
noncomputable def allCoords {n s : ℕ} :
    Tensor K n s →ₗ[K] ((Fin s → Fin n) → K) where
  toFun t := fun coords => tensorCoord coords t
  map_add' t u := by funext coords; exact (tensorCoord coords).map_add t u
  map_smul' c t := by funext coords; exact (tensorCoord coords).map_smul c t

/-- Linear reconstruction from all coordinates. -/
noncomputable def fromCoords {n s : ℕ} :
    ((Fin s → Fin n) → K) →ₗ[K] Tensor K n s where
  toFun f := ∑ coords, f coords • elementaryTensor coords
  map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c f := by simp [smul_smul, Finset.smul_sum, smul_eq_mul]

theorem allCoords_fromCoords {n s : ℕ} :
    (allCoords (K:=K) (n:=n) (s:=s)).comp fromCoords = LinearMap.id := by
  apply LinearMap.ext
  intro f
  funext row
  change tensorCoord row (∑ col : Fin s → Fin n, f col • elementaryTensor col) = f row
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, tensorCoord_elementary]
  rw [Finset.sum_eq_single row]
  · simp
  · intro col hcol hne
    simp [Ne.symm hne]
  · intro h
    exact False.elim (h (Finset.mem_univ row))

theorem fromCoords_allCoords {n s : ℕ} :
    (fromCoords (K:=K) (n:=n) (s:=s)).comp allCoords = LinearMap.id := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  change (∑ coords : Fin s → Fin n,
    tensorCoord coords (PiTensorProduct.tprod K v) • elementaryTensor coords) =
      PiTensorProduct.tprod K v
  simp only [tensorCoord_tprod]
  exact (elementaryTensor_expansion_tprod v).symm

/-- Actual linear isomorphism between the indexed tensor product and
    functions on the finite standard multi-index set. -/
noncomputable def tensorCoordinates {n s : ℕ} :
    Tensor K n s ≃ₗ[K] ((Fin s → Fin n) → K) :=
  LinearEquiv.ofLinear allCoords fromCoords allCoords_fromCoords fromCoords_allCoords

@[simp] theorem tensorCoordinates_apply {n s : ℕ} (t : Tensor K n s)
    (coords : Fin s → Fin n) :
    tensorCoordinates t coords = tensorCoord coords t := rfl

theorem elementaryTensor_expansion {n s : ℕ} (t : Tensor K n s) :
    t = ∑ coords : Fin s → Fin n, tensorCoord coords t • elementaryTensor coords := by
  exact (LinearMap.congr_fun fromCoords_allCoords t).symm

/-- The actual tensor permutation is transported to permutation of
    standard coordinates by the proved coordinate isomorphism. -/
theorem tensorCoord_permute {n s : ℕ} (π : Equiv.Perm (Fin s))
    (t : Tensor K n s) (coords : Fin s → Fin n) :
    tensorCoord coords (permute π t) = tensorCoord (fun i => coords (π i)) t := by
  have he : (tensorCoord (K:=K) coords).comp (permute π).toLinearMap =
      tensorCoord (fun i => coords (π i)) := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, permute, PiTensorProduct.reindex_tprod, tensorCoord_tprod]
    exact (Equiv.prod_comp π (fun i => v (π.symm i) (coords i))).symm.trans (by simp)
  exact LinearMap.congr_fun he t

/-- The invariant-subspace realization of the symmetric power matches
    exactly the permutation-invariant functions in the finite basis.
    Coordinate completeness is now a theorem, not an input. -/
theorem symmetric_mem_iff_coords_invariant {n s : ℕ} (t : Tensor K n s) :
    t ∈ symmetricSubspace K n s ↔
      ∀ π : Equiv.Perm (Fin s), ∀ coords : Fin s → Fin n,
        tensorCoord (fun i => coords (π i)) t = tensorCoord coords t := by
  constructor
  · intro h π coords
    rw [← tensorCoord_permute, (mem_symmetricSubspace t).mp h π]
  · intro h
    apply (mem_symmetricSubspace t).mpr
    intro π
    apply (tensorCoordinates (K:=K)).injective
    funext coords
    simp only [tensorCoordinates_apply, tensorCoord_permute]
    exact h π coords

/-- Scalar diagonal coefficient in the defining elementary tensor basis,
    exactly the expression G_X(u_1,...,u_s) on diagonal X. -/
def diagonalCoefficient {n s D : ℕ} (H : ℕ → K) (x : V K n)
    (mom : (Fin s → Fin (s*D+1)) → K) (coords : Fin s → Fin n) : K :=
  ∑ a ∈ multiIndices s D, mom a * ∏ i : Fin s, B H (x (coords i)) (a i).val

theorem highOperator_elementary_diagonal {n s D : ℕ}
    (H : ℕ → K) (x : V K n)
    (mom : (Fin s → Fin (s*D+1)) → K) (coords : Fin s → Fin n) :
    highOperator (B H (diagonalEnd x)) mom (elementaryTensor coords) =
      diagonalCoefficient H x mom coords • elementaryTensor coords := by
  simp only [elementaryTensor, highOperator_tprod, B_diagonal_standard,
    MultilinearMap.map_smul_univ, smul_smul, diagonalCoefficient, Finset.sum_smul]

@[simp] theorem permute_elementary {n s : ℕ} (π : Equiv.Perm (Fin s))
    (coords : Fin s → Fin n) :
    permute (K:=K) π (elementaryTensor coords) =
      elementaryTensor (fun i => coords (π.symm i)) := by
  simp [permute, elementaryTensor]

theorem diagonalCoefficient_perm {n s D : ℕ}
    (H : ℕ → K) (x : V K n)
    (mom : (Fin s → Fin (s*D+1)) → K)
    (hmom : ∀ π a, mom (indexPerm π a) = mom a)
    (coords : Fin s → Fin n) (π : Equiv.Perm (Fin s)) :
    diagonalCoefficient H x mom (fun i => coords (π.symm i)) =
      diagonalCoefficient H x mom coords := by
  have he := congrArg (permute (K:=K) π)
    (highOperator_elementary_diagonal H x mom coords)
  rw [highOperator_permute _ _ hmom, map_smul, permute_elementary,
    highOperator_elementary_diagonal] at he
  have he' := congrArg (tensorCoord (fun i => coords (π.symm i))) he
  simp [tensorCoord_elementary, smul_eq_mul] at he'
  exact he'

theorem permute_permute {n s : ℕ} (π σ : Equiv.Perm (Fin s)) (t : Tensor K n s) :
    permute π (permute σ t) = permute (σ.trans π) t := by
  exact PiTensorProduct.reindex_reindex σ π t

/-- Unnormalized orbit symmetrization. Characteristic zero is enough
    for the resulting vector to be nonzero. -/
noncomputable def symmetrizedBasis {n s : ℕ} (coords : Fin s → Fin n) :
    Tensor K n s :=
  ∑ π : Equiv.Perm (Fin s), permute π (elementaryTensor coords)

def permCompositionEquiv {s : ℕ} (π : Equiv.Perm (Fin s)) :
    Equiv.Perm (Equiv.Perm (Fin s)) where
  toFun σ := σ.trans π
  invFun σ := σ.trans π.symm
  left_inv σ := by ext i; simp
  right_inv σ := by ext i; simp

theorem symmetrizedBasis_mem {n s : ℕ} (coords : Fin s → Fin n) :
    symmetrizedBasis (K:=K) coords ∈ symmetricSubspace K n s := by
  rw [mem_symmetricSubspace]
  intro π
  simp only [symmetrizedBasis, map_sum, permute_permute]
  exact Equiv.sum_comp (permCompositionEquiv π)
    (fun σ => permute σ (elementaryTensor coords))

/-- The orbit sum has a nonzero diagonal coefficient (its positive
    integral stabilizer cardinality), so is not the zero tensor. -/
theorem symmetrizedBasis_ne_zero {n s : ℕ} [CharZero K]
    (coords : Fin s → Fin n) :
    symmetrizedBasis (K:=K) coords ≠ 0 := by
  classical
  intro h
  have he := congrArg (tensorCoord (K:=K) coords) h
  simp only [symmetrizedBasis, map_sum, map_zero, permute_elementary,
    tensorCoord_elementary] at he
  let g : Equiv.Perm (Fin s) → ℕ := fun π =>
    if coords = (fun i => coords (π.symm i)) then 1 else 0
  have hg : (∑ π, g π) ≠ 0 := by
    have hle := Finset.single_le_sum (fun π _ => Nat.zero_le (g π))
      (Finset.mem_univ (Equiv.refl (Fin s)))
    have h1 : g (Equiv.refl (Fin s)) = 1 := by simp [g]
    rw [h1] at hle
    omega
  have he' : ((∑ π, g π : ℕ) : K) = 0 := by
    push_cast
    simp only [g,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    exact he
  exact hg (by exact_mod_cast he')

/-- Actual monomial symmetrization is a diagonal eigenvector with the
    finite scalar coefficient above. Thus the displayed diagonal formula
    in the manuscript is a genuine symmetric-power matrix coefficient. -/
theorem symmetricHigh_diagonal_symmetrized {n s D : ℕ}
    (H : ℕ → K) (x : V K n)
    (mom : (Fin s → Fin (s*D+1)) → K)
    (hmom : ∀ π a, mom (indexPerm π a) = mom a)
    (coords : Fin s → Fin n) :
    symmetricHigh (B H (diagonalEnd x)) mom hmom
      ⟨symmetrizedBasis coords,symmetrizedBasis_mem coords⟩ =
      diagonalCoefficient H x mom coords •
      (⟨symmetrizedBasis coords,symmetrizedBasis_mem coords⟩ : symmetricSubspace K n s) := by
  apply Subtype.ext
  change highOperator (B H (diagonalEnd x)) mom (symmetrizedBasis coords) =
    diagonalCoefficient H x mom coords • symmetrizedBasis coords
  simp only [symmetrizedBasis, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro π _
  rw [← highOperator_permute _ _ hmom, highOperator_elementary_diagonal, map_smul]

/-! Link the one-eigenvalue factors in the two-eigenvalue diagonal
    evaluation to the finite polynomial Morris moment expression. -/

section Binomial
variable [CharZero K]

theorem binomEval_zero (A : K) : binomEval A 0 = 1 := by
  simp [binomEval]

theorem binomEval_succ (A : K) (i : ℕ) :
    binomEval A (i+1) = binomEval A i * (A-(i:K))/((i:K)+1) := by
  simp only [binomEval, Finset.prod_range_succ, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ, mul_inv_rev, div_eq_mul_inv]
  ring

/-- Generalized Pascal identity over any characteristic-zero field. -/
theorem binomEval_pascal (A : K) (i : ℕ) :
    binomEval A (i+1) =
      binomEval (A-1) (i+1) + binomEval (A-1) i := by
  induction i with
  | zero =>
    rw [binomEval_succ A 0, binomEval_succ (A-1) 0]
    simp [binomEval_zero]
  | succ i ih =>
    rw [binomEval_succ A (i+1), ih,
      binomEval_succ (A-1) (i+1), binomEval_succ (A-1) i]
    push_cast
    have h1 : ((i:K)+1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero i)
    have h2 : ((i:K)+1+1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (i+1))
    field_simp
    ring

/-- Coefficients of the generalized binomial (1-z)^A, defined by the
    actual finite falling-factorial polynomial already checked. -/
def binomialH (A : K) (i : ℕ) : K := (-1 : K)^i * binomEval A i

/-- Actual reciprocal-series coefficient H(z)/(1-z) for a binomial
    H(z)=(1-z)^A. This is the polynomial identity needed to pass from
    (high-B-expansion) to the two-eigenvalue Morris average. -/
theorem B_binomial_one (A : K) (i : ℕ) :
    B (binomialH A) (1 : K) i = (-1 : K)^i * binomEval (A-1) i := by
  induction i with
  | zero => simp [B_zero, binomialH, binomEval_zero, smul_eq_mul]
  | succ i ih =>
    rw [B_succ, ih, one_mul]
    simp only [smul_eq_mul, mul_one, binomialH, binomEval_pascal A i, pow_succ]
    ring

/-- In an eigenvalue-one diagonal weight, the exact diagonal coefficient
    equals ψ(A−1), not merely a proportional polynomial. -/
theorem diagonalCoefficient_binomial_ones {n s D : ℕ}
    (A : K) (x : V K n)
    (mom : (Fin s → Fin (s*D+1)) → K) (coords : Fin s → Fin n)
    (hx : ∀ i, x (coords i) = 1) :
    diagonalCoefficient (binomialH A) x mom coords =
      (psiPoly s D mom).eval (A-1) := by
  rw [diagonalCoefficient, psiPoly_eval, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [hx, B_binomial_one, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, (mem_multiIndices a).mp ha]
  ring

/-- The actual diagonal matrix with ℓ diagonal entries equal to one,
    and the rest zero. -/
def twoEigenvalue (K : Type*) [Field K] (n ell : ℕ) : V K n :=
  fun i => if i.val < ell then 1 else 0

/-- Two-eigenvalue evaluation for the exact actual symmetric-power
    matrix coefficient on a monomial supported at the eigenvalue one.
    The only analytic source premise is the normalized Morris moment
    formula at nonnegative integral exponents, as in High.lean. -/
theorem diagonalCoefficient_two_eigenvalue_nonzero
    (p q m r ell : ℕ) (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hr : 0 < r) (hrp : r < p)
    (hell : 0 < ell) (hellmax : ell ≤ m*p+r)
    (mom : (Fin (p-r+1) → Fin ((p-r+1)*((m+1)*q)+1)) → K)
    (coords : Fin (p-r+1) → Fin (m*p+r))
    (hcoords : ∀ i, (coords i).val < ell)
    (hMorris : ∀ A : ℕ, (m+1)*q ≤ A →
      (psiPoly (p-r+1) ((m+1)*q) mom).eval (A : K) =
      (-1 : K)^((p-r+1)*((m+1)*q)) * ∏ j ∈ Finset.range (p-r+1),
        risingF (1+(A:K)-((m+1)*q:ℕ)+(j:K)*(q:K)/(p:K)) ((m+1)*q) /
          risingF (1+(j:K)*(q:K)/(p:K)) ((m+1)*q)) :
    diagonalCoefficient (binomialH ((ell:K)*((q:K)/(p:K))))
      (twoEigenvalue K (m*p+r) ell) mom coords ≠ 0 ↔
      1 ≤ ell % p ∧ ell % p ≤ r-1 := by
  rw [diagonalCoefficient_binomial_ones _ _ _ _ (by intro i; simp [twoEigenvalue,hcoords])]
  exact psi_two_eigenvalues_ne_zero_iff p q m r ell hp hq hc hr hrp hell hellmax mom hMorris

/-- Nonvanishing of the image of an actual nonzero monomial symmetric
    tensor at the two-eigenvalue diagonal matrix, precisely at the
    forbidden residual multiplicities 1,...,r−1. -/
theorem symmetricHigh_two_eigenvalue_nonzero
    (p q m r ell : ℕ) (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hr : 0 < r) (hrp : r < p)
    (hell : 0 < ell) (hellmax : ell ≤ m*p+r)
    (mom : (Fin (p-r+1) → Fin ((p-r+1)*((m+1)*q)+1)) → K)
    (hmom : ∀ π a, mom (indexPerm π a) = mom a)
    (coords : Fin (p-r+1) → Fin (m*p+r))
    (hcoords : ∀ i, (coords i).val < ell)
    (hMorris : ∀ A : ℕ, (m+1)*q ≤ A →
      (psiPoly (p-r+1) ((m+1)*q) mom).eval (A : K) =
      (-1 : K)^((p-r+1)*((m+1)*q)) * ∏ j ∈ Finset.range (p-r+1),
        risingF (1+(A:K)-((m+1)*q:ℕ)+(j:K)*(q:K)/(p:K)) ((m+1)*q) /
          risingF (1+(j:K)*(q:K)/(p:K)) ((m+1)*q)) :
    symmetricHigh (B (binomialH ((ell:K)*((q:K)/(p:K))))
        (diagonalEnd (twoEigenvalue K (m*p+r) ell))) mom hmom
      ⟨symmetrizedBasis coords,symmetrizedBasis_mem coords⟩ ≠ 0 ↔
      1 ≤ ell % p ∧ ell % p ≤ r-1 := by
  rw [symmetricHigh_diagonal_symmetrized]
  have hV : (⟨symmetrizedBasis coords,symmetrizedBasis_mem coords⟩ :
      symmetricSubspace K (m*p+r) (p-r+1)) ≠ 0 := by
    intro he
    exact symmetrizedBasis_ne_zero coords (congrArg Subtype.val he)
  rw [smul_ne_zero_iff_left hV]
  exact diagonalCoefficient_two_eigenvalue_nonzero p q m r ell hp hq hc hr hrp
    hell hellmax mom coords hcoords hMorris

end Binomial
end AVCheck.ActualSymmetric


