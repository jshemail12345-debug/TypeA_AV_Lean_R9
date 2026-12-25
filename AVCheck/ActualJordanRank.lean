import AVCheck.Jordan
import AVCheck.Geometry
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Data.Fintype.Sigma

namespace AVCheck.ActualJordanRank
open scoped BigOperators
open AVCheck.Jordan
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (size : I → ℕ)

abbrev Index := Σ i, Fin (size i)
abbrev Surviving (a : ℕ) := Σ i, Fin (size i-a)

/-- Actual nilpotent matrix in a Jordan basis, on a disjoint union of
the (possibly different length) Jordan chains. -/
def blockJordan : Matrix (Index size) (Index size) ℂ :=
  Matrix.blockDiagonal' fun i => jordan (n:=size i)

/-- Matrix powers shift by a steps within the individual chain. -/
theorem blockJordan_pow (a : ℕ) :
    blockJordan size ^ a = Matrix.blockDiagonal' (fun i => shift (n:=size i) a) := by
  unfold blockJordan
  rw [←Matrix.blockDiagonal'_pow]
  apply congrArg Matrix.blockDiagonal'
  funext i
  exact jordan_pow a

def liveEmbed (a : ℕ) (x : Surviving size a) : Index size :=
  ⟨x.1, ⟨x.2.val, by have := x.2.isLt; omega⟩⟩

def tailEmbed (a : ℕ) (x : Surviving size a) : Index size :=
  ⟨x.1, ⟨x.2.val+a, by have := x.2.isLt; omega⟩⟩

theorem liveEmbed_injective (a : ℕ) : Function.Injective (liveEmbed size a) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have e : i=j := congrArg Sigma.fst h
  subst j
  congr
  apply Fin.ext
  exact congrArg (fun z : Index size => z.2.val) h

theorem tailEmbed_injective (a : ℕ) : Function.Injective (tailEmbed size a) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have e : i=j := congrArg Sigma.fst h
  subst j
  congr
  apply Fin.ext
  have E := congrArg (fun z : Index size => z.2.val) h
  change x.val+a=y.val+a at E
  omega

/-- The coordinate of the actual matrix power at a surviving row is
the corresponding input coordinate a places farther along the block;
every other row is zero. -/
theorem blockJordan_mulVec (a : ℕ) (v : Index size → ℂ) (i : I) (j : Fin (size i)) :
    (blockJordan size ^ a).mulVec v ⟨i,j⟩ =
      if h : j.val+a<size i then v ⟨i,⟨j.val+a,h⟩⟩ else 0 := by
  rw [blockJordan_pow]
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · by_cases h : j.val+a<size i
    · rw [dif_pos h]
      rw [Finset.sum_eq_single (⟨j.val+a,h⟩ : Fin (size i))]
      · simp [shift]
      · intro b hb ne
        have N : b.val≠j.val+a := fun e => ne (Fin.ext e)
        simp [shift,N]
      · simp
    · rw [dif_neg h]
      apply Finset.sum_eq_zero
      intro b hb
      have N : b.val≠j.val+a := by omega
      simp [shift,N]
  · intro k hk ne
    apply Finset.sum_eq_zero
    intro b hb
    change Matrix.blockDiagonal' (fun i=>shift (n:=size i) a) ⟨i,j⟩ ⟨k,b⟩ * v ⟨k,b⟩ = 0
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm ne),zero_mul]
  · simp

/-- Extension by zero onto the surviving actual rows. -/
def extendLive (a : ℕ) : (Surviving size a → ℂ) →ₗ[ℂ] (Index size → ℂ) where
  toFun v x := if h : x.2.val<size x.1-a then v ⟨x.1,⟨x.2.val,h⟩⟩ else 0
  map_add' u v := by funext x; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := by funext x; simp only [Pi.smul_apply]; split_ifs <;> simp

theorem extendLive_apply_live (a : ℕ) (v : Surviving size a → ℂ) (x : Surviving size a) :
    extendLive size a v (liveEmbed size a x) = v x := by
  rcases x with ⟨i,j⟩
  simp [extendLive,liveEmbed,j.isLt]

theorem extendLive_injective (a : ℕ) : Function.Injective (extendLive size a) := by
  intro v w h
  funext x
  have H := congrFun h (liveEmbed size a x)
  simpa only [extendLive_apply_live] using H

theorem range_blockJordan_eq (a : ℕ) :
    LinearMap.range (blockJordan size ^ a).mulVecLin = LinearMap.range (extendLive size a) := by
  ext y
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨fun x=>v (tailEmbed size a x),?_⟩
    funext x
    rcases x with ⟨i,j⟩
    change extendLive size a _ ⟨i,j⟩ = (blockJordan size ^ a).mulVec v ⟨i,j⟩
    rw [blockJordan_mulVec]
    have E : j.val < size i-a ↔ j.val+a<size i := by omega
    by_cases h : j.val+a<size i
    · simp [extendLive,tailEmbed,h,E.mpr h]
    · have N : ¬j.val<size i-a := by omega
      simp [extendLive,h,N]
  · rintro ⟨v,rfl⟩
    let w : Index size → ℂ := fun x=> if h : a≤x.2.val then
      v ⟨x.1,⟨x.2.val-a,by have := x.2.isLt; omega⟩⟩ else 0
    refine ⟨w,?_⟩
    funext x
    rcases x with ⟨i,j⟩
    change (blockJordan size ^ a).mulVec w ⟨i,j⟩=extendLive size a v ⟨i,j⟩
    rw [blockJordan_mulVec]
    have E : j.val < size i-a ↔ j.val+a<size i := by omega
    by_cases h : j.val+a<size i
    · simp [extendLive,w,h,E.mpr h]
    · have N : ¬j.val<size i-a := by omega
      simp [extendLive,h,N]

/-- The rank of the a-th power in the actual Jordan basis is exactly
the sum of the chain excesses; no rank-to-partition assumption. -/
theorem rank_blockJordan_pow (a : ℕ) :
    Module.finrank ℂ (LinearMap.range (blockJordan size ^ a).mulVecLin) =
      ∑ i, (size i-a) := by
  rw [range_blockJordan_eq]
  rw [←(LinearEquiv.ofInjective (extendLive size a) (extendLive_injective size a)).finrank_eq]
  rw [Module.finrank_pi, Fintype.card_sigma]
  simp

theorem mulVecLin_pow {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (a : ℕ) :
    (A^a).mulVecLin = A.mulVecLin ^ a := by
  induction a with
  | zero => rw [pow_zero,pow_zero,Matrix.mulVecLin_one]; rfl
  | succ a ih =>
    rw [pow_succ,pow_succ,Matrix.mulVecLin_mul,ih]; rfl

/-- The actual rank is invariant under the Jordan basis equivalence. -/
theorem finrank_range_conj {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (e : V ≃ₗ[ℂ] W) (A : Module.End ℂ V) :
    Module.finrank ℂ (LinearMap.range (e.conjRingEquiv A)) =
    Module.finrank ℂ (LinearMap.range A) := by
  change Module.finrank ℂ (LinearMap.range ((e.toLinearMap.comp A).comp e.symm.toLinearMap))=_
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),LinearMap.range_comp]
  exact LinearEquiv.finrank_map_eq e _

theorem rank_power_in_jordan_basis {V : Type*} [AddCommGroup V] [Module ℂ V]
    (N : Module.End ℂ V) (e : (Index size → ℂ) ≃ₗ[ℂ] V)
    (h : N=e.conjRingEquiv (blockJordan size).mulVecLin) (a : ℕ) :
    Module.finrank ℂ (LinearMap.range (N^a)) = ∑ i, (size i-a) := by
  rw [h,←map_pow,finrank_range_conj,←mulVecLin_pow,rank_blockJordan_pow]

open AVCheck.Geometry
/-- If the standard Jordan-basis identification is supplied for an
actual nilpotent N with a list of Jordan row lengths, then the integer
rank quantity used in the manuscript is the actual linear rank. -/
theorem rankAt_actual (rows : List ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (N : Module.End ℂ V) (e : (Index rows.get → ℂ) ≃ₗ[ℂ] V)
    (h : N=e.conjRingEquiv (blockJordan rows.get).mulVecLin) (a : ℕ) :
    Module.finrank ℂ (LinearMap.range (N^a)) = rankAt rows a := by
  rw [rank_power_in_jordan_basis rows.get N e h a]
  unfold rankAt
  conv_rhs => rw [←List.ofFn_get rows,List.map_ofFn,List.sum_ofFn]
  rfl

end AVCheck.ActualJordanRank
