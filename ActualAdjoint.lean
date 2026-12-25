import AVCheck.ActualJordanRank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Sharp adjoint nilpotence test on actual direct sums of Jordan
blocks, on the traceless endomorphisms as in the known admissible
branch of the manuscript. No `sl₂` decomposition is needed. -/

namespace AVCheck.ActualAdjoint
open scoped BigOperators
open AVCheck.Jordan AVCheck.ActualJordanRank
variable {I : Type*} [Fintype I] [DecidableEq I] (size : I → ℕ)

theorem shift_eq_zero_of_le {n a : ℕ} (h : n≤a) : shift (n:=n) a=0 := by
  ext i j
  have hn : j.val≠i.val+a := by omega
  simp [shift,hn]

theorem blockJordan_pow_zero_iff (a : ℕ) :
    blockJordan size ^ a=0 ↔ ∀ i,size i≤a := by
  rw [blockJordan_pow,← Matrix.blockDiagonal'_zero,Matrix.blockDiagonal'_inj]
  constructor
  · intro h i
    by_contra! hi
    have he := congrArg (fun f : (∀ i, Matrix (Fin (size i)) (Fin (size i)) ℂ) =>
      f i ⟨0,by omega⟩ ⟨a,hi⟩) h
    simp [shift] at he
  · intro h
    funext i
    exact shift_eq_zero_of_le (h i)

def testBlocks (i : I) : Matrix (Fin (size i)) (Fin (size i)) ℂ :=
  if h : 2≤size i then oppositeUnit (by omega) else 0

def testMatrix : Matrix (Index size) (Index size) ℂ := Matrix.blockDiagonal' (testBlocks size)

theorem testBlocks_trace (i : I) : Matrix.trace (testBlocks size i)=0 := by
  unfold testBlocks
  split_ifs with h
  · exact oppositeUnit_trace_zero h
  · simp

theorem testMatrix_trace : Matrix.trace (testMatrix size)=0 := by
  simp [testMatrix, Matrix.trace_blockDiagonal',testBlocks_trace]

theorem ad_blockDiagonal_power
    (A B : ∀ i, Matrix (Fin (size i)) (Fin (size i)) ℂ) (k : ℕ) :
    (adEnd (Matrix.blockDiagonal' A)^k) (Matrix.blockDiagonal' B) =
      Matrix.blockDiagonal' (fun i => (adEnd (A i)^k) (B i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change adEnd (Matrix.blockDiagonal' A)
      ((adEnd (Matrix.blockDiagonal' A)^k) (Matrix.blockDiagonal' B)) = _
    rw [ih,adEnd_apply,← Matrix.blockDiagonal'_mul,← Matrix.blockDiagonal'_mul,
      ← Matrix.blockDiagonal'_sub]
    apply congrArg Matrix.blockDiagonal'
    funext i
    rw [pow_succ']
    rfl

theorem ad_blockJordan_top_nonzero (i : I) (ht : 2≤size i) :
    (adEnd (blockJordan size)^(2*(size i-1))) (testMatrix size) ≠ 0 := by
  intro h
  unfold blockJordan testMatrix at h
  rw [ad_blockDiagonal_power size, ← Matrix.blockDiagonal'_zero,
      Matrix.blockDiagonal'_inj] at h
  have hi := congrFun h i
  simp only [testBlocks,dif_pos ht,Pi.zero_apply] at hi
  exact jordan_ad_top_nonzero ht hi

theorem ad_pow_apply_add (A B : Matrix (Index size) (Index size) ℂ) (a b : ℕ) :
    (adEnd A ^ (a+b)) B = (adEnd A ^ a) ((adEnd A ^ b) B) := by
  rw [pow_add]
  rfl

theorem blockJordan_ad_upper (t : ℕ) (ht : 0<t) (hs : ∀ i,size i≤t)
    (B : Matrix (Index size) (Index size) ℂ) :
    (adEnd (blockJordan size)^(2*t-1)) B=0 :=
  ad_upper_bound _ t ht ((blockJordan_pow_zero_iff size t).mpr hs) B

/-- The exact test on the trace-zero space: for every q≥1, the
2q-th adjoint power vanishes iff every actual Jordan block has size
at most q. This also covers the zero nilpotent (all chains length one). -/
theorem blockJordan_admissible_iff (q : ℕ) (hq : 0<q) :
    (∀ B : Matrix (Index size) (Index size) ℂ, Matrix.trace B=0 →
        (adEnd (blockJordan size)^(2*q)) B=0) ↔ ∀ i,size i≤q := by
  constructor
  · intro h i
    by_contra! hi
    have E := h (testMatrix size) (testMatrix_trace size)
    have ht : 2≤size i := by omega
    have he : 2*(size i-1)=(2*(size i-1)-2*q)+2*q := by omega
    apply ad_blockJordan_top_nonzero size i ht
    rw [he,ad_pow_apply_add size,E,map_zero]
  · intro h B hB
    have E := blockJordan_ad_upper size q hq h B
    rw [show 2*q=1+(2*q-1) by omega, ad_pow_apply_add size,E,map_zero]

section Similarity

variable {D : Type*} [Fintype D] [DecidableEq D]

theorem ad_pow_ringEquiv (e : Matrix (Index size) (Index size) ℂ ≃+* Matrix D D ℂ)
    (A B : Matrix (Index size) (Index size) ℂ) (k : ℕ) :
    e ((adEnd A^k) B) = (adEnd (e A)^k) (e B) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ']
    change e (adEnd A ((adEnd A^k) B)) = adEnd (e A) ((adEnd (e A)^k) (e B))
    rw [adEnd_apply,adEnd_apply,map_sub,map_mul,map_mul,ih]

/-- Any trace-preserving genuine matrix algebra isomorphism
transports the sharp adjoint condition. -/
theorem ad_test_ringEquiv (e : Matrix (Index size) (Index size) ℂ ≃+* Matrix D D ℂ)
    (htrace : ∀ B, Matrix.trace (e B)=Matrix.trace B)
    (A : Matrix (Index size) (Index size) ℂ) (k : ℕ) :
    (∀ B : Matrix D D ℂ,Matrix.trace B=0→(adEnd (e A)^k) B=0) ↔
    (∀ B : Matrix (Index size) (Index size) ℂ,Matrix.trace B=0→(adEnd A^k) B=0) := by
  constructor
  · intro h B hB
    have he := h (e B) (htrace B ▸ hB)
    apply e.injective
    rw [ad_pow_ringEquiv size, map_zero]
    exact he
  · intro h B hB
    obtain ⟨B',rfl⟩ := e.surjective B
    rw [htrace] at hB
    rw [← ad_pow_ringEquiv size,h B' hB,map_zero]

theorem admissible_actual_matrix_iff
    (e : Matrix (Index size) (Index size) ℂ ≃+* Matrix D D ℂ)
    (htrace : ∀ B, Matrix.trace (e B)=Matrix.trace B)
    (A : Matrix D D ℂ) (hJordan : A=e (blockJordan size)) (q : ℕ) (hq : 0<q) :
    (∀ B : Matrix D D ℂ, Matrix.trace B=0→(adEnd A^(2*q)) B=0) ↔
      ∀ i,size i≤q := by
  rw [hJordan,ad_test_ringEquiv size e htrace,blockJordan_admissible_iff size q hq]

end Similarity

section ConcreteSimilarity
variable {D : Type*} [Fintype D] [DecidableEq D]

def unitConjugation (U : (Matrix D D ℂ)ˣ) : Matrix D D ℂ ≃+* Matrix D D ℂ where
  toFun B := (↑U : Matrix D D ℂ)*B*(↑U⁻¹ : Matrix D D ℂ)
  invFun B := (↑U⁻¹ : Matrix D D ℂ)*B*(↑U : Matrix D D ℂ)
  left_inv B := by
    simp only [mul_assoc]
    rw [Units.inv_mul, mul_one,← mul_assoc,Units.inv_mul,one_mul]
  right_inv B := by
    simp only [mul_assoc]
    rw [Units.mul_inv, mul_one,← mul_assoc,Units.mul_inv,one_mul]
  map_mul' A B := by
    simp only [mul_assoc]
    rw [← mul_assoc (↑U⁻¹ : Matrix D D ℂ) (↑U : Matrix D D ℂ),
      Units.inv_mul,one_mul]
  map_add' A B := by simp [mul_add,add_mul]

theorem unitConjugation_trace (U : (Matrix D D ℂ)ˣ) (B : Matrix D D ℂ) :
    Matrix.trace (unitConjugation U B)=Matrix.trace B :=
  Matrix.trace_units_conj U B

theorem reindex_trace (e : Index size ≃ D) (B : Matrix (Index size) (Index size) ℂ) :
    Matrix.trace ((Matrix.reindexAlgEquiv ℂ ℂ e) B)=Matrix.trace B := by
  change (∑ i : D, B (e.symm i) (e.symm i)) = ∑ i, B i i
  exact Equiv.sum_comp e.symm (fun i => B i i)

/-- Actual reindexing followed by a concrete invertible matrix
conjugation; trace preservation is proved rather than assumed. -/
theorem admissible_actual_conjugate_iff (e : Index size ≃ D) (U : (Matrix D D ℂ)ˣ)
    (A : Matrix D D ℂ)
    (hJordan : A=(↑U : Matrix D D ℂ)*(Matrix.reindexAlgEquiv ℂ ℂ e (blockJordan size))*
      (↑U⁻¹ : Matrix D D ℂ)) (q : ℕ) (hq : 0<q) :
    (∀ B : Matrix D D ℂ, Matrix.trace B=0→(adEnd A^(2*q)) B=0) ↔
      ∀ i,size i≤q := by
  let E := (Matrix.reindexAlgEquiv ℂ ℂ e).toRingEquiv.trans (unitConjugation U)
  have ht (B : Matrix (Index size) (Index size) ℂ) : Matrix.trace (E B)=Matrix.trace B := by
    change Matrix.trace (unitConjugation U ((Matrix.reindexAlgEquiv ℂ ℂ e) B))=_
    rw [unitConjugation_trace,reindex_trace]
  exact admissible_actual_matrix_iff size E ht A hJordan q hq

end ConcreteSimilarity
end AVCheck.ActualAdjoint
