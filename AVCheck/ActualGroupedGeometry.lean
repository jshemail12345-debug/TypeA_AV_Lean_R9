import AVCheck.ActualDegeneration
import AVCheck.CommonLocus

/-!
# Grouping of the actual Jordan-degeneration matrices

The row-first matrix model used for the companion curve is reindexed to
the eigenvalue-first block model. The weighted trace condition of the
manuscript is exactly the trace-zero condition at coalescence; no
separate trace hypothesis on the limiting matrix is needed.
-/

open scoped BigOperators

namespace AVCheck.ActualGroupedGeometry
open AVCheck.ActualDegeneration

section Grouping
variable {K ρ ι : Type*} [Field K] [Fintype ρ] [Fintype ι]
    [DecidableEq ρ] [DecidableEq ι]
set_option linter.unusedSectionVars false

abbrev RowIndex (m : ρ→ι→Nat) := Σ r, Fin (rowTotal m r)
abbrev EigenIndex (m : ρ→ι→Nat) := Σ i, Σ r, Fin (m r i)

/-- Reorder first by the distinct-eigenvalue label i, then by row r,
preserving the coordinate along each Jordan chain. -/
noncomputable def rowToEigen (m : ρ→ι→Nat) : RowIndex m ≃ EigenIndex m where
  toFun x :=
    let y := (factorIndexEquiv (m x.1)).symm x.2
    ⟨y.1, ⟨x.1,y.2⟩⟩
  invFun y := ⟨y.2.1,factorIndexEquiv (m y.2.1) ⟨y.1,y.2.2⟩⟩
  left_inv := by
    rintro ⟨r,a⟩
    simp
  right_inv := by
    rintro ⟨i,r,a⟩
    change (fun y : (Σ j, Fin (m r j)) => (⟨y.1, ⟨r,y.2⟩⟩ : EigenIndex m))
      ((factorIndexEquiv (m r)).symm ((factorIndexEquiv (m r)) ⟨i,a⟩)) = ⟨i,r,a⟩
    rw [Equiv.symm_apply_apply]

theorem rowToEigen_symm_apply (m : ρ→ι→Nat) (i : ι) (r : ρ) (a : Fin (m r i)) :
    (rowToEigen m).symm ⟨i,r,a⟩=⟨r,factorIndexEquiv (m r) ⟨i,a⟩⟩ := rfl

/-- Same Jordan data as indexedJordan, but in the usual primary-block
ordering, with one outer block for each distinct eigenvalue. -/
noncomputable def eigenGroupedJordan (t : ι→K) (m : ρ→ι→Nat) :
    Matrix (EigenIndex m) (EigenIndex m) K :=
  Matrix.blockDiagonal' (fun i => Matrix.blockDiagonal' (fun r => jordanBlock (m r i) (t i)))

theorem indexedJordan_reindex_eigen (t : ι→K) (m : ρ→ι→Nat) :
    Matrix.reindex (rowToEigen m) (rowToEigen m) (indexedJordan t m) =
      eigenGroupedJordan t m := by
  ext x y
  rcases x with ⟨i,r,a⟩
  rcases y with ⟨j,s,b⟩
  change indexedJordan t m ((rowToEigen m).symm ⟨i,r,a⟩)
    ((rowToEigen m).symm ⟨j,s,b⟩) =
      eigenGroupedJordan t m ⟨i,r,a⟩ ⟨j,s,b⟩
  rw [rowToEigen_symm_apply,rowToEigen_symm_apply]
  unfold indexedJordan eigenGroupedJordan
  by_cases h : r=s
  · subst s
    rw [Matrix.blockDiagonal'_apply_eq]
    by_cases h' : i=j
    · subst j
      rw [separatedJordan_same_block t (m r) (factorIndexEquiv (m r)) i a b, Matrix.blockDiagonal'_apply_eq,
        Matrix.blockDiagonal'_apply_eq]
    · rw [separatedJordan_other_block t (m r) (factorIndexEquiv (m r)) a b h',Matrix.blockDiagonal'_apply_ne _ _ _ h']
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
    by_cases h' : i=j
    · subst j
      rw [Matrix.blockDiagonal'_apply_eq,Matrix.blockDiagonal'_apply_ne _ _ _ h]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h']

theorem jordanBlock_trace (n : Nat) (u : K) :
    Matrix.trace (jordanBlock n u) = (n : K)*u := by
  have hz : Matrix.trace (lowerShift (K:=K) n)=0 := by
    unfold Matrix.trace Matrix.diag
    apply Finset.sum_eq_zero
    intro i hi
    have h : i.val≠i.val+1 := by omega
    simp [lowerShift,h]
  rw [jordanBlock,Matrix.trace_add,hz,Matrix.trace_smul,Matrix.trace_one,
    Fintype.card_fin,smul_eq_mul,add_zero,mul_comm]

theorem trace_reindex_equiv {a b : Type*} [Fintype a] [Fintype b]
    (e : a ≃ b) (A : Matrix a a K) :
    Matrix.trace (Matrix.reindex e e A)=Matrix.trace A := by
  unfold Matrix.trace Matrix.diag
  change (∑ i, A (e.symm i) (e.symm i))=∑ i,A i i
  exact e.symm.sum_comp (fun i => A i i)

theorem eigenGroupedJordan_trace (t : ι→K) (m : ρ→ι→Nat) :
    Matrix.trace (eigenGroupedJordan t m)=∑ i, ((∑ r,m r i : Nat):K)*t i := by
  rw [eigenGroupedJordan,Matrix.trace_blockDiagonal']
  apply Finset.sum_congr rfl
  intro i hi
  rw [Matrix.trace_blockDiagonal']
  simp only [jordanBlock_trace, Nat.cast_sum,Finset.sum_mul]

theorem indexedJordan_trace (t : ι→K) (m : ρ→ι→Nat) :
    Matrix.trace (indexedJordan t m)=∑ i, ((∑ r,m r i : Nat):K)*t i := by
  rw [←trace_reindex_equiv (rowToEigen m) (indexedJordan t m),
    indexedJordan_reindex_eigen,eigenGroupedJordan_trace]

theorem companion_purePower_trace (n : Nat) (u : K) :
    Matrix.trace (companion n ((Polynomial.X-Polynomial.C u)^n))=(n : K)*u := by
  cases n with
  | zero => simp [Matrix.trace_fin_zero]
  | succ n =>
    obtain ⟨B,hB,h⟩ := companion_purePower_similar_to_jordan n u
    rw [trace_eq_of_intertwines _ _ _ hB h,jordanBlock_trace]

theorem coalescedCompanion_trace (m : ρ→ι→Nat) (v : ρ→K) :
    Matrix.trace (Matrix.blockDiagonal' (fun r =>
      companion (rowTotal m r) ((Polynomial.X-Polynomial.C (v r))^(rowTotal m r)))) =
      ∑ r,(rowTotal m r : K)*v r := by
  rw [Matrix.trace_blockDiagonal']
  simp only [companion_purePower_trace]

/-- Under the collision assignments of the manuscript the trace at
the limiting point is exactly the weighted sum of limiting eigenvalues
with the full multiplicities, expressed in the original labels. -/
theorem indexedCurve_zero_trace_weighted (u c : ι→K) (m : ρ→ι→Nat) (v : ρ→K)
    (h : ∀ r i, 0<m r i → u i=v r) :
    Matrix.trace (familyAt (indexedRowCurve u c m) 0)=
      ∑ i, ((∑ r,m r i : Nat):K)*u i := by
  rw [indexedCurve_zero_coalesced u c m v h,coalescedCompanion_trace]
  simp only [rowTotal,Nat.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro r hr
  by_cases H : m r i=0
  · simp [H]
  · rw [h r i (Nat.pos_of_ne_zero H)]

/-- Weighted eigenvalue trace-zero condition from the original decomposition
class gives the actual trace-zero coalescence theorem, with no separate
hypothesis about the matrix trace at the limiting parameter. -/
theorem weighted_traceZero_coalescence_closure [Infinite K] [CharZero K]
    (u c : ι→K) (m : ρ→ι→Nat) [Nonempty (RowIndex m)] (v : ρ→K)
    (hc : Function.Injective c) (h : ∀ r i, 0<m r i→u i=v r)
    (ht : ∑ i, ((∑ r,m r i : Nat):K)*u i=0) :
    Matrix.blockDiagonal' (fun r =>
      companion (rowTotal m r) ((Polynomial.X-Polynomial.C (v r))^(rowTotal m r))) ∈
      polynomialClosure (indexedTraceZeroSeparatedClass m) := by
  apply indexedCurve_traceZero_coalescence_closure u c m v hc h
  rw [indexedCurve_zero_trace_weighted u c m v h,ht]

end Grouping

/-! Polynomial maps between actual matrix affine spaces commute with
taking the polynomial closure in the needed inclusion direction. -/
section PolynomialMaps
variable {K a b : Type*} [Field K]

noncomputable def matrixEvalHom (A : Matrix a a K) :
    MvPolynomial (a×a) K →+* K :=
  MvPolynomial.eval₂Hom (RingHom.id K) (fun ij => A ij.1 ij.2)

theorem matrixEvalHom_apply (A : Matrix a a K) (p : MvPolynomial (a×a) K) :
    matrixEvalHom A p=matrixEval A p := rfl

noncomputable def evalPolyMatrix
    (F : Matrix b b (MvPolynomial (a×a) K)) (A : Matrix a a K) : Matrix b b K :=
  F.map (matrixEvalHom A)

noncomputable def mapPullback
    (F : Matrix b b (MvPolynomial (a×a) K)) (p : MvPolynomial (b×b) K) :
    MvPolynomial (a×a) K :=
  MvPolynomial.eval₂ MvPolynomial.C (fun ij => F ij.1 ij.2) p

theorem polynomialMap_pullback (F : Matrix b b (MvPolynomial (a×a) K))
    (p : MvPolynomial (b×b) K) (A : Matrix a a K) :
    matrixEval (evalPolyMatrix F A) p=matrixEval A (mapPullback F p) := by
  have he := MvPolynomial.eval₂_comp_left (matrixEvalHom A)
    MvPolynomial.C (fun (ij : b×b) => F ij.1 ij.2) p
  have H : (matrixEvalHom A).comp MvPolynomial.C=RingHom.id K := by
    ext x
    simp [matrixEvalHom]
  rw [H] at he
  exact he.symm

theorem polynomialClosure_map (F : Matrix b b (MvPolynomial (a×a) K))
    (S : Set (Matrix a a K)) (T : Set (Matrix b b K))
    (hf : ∀ A∈S,evalPolyMatrix F A∈T) (A : Matrix a a K) (hA : A∈polynomialClosure S) :
    evalPolyMatrix F A∈polynomialClosure T := by
  intro p hp
  rw [polynomialMap_pullback]
  apply hA
  intro B hB
  rw [←polynomialMap_pullback]
  exact hp _ (hf B hB)

theorem polynomialClosure_mono (S T : Set (Matrix a a K)) (h : S⊆T) :
    polynomialClosure S⊆polynomialClosure T := by
  intro A hA p hp
  exact hA p (fun B hB => hp B (h hB))

theorem polynomialClosure_idem (S : Set (Matrix a a K)) :
    polynomialClosure (polynomialClosure S)=polynomialClosure S := by
  apply le_antisymm
  · intro A hA p hp
    exact hA p (fun B hB => hB p hp)
  · exact subset_polynomialClosure (polynomialClosure S)

noncomputable def genericMatrix (K a : Type*) [Field K] :
    Matrix a a (MvPolynomial (a×a) K) :=
  fun i j => MvPolynomial.X (i,j)

theorem evalPolyMatrix_generic (A : Matrix a a K) :
    evalPolyMatrix (genericMatrix K a) A=A := by
  ext i j
  simp [evalPolyMatrix,genericMatrix,matrixEvalHom]

theorem evalPolyMatrix_constant (B : Matrix b b K) (A : Matrix a a K) :
    evalPolyMatrix (B.map (MvPolynomial.C : K→+*MvPolynomial (a×a) K)) A=B := by
  ext i j
  simp [evalPolyMatrix,matrixEvalHom]

end PolynomialMaps

section Conjugation
variable {K a : Type*} [Field K] [Fintype a] [DecidableEq a]

def matrixOrbit (J : Matrix a a K) : Set (Matrix a a K) :=
  {A | ∃ B : Matrix a a K, IsUnit B ∧ A*B=B*J}

theorem matrixOrbit_self (J : Matrix a a K) : J∈matrixOrbit J :=
  ⟨1,isUnit_one,by simp⟩

/-- Conjugation written with an actual unit, not merely a matrix with
an abstract invertibility predicate. -/
def conjMatrix (U : (Matrix a a K)ˣ) (A : Matrix a a K) : Matrix a a K :=
  (↑(U⁻¹) : Matrix a a K)*A*(↑U : Matrix a a K)

noncomputable def conjugationEntries (U : (Matrix a a K)ˣ) :
    Matrix a a (MvPolynomial (a×a) K) :=
  (↑(U⁻¹) : Matrix a a K).map MvPolynomial.C * genericMatrix K a *
    (↑U : Matrix a a K).map MvPolynomial.C

theorem evalPolyMatrix_conjugation (U : (Matrix a a K)ˣ) (A : Matrix a a K) :
    evalPolyMatrix (conjugationEntries U) A = conjMatrix U A := by
  unfold conjugationEntries conjMatrix evalPolyMatrix
  rw [Matrix.map_mul, Matrix.map_mul]
  change evalPolyMatrix _ A * evalPolyMatrix _ A * evalPolyMatrix _ A=_
  rw [evalPolyMatrix_generic,evalPolyMatrix_constant,evalPolyMatrix_constant]

theorem polynomialClosure_conjugation (U : (Matrix a a K)ˣ)
    (S : Set (Matrix a a K))
    (hS : ∀ A∈S,conjMatrix U A∈S)
    (A : Matrix a a K) (hA : A∈polynomialClosure S) :
    conjMatrix U A∈polynomialClosure S := by
  rw [←evalPolyMatrix_conjugation]
  apply polynomialClosure_map _ _ _ _ A hA
  intro B hB
  rw [evalPolyMatrix_conjugation]
  exact hS B hB

theorem conjMatrix_mem_orbit (U : (Matrix a a K)ˣ) {A J : Matrix a a K}
    (hA : A∈matrixOrbit J) : conjMatrix U A∈matrixOrbit J := by
  obtain ⟨B,hB,h⟩ := hA
  have hv : (↑U : Matrix a a K)*(↑(U⁻¹) : Matrix a a K)=1 := U.val_inv
  refine ⟨(↑(U⁻¹) : Matrix a a K)*B, (U⁻¹).isUnit.mul hB, ?_⟩
  unfold conjMatrix
  calc
    _ = (↑(U⁻¹) : Matrix a a K)*A*(((↑U : Matrix a a K)*(↑(U⁻¹) : Matrix a a K))*B) := by
      simp only [mul_assoc]
    _ = (↑(U⁻¹) : Matrix a a K)*A*B := by rw [hv,one_mul]
    _ = _ := by rw [mul_assoc,h,←mul_assoc]

theorem conjMatrix_trace (U : (Matrix a a K)ˣ) (A : Matrix a a K) :
    Matrix.trace (conjMatrix U A)=Matrix.trace A := by
  unfold conjMatrix
  simpa only [inv_inv] using Matrix.trace_units_conj U⁻¹ A

theorem conjMatrix_of_intertwining (U : (Matrix a a K)ˣ) (A J : Matrix a a K)
    (h : A*(↑U : Matrix a a K)=(↑U : Matrix a a K)*J) :
    conjMatrix U A=J := by
  have he : (↑(U⁻¹) : Matrix a a K)*(↑U : Matrix a a K)=1 := U.inv_val
  unfold conjMatrix
  rw [mul_assoc,h,←mul_assoc,he,one_mul]

end Conjugation

section CoalescedJordan
variable {K ρ ι : Type*} [Field K] [Fintype ρ] [Fintype ι]
    [DecidableEq ρ] [DecidableEq ι]
set_option linter.unusedSectionVars false

/-- The indexed trace-zero class is invariant under actual matrix
conjugation, by composing the explicit intertwining matrix. -/
theorem indexedTraceZeroSeparated_conj (m : ρ→ι→Nat)
    (U : (Matrix (RowIndex m) (RowIndex m) K)ˣ)
    (A : Matrix (RowIndex m) (RowIndex m) K) (hA : A∈indexedTraceZeroSeparatedClass m) :
    conjMatrix U A∈indexedTraceZeroSeparatedClass m := by
  rcases hA with ⟨ht,t,htinj,hJ⟩
  refine ⟨by rw [conjMatrix_trace,ht],t,htinj,?_⟩
  exact conjMatrix_mem_orbit U hJ

noncomputable def coalescedJordan (m : ρ→ι→Nat) (v : ρ→K) :
    Matrix (RowIndex m) (RowIndex m) K :=
  Matrix.blockDiagonal' (fun r => jordanBlock (rowTotal m r) (v r))

noncomputable def coalescedCompanion (m : ρ→ι→Nat) (v : ρ→K) :
    Matrix (RowIndex m) (RowIndex m) K :=
  Matrix.blockDiagonal' (fun r =>
    companion (rowTotal m r) ((Polynomial.X-Polynomial.C (v r))^(rowTotal m r)))

noncomputable def coalescedBasis (m : ρ→ι→Nat) (v : ρ→K) :
    Matrix (RowIndex m) (RowIndex m) K :=
  Matrix.blockDiagonal' (fun r => shiftedBasis (rowTotal m r) (v r))

/-- Direct sum of actual invertible matrices is invertible. -/
theorem blockDiagonal_isUnit {d : ρ→Nat}
    (B : ∀ r, Matrix (Fin (d r)) (Fin (d r)) K) (hB : ∀ r,IsUnit (B r)) :
    IsUnit (Matrix.blockDiagonal' B) := by
  classical
  choose U hU using hB
  let W : (∀ r, Matrix (Fin (d r)) (Fin (d r)) K)ˣ :=
    ⟨fun r => ↑(U r), fun r => ↑((U r)⁻¹), by
      funext r
      exact (U r).val_inv, by
      funext r
      exact (U r).inv_val⟩
  have hW : IsUnit B := ⟨W,funext hU⟩
  exact hW.map (Matrix.blockDiagonal'RingHom (fun r => Fin (d r)) K)

theorem coalescedBasis_isUnit (m : ρ→ι→Nat) (v : ρ→K) : IsUnit (coalescedBasis m v) :=
  blockDiagonal_isUnit _ (fun r => shiftedBasis_isUnit (rowTotal m r) (v r))

theorem companion_purePower_intertwines_allSizes (n : Nat) (u : K) :
    companion n ((Polynomial.X-Polynomial.C u)^n)*shiftedBasis n u=
      shiftedBasis n u*jordanBlock n u := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ n => exact companion_purePower_intertwines n u

theorem coalesced_intertwines (m : ρ→ι→Nat) (v : ρ→K) :
    coalescedCompanion m v*coalescedBasis m v=coalescedBasis m v*coalescedJordan m v := by
  rw [coalescedCompanion,coalescedBasis,coalescedJordan,
    ←Matrix.blockDiagonal'_mul,←Matrix.blockDiagonal'_mul]
  apply congrArg Matrix.blockDiagonal'
  funext r
  exact companion_purePower_intertwines_allSizes (rowTotal m r) (v r)

/-- The actual coalesced *Jordan matrix* lies in the polynomial closure
of the trace-zero separated decomposition class, not merely its
companion-matrix model. -/
theorem weighted_coalescedJordan_closure [Infinite K] [CharZero K]
    (u c : ι→K) (m : ρ→ι→Nat) [Nonempty (RowIndex m)] (v : ρ→K)
    (hc : Function.Injective c) (h : ∀ r i,0<m r i→u i=v r)
    (ht : ∑ i, ((∑ r,m r i : Nat):K)*u i=0) :
    coalescedJordan m v∈polynomialClosure (indexedTraceZeroSeparatedClass m) := by
  obtain ⟨U,hU⟩ := coalescedBasis_isUnit m v
  have H := weighted_traceZero_coalescence_closure u c m v hc h ht
  change coalescedCompanion m v∈polynomialClosure (indexedTraceZeroSeparatedClass m) at H
  have HC := polynomialClosure_conjugation U _ (indexedTraceZeroSeparated_conj m U) _ H
  have hAB := coalesced_intertwines m v
  rw [←hU] at hAB
  rw [conjMatrix_of_intertwining U _ _ hAB] at HC
  exact HC

end CoalescedJordan

/-! Polynomial insertion of individual matrices proves a finite
block-product closure lemma without importing an algebraic-geometric
product-closure theorem. -/
section ProductClosure
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
set_option linter.unusedSectionVars false

noncomputable def blockInsertEntries (d : I→Nat)
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (i : I) :
    Matrix (Σ j,Fin (d j)) (Σ j,Fin (d j)) (MvPolynomial (Fin (d i)×Fin (d i)) K) :=
  Matrix.blockDiagonal' (Function.update
    (fun j => (A j).map MvPolynomial.C) i (genericMatrix K (Fin (d i))))

theorem evalPolyMatrix_blockInsert (d : I→Nat)
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (i : I)
    (B : Matrix (Fin (d i)) (Fin (d i)) K) :
    evalPolyMatrix (blockInsertEntries d A i) B =
      Matrix.blockDiagonal' (Function.update A i B) := by
  ext x y
  rcases x with ⟨r,a⟩
  rcases y with ⟨s,b⟩
  simp only [evalPolyMatrix,blockInsertEntries,Matrix.map_apply]
  by_cases h : r=s
  · subst s
    rw [Matrix.blockDiagonal'_apply_eq,Matrix.blockDiagonal'_apply_eq]
    by_cases hr : r=i
    · subst r
      simp [Function.update_self,genericMatrix,matrixEvalHom]
    · simp [Function.update_of_ne hr,matrixEvalHom]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h,Matrix.blockDiagonal'_apply_ne _ _ _ h,map_zero]

def blockProductSet (d : I→Nat)
    (S : ∀ i, Set (Matrix (Fin (d i)) (Fin (d i)) K)) :
    Set (Matrix (Σ i,Fin (d i)) (Σ i,Fin (d i)) K) :=
  {M | ∃ B : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K,
    (∀ i,B i∈S i) ∧ M=Matrix.blockDiagonal' B}

/-- Finite products of component closures embed into the closure of
their block-diagonal product. Proof: fix all components except one,
pull back the vanishing polynomial under block insertion, and proceed
through the finite index set. -/
theorem blockDiagonal_closure_of_each (d : I→Nat)
    (S : ∀ i, Set (Matrix (Fin (d i)) (Fin (d i)) K))
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K)
    (hA : ∀ i,A i∈polynomialClosure (S i)) :
    Matrix.blockDiagonal' A∈polynomialClosure (blockProductSet d S) := by
  intro p hp
  have H : ∀ T : Finset I, ∀ B : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K,
      (∀ i∈T,B i∈polynomialClosure (S i)) →
      (∀ i,i∉T→B i∈S i) → matrixEval (Matrix.blockDiagonal' B) p=0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro B hcl hs
      exact hp _ ⟨B,fun i => hs i (by simp),rfl⟩
    | @insert i T hi ih =>
      intro B hcl hs
      have hBi := hcl i (Finset.mem_insert_self _ _)
      have hPull : ∀ C∈S i, matrixEval C (mapPullback (blockInsertEntries d B i) p)=0 := by
        intro C hc
        rw [←polynomialMap_pullback,evalPolyMatrix_blockInsert]
        apply ih
        · intro j hj
          have hji : j≠i := by
            intro hh
            subst j
            exact hi hj
          rw [Function.update_of_ne hji]
          exact hcl j (Finset.mem_insert_of_mem hj)
        · intro j hj
          by_cases hji : j=i
          · subst j
            simpa using hc
          · rw [Function.update_of_ne hji]
            exact hs j (by simp [hji,hj])
      have h := hBi _ hPull
      rw [←polynomialMap_pullback,evalPolyMatrix_blockInsert,Function.update_eq_self] at h
      exact h
  exact H Finset.univ A (fun i hi => hA i) (fun i hi => False.elim (hi (Finset.mem_univ i)))

theorem blockProduct_orbit_subset (d : I→Nat)
    (J : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) :
    blockProductSet d (fun i => matrixOrbit (J i)) ⊆
      matrixOrbit (Matrix.blockDiagonal' J) := by
  rintro A ⟨B,hB,rfl⟩
  choose U hU hi using hB
  refine ⟨Matrix.blockDiagonal' U,blockDiagonal_isUnit U hU,?_⟩
  rw [←Matrix.blockDiagonal'_mul,←Matrix.blockDiagonal'_mul]
  apply congrArg Matrix.blockDiagonal'
  funext i
  exact hi i

theorem blockDiagonal_orbit_closure_of_each (d : I→Nat)
    (A J : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K)
    (hA : ∀ i,A i∈polynomialClosure (matrixOrbit (J i))) :
    Matrix.blockDiagonal' A∈polynomialClosure (matrixOrbit (Matrix.blockDiagonal' J)) :=
  polynomialClosure_mono _ _ (blockProduct_orbit_subset d J)
    (blockDiagonal_closure_of_each d _ A hA)

end ProductClosure

section ClosureTransitivity
variable {K a : Type*} [Field K] [Fintype a] [DecidableEq a]

theorem conjMatrix_inverse_apply (U : (Matrix a a K)ˣ) (A : Matrix a a K) :
    conjMatrix U⁻¹ (conjMatrix U A)=A := by
  unfold conjMatrix
  simp only [inv_inv]
  have he : (↑U : Matrix a a K)*(↑(U⁻¹) : Matrix a a K)=1 := U.val_inv
  calc
    _ = ((↑U : Matrix a a K)*(↑(U⁻¹) : Matrix a a K))*A*
        ((↑U : Matrix a a K)*(↑(U⁻¹) : Matrix a a K)) := by
      simp only [mul_assoc]
    _ = A := by rw [he,one_mul,mul_one]

/-- If a conjugation-invariant class contains J in its polynomial
closure then the complete nilpotent (or arbitrary matrix) orbit
closure of J is contained in it. -/
theorem orbitClosure_subset_invariant_closure
    (S : Set (Matrix a a K)) (hS : ∀ U : (Matrix a a K)ˣ,
      ∀ A∈S,conjMatrix U A∈S) (J : Matrix a a K) (hJ : J∈polynomialClosure S) :
    polynomialClosure (matrixOrbit J)⊆polynomialClosure S := by
  have hOrb : matrixOrbit J⊆polynomialClosure S := by
    intro A hA
    obtain ⟨B,hB,h⟩ := hA
    obtain ⟨U,rfl⟩ := hB
    have hJ' := conjMatrix_of_intertwining U A J h
    have H := polynomialClosure_conjugation U⁻¹ S (hS U⁻¹) J hJ
    rw [←hJ',conjMatrix_inverse_apply] at H
    exact H
  have H := polynomialClosure_mono _ _ hOrb
  rwa [polynomialClosure_idem] at H

end ClosureTransitivity

/-! Actual Jordan matrices of finite list partitions. The standard
nilpotent dominance theorem is deliberately a proof argument in the
following matrix-valued statement, not an axiom or a hidden assertion
about the entire decomposition class. -/
section PartitionModels
open AVCheck.Geometry
variable {K : Type*} [Field K]

abbrev PartitionIndex (rows : List Nat) := Σ i : Fin rows.length, Fin (rows.get i)

theorem partitionIndex_card (rows : List Nat) :
    Fintype.card (PartitionIndex rows)=rows.sum := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [←List.sum_ofFn,List.ofFn_get]

noncomputable def partitionIndexEquiv (rows : List Nat) (n : Nat) (h : rows.sum=n) :
    PartitionIndex rows≃Fin n :=
  Fintype.equivFinOfCardEq ((partitionIndex_card rows).trans h)

noncomputable def partitionJordanOn (rows : List Nat) (n : Nat) (h : rows.sum=n)
    (u : K) : Matrix (Fin n) (Fin n) K :=
  Matrix.reindex (partitionIndexEquiv rows n h) (partitionIndexEquiv rows n h)
    (Matrix.blockDiagonal' (fun i : Fin rows.length => jordanBlock (rows.get i) u))

/-- Translation by a scalar matrix is an actual polynomial map. -/
def translateMatrix {a : Type*} [DecidableEq a] (A : Matrix a a K) (u : K) :
    Matrix a a K := A+u • 1

noncomputable def translateEntries {a : Type*} [DecidableEq a] (u : K) :
    Matrix a a (MvPolynomial (a×a) K) :=
  genericMatrix K a+(u • (1 : Matrix a a K)).map MvPolynomial.C

theorem evalPolyMatrix_translate {a : Type*} [DecidableEq a] (u : K)
    (A : Matrix a a K) :
    evalPolyMatrix (translateEntries u) A=translateMatrix A u := by
  unfold translateEntries translateMatrix evalPolyMatrix
  rw [Matrix.map_add _ (map_add _)]
  change evalPolyMatrix (genericMatrix K a) A + evalPolyMatrix _ A=_
  rw [evalPolyMatrix_generic,evalPolyMatrix_constant]

theorem translateMatrix_mem_orbit {a : Type*} [Fintype a] [DecidableEq a]
    (u : K) {A J : Matrix a a K} (h : A∈matrixOrbit J) :
    translateMatrix A u∈matrixOrbit (translateMatrix J u) := by
  obtain ⟨B,hB,hAB⟩ := h
  refine ⟨B,hB,?_⟩
  unfold translateMatrix
  rw [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,hAB]

theorem translateMatrix_orbitClosure {a : Type*} [Fintype a] [DecidableEq a]
    (u : K) {A J : Matrix a a K} (h : A∈polynomialClosure (matrixOrbit J)) :
    translateMatrix A u∈polynomialClosure (matrixOrbit (translateMatrix J u)) := by
  have hf : ∀ B∈matrixOrbit J,
      evalPolyMatrix (translateEntries u) B∈matrixOrbit (translateMatrix J u) := by
    intro B hB
    rw [evalPolyMatrix_translate]
    exact translateMatrix_mem_orbit u hB
  have hh := polynomialClosure_map (translateEntries u) (matrixOrbit J)
    (matrixOrbit (translateMatrix J u)) hf A h
  rw [evalPolyMatrix_translate] at hh
  exact hh

theorem partitionJordan_translate (rows : List Nat) (n : Nat) (h : rows.sum=n) (u : K) :
    partitionJordanOn rows n h u=translateMatrix (partitionJordanOn rows n h 0) u := by
  let e := partitionIndexEquiv rows n h
  ext a b
  obtain ⟨⟨i,x⟩,rfl⟩ := e.surjective a
  obtain ⟨⟨j,y⟩,rfl⟩ := e.surjective b
  have he : (fun M : Matrix (PartitionIndex rows) (PartitionIndex rows) K =>
      Matrix.reindex e e M (e ⟨i,x⟩) (e ⟨j,y⟩)) =
        (fun M => M ⟨i,x⟩ ⟨j,y⟩) := by
    funext M
    simp [Matrix.reindex_apply,Matrix.submatrix_apply]
  unfold partitionJordanOn translateMatrix
  change Matrix.reindex e e _ (e ⟨i,x⟩) (e ⟨j,y⟩) =
    Matrix.reindex e e _ (e ⟨i,x⟩) (e ⟨j,y⟩) +
      u*(1 : Matrix (Fin n) (Fin n) K) (e ⟨i,x⟩) (e ⟨j,y⟩)
  have H₁ (M : Matrix (PartitionIndex rows) (PartitionIndex rows) K) :
      Matrix.reindex e e M (e ⟨i,x⟩) (e ⟨j,y⟩)=M ⟨i,x⟩ ⟨j,y⟩ := congrFun he M
  rw [H₁,H₁]
  by_cases hij : i=j
  · subst j
    rw [Matrix.blockDiagonal'_apply_eq,Matrix.blockDiagonal'_apply_eq]
    by_cases hx : x=y
    · subst y
      simp [jordanBlock,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,add_comm]
    · have Hne : e ⟨i,x⟩≠e ⟨i,y⟩ := by
        intro hh
        have hh' := e.injective hh
        cases hh'
        exact hx rfl
      simp [jordanBlock,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,hx,Hne]
  · have Hne : e ⟨i,x⟩≠e ⟨j,y⟩ := fun hh => hij (congrArg Sigma.fst (e.injective hh))
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij,Matrix.blockDiagonal'_apply_ne _ _ _ hij]
    simp [Matrix.one_apply,Hne]

/-- Exact cited nilpotent orbit-closure implication on actual matrices:
if μ is dominated by λ, the Jordan matrix of μ is in the Zariski
closure of the GL_n orbit of the Jordan matrix of λ. This is the
standard type A nilpotent orbit-closure theorem (e.g. Gerstenhaber).
Only this statement, not the decomposition-class closure being proved,
is taken as a source input below. -/
def NilpotentDominanceSource (K : Type*) [Field K] : Prop :=
  ∀ (n : Nat) (la mu : List Nat) (hla : la.sum=n) (hmu : mu.sum=n),
    descending la → descending mu →
    (∀ j,rowPrefix mu j≤rowPrefix la j) →
    partitionJordanOn mu n hmu (0:K)∈
      polynomialClosure (matrixOrbit (partitionJordanOn la n hla (0:K)))

theorem primary_orbit_closure_of_dominance
    (hd : NilpotentDominanceSource K) (n : Nat) (la mu : List Nat)
    (hla : la.sum=n) (hmu : mu.sum=n) (hsla : descending la) (hsmu : descending mu)
    (hdom : ∀ j,rowPrefix mu j≤rowPrefix la j) (u : K) :
    partitionJordanOn mu n hmu u∈polynomialClosure (matrixOrbit (partitionJordanOn la n hla u)) := by
  rw [partitionJordan_translate la n hla u,partitionJordan_translate mu n hmu u]
  exact translateMatrix_orbitClosure u (A := partitionJordanOn mu n hmu (0:K))
    (J := partitionJordanOn la n hla (0:K)) (hd n la mu hla hmu hsla hsmu hdom)

theorem primary_blocks_lower_orbit_closure {I : Type*} [Fintype I] [DecidableEq I]
    (hd : NilpotentDominanceSource K) (d : I→Nat) (la mu : I→List Nat)
    (hla : ∀ i,(la i).sum=d i) (hmu : ∀ i,(mu i).sum=d i)
    (hsla : ∀ i,descending (la i)) (hsmu : ∀ i,descending (mu i))
    (hdom : ∀ i j,rowPrefix (mu i) j≤rowPrefix (la i) j) (u : I→K) :
    Matrix.blockDiagonal' (fun i => partitionJordanOn (mu i) (d i) (hmu i) (u i)) ∈
      polynomialClosure (matrixOrbit (Matrix.blockDiagonal'
        (fun i => partitionJordanOn (la i) (d i) (hla i) (u i)))) := by
  apply blockDiagonal_orbit_closure_of_each
  intro i
  exact primary_orbit_closure_of_dominance hd (d i) (la i) (mu i) (hla i) (hmu i)
    (hsla i) (hsmu i) (hdom i) (u i)

end PartitionModels

/-! Construct the actual coalescence multiplicities from the primary
Jordan data in CommonLocus. Each original p-block gets one label and
the (concentrated) residual gets one additional label. Rows are padded
to a common height H≥p, so every original Jordan chain is represented. -/
section ExplicitAllocation
open AVCheck.Geometry AVCheck.CommonLocus
variable {U : Type*} [Fintype U] [DecidableEq U] {p : Nat}
set_option linter.unusedSectionVars false

def residualFlag (J : PrimaryData U p) (u : U) : Nat :=
  if J.d u=0 then 0 else 1

abbrev OriginalLabel (J : PrimaryData U p) :=
  Σ u, Fin (J.a u) ⊕ Fin (residualFlag J u)

def originalLabelSize (J : PrimaryData U p) (b : OriginalLabel J) : Nat :=
  Sum.elim (fun _ => p) (fun _ => J.d b.1) b.2

def allocatedMultiplicity (J : PrimaryData U p) (q H : Nat)
    (r : U × Fin H) (b : OriginalLabel J) : Nat :=
  if r.1=b.1 then cappedRow (originalLabelSize J b) q r.2.val else 0

theorem originalLabelSize_le (J : PrimaryData U p) (b : OriginalLabel J) :
    originalLabelSize J b≤p := by
  rcases b with ⟨u,b | b⟩
  · simp [originalLabelSize]
  · exact (J.remainder u).le

theorem allocated_rowTotal (J : PrimaryData U p) (q H : Nat) (u : U) (j : Fin H) :
    rowTotal (allocatedMultiplicity J q H) (u,j)=
      orbitRow (J.a u) p (J.d u) q j.val := by
  rw [rowTotal,Fintype.sum_sigma,Finset.sum_eq_single u]
  · rw [Fintype.sum_sum_type,orbitRow]
    simp only [allocatedMultiplicity,originalLabelSize,Sum.elim_inl,Sum.elim_inr,
      if_pos rfl,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
    by_cases hd : J.d u=0
    · simp [residualFlag,hd,cappedRow]
    · simp [residualFlag,hd]
  · intro v hv hne
    apply Finset.sum_eq_zero
    intro b hb
    simp [allocatedMultiplicity,hne.symm]
  · simp

theorem sumRows_eq_finSum (f : Nat→Nat) (H : Nat) :
    sumRows f H=∑ i : Fin H,f i.val := by
  induction H with
  | zero => simp [sumRows]
  | succ H ih =>
    rw [sumRows,ih,Fin.sum_univ_castSucc]
    rfl

theorem allocated_columnTotal (J : PrimaryData U p) (q H : Nat)
    (hq : 0<q) (hH : p≤H) (b : OriginalLabel J) :
    (∑ r, allocatedMultiplicity J q H r b)=originalLabelSize J b := by
  rw [Fintype.sum_prod_type,Finset.sum_eq_single b.1]
  · simp only [allocatedMultiplicity,if_pos rfl,if_true]
    rw [←sumRows_eq_finSum,capped_row_prefix]
    have hh : H≤H*q := by
      have hh := Nat.mul_le_mul_left H (show 1≤q by omega)
      rwa [Nat.mul_one] at hh
    exact Nat.min_eq_left ((originalLabelSize_le J b).trans (hH.trans hh))
  · intro u hu hne
    apply Finset.sum_eq_zero
    intro j hj
    simp [allocatedMultiplicity,hne]
  · simp

theorem original_labelSize_sum_over_primary (J : PrimaryData U p) (u : U) :
    (∑ b : Fin (J.a u) ⊕ Fin (residualFlag J u),
        originalLabelSize J ⟨u,b⟩) = J.a u*p+J.d u := by
  rw [Fintype.sum_sum_type]
  simp only [originalLabelSize,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  by_cases h : J.d u=0 <;> simp [residualFlag,h]

theorem residualFlag_sum_concentrated (J : PrimaryData U p) (r : Nat)
    (h : (∑ u,J.d u)=r) (hc : ∀ u,J.d u=0∨J.d u=r) :
    (∑ u,residualFlag J u)=if r=0 then 0 else 1 := by
  by_cases hr : r=0
  · rw [if_pos hr]
    apply Finset.sum_eq_zero
    intro u hu
    have H := residual_le J r h u
    have H' : J.d u=0 := by omega
    simp [residualFlag,H']
  · rw [if_neg hr]
    obtain ⟨b,hb⟩ := residual_exists J r h (Nat.pos_of_ne_zero hr) hc
    rw [Finset.sum_eq_single b]
    · simp [residualFlag,hb,hr]
    · intro u hu hne
      simp [residualFlag, other_residual_zero J r h b hb u hne]
    · simp

variable {K : Type*} [Field K]

theorem allocated_weighted_trace (J : PrimaryData U p) (q H : Nat)
    (hq : 0<q) (hH : p≤H) (u : U→K) :
    ∑ b : OriginalLabel J, ((∑ r,allocatedMultiplicity J q H r b : Nat):K)*u b.1 =
      ∑ v, ((J.rows v).sum:K)*u v := by
  simp only [allocated_columnTotal J q H hq hH]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro v hv
  change (∑ y : Fin (J.a v) ⊕ Fin (residualFlag J v),
    (originalLabelSize J ⟨v,y⟩ : K)*u v) = ((J.rows v).sum:K)*u v
  rw [←Finset.sum_mul,←Nat.cast_sum,original_labelSize_sum_over_primary,←J.size v]

noncomputable def labelSlopes [CharZero K] (J : PrimaryData U p) :
    OriginalLabel J→K :=
  fun b => ((Fintype.equivFin (OriginalLabel J) b).val:K)

theorem labelSlopes_injective [CharZero K] (J : PrimaryData U p) :
    Function.Injective (labelSlopes (K:=K) J) := by
  intro a b h
  apply (Fintype.equivFin (OriginalLabel J)).injective
  apply Fin.ext
  exact Nat.cast_injective h

/-- An actual weighted coalescing curve is constructed directly from the
primary multiplicities (a_u,d_u). No choice of a hypothetical grouping
is assumed: the labels, row multiplicities and distinct slopes are
explicit. Concentration identifies exactly m p-blocks and at most one
r-block when ClosureConditions holds. -/
theorem primaryData_coalescedJordan_closure [CharZero K] [Infinite K]
    (J : PrimaryData U p) (q H : Nat) (hq : 0<q) (hH : p≤H)
    [Nonempty (RowIndex (allocatedMultiplicity J q H))] (u : U→K)
    (htrace : ∑ v, ((J.rows v).sum:K)*u v=0) :
    coalescedJordan (allocatedMultiplicity J q H) (fun r => u r.1) ∈
      polynomialClosure (indexedTraceZeroSeparatedClass (allocatedMultiplicity J q H)) := by
  apply weighted_coalescedJordan_closure (fun b => u b.1)
    (labelSlopes J) (allocatedMultiplicity J q H) (fun r => u r.1)
    (labelSlopes_injective J)
  · intro r b h
    by_cases hr : r.1=b.1
    · rw [hr]
    · simp [allocatedMultiplicity,hr] at h
  · rw [allocated_weighted_trace J q H hq hH u,htrace]

end ExplicitAllocation

/-! The explicit allocated rows are the literal padded orbit partition
a_u ν_p(q)+ν_{d_u}(q). The lemmas below identify its complete row-prefix
data and the actual primary matrix basis, including trailing zero rows. -/
section InducedRows
open AVCheck.Geometry AVCheck.CommonLocus
variable {U : Type*} [Fintype U] [DecidableEq U] {p : Nat}
set_option linter.unusedSectionVars false

theorem sumRows_succ_head (f : Nat→Nat) (j : Nat) :
    sumRows f (j+1)=f 0+sumRows (fun i => f (i+1)) j := by
  induction j with
  | zero => simp [sumRows]
  | succ j ih =>
    change sumRows f (j+1)+f (j+1)=f 0+
      (sumRows (fun i => f (i+1)) j+f (j+1))
    rw [ih]
    omega

theorem rowPrefix_ofFn (f : Nat→Nat) (H j : Nat) :
    rowPrefix (List.ofFn (fun i : Fin H => f i.val)) j = sumRows f (min H j) := by
  induction H generalizing f j with
  | zero => simp [List.ofFn_zero,rowPrefix,sumRows]
  | succ H ih =>
    cases j with
    | zero => simp [rowPrefix,sumRows]
    | succ j =>
      rw [List.ofFn_succ]
      change f 0 + rowPrefix (List.ofFn (fun i : Fin H => f (i.val+1))) j =
        sumRows f (min (H+1) (j+1))
      rw [ih (fun n => f (n+1)) j,Nat.succ_min_succ,sumRows_succ_head]

theorem sumRows_stable_of_zero_after (f : Nat→Nat) (H : Nat)
    (hf : ∀ n,H≤n→f n=0) (j : Nat) :
    sumRows f j=sumRows f (min H j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases h : j<H
    · rw [Nat.min_eq_right (Nat.succ_le_of_lt h)]
    · have h' : H≤j := by omega
      rw [sumRows,ih,Nat.min_eq_left h',hf j h',Nat.add_zero,
        Nat.min_eq_left (by omega : H≤j+1)]

theorem cappedRow_antitone (h q : Nat) : Antitone (cappedRow h q) := by
  intro i j hij
  unfold cappedRow
  exact min_le_min_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_right q hij) h)

theorem orbitRow_antitone (a p d q : Nat) : Antitone (orbitRow a p d q) := by
  intro i j hij
  unfold orbitRow
  have h1 := Nat.mul_le_mul_left a (cappedRow_antitone p q hij)
  have h2 := cappedRow_antitone d q hij
  omega

def inducedRows (J : PrimaryData U p) (q H : Nat) (u : U) : List Nat :=
  List.ofFn (fun j : Fin H => orbitRow (J.a u) p (J.d u) q j.val)

theorem inducedRows_descending (J : PrimaryData U p) (q H : Nat) (u : U) :
    descending (inducedRows J q H u) := by
  rw [descending,inducedRows,List.pairwise_ofFn]
  intro i j h
  exact orbitRow_antitone (J.a u) p (J.d u) q h.le

theorem inducedRows_sum (J : PrimaryData U p) (q H : Nat)
    (hq : 0<q) (hH : p≤H) (u : U) :
    (inducedRows J q H u).sum=(J.rows u).sum := by
  rw [inducedRows,List.sum_ofFn,←sumRows_eq_finSum,orbit_row_prefix,J.size]
  have hmul : H≤H*q := by
    have e := Nat.mul_le_mul_left H (show 1≤q by omega)
    rwa [Nat.mul_one] at e
  rw [Nat.min_eq_left (hH.trans hmul),
    Nat.min_eq_left ((J.remainder u).le.trans (hH.trans hmul))]

theorem inducedRows_prefix (J : PrimaryData U p) (q H : Nat)
    (hq : 0<q) (hH : p≤H) (u : U) (j : Nat) :
    rowPrefix (inducedRows J q H u) j=sumRows (orbitRow (J.a u) p (J.d u) q) j := by
  rw [inducedRows,rowPrefix_ofFn]
  have hzero : ∀ k,H ≤ k → orbitRow (J.a u) p (J.d u) q k=0 := by
    intro k hk
    have hmul : k≤k*q := by
      have e := Nat.mul_le_mul_left k (show 1≤q by omega)
      rwa [Nat.mul_one] at e
    have hp : p≤k*q := hH.trans (hk.trans hmul)
    have hd : J.d u≤k*q := (J.remainder u).le.trans hp
    simp [orbitRow,cappedRow,Nat.sub_eq_zero_of_le hp,Nat.sub_eq_zero_of_le hd]
  exact (sumRows_stable_of_zero_after _ H hzero j).symm

theorem inducedRows_get (J : PrimaryData U p) (q H : Nat) (u : U) (j : Fin H) :
    (inducedRows J q H u).get (finCongr (by simp [inducedRows]) j) =
      rowTotal (allocatedMultiplicity J q H) (u,j) := by
  rw [allocated_rowTotal]
  unfold inducedRows
  rw [List.get_ofFn]
  rfl

end InducedRows

section AllocatedReindex
open AVCheck.Geometry AVCheck.CommonLocus
variable {K U : Type*} [Field K] [Fintype U] [DecidableEq U] {p : Nat}
set_option linter.unusedSectionVars false

abbrev AllocatedIndex (J : PrimaryData U p) (q H : Nat) :=
  RowIndex (allocatedMultiplicity J q H)

abbrev GroupedPartitionIndex (J : PrimaryData U p) (q H : Nat) :=
  Σ u, PartitionIndex (inducedRows J q H u)

def allocatedRowAssoc (J : PrimaryData U p) (q H : Nat) :
    AllocatedIndex J q H ≃
      (Σ u, Σ j : Fin H, Fin (rowTotal (allocatedMultiplicity J q H) (u,j))) where
  toFun x := ⟨x.1.1,x.1.2,x.2⟩
  invFun x := ⟨(x.1,x.2.1),x.2.2⟩
  left_inv := by rintro ⟨⟨u,j⟩,a⟩; rfl
  right_inv := by rintro ⟨u,j,a⟩; rfl

noncomputable def inducedInnerIndexEquiv (J : PrimaryData U p) (q H : Nat) (u : U) :
    (Σ j : Fin H, Fin (rowTotal (allocatedMultiplicity J q H) (u,j))) ≃
      PartitionIndex (inducedRows J q H u) :=
  Equiv.sigmaCongr (finCongr (by simp [inducedRows]))
    (fun j => finCongr (inducedRows_get J q H u j).symm)

noncomputable def allocatedToPartition (J : PrimaryData U p) (q H : Nat) :
    AllocatedIndex J q H ≃ GroupedPartitionIndex J q H :=
  (allocatedRowAssoc J q H).trans (Equiv.sigmaCongrRight (inducedInnerIndexEquiv J q H))

theorem allocatedToPartition_apply (J : PrimaryData U p) (q H : Nat)
    (u : U) (j : Fin H) (a : Fin (rowTotal (allocatedMultiplicity J q H) (u,j))) :
    allocatedToPartition J q H ⟨(u,j),a⟩ =
      ⟨u,finCongr (by simp [inducedRows]) j,
        finCongr (inducedRows_get J q H u j).symm a⟩ := rfl

/-- The padded coalesced row-block matrix is literally the block
diagonal of the induced primary partitions after reindexing. -/
theorem allocated_coalesced_reindex_partitions (J : PrimaryData U p) (q H : Nat)
    (u : U→K) :
    Matrix.reindex (allocatedToPartition J q H) (allocatedToPartition J q H)
      (coalescedJordan (allocatedMultiplicity J q H) (fun r => u r.1)) =
    Matrix.blockDiagonal' (fun v => Matrix.blockDiagonal'
      (fun j : Fin (inducedRows J q H v).length => jordanBlock ((inducedRows J q H v).get j) (u v))) := by
  let e := allocatedToPartition J q H
  ext a b
  obtain ⟨⟨⟨v,i⟩,x⟩,rfl⟩ := e.surjective a
  obtain ⟨⟨⟨w,j⟩,y⟩,rfl⟩ := e.surjective b
  change coalescedJordan (allocatedMultiplicity J q H) (fun r => u r.1)
    (e.symm (e ⟨(v,i),x⟩)) (e.symm (e ⟨(w,j),y⟩)) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  dsimp only [e]
  rw [allocatedToPartition_apply,allocatedToPartition_apply]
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
      have h2 : finCongr (by simp [inducedRows]) i≠
          (finCongr (by simp [inducedRows]) j : Fin (inducedRows J q H v).length) :=
        fun hh => hij ((finCongr _).injective hh)
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ h1,Matrix.blockDiagonal'_apply_ne _ _ _ h2]
  · have h1 : (v,i)≠(w,j) := fun hh => h (congrArg Prod.fst hh)
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ h1,Matrix.blockDiagonal'_apply_ne _ _ _ h]

theorem reindex_blockDiagonal_sigmaCongrRight
    {I : Type*} [DecidableEq I] {d d' : I→Type*}
    (e : ∀ i, d i≃d' i) (A : ∀ i,Matrix (d i) (d i) K) :
    Matrix.reindex (Equiv.sigmaCongrRight e) (Equiv.sigmaCongrRight e)
      (Matrix.blockDiagonal' A) =
        Matrix.blockDiagonal' (fun i => Matrix.reindex (e i) (e i) (A i)) := by
  ext a b
  rcases a with ⟨i,x⟩
  rcases b with ⟨j,y⟩
  change Matrix.blockDiagonal' A ⟨i,(e i).symm x⟩ ⟨j,(e j).symm y⟩=_
  by_cases h : i=j
  · subst j
    rw [Matrix.blockDiagonal'_apply_eq,Matrix.blockDiagonal'_apply_eq]
    rfl
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h,Matrix.blockDiagonal'_apply_ne _ _ _ h]

theorem reindex_trans_apply {a b c : Type*} (e : a≃b) (f : b≃c) (A : Matrix a a K) :
    Matrix.reindex (e.trans f) (e.trans f) A =
      Matrix.reindex f f (Matrix.reindex e e A) := rfl

noncomputable def allocatedToPrimarySized (J : PrimaryData U p) (q H : Nat)
    (hq : 0<q) (hH : p≤H) :
    AllocatedIndex J q H ≃ Σ u,Fin (J.rows u).sum :=
  (allocatedToPartition J q H).trans (Equiv.sigmaCongrRight
    (fun u => partitionIndexEquiv (inducedRows J q H u) (J.rows u).sum
      (inducedRows_sum J q H hq hH u)))

theorem allocated_coalesced_reindex_primary (J : PrimaryData U p) (q H : Nat)
    (hq : 0<q) (hH : p≤H) (u : U→K) :
    Matrix.reindex (allocatedToPrimarySized J q H hq hH) (allocatedToPrimarySized J q H hq hH)
      (coalescedJordan (allocatedMultiplicity J q H) (fun r => u r.1)) =
    Matrix.blockDiagonal' (fun v => partitionJordanOn (inducedRows J q H v) (J.rows v).sum
      (inducedRows_sum J q H hq hH v) (u v)) := by
  rw [allocatedToPrimarySized,reindex_trans_apply,allocated_coalesced_reindex_partitions,
    reindex_blockDiagonal_sigmaCongrRight]
  rfl

end AllocatedReindex

/-! Transport orbit closures across concrete reindexings, then compose
the coalescence and lower nilpotent orbit arguments. -/
section ReindexClosure
variable {K a b : Type*} [Field K] [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b]
set_option linter.unusedSectionVars false

noncomputable def reindexEntries (e : a≃b) : Matrix b b (MvPolynomial (a×a) K) :=
  Matrix.reindex e e (genericMatrix K a)

theorem evalPolyMatrix_reindex (e : a≃b) (A : Matrix a a K) :
    evalPolyMatrix (reindexEntries e) A=Matrix.reindex e e A := by
  ext i j
  simp [evalPolyMatrix,reindexEntries,Matrix.reindex_apply,Matrix.submatrix_apply,
    genericMatrix,matrixEvalHom]

theorem reindex_mem_orbit (e : a≃b) {A J : Matrix a a K} (hA : A∈matrixOrbit J) :
    Matrix.reindex e e A∈matrixOrbit (Matrix.reindex e e J) := by
  obtain ⟨B,hB,h⟩ := hA
  let E := Matrix.reindexAlgEquiv K K e
  exact ⟨E B,hB.map E, by
    have H := congrArg E h
    simpa only [map_mul] using H⟩

theorem reindex_mem_orbitClosure (e : a≃b) {A J : Matrix a a K}
    (h : A∈polynomialClosure (matrixOrbit J)) :
    Matrix.reindex e e A∈polynomialClosure (matrixOrbit (Matrix.reindex e e J)) := by
  have hf : ∀ B∈matrixOrbit J,
      evalPolyMatrix (reindexEntries e) B∈matrixOrbit (Matrix.reindex e e J) := by
    intro B hB
    rw [evalPolyMatrix_reindex]
    exact reindex_mem_orbit e hB
  have H := polynomialClosure_map (reindexEntries e) _ _ hf A h
  rw [evalPolyMatrix_reindex] at H
  exact H

theorem reindex_symm_reindex (e : a≃b) (A : Matrix a a K) :
    Matrix.reindex e.symm e.symm (Matrix.reindex e e A)=A := by
  ext i j
  simp [Matrix.reindex_apply,Matrix.submatrix_apply]

end ReindexClosure

section MainGeometryBridge
open AVCheck.Geometry AVCheck.CommonLocus
variable {K U : Type*} [Field K] [Fintype U] [DecidableEq U] {p : Nat}
set_option linter.unusedSectionVars false

noncomputable def actualPrimaryMatrix (J : PrimaryData U p) (u : U→K) :
    Matrix (Σ v,Fin (J.rows v).sum) (Σ v,Fin (J.rows v).sum) K :=
  Matrix.blockDiagonal' (fun v => partitionJordanOn (J.rows v) (J.rows v).sum rfl (u v))

noncomputable def allocatedTargetMatrix (J : PrimaryData U p) (q H : Nat)
    (hq : 0<q) (hH : p≤H) (u : U→K) :
    Matrix (AllocatedIndex J q H) (AllocatedIndex J q H) K :=
  Matrix.reindex (allocatedToPrimarySized J q H hq hH).symm
    (allocatedToPrimarySized J q H hq hH).symm (actualPrimaryMatrix J u)

set_option maxHeartbeats 1000000 in
theorem allocatedTarget_in_coalesced_orbitClosure
    (source : NilpotentDominanceSource K)
    (J : PrimaryData U p) (m r q H : Nat) (hq : 0<q) (hH : p≤H) (u : U→K)
    (hc : ClosureConditions J m r q) :
    allocatedTargetMatrix J q H hq hH u ∈ polynomialClosure
      (matrixOrbit (coalescedJordan (allocatedMultiplicity J q H) (fun r => u r.1))) := by
  let e := allocatedToPrimarySized J q H hq hH
  have hdom : ∀ v j,rowPrefix (J.rows v) j≤rowPrefix (inducedRows J q H v) j := by
    intro v j
    rw [inducedRows_prefix J q H hq hH]
    exact hc.2.2 v j
  have HL := primary_blocks_lower_orbit_closure source
    (fun v => (J.rows v).sum) (inducedRows J q H) J.rows
    (inducedRows_sum J q H hq hH) (fun _=>rfl)
    (inducedRows_descending J q H) J.sorted hdom u
  change actualPrimaryMatrix J u ∈ polynomialClosure
    (matrixOrbit (Matrix.blockDiagonal' (fun v =>
      partitionJordanOn (inducedRows J q H v) (J.rows v).sum
        (inducedRows_sum J q H hq hH v) (u v)))) at HL
  rw [←allocated_coalesced_reindex_primary J q H hq hH u] at HL
  have HH := reindex_mem_orbitClosure e.symm HL
  rw [reindex_symm_reindex] at HH
  exact HH

/-- Reverse inclusion of the common-zero proof for the actual
primary Jordan representative. All companion degeneration, CRT,
grouping, trace-zero correction, and polynomial closure steps are proved
above. The sole additional geometric source is ordinary nilpotent
orbit closure in type A. -/
theorem primaryData_dominatedMatrix_in_decompositionClosure [Infinite K] [CharZero K]
    (source : NilpotentDominanceSource K)
    (J : PrimaryData U p) (m r q H : Nat) (hq : 0<q) (hH : p≤H)
    [Nonempty (AllocatedIndex J q H)] (u : U→K)
    (hc : ClosureConditions J m r q)
    (ht : ∑ v, ((J.rows v).sum:K)*u v=0) :
    allocatedTargetMatrix J q H hq hH u ∈
      polynomialClosure (indexedTraceZeroSeparatedClass (allocatedMultiplicity J q H)) := by
  have HT := primaryData_coalescedJordan_closure J q H hq hH u ht
  have hLower := allocatedTarget_in_coalesced_orbitClosure source J m r q H hq hH u hc
  exact orbitClosure_subset_invariant_closure _ (indexedTraceZeroSeparated_conj _) _ HT hLower

/-- The actual two symbol rank tests, with primary data, imply
membership of the corresponding actual matrix representative in the
decomposition-class closure. This removes the abstract closureRead
premise for this reverse direction. -/
theorem primaryData_symbolTests_reverse_inclusion [Infinite K] [CharZero K]
    (source : NilpotentDominanceSource K)
    (J : PrimaryData U p) (m r q H : Nat) (hq : 0<q) (hH : p≤H)
    [Nonempty (AllocatedIndex J q H)] (u : U→K)
    (hsize : (∑ v,(J.rows v).sum)=m*p+r)
    (ht : ∑ v, ((J.rows v).sum:K)*u v=0)
    (hsmall : SmallCondition J m q) (hhigh : HighCondition J r q) :
    allocatedTargetMatrix J q H hq hH u ∈
      polynomialClosure (indexedTraceZeroSeparatedClass (allocatedMultiplicity J q H)) :=
  primaryData_dominatedMatrix_in_decompositionClosure source J m r q H hq hH u
    ((common_zero_conditions_iff J m r q hq hsize).mp ⟨hsmall,hhigh⟩) ht

/-- Any actual matrix in the same Jordan similarity class, rather
than only the representative, belongs to the same closure. -/
theorem primaryData_actual_similar_reverse_inclusion [Infinite K] [CharZero K]
    (source : NilpotentDominanceSource K)
    (J : PrimaryData U p) (m r q H : Nat) (hq : 0<q) (hH : p≤H)
    [Nonempty (AllocatedIndex J q H)] (u : U→K)
    (hsize : (∑ v,(J.rows v).sum)=m*p+r)
    (ht : ∑ v, ((J.rows v).sum:K)*u v=0)
    (hsmall : SmallCondition J m q) (hhigh : HighCondition J r q)
    (A : Matrix (AllocatedIndex J q H) (AllocatedIndex J q H) K)
    (hA : A∈matrixOrbit (allocatedTargetMatrix J q H hq hH u)) :
    A∈polynomialClosure (indexedTraceZeroSeparatedClass (allocatedMultiplicity J q H)) := by
  have H := primaryData_symbolTests_reverse_inclusion source J m r q H hq hH u hsize ht hsmall hhigh
  exact orbitClosure_subset_invariant_closure _ (indexedTraceZeroSeparated_conj _) _ H
    (subset_polynomialClosure _ hA)

/-- Forward inclusion: a family of actual polynomial equations which
vanishes on all separated matrices vanishes on their entire Zariski
closure. No additional closedness premise is necessary. -/
def matrixZeroLocus {a : Type*} (P : Set (MvPolynomial (a×a) K)) :
    Set (Matrix a a K) := {A | ∀ p∈P,matrixEval A p=0}

theorem closure_subset_matrixZeroLocus {a : Type*}
    (S : Set (Matrix a a K)) (P : Set (MvPolynomial (a×a) K))
    (h : S⊆matrixZeroLocus P) : polynomialClosure S⊆matrixZeroLocus P := by
  intro A hA p hp
  exact hA p (fun B hB => h hB p hp)

end MainGeometryBridge

/-! Fixed decomposition-class labels. This removes the dependence of
the separated family on the primary distribution: only the original
m p-blocks, one residual block (if present), and q remain. -/
section FixedProfile
open AVCheck.Geometry AVCheck.CommonLocus
variable {K U : Type*} [Field K] [Fintype U] [DecidableEq U] {p : Nat}
set_option linter.unusedSectionVars false

def extraLabelCount (r : Nat) : Nat := if r=0 then 0 else 1
abbrev FixedLabel (m r : Nat) := Fin m ⊕ Fin (extraLabelCount r)

def fixedLabelSize (p r m : Nat) (b : FixedLabel m r) : Nat :=
  Sum.elim (fun _ => p) (fun _ => r) b

noncomputable def fixedLabelEquiv (J : PrimaryData U p) (m r q : Nat)
    (ht : (∑ u,(J.rows u).sum)=m*p+r)
    (hc : ClosureConditions J m r q) : OriginalLabel J≃FixedLabel m r :=
  (Equiv.sigmaSumDistrib (fun u => Fin (J.a u)) (fun u => Fin (residualFlag J u))).trans
    (Equiv.sumCongr
      (Fintype.equivFinOfCardEq (by simpa [Fintype.card_sigma] using hc.1))
      (Fintype.equivFinOfCardEq (by
        simpa [Fintype.card_sigma,extraLabelCount] using
          residualFlag_sum_concentrated J r (residual_sum J m r ht hc.1) hc.2.1)))

theorem fixedLabelEquiv_size (J : PrimaryData U p) (m r q : Nat)
    (ht : (∑ u,(J.rows u).sum)=m*p+r)
    (hc : ClosureConditions J m r q) (b : OriginalLabel J) :
    fixedLabelSize p r m (fixedLabelEquiv J m r q ht hc b)=originalLabelSize J b := by
  rcases b with ⟨u,b | b⟩
  · rfl
  · have hb : J.d u≠0 := by
      intro H
      have hh := b.isLt
      simp [residualFlag,H] at hh
    have he := (hc.2.1 u).resolve_left hb
    exact he.symm

theorem allocated_row_coordinate_group (J : PrimaryData U p) (q H : Nat)
    (b : OriginalLabel J) (x : Σ r : U×Fin H, Fin (allocatedMultiplicity J q H r b)) :
    x.1.1=b.1 := by
  by_contra h
  have hh := x.2.isLt
  simp [allocatedMultiplicity,h] at hh

theorem allocatedMultiplicity_within (J : PrimaryData U p) (q H : Nat) (b : OriginalLabel J)
    (r : U×Fin H) (h : r.1=b.1) :
    allocatedMultiplicity J q H r b = cappedRow (originalLabelSize J b) q r.2.val := by
  simp [allocatedMultiplicity,h]

/-- Remove the zero-dimensional rows outside one original eigenvalue
label and retain exactly its actual capped Jordan rows. -/
noncomputable def allocatedEigenToRows (J : PrimaryData U p) (q H : Nat)
    (b : OriginalLabel J) :
    (Σ r : U×Fin H,Fin (allocatedMultiplicity J q H r b)) ≃
      (Σ j : Fin H, Fin (cappedRow (originalLabelSize J b) q j.val)) where
  toFun x :=
    ⟨x.1.2,finCongr (allocatedMultiplicity_within J q H b x.1
      (allocated_row_coordinate_group J q H b x)) x.2⟩
  invFun x := ⟨(b.1,x.1),finCongr (allocatedMultiplicity_within J q H b (b.1,x.1) rfl).symm x.2⟩
  left_inv := by
    rintro ⟨⟨u,j⟩,a⟩
    have h := allocated_row_coordinate_group J q H b ⟨(u,j),a⟩
    change u=b.1 at h
    subst u
    congr
  right_inv := by
    rintro ⟨j,a⟩
    congr

theorem allocatedEigenToRows_symm_apply (J : PrimaryData U p) (q H : Nat)
    (b : OriginalLabel J) (j : Fin H) (a : Fin (cappedRow (originalLabelSize J b) q j.val)) :
    (allocatedEigenToRows J q H b).symm ⟨j,a⟩ =
      ⟨(b.1,j),finCongr (allocatedMultiplicity_within J q H b (b.1,j) rfl).symm a⟩ := rfl

theorem allocatedEigen_reindex_rows (J : PrimaryData U p) (q H : Nat)
    (b : OriginalLabel J) (t : K) :
    Matrix.reindex (allocatedEigenToRows J q H b) (allocatedEigenToRows J q H b)
      (Matrix.blockDiagonal' (fun r => jordanBlock (allocatedMultiplicity J q H r b) t)) =
    Matrix.blockDiagonal' (fun j : Fin H => jordanBlock (cappedRow (originalLabelSize J b) q j.val) t) := by
  ext x y
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b'⟩
  change Matrix.blockDiagonal' (fun r => jordanBlock (allocatedMultiplicity J q H r b) t) ((allocatedEigenToRows J q H b).symm ⟨i,a⟩)
    ((allocatedEigenToRows J q H b).symm ⟨j,b'⟩)=_
  rw [allocatedEigenToRows_symm_apply,allocatedEigenToRows_symm_apply]
  by_cases h : i=j
  · subst j
    rw [Matrix.blockDiagonal'_apply_eq,Matrix.blockDiagonal'_apply_eq,
      jordanBlock_apply,jordanBlock_apply]
    simp [Fin.ext_iff]
  · have h' : (b.1,i)≠(b.1,j) := fun hh => h (congrArg Prod.snd hh)
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ h',Matrix.blockDiagonal'_apply_ne _ _ _ h]

abbrev FixedProfileIndex (p q m r H : Nat) :=
  Σ b : FixedLabel m r, Σ j : Fin H, Fin (cappedRow (fixedLabelSize p r m b) q j.val)

noncomputable def fixedProfileJordan (p q m r H : Nat) (t : FixedLabel m r→K) :
    Matrix (FixedProfileIndex p q m r H) (FixedProfileIndex p q m r H) K :=
  Matrix.blockDiagonal' (fun b =>
    Matrix.blockDiagonal' (fun j : Fin H => jordanBlock (cappedRow (fixedLabelSize p r m b) q j.val) (t b)))

noncomputable def allocatedEigenRowsToFixed (J : PrimaryData U p) (m r q H : Nat)
    (ht : (∑ u,(J.rows u).sum)=m*p+r) (hc : ClosureConditions J m r q) :
    (Σ b : OriginalLabel J, Σ j : Fin H, Fin (cappedRow (originalLabelSize J b) q j.val)) ≃
      FixedProfileIndex p q m r H :=
  Equiv.sigmaCongr (fixedLabelEquiv J m r q ht hc) (fun b =>
    Equiv.sigmaCongrRight (fun j => finCongr
      (congrArg (fun n => cappedRow n q j.val) (fixedLabelEquiv_size J m r q ht hc b).symm)))

noncomputable def allocatedToFixedProfile (J : PrimaryData U p) (m r q H : Nat)
    (ht : (∑ u,(J.rows u).sum)=m*p+r) (hc : ClosureConditions J m r q) :
    AllocatedIndex J q H≃FixedProfileIndex p q m r H :=
  (rowToEigen (allocatedMultiplicity J q H)).trans
    ((Equiv.sigmaCongrRight (allocatedEigenToRows J q H)).trans
      (allocatedEigenRowsToFixed J m r q H ht hc))

theorem allocatedEigenRowsToFixed_apply
    (J : PrimaryData U p) (m r q H : Nat)
    (ht : (∑ u,(J.rows u).sum)=m*p+r) (hc : ClosureConditions J m r q)
    (b : OriginalLabel J) (j : Fin H) (a : Fin (cappedRow (originalLabelSize J b) q j.val)) :
    allocatedEigenRowsToFixed J m r q H ht hc ⟨b,j,a⟩ =
      ⟨fixedLabelEquiv J m r q ht hc b,j,
        finCongr (congrArg (fun n => cappedRow n q j.val)
          (fixedLabelEquiv_size J m r q ht hc b).symm) a⟩ := rfl

/-- Explicit reindexing of padded primary rows to the fixed m p-blocks
and the optional residual r-block. The resulting Jordan entries do
not depend on the allocation of those labels to coalesced eigenvalues. -/
theorem allocated_labelRows_reindex_fixed (J : PrimaryData U p) (m r q H : Nat)
    (ht : (∑ u,(J.rows u).sum)=m*p+r) (hc : ClosureConditions J m r q)
    (t : OriginalLabel J→K) :
    Matrix.reindex (allocatedEigenRowsToFixed J m r q H ht hc)
      (allocatedEigenRowsToFixed J m r q H ht hc)
      (Matrix.blockDiagonal' (fun b => Matrix.blockDiagonal'
        (fun j : Fin H => jordanBlock (cappedRow (originalLabelSize J b) q j.val) (t b)))) =
    fixedProfileJordan p q m r H (fun b => t ((fixedLabelEquiv J m r q ht hc).symm b)) := by
  let e := allocatedEigenRowsToFixed J m r q H ht hc
  let L := fixedLabelEquiv J m r q ht hc
  ext x y
  obtain ⟨⟨b,i,a⟩,rfl⟩ := e.surjective x
  obtain ⟨⟨b',j,a'⟩,rfl⟩ := e.surjective y
  change Matrix.blockDiagonal' (fun b => Matrix.blockDiagonal' (fun j : Fin H => jordanBlock (cappedRow (originalLabelSize J b) q j.val) (t b))) (e.symm (e ⟨b,i,a⟩)) (e.symm (e ⟨b',j,a'⟩))=_
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  dsimp only [e]
  rw [allocatedEigenRowsToFixed_apply,allocatedEigenRowsToFixed_apply]
  unfold fixedProfileJordan
  by_cases h : b=b'
  · subst b'
    rw [Matrix.blockDiagonal'_apply_eq,Matrix.blockDiagonal'_apply_eq]
    simp only [Equiv.symm_apply_apply]
    by_cases hij : i=j
    · subst j
      rw [Matrix.blockDiagonal'_apply_eq,Matrix.blockDiagonal'_apply_eq,
        jordanBlock_apply,jordanBlock_apply]
      simp [Fin.ext_iff]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij,Matrix.blockDiagonal'_apply_ne _ _ _ hij]
  · have hL : L b≠L b' := fun hh => h (L.injective hh)
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ h,Matrix.blockDiagonal'_apply_ne _ _ _ hL]

theorem allocated_indexedJordan_reindex_fixed (J : PrimaryData U p) (m r q H : Nat)
    (ht : (∑ u,(J.rows u).sum)=m*p+r) (hc : ClosureConditions J m r q)
    (t : OriginalLabel J→K) :
    Matrix.reindex (allocatedToFixedProfile J m r q H ht hc)
      (allocatedToFixedProfile J m r q H ht hc)
      (indexedJordan t (allocatedMultiplicity J q H)) =
    fixedProfileJordan p q m r H (fun b => t ((fixedLabelEquiv J m r q ht hc).symm b)) := by
  rw [allocatedToFixedProfile,reindex_trans_apply,indexedJordan_reindex_eigen,reindex_trans_apply]
  unfold eigenGroupedJordan
  rw [reindex_blockDiagonal_sigmaCongrRight]
  have H' : (fun b => Matrix.reindex (allocatedEigenToRows J q H b)
      (allocatedEigenToRows J q H b) (Matrix.blockDiagonal'
        (fun r => jordanBlock (allocatedMultiplicity J q H r b) (t b)))) =
      (fun b => Matrix.blockDiagonal' (fun j : Fin H =>
        jordanBlock (cappedRow (originalLabelSize J b) q j.val) (t b))) := by
    funext b
    exact allocatedEigen_reindex_rows J q H b (t b)
  rw [H']
  exact allocated_labelRows_reindex_fixed J m r q H ht hc t

end FixedProfile

/-! Final fixed-profile matrix-space inclusion. Reindexing sends the
allocated separated family into a single decomposition class whose
p-block and residual Jordan types depend only on p,q,m,r. -/
section FixedClass
open AVCheck.Geometry AVCheck.CommonLocus
variable {K U : Type*} [Field K] [Fintype U] [DecidableEq U] {p : Nat}
set_option linter.unusedSectionVars false

def fixedTraceZeroSeparatedClass (p q m r H : Nat) :
    Set (Matrix (FixedProfileIndex p q m r H) (FixedProfileIndex p q m r H) K) :=
  {A | Matrix.trace A=0 ∧ ∃ t : FixedLabel m r→K,
    Function.Injective t ∧ A∈matrixOrbit (fixedProfileJordan p q m r H t)}

theorem reindex_allocated_mem_fixedClass (J : PrimaryData U p) (m r q H : Nat)
    (ht : (∑ v,(J.rows v).sum)=m*p+r) (hc : ClosureConditions J m r q)
    (A : Matrix (AllocatedIndex J q H) (AllocatedIndex J q H) K)
    (hA : A∈indexedTraceZeroSeparatedClass (allocatedMultiplicity J q H)) :
    Matrix.reindex (allocatedToFixedProfile J m r q H ht hc)
      (allocatedToFixedProfile J m r q H ht hc) A ∈
      fixedTraceZeroSeparatedClass p q m r H := by
  obtain ⟨hz,t,htinj,hOrb⟩ := hA
  refine ⟨by rw [trace_reindex_equiv,hz],
    fun b => t ((fixedLabelEquiv J m r q ht hc).symm b), htinj.comp (Equiv.injective _),?_⟩
  have hO := reindex_mem_orbit (allocatedToFixedProfile J m r q H ht hc) hOrb
  rw [allocated_indexedJordan_reindex_fixed] at hO
  exact hO

theorem reindex_allocatedClosure_mem_fixedClosure (J : PrimaryData U p) (m r q H : Nat)
    (ht : (∑ v,(J.rows v).sum)=m*p+r) (hc : ClosureConditions J m r q)
    (A : Matrix (AllocatedIndex J q H) (AllocatedIndex J q H) K)
    (hA : A∈polynomialClosure (indexedTraceZeroSeparatedClass (allocatedMultiplicity J q H))) :
    Matrix.reindex (allocatedToFixedProfile J m r q H ht hc)
      (allocatedToFixedProfile J m r q H ht hc) A ∈
      polynomialClosure (fixedTraceZeroSeparatedClass p q m r H) := by
  let e := allocatedToFixedProfile J m r q H ht hc
  have hf : ∀ B∈indexedTraceZeroSeparatedClass (K:=K) (allocatedMultiplicity J q H),
      evalPolyMatrix (reindexEntries (K:=K) e) B∈fixedTraceZeroSeparatedClass (K:=K) p q m r H := by
    intro B hB
    rw [evalPolyMatrix_reindex]
    exact reindex_allocated_mem_fixedClass J m r q H ht hc B hB
  have hh := polynomialClosure_map (reindexEntries e) _ _ hf A hA
  rw [evalPolyMatrix_reindex] at hh
  exact hh

noncomputable def fixedTargetMatrix (J : PrimaryData U p) (m r q H : Nat)
    (hq : 0<q) (hH : p≤H)
    (ht : (∑ v,(J.rows v).sum)=m*p+r) (hc : ClosureConditions J m r q)
    (u : U→K) : Matrix (FixedProfileIndex p q m r H) (FixedProfileIndex p q m r H) K :=
  Matrix.reindex (allocatedToFixedProfile J m r q H ht hc)
    (allocatedToFixedProfile J m r q H ht hc) (allocatedTargetMatrix J q H hq hH u)

theorem primaryData_fixedTarget_in_closure [Infinite K] [CharZero K]
    (source : NilpotentDominanceSource K)
    (J : PrimaryData U p) (m r q H : Nat) (hq : 0<q) (hH : p≤H)
    [Nonempty (AllocatedIndex J q H)] (u : U→K)
    (ht : (∑ v,(J.rows v).sum)=m*p+r) (hc : ClosureConditions J m r q)
    (htrace : ∑ v, ((J.rows v).sum : K)*u v=0) :
    fixedTargetMatrix J m r q H hq hH ht hc u ∈
      polynomialClosure (fixedTraceZeroSeparatedClass p q m r H) := by
  exact reindex_allocatedClosure_mem_fixedClosure J m r q H ht hc _
    (primaryData_dominatedMatrix_in_decompositionClosure source J m r q H hq hH u hc htrace)

theorem fixedTraceZeroSeparated_conj (p q m r H : Nat)
    (U' : (Matrix (FixedProfileIndex p q m r H) (FixedProfileIndex p q m r H) K)ˣ)
    (A : Matrix (FixedProfileIndex p q m r H) (FixedProfileIndex p q m r H) K)
    (hA : A∈fixedTraceZeroSeparatedClass p q m r H) :
    conjMatrix U' A∈fixedTraceZeroSeparatedClass p q m r H := by
  obtain ⟨hz,t,ht,hOrb⟩ := hA
  exact ⟨by rw [conjMatrix_trace,hz],t,ht,conjMatrix_mem_orbit U' hOrb⟩

theorem primaryData_actual_fixedMatrix_reverse_inclusion [Infinite K] [CharZero K]
    (source : NilpotentDominanceSource K)
    (J : PrimaryData U p) (m r q H : Nat) (hq : 0<q) (hH : p≤H)
    [Nonempty (AllocatedIndex J q H)] (u : U→K)
    (ht : (∑ v,(J.rows v).sum)=m*p+r) (hc : ClosureConditions J m r q)
    (htrace : ∑ v, ((J.rows v).sum : K)*u v=0)
    (A : Matrix (FixedProfileIndex p q m r H) (FixedProfileIndex p q m r H) K)
    (hA : A∈matrixOrbit (fixedTargetMatrix J m r q H hq hH ht hc u)) :
    A∈polynomialClosure (fixedTraceZeroSeparatedClass p q m r H) := by
  have H' := primaryData_fixedTarget_in_closure source J m r q H hq hH u ht hc htrace
  exact orbitClosure_subset_invariant_closure _ (fixedTraceZeroSeparated_conj _ _ _ _ _) _ H'
    (subset_polynomialClosure _ hA)

end FixedClass

/-! A two-way matrix-locus certificate which replaces the abstract
closureRead hypothesis. The hypotheses are exactly actual symbol tests,
Jordan form identification, and the standard nilpotent dominance source.
The forward direction uses only the vanishing of the equations on the
separated class. The reverse direction uses the proved explicit
degeneration and lower-orbit construction. -/
section TwoWayCertificate
open AVCheck.Geometry AVCheck.CommonLocus
variable {K : Type*} [Field K] [CharZero K] [Infinite K]

abbrev FixedMatrix (K : Type*) (p q m r H : Nat) :=
  Matrix (FixedProfileIndex p q m r H) (FixedProfileIndex p q m r H) K

theorem fixedProfile_twoWay_commonZeroLocus
    (source : NilpotentDominanceSource K)
    (p q m r H : Nat) (hq : 0<q) (hH : p≤H)
    (P : Set (MvPolynomial (FixedProfileIndex p q m r H × FixedProfileIndex p q m r H) K))
    (V : FixedMatrix K p q m r H → Type*) [∀ A,Fintype (V A)] [∀ A,DecidableEq (V A)]
    (J : ∀ A,PrimaryData (V A) p) (u : ∀ A,V A→K)
    [∀ A,Nonempty (AllocatedIndex (J A) q H)]
    (ht : ∀ A,(∑ v,((J A).rows v).sum)=m*p+r)
    (htrace : ∀ A∈matrixZeroLocus P, ∑ v, (((J A).rows v).sum:K)*u A v=0)
    (hSeparated : fixedTraceZeroSeparatedClass (K:=K) p q m r H ⊆ matrixZeroLocus P)
    (hsmall : ∀ A∈matrixZeroLocus P, SmallCondition (J A) m q)
    (hhigh : ∀ A∈matrixZeroLocus P, HighCondition (J A) r q)
    (hJordan : ∀ A∈matrixZeroLocus P, ∀ hc : ClosureConditions (J A) m r q,
      A∈matrixOrbit (fixedTargetMatrix (J A) m r q H hq hH (ht A) hc (u A))) :
    matrixZeroLocus P=polynomialClosure (fixedTraceZeroSeparatedClass p q m r H) := by
  apply le_antisymm
  · intro A hA
    have hc : ClosureConditions (J A) m r q :=
      (common_zero_conditions_iff (J A) m r q hq (ht A)).mp ⟨hsmall A hA,hhigh A hA⟩
    exact primaryData_actual_fixedMatrix_reverse_inclusion source (J A) m r q H hq hH
      (u A) (ht A) hc (htrace A hA) A (hJordan A hA hc)
  · exact closure_subset_matrixZeroLocus _ _ hSeparated

end TwoWayCertificate

end AVCheck.ActualGroupedGeometry
