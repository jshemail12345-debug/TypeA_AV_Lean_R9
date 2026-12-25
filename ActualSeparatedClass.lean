import AVCheck.ActualGroupedGeometry
import AVCheck.ActualMatrixCertificate
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Actual separated profile and the common-locus forward inclusion

Each of the original m labels has precisely the partition ν_p(q);
the optional label has ν_r(q). The first/second symbol tests therefore
hold in these concrete primary components. The actual block-primary
identification and the two-way matrix-locus certificate below use the
same fixed-profile Jordan matrix that appears in the degeneration.
-/

open scoped BigOperators

namespace AVCheck.ActualSeparatedClass
open AVCheck.Geometry AVCheck.CommonLocus
open AVCheck.ActualGroupedGeometry AVCheck.ActualDegeneration

def profileRows (p q m r H : Nat) (b : FixedLabel m r) : List Nat :=
  List.ofFn (fun j : Fin H => cappedRow (fixedLabelSize p r m b) q j.val)

def profileA (m r : Nat) : FixedLabel m r→Nat
  | Sum.inl _ => 1
  | Sum.inr _ => 0

def profileD (m r : Nat) : FixedLabel m r→Nat
  | Sum.inl _ => 0
  | Sum.inr _ => r

theorem fixedLabelSize_le (p m r : Nat) (hr : r<p) (b : FixedLabel m r) :
    fixedLabelSize p r m b≤p := by
  cases b with
  | inl b => rfl
  | inr b => exact hr.le

theorem profileRows_sum (p q m r H : Nat) (hr : r<p) (hq : 0<q) (hH : p≤H)
    (b : FixedLabel m r) :
    (profileRows p q m r H b).sum=fixedLabelSize p r m b := by
  rw [profileRows,List.sum_ofFn,←sumRows_eq_finSum,capped_row_prefix]
  have hh := Nat.mul_le_mul_left H (show 1≤q by omega)
  rw [Nat.mul_one] at hh
  exact Nat.min_eq_left ((fixedLabelSize_le p m r hr b).trans (hH.trans hh))

theorem profileRows_descending (p q m r H : Nat) (b : FixedLabel m r) :
    descending (profileRows p q m r H b) := by
  rw [descending,profileRows,List.pairwise_ofFn]
  intro i j h
  exact cappedRow_antitone (fixedLabelSize p r m b) q h.le

theorem profileRows_le_q (p q m r H : Nat) (b : FixedLabel m r) :
    ∀ x∈profileRows p q m r H b,x≤q := by
  intro x hx
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hx
  rw [←hi]
  exact Nat.min_le_left _ _

theorem profileRows_rankAt_q (p q m r H : Nat) (b : FixedLabel m r) :
    rankAt (profileRows p q m r H b) q=0 :=
  rankAt_zero_of_rows_le _ _ (profileRows_le_q p q m r H b)

theorem rankAt_zero (rows : List Nat) : rankAt rows 0=rows.sum := by
  simp [rankAt]

/-- Primary partitions in the actual separated decomposition class.
The nilpotents have a largest Jordan chain of size at most q. -/
def fixedPrimaryData (p q m r H : Nat) (hr : r<p) (hq : 0<q) (hH : p≤H) :
    PrimaryData (FixedLabel m r) p where
  rows := profileRows p q m r H
  a := profileA m r
  d := profileD m r
  sorted := profileRows_descending p q m r H
  size b := by
    rw [profileRows_sum p q m r H hr hq hH]
    cases b <;> simp [fixedLabelSize,profileA,profileD]
  remainder b := by cases b <;> simp [profileD] <;> omega

theorem fixedProfileA_sum (m r : Nat) : (∑ b : FixedLabel m r,profileA m r b)=m := by
  rw [Fintype.sum_sum_type]
  simp [profileA]

theorem fixedProfileD_sum (m r : Nat) : (∑ b : FixedLabel m r,profileD m r b)=r := by
  rw [Fintype.sum_sum_type]
  simp only [profileD,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_id,mul_zero,zero_add]
  by_cases h : r=0 <;> simp [extraLabelCount,h]

theorem fixedPrimary_total (p q m r H : Nat) (hr : r<p) (hq : 0<q) (hH : p≤H) :
    (∑ b,((fixedPrimaryData p q m r H hr hq hH).rows b).sum)=m*p+r := by
  simp only [PrimaryData.size,Finset.sum_add_distrib,←Finset.sum_mul]
  change (∑ b : FixedLabel m r,profileA m r b)*p +
      (∑ b : FixedLabel m r,profileD m r b)=_
  rw [fixedProfileA_sum,fixedProfileD_sum]

theorem fixedPrimary_small (p q m r H : Nat) (hr : r<p) (hq : 0<q) (hH : p≤H) :
    SmallCondition (fixedPrimaryData p q m r H hr hq hH) m q := by
  refine ⟨fixedProfileA_sum m r,?_⟩
  intro b
  cases b with
  | inl i =>
    change rankAt (profileRows p q m r H (Sum.inl i)) (q*1)≤0
    rw [Nat.mul_one,profileRows_rankAt_q]
  | inr i =>
    change rankAt (profileRows p q m r H (Sum.inr i)) (q*0)≤r
    rw [Nat.mul_zero,rankAt_zero,profileRows_sum p q m r H hr hq hH]
    rfl

theorem fixedPrimary_high (p q m r H : Nat) (hr : r<p) (hq : 0<q) (hH : p≤H) :
    HighCondition (fixedPrimaryData p q m r H hr hq hH) r q := by
  by_cases h : r≤1
  · exact Or.inl h
  · have hflag : 0<extraLabelCount r := by simp [extraLabelCount,show r≠0 by omega]
    let b : FixedLabel m r := Sum.inr ⟨0,hflag⟩
    refine Or.inr ⟨b,rfl,?_⟩
    change rankAt (profileRows p q m r H b) (q*(0+1))=0
    rw [Nat.zero_add,Nat.mul_one,profileRows_rankAt_q]

theorem fixedPrimary_closure (p q m r H : Nat) (hr : r<p) (hq : 0<q) (hH : p≤H) :
    ClosureConditions (fixedPrimaryData p q m r H hr hq hH) m r q :=
  (common_zero_conditions_iff _ _ _ _ hq (fixedPrimary_total p q m r H hr hq hH)).mp
    ⟨fixedPrimary_small p q m r H hr hq hH, fixedPrimary_high p q m r H hr hq hH⟩

/-! Literal primary blocks of the separated matrix. We prove directly
that the generalized eigenspace kernel is the corresponding coordinate
block: the remaining shifted blocks are invertible because their
eigenvalues differ. -/
section ActualPrimary

abbrev ProfileBlockIndex (p q m r H : Nat) (b : FixedLabel m r) :=
  Σ j : Fin H,Fin (cappedRow (fixedLabelSize p r m b) q j.val)

theorem lowerShift_eq_transpose (n : Nat) :
    lowerShift (K:=ℂ) n=(AVCheck.Jordan.jordan (n:=n)).transpose := by
  ext i j
  rfl

theorem lowerShift_pow_zero (n q : Nat) (h : n≤q) :
    (lowerShift (K:=ℂ) n)^q=0 := by
  rw [lowerShift_eq_transpose,←Matrix.transpose_pow,
    AVCheck.Jordan.nilpotent_powers (AVCheck.Jordan.jordan (n:=n)) n q
      AVCheck.Jordan.jordan_nilpotent h]
  rfl

noncomputable def profileNilpotent (p q m r H : Nat) (b : FixedLabel m r) :
    Matrix (ProfileBlockIndex p q m r H b) (ProfileBlockIndex p q m r H b) ℂ :=
  Matrix.blockDiagonal' (fun j => lowerShift (cappedRow (fixedLabelSize p r m b) q j.val))

theorem profileNilpotent_pow_zero (p q m r H : Nat) (b : FixedLabel m r) :
    (profileNilpotent p q m r H b)^q=0 := by
  rw [profileNilpotent,←Matrix.blockDiagonal'_pow]
  have H' : (fun j : Fin H => lowerShift (K:=ℂ) (cappedRow (fixedLabelSize p r m b) q j.val))^q =
      (0 : ∀ j : Fin H, Matrix (Fin (cappedRow (fixedLabelSize p r m b) q j.val))
        (Fin (cappedRow (fixedLabelSize p r m b) q j.val)) ℂ) := by
    funext j
    exact lowerShift_pow_zero _ q (Nat.min_le_left _ _)
  rw [H']
  simp

noncomputable def profileBlock (p q m r H : Nat) (b : FixedLabel m r) (t : ℂ) :
    Matrix (ProfileBlockIndex p q m r H b) (ProfileBlockIndex p q m r H b) ℂ :=
  Matrix.blockDiagonal' (fun j => jordanBlock (cappedRow (fixedLabelSize p r m b) q j.val) t)

theorem profileBlock_eq (p q m r H : Nat) (b : FixedLabel m r) (t : ℂ) :
    profileBlock p q m r H b t=t • 1+profileNilpotent p q m r H b := by
  unfold profileBlock profileNilpotent
  change Matrix.blockDiagonal'
      (t • (1 : ∀ j : Fin H, Matrix (Fin (cappedRow (fixedLabelSize p r m b) q j.val))
        (Fin (cappedRow (fixedLabelSize p r m b) q j.val)) ℂ)+
        (fun j : Fin H => lowerShift (K:=ℂ) (cappedRow (fixedLabelSize p r m b) q j.val)))=_
  rw [Matrix.blockDiagonal'_add,Matrix.blockDiagonal'_smul,Matrix.blockDiagonal'_one]

noncomputable def shiftedPrimaryBlock (p q m r H : Nat) (t : FixedLabel m r→ℂ)
    (b i : FixedLabel m r) :
    Matrix (ProfileBlockIndex p q m r H i) (ProfileBlockIndex p q m r H i) ℂ :=
  (t i-t b) • 1+profileNilpotent p q m r H i

theorem fixedProfile_shift_blocks (p q m r H : Nat) (t : FixedLabel m r→ℂ)
    (b : FixedLabel m r) :
    fixedProfileJordan p q m r H t-t b • 1 =
      Matrix.blockDiagonal' (shiftedPrimaryBlock p q m r H t b) := by
  change Matrix.blockDiagonal' (fun i => profileBlock p q m r H i (t i))-t b • 1=_
  have E : t b • (1 : Matrix (FixedProfileIndex p q m r H)
      (FixedProfileIndex p q m r H) ℂ) =
      Matrix.blockDiagonal' (t b • (1 : ∀ i : FixedLabel m r,
        Matrix (ProfileBlockIndex p q m r H i) (ProfileBlockIndex p q m r H i) ℂ)) := by
    rw [Matrix.blockDiagonal'_smul,Matrix.blockDiagonal'_one]
  rw [E,←Matrix.blockDiagonal'_sub]
  apply congrArg Matrix.blockDiagonal'
  funext i
  change profileBlock p q m r H i (t i)-t b • 1=shiftedPrimaryBlock p q m r H t b i
  rw [profileBlock_eq,add_sub_right_comm,←sub_smul]
  rfl

theorem shiftedPrimaryBlock_same (p q m r H : Nat) (t : FixedLabel m r→ℂ)
    (b : FixedLabel m r) :
    shiftedPrimaryBlock p q m r H t b b=profileNilpotent p q m r H b := by
  simp [shiftedPrimaryBlock]

theorem scalarMatrix_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ℂ) (hz : z≠0) : IsUnit (z • (1 : Matrix ι ι ℂ)) := by
  rw [←Algebra.algebraMap_eq_smul_one]
  exact (isUnit_iff_ne_zero.mpr hz).map (algebraMap ℂ (Matrix ι ι ℂ))

theorem shiftedPrimaryBlock_other_isUnit (p q m r H : Nat)
    (t : FixedLabel m r→ℂ) (ht : Function.Injective t)
    {b i : FixedLabel m r} (h : i≠b) :
    IsUnit (shiftedPrimaryBlock p q m r H t b i) := by
  unfold shiftedPrimaryBlock
  have hNil : IsNilpotent (profileNilpotent p q m r H i) :=
    ⟨q,profileNilpotent_pow_zero p q m r H i⟩
  have hU : IsUnit ((t i-t b) •
      (1 : Matrix (ProfileBlockIndex p q m r H i) (ProfileBlockIndex p q m r H i) ℂ)) :=
    scalarMatrix_isUnit _ (sub_ne_zero.mpr (fun H => h (ht H)))
  apply hNil.isUnit_add_left_of_commute hU
  change profileNilpotent p q m r H i * ((t i-t b) • 1) =
    ((t i-t b) • 1)*profileNilpotent p q m r H i
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]

theorem blockDiagonal_mulVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι→Type*} [∀ i,Fintype (d i)]
    (B : ∀ i,Matrix (d i) (d i) ℂ) (v : (Σ i,d i)→ℂ) (i : ι) (a : d i) :
    (Matrix.blockDiagonal' B).mulVec v ⟨i,a⟩=(B i).mulVec (fun b=>v ⟨i,b⟩) a := by
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_sigma,Finset.sum_eq_single i]
  · simp [Matrix.blockDiagonal'_apply_eq]
  · intro j hj hne
    apply Finset.sum_eq_zero
    intro b hb
    change Matrix.blockDiagonal' B ⟨i,a⟩ ⟨j,b⟩ * v ⟨j,b⟩=0
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ hne.symm,zero_mul]
  · simp

/-- The q-th generalized eigenspace kernel on the literal separated
matrix is precisely the coordinates with the given eigenvalue label.
The other primary blocks cannot contribute because they are invertible. -/
theorem fixedProfile_primary_kernel (p q m r H : Nat)
    (t : FixedLabel m r→ℂ) (ht : Function.Injective t) (b : FixedLabel m r)
    (v : FixedProfileIndex p q m r H→ℂ) :
    ((fixedProfileJordan p q m r H t-t b • 1)^q).mulVec v=0 ↔
      ∀ i,i≠b→∀ a : ProfileBlockIndex p q m r H i,v ⟨i,a⟩=0 := by
  rw [fixedProfile_shift_blocks,←Matrix.blockDiagonal'_pow]
  constructor
  · intro h i hi
    have hv : ((shiftedPrimaryBlock p q m r H t b i)^q).mulVec
        (fun a => v ⟨i,a⟩)=0 := by
      funext a
      have he := congrFun h ⟨i,a⟩
      rw [blockDiagonal_mulVec_apply] at he
      exact he
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
      ((shiftedPrimaryBlock_other_isUnit p q m r H t ht hi).pow q)
    have he := hinj (hv.trans (Matrix.mulVec_zero _).symm)
    intro a
    exact congrFun he a
  · intro h
    funext x
    rcases x with ⟨i,a⟩
    rw [blockDiagonal_mulVec_apply]
    by_cases hi : i=b
    · subst i
      simp [shiftedPrimaryBlock_same,profileNilpotent_pow_zero,Matrix.zero_mulVec]
    · have he : (fun a : ProfileBlockIndex p q m r H i => v ⟨i,a⟩)=0 := funext (h i hi)
      rw [he,Matrix.mulVec_zero]
      rfl

theorem matrix_shift_intertwining {d : Type*} [Fintype d] [DecidableEq d]
    (A J B : Matrix d d ℂ) (h : A*B=B*J) (z : ℂ) (q : Nat) :
    (A-z • 1)^q*B=B*(J-z • 1)^q := by
  have h₁ : (A-z • 1)*B=B*(J-z • 1) := by
    rw [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,h]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ,pow_succ,mul_assoc,h₁,←mul_assoc,ih,mul_assoc]

/-- For an arbitrary conjugate in the separated class, the actual
primary kernel is transported by the actual invertible matrix witnessing
the class membership. -/
theorem actual_separated_primary_kernel (p q m r H : Nat)
    (t : FixedLabel m r→ℂ) (ht : Function.Injective t)
    (A B : Matrix (FixedProfileIndex p q m r H) (FixedProfileIndex p q m r H) ℂ)
    (hB : IsUnit B) (hAB : A*B=B*fixedProfileJordan p q m r H t)
    (b : FixedLabel m r) (v : FixedProfileIndex p q m r H→ℂ) :
    ((A-t b • 1)^q).mulVec (B.mulVec v)=0 ↔
      ∀ i,i≠b→∀ a : ProfileBlockIndex p q m r H i,v ⟨i,a⟩=0 := by
  rw [Matrix.mulVec_mulVec,matrix_shift_intertwining A _ B hAB,←Matrix.mulVec_mulVec]
  rw [←fixedProfile_primary_kernel p q m r H t ht b]
  constructor
  · intro h
    exact (Matrix.mulVec_injective_iff_isUnit.mpr hB) (h.trans (Matrix.mulVec_zero B).symm)
  · intro h
    rw [h,Matrix.mulVec_zero]

end ActualPrimary

/-! Jordan-basis presentations of actual matrices. The usual Jordan
normal-form theorem supplies such a presentation for a general matrix.
For the separated class we construct it explicitly, rather than treating
the class-check condition as a source assumption. -/
section JordanPresentations

variable {U D : Type*} [Fintype U] [DecidableEq U] [Fintype D] [DecidableEq D]
variable {p : Nat}

/-- All chain coordinates of the actual primary data. -/
abbrev PrimaryJordanIndex (J : PrimaryData U p) := Σ u, PartitionIndex (J.rows u)

noncomputable def primaryJordanBlocks (J : PrimaryData U p) (t : U→ℂ) :
    Matrix (PrimaryJordanIndex J) (PrimaryJordanIndex J) ℂ :=
  Matrix.blockDiagonal' (fun u => Matrix.blockDiagonal'
    (fun j : Fin (J.rows u).length => jordanBlock ((J.rows u).get j) (t u)))

/-- A literal Jordan-basis presentation of A. Distinct eigenvalue
labels and the actual row sizes are tied to A by an invertible
intertwining matrix and a coordinate-index equivalence. This is not
an unconstrained list of hypothetical primary data. -/
def PrimaryPresentation (A : Matrix D D ℂ) (J : PrimaryData U p) (t : U→ℂ) : Prop :=
  Function.Injective t ∧
    ∃ e : PrimaryJordanIndex J≃D,
      A∈matrixOrbit (Matrix.reindex e e (primaryJordanBlocks J t))

theorem profileRows_get (p q m r H : Nat) (b : FixedLabel m r) (j : Fin H) :
    (profileRows p q m r H b).get (finCongr (by simp [profileRows]) j) =
      cappedRow (fixedLabelSize p r m b) q j.val := by
  unfold profileRows
  rw [List.get_ofFn]
  rfl

noncomputable def profileIndexEquiv (p q m r H : Nat) (b : FixedLabel m r) :
    ProfileBlockIndex p q m r H b≃PartitionIndex (profileRows p q m r H b) :=
  Equiv.sigmaCongr (finCongr (by simp [profileRows]))
    (fun j=>finCongr (profileRows_get p q m r H b j).symm)

noncomputable def profileToPrimaryIndex (p q m r H : Nat) (hr : r<p)
    (hq : 0<q) (hH : p≤H) :
    FixedProfileIndex p q m r H ≃ PrimaryJordanIndex (fixedPrimaryData p q m r H hr hq hH) :=
  Equiv.sigmaCongrRight (profileIndexEquiv p q m r H)

theorem profileIndexEquiv_apply (p q m r H : Nat) (b : FixedLabel m r)
    (j : Fin H) (a : Fin (cappedRow (fixedLabelSize p r m b) q j.val)) :
    profileIndexEquiv p q m r H b ⟨j,a⟩ =
      ⟨finCongr (by simp [profileRows]) j,finCongr (profileRows_get p q m r H b j).symm a⟩ := rfl

theorem profileBlock_reindex_rows (p q m r H : Nat) (b : FixedLabel m r) (t : ℂ) :
    Matrix.reindex (profileIndexEquiv p q m r H b) (profileIndexEquiv p q m r H b)
      (profileBlock p q m r H b t) =
    Matrix.blockDiagonal' (fun j : Fin (profileRows p q m r H b).length =>
      jordanBlock ((profileRows p q m r H b).get j) t) := by
  let e := profileIndexEquiv p q m r H b
  ext x y
  obtain ⟨⟨i,a⟩,rfl⟩ := e.surjective x
  obtain ⟨⟨j,b'⟩,rfl⟩ := e.surjective y
  change profileBlock p q m r H b t (e.symm (e ⟨i,a⟩)) (e.symm (e ⟨j,b'⟩))=_
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  dsimp only [e]
  rw [profileIndexEquiv_apply,profileIndexEquiv_apply]
  unfold profileBlock
  by_cases h : i=j
  · subst j
    rw [Matrix.blockDiagonal'_apply_eq,Matrix.blockDiagonal'_apply_eq,
      jordanBlock_apply,jordanBlock_apply]
    simp [Fin.ext_iff]
  · have h' : finCongr (by simp [profileRows]) i≠
        (finCongr (by simp [profileRows]) j : Fin (profileRows p q m r H b).length) :=
      fun hh => h ((finCongr _).injective hh)
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ h,Matrix.blockDiagonal'_apply_ne _ _ _ h']

theorem fixedProfile_reindex_primary (p q m r H : Nat) (hr : r<p) (hq : 0<q)
    (hH : p≤H) (t : FixedLabel m r→ℂ) :
    Matrix.reindex (profileToPrimaryIndex p q m r H hr hq hH)
      (profileToPrimaryIndex p q m r H hr hq hH) (fixedProfileJordan p q m r H t) =
    primaryJordanBlocks (fixedPrimaryData p q m r H hr hq hH) t := by
  unfold profileToPrimaryIndex fixedProfileJordan primaryJordanBlocks
  rw [reindex_blockDiagonal_sigmaCongrRight]
  apply congrArg Matrix.blockDiagonal'
  funext b
  exact profileBlock_reindex_rows p q m r H b (t b)

/-- Actual separated-class matrices carry the fixed primary
presentation whose rank conditions were proved above. -/
theorem fixedTraceZeroClass_primaryPresentation (p q m r H : Nat)
    (hr : r<p) (hq : 0<q) (hH : p≤H)
    (A : Matrix (FixedProfileIndex p q m r H) (FixedProfileIndex p q m r H) ℂ)
    (hA : A∈fixedTraceZeroSeparatedClass p q m r H) :
    ∃ t : FixedLabel m r→ℂ, PrimaryPresentation A
      (fixedPrimaryData p q m r H hr hq hH) t := by
  obtain ⟨htr,t,ht,hOrb⟩ := hA
  refine ⟨t,ht,(profileToPrimaryIndex p q m r H hr hq hH).symm,?_⟩
  rw [←fixedProfile_reindex_primary p q m r H hr hq hH t,reindex_symm_reindex]
  exact hOrb

end JordanPresentations

/-! Actual permutation intertwiners remove the dependence of the
primary representative on the chosen indexing equivalence. -/
section ReindexSimilarity
set_option linter.unusedSectionVars false
variable {D U : Type*} [Fintype D] [DecidableEq D] [Fintype U] [DecidableEq U]

noncomputable def permutationMatrix (e : D≃D) : Matrix D D ℂ :=
  fun i j => if i=e j then 1 else 0

theorem permutation_mul (e : D≃D) (M : Matrix D D ℂ) (i j : D) :
    (permutationMatrix e*M) i j=M (e.symm i) j := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (e.symm i)]
  · simp [permutationMatrix]
  · intro k hk ne
    have h : i≠e k := by
      intro hh
      apply ne
      exact e.eq_symm_apply.mpr hh.symm
    simp [permutationMatrix,h]
  · simp

theorem mul_permutation (e : D≃D) (M : Matrix D D ℂ) (i j : D) :
    (M*permutationMatrix e) i j=M i (e j) := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (e j)]
  · simp [permutationMatrix]
  · intro k hk ne
    simp [permutationMatrix,ne]
  · simp

theorem permutation_mul_inv (e : D≃D) : permutationMatrix e*permutationMatrix e.symm=1 := by
  ext i j
  rw [permutation_mul]
  simp [permutationMatrix,Matrix.one_apply, e.symm.injective.eq_iff]

theorem permutation_isUnit (e : D≃D) : IsUnit (permutationMatrix e) :=
  ⟨⟨_,permutationMatrix e.symm,permutation_mul_inv e,permutation_mul_inv e.symm⟩,rfl⟩

theorem reindex_permutation_intertwines (e : D≃D) (A : Matrix D D ℂ) :
    Matrix.reindex e e A * permutationMatrix e=permutationMatrix e*A := by
  ext i j
  rw [mul_permutation,permutation_mul]
  simp [Matrix.reindex_apply,Matrix.submatrix_apply]

theorem reindex_permutation_orbit (e : D≃D) (A : Matrix D D ℂ) :
    Matrix.reindex e e A∈matrixOrbit A :=
  ⟨permutationMatrix e,permutation_isUnit e,reindex_permutation_intertwines e A⟩

theorem matrixOrbit_trans {A B C : Matrix D D ℂ}
    (hAB : A∈matrixOrbit B) (hBC : B∈matrixOrbit C) : A∈matrixOrbit C := by
  obtain ⟨X,hX,h⟩ := hAB
  obtain ⟨Y,hY,k⟩ := hBC
  refine ⟨X*Y,hX.mul hY,?_⟩
  rw [←mul_assoc A X Y,h,mul_assoc,k,←mul_assoc]

theorem reindex_change_of_coordinates (e f : U≃D) (A : Matrix U U ℂ) :
    Matrix.reindex e e A∈matrixOrbit (Matrix.reindex f f A) := by
  have H := reindex_permutation_orbit (f.symm.trans e) (Matrix.reindex f f A)
  have E : f.trans (f.symm.trans e)=e := by ext x; simp
  rw [←reindex_trans_apply,E] at H
  exact H

/-- The trace of an actual Jordan presentation is the weighted
sum of its primary eigenvalues with their full dimensions. -/
theorem primaryJordanBlocks_trace {p : Nat} (J : PrimaryData U p) (t : U→ℂ) :
    Matrix.trace (primaryJordanBlocks J t)=∑ u, ((J.rows u).sum:ℂ)*t u := by
  rw [primaryJordanBlocks, Matrix.trace_blockDiagonal']
  apply Finset.sum_congr rfl
  intro u hu
  rw [Matrix.trace_blockDiagonal']
  simp only [jordanBlock_trace]
  rw [←Finset.sum_mul,←Nat.cast_sum,←List.sum_ofFn,List.ofFn_get]

theorem primaryPresentation_trace {p : Nat} {A : Matrix D D ℂ}
    {J : PrimaryData U p} {t : U→ℂ} (h : PrimaryPresentation A J t) :
    Matrix.trace A=∑ u, ((J.rows u).sum:ℂ)*t u := by
  obtain ⟨_,e,B,hB,hAB⟩ := h
  rw [trace_eq_of_intertwines A _ B hB hAB,trace_reindex_equiv,primaryJordanBlocks_trace]

end ReindexSimilarity

/-! Identification of the canonical target representative with any
actual Jordan basis. Neither the fixed class check nor the chosen
canonical index equivalence is a further source premise. -/
section TargetIdentification
variable {U : Type*} [Fintype U] [DecidableEq U] {p : Nat}
set_option linter.unusedSectionVars false

noncomputable def primarySizedEquiv (J : PrimaryData U p) :
    PrimaryJordanIndex J≃Σ v,Fin (J.rows v).sum :=
  Equiv.sigmaCongrRight (fun v => partitionIndexEquiv (J.rows v) (J.rows v).sum rfl)

theorem actualPrimaryMatrix_reindex (J : PrimaryData U p) (t : U→ℂ) :
    actualPrimaryMatrix J t =
      Matrix.reindex (primarySizedEquiv J) (primarySizedEquiv J) (primaryJordanBlocks J t) := by
  rw [primarySizedEquiv,primaryJordanBlocks,reindex_blockDiagonal_sigmaCongrRight]
  rfl

noncomputable def canonicalTargetEquiv (J : PrimaryData U p) (m r q H : Nat)
    (hq : 0<q) (hH : p≤H)
    (ht : (∑ v,(J.rows v).sum)=m*p+r) (hc : ClosureConditions J m r q) :
    PrimaryJordanIndex J≃FixedProfileIndex p q m r H :=
  ((primarySizedEquiv J).trans (allocatedToPrimarySized J q H hq hH).symm).trans
    (allocatedToFixedProfile J m r q H ht hc)

theorem fixedTargetMatrix_reindex_primary (J : PrimaryData U p) (m r q H : Nat)
    (hq : 0<q) (hH : p≤H)
    (ht : (∑ v,(J.rows v).sum)=m*p+r) (hc : ClosureConditions J m r q) (t : U→ℂ) :
    fixedTargetMatrix J m r q H hq hH ht hc t=
      Matrix.reindex (canonicalTargetEquiv J m r q H hq hH ht hc)
        (canonicalTargetEquiv J m r q H hq hH ht hc) (primaryJordanBlocks J t) := by
  rw [fixedTargetMatrix,allocatedTargetMatrix,actualPrimaryMatrix_reindex,
    ←reindex_trans_apply,←reindex_trans_apply]
  rfl

theorem primaryPresentation_implies_fixedTarget_orbit (J : PrimaryData U p)
    (m r q H : Nat) (hq : 0<q) (hH : p≤H)
    (ht : (∑ v,(J.rows v).sum)=m*p+r) (hc : ClosureConditions J m r q)
    (t : U→ℂ)
    (A : Matrix (FixedProfileIndex p q m r H) (FixedProfileIndex p q m r H) ℂ)
    (hA : PrimaryPresentation A J t) :
    A∈matrixOrbit (fixedTargetMatrix J m r q H hq hH ht hc t) := by
  obtain ⟨_,e,hAe⟩ := hA
  rw [fixedTargetMatrix_reindex_primary]
  exact matrixOrbit_trans hAe (reindex_change_of_coordinates e _ _)

theorem primaryPresentation_total {D : Type*} [Fintype D] [DecidableEq D]
    (A : Matrix D D ℂ) (J : PrimaryData U p) (t : U→ℂ)
    (h : PrimaryPresentation A J t) :
    (∑ v,(J.rows v).sum)=Fintype.card D := by
  obtain ⟨_,e,_⟩ := h
  have hc := Fintype.card_congr e
  unfold PrimaryJordanIndex at hc
  rw [Fintype.card_sigma] at hc
  simpa only [partitionIndex_card] using hc

theorem fixedProfileIndex_card (p q m r H : Nat) (hr : r<p) (hq : 0<q) (hH : p≤H) :
    Fintype.card (FixedProfileIndex p q m r H)=m*p+r := by
  rw [Fintype.card_congr (profileToPrimaryIndex p q m r H hr hq hH)]
  unfold PrimaryJordanIndex
  rw [Fintype.card_sigma]
  simp only [partitionIndex_card]
  exact fixedPrimary_total p q m r H hr hq hH

theorem allocatedIndex_card (J : PrimaryData U p) (q H : Nat) (hq : 0<q) (hH : p≤H) :
    Fintype.card (AllocatedIndex J q H)=∑ v,(J.rows v).sum := by
  rw [Fintype.card_congr (allocatedToPrimarySized J q H hq hH),Fintype.card_sigma]
  simp

theorem allocatedIndex_nonempty (J : PrimaryData U p) (m r q H : Nat)
    (hq : 0<q) (hH : p≤H) (hp : 0<p) (hm : 0<m)
    (ht : (∑ v,(J.rows v).sum)=m*p+r) : Nonempty (AllocatedIndex J q H) := by
  apply Fintype.card_pos_iff.mp
  rw [allocatedIndex_card J q H hq hH,ht]
  have hh := Nat.mul_pos hm hp
  omega

end TargetIdentification

/-! Final matrix common-locus splice. Source symbol reads are stated on
actual Jordan presentations. The high test is, as in the manuscript,
only applicable after the small test. No classCheck, closureRead or
canonical Jordan index matching is now required from the source. -/
section FinalMatrixLocus
open AVCheck.ActualMatrixCertificate AVCheck.Symbols

variable {D M : Type*} [Fintype D] [DecidableEq D] [AddCommGroup M] [Module ℂ M]

/-- Exact external symbol inputs on an actual matrix Jordan presentation.
The presentation must identify the literal matrix, not merely supply
an arbitrary partition list. -/
structure MatrixSymbolTests (p m r q : Nat)
    (π : M→ₗ[ℂ] MvPolynomial (D×D) ℂ) (S T : Set M) : Prop where
  small : ∀ (U : Type) [Fintype U] [DecidableEq U] (A : Matrix D D ℂ)
    (J : PrimaryData U p) (t : U→ℂ), PrimaryPresentation A J t →
      (A∈matrixSeedZero π S ↔ SmallCondition J m q)
  high : ∀ (U : Type) [Fintype U] [DecidableEq U] (A : Matrix D D ℂ)
    (J : PrimaryData U p) (t : U→ℂ), PrimaryPresentation A J t →
      SmallCondition J m q → (A∈matrixSeedZero π T ↔ HighCondition J r q)

theorem fixedTraceZeroClass_symbolCheck
    (p q m r H : Nat) (hr : r<p) (hq : 0<q) (hH : p≤H)
    (π : M→ₗ[ℂ] MvPolynomial
      (FixedProfileIndex p q m r H×FixedProfileIndex p q m r H) ℂ) (S T : Set M)
    (reads : MatrixSymbolTests p m r q π S T)
    (A : Matrix (FixedProfileIndex p q m r H) (FixedProfileIndex p q m r H) ℂ)
    (hA : A∈fixedTraceZeroSeparatedClass p q m r H) :
    A∈matrixSeedZero π S∩matrixSeedZero π T := by
  obtain ⟨t,hp⟩ := fixedTraceZeroClass_primaryPresentation p q m r H hr hq hH A hA
  let J := fixedPrimaryData p q m r H hr hq hH
  have hs : SmallCondition J m q := fixedPrimary_small p q m r H hr hq hH
  have hh : HighCondition J r q := fixedPrimary_high p q m r H hr hq hH
  exact ⟨(reads.small (FixedLabel m r) A J t hp).mpr hs,
    (reads.high (FixedLabel m r) A J t hp hs).mpr hh⟩

theorem fixedTraceZeroClass_closure_seedZero
    (p q m r H : Nat) (hr : r<p) (hq : 0<q) (hH : p≤H)
    (π : M→ₗ[ℂ] MvPolynomial
      (FixedProfileIndex p q m r H×FixedProfileIndex p q m r H) ℂ) (S T : Set M)
    (reads : MatrixSymbolTests p m r q π S T) :
    polynomialClosure (fixedTraceZeroSeparatedClass (K:=ℂ) p q m r H)⊆
      matrixSeedZero π (S∪T) ∩ traceZeroMatrices := by
  intro A hA
  refine ⟨closure_subset_matrixSeedZero π (S∪T) _ ?_ hA,closure_traceZero _ ?_ hA⟩
  · rw [matrixSeedZero_union]
    exact fun B hB => fixedTraceZeroClass_symbolCheck p q m r H hr hq hH π S T reads B hB
  · exact fun B hB => hB.1

/-- The actual nonadmissible common-zero theorem in the fixed-profile
matrix affine space, with explicit source inputs only for the symbol
tests, ordinary Jordan normal form of a general matrix and the
standard nilpotent dominance theorem. The entire separated-class check,
coalescence and trace correction, all matrix reindexing, and closure
assembly are derived in the verified chain. -/
theorem actual_fixedProfile_matrix_common_locus
    (source : NilpotentDominanceSource ℂ)
    (p q m r H : Nat) (hr : r<p) (hq : 0<q) (hH : p≤H) (hm : 0<m)
    (action : ℕ → (FixedProfileIndex p q m r H×FixedProfileIndex p q m r H) → M→ₗ[ℂ] M)
    (π : M→ₗ[ℂ] MvPolynomial
      (FixedProfileIndex p q m r H×FixedProfileIndex p q m r H) ℂ) (S T : Set M)
    (hfirst : ∀ i v,π (action 0 i v)=MvPolynomial.X i*π v)
    (hlower : ∀ j i v,π (action (j+1) i v)=0)
    (reads : MatrixSymbolTests p m r q π S T)
    (V : Matrix (FixedProfileIndex p q m r H) (FixedProfileIndex p q m r H) ℂ → Type)
    [∀ A,Fintype (V A)] [∀ A,DecidableEq (V A)]
    (J : ∀ A,PrimaryData (V A) p) (t : ∀ A,V A→ℂ)
    (normalForm : ∀ A,A∈traceZeroMatrices→PrimaryPresentation A (J A) (t A)) :
    matrixIdealZero (projectedIdeal action π (S∪T) hfirst)∩traceZeroMatrices =
      polynomialClosure (fixedTraceZeroSeparatedClass (K:=ℂ) p q m r H) := by
  rw [matrixProjectedIdeal_zero action π _ hfirst hlower]
  apply Set.Subset.antisymm
  · rw [matrixSeedZero_union]
    rintro A ⟨⟨hs,hh⟩,hz⟩
    have hp := normalForm A hz
    have hsmall := (reads.small (V A) A (J A) (t A) hp).mp hs
    have hhigh := (reads.high (V A) A (J A) (t A) hp hsmall).mp hh
    have htotal := primaryPresentation_total A (J A) (t A) hp
    rw [fixedProfileIndex_card p q m r H hr hq hH] at htotal
    have hc := (common_zero_conditions_iff (J A) m r q hq htotal).mp ⟨hsmall,hhigh⟩
    have htrace := primaryPresentation_trace hp
    change Matrix.trace A=0 at hz
    rw [hz] at htrace
    have htrace' := htrace.symm
    letI : Nonempty (AllocatedIndex (J A) q H) :=
      allocatedIndex_nonempty (J A) m r q H hq hH (by omega) hm htotal
    apply primaryData_actual_fixedMatrix_reverse_inclusion source (J A) m r q H hq hH (t A)
      htotal hc htrace' A
    exact primaryPresentation_implies_fixedTarget_orbit (J A) m r q H hq hH htotal hc (t A) A hp
  · exact fixedTraceZeroClass_closure_seedZero p q m r H hr hq hH π S T reads

end FinalMatrixLocus

/-! Centralizer dimension input: actual Hom between two Jordan chains.
A chain of length b is generated by the first standard vector. An
intertwiner is therefore determined by one vector in ker N_a^b. The
kernel consists of the last min(a,b) coordinates. We implement both
linear identifications. -/
section ChainHomDimension

noncomputable def chainHom (a b : Nat) : Submodule ℂ (Matrix (Fin a) (Fin b) ℂ) where
  carrier := {M | lowerShift (K:=ℂ) a*M=M*lowerShift (K:=ℂ) b}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hx hy
    change lowerShift (K:=ℂ) a*X=X*lowerShift (K:=ℂ) b at hx
    change lowerShift (K:=ℂ) a*Y=Y*lowerShift (K:=ℂ) b at hy
    change lowerShift (K:=ℂ) a*(X+Y)=(X+Y)*lowerShift (K:=ℂ) b
    rw [Matrix.mul_add,Matrix.add_mul,hx,hy]
  smul_mem' := by
    intro z X hx
    change lowerShift (K:=ℂ) a*X=X*lowerShift (K:=ℂ) b at hx
    change lowerShift (K:=ℂ) a*(z • X)=(z • X)*lowerShift (K:=ℂ) b
    rw [Matrix.mul_smul,Matrix.smul_mul,hx]

noncomputable def chainKernel (a b : Nat) : Submodule ℂ (Fin a→ℂ) :=
  LinearMap.ker (((lowerShift (K:=ℂ) a)^b).mulVecLin)

theorem mul_lowerShift_rect_apply (a b : Nat) (M : Matrix (Fin a) (Fin b) ℂ)
    (i : Fin a) (j : Fin b) :
    (M*lowerShift (K:=ℂ) b) i j=if h : j.val+1<b then M i ⟨j.val+1,h⟩ else 0 := by
  rw [Matrix.mul_apply]
  by_cases hj : j.val+1<b
  · rw [dif_pos hj]
    let k : Fin b := ⟨j.val+1,hj⟩
    rw [Finset.sum_eq_single k]
    · simp [lowerShift,k]
    · intro l hl hne
      have hn : l.val≠j.val+1 := fun h=>hne (Fin.ext h)
      simp [lowerShift,hn]
    · simp
  · rw [dif_neg hj]
    apply Finset.sum_eq_zero
    intro k hk
    have hn : k.val≠j.val+1 := by omega
    simp [lowerShift,hn]

theorem chainHom_column_step (a b : Nat) (M : chainHom a b) (j : Fin b) :
    (lowerShift (K:=ℂ) a).mulVec (fun i => (M:Matrix (Fin a) (Fin b) ℂ) i j) =
      (if h : j.val+1<b then (fun i => (M:Matrix (Fin a) (Fin b) ℂ) i ⟨j.val+1,h⟩) else 0) := by
  funext i
  have h := congrArg (fun A : Matrix (Fin a) (Fin b) ℂ => A i j) M.property
  change (lowerShift (K:=ℂ) a*(M:Matrix (Fin a) (Fin b) ℂ)) i j=
    ((M:Matrix (Fin a) (Fin b) ℂ)*lowerShift (K:=ℂ) b) i j at h
  rw [mul_lowerShift_rect_apply] at h
  by_cases hj : j.val+1<b
  · simp only [dif_pos hj] at h ⊢
    exact h
  · simp only [dif_neg hj] at h ⊢
    exact h

theorem chainHom_column_formula (a b : Nat) (M : chainHom a (b+1)) (j : Fin (b+1)) :
    (fun i => (M:Matrix (Fin a) (Fin (b+1)) ℂ) i j) =
      ((lowerShift (K:=ℂ) a)^j.val).mulVec (fun i => (M:Matrix (Fin a) (Fin (b+1)) ℂ) i 0) := by
  induction j using Fin.induction with
  | zero => simp [Matrix.one_mulVec]
  | succ j ih =>
    have h := chainHom_column_step a (b+1) M j.castSucc
    have H : j.castSucc.val+1<b+1 := by have := j.isLt; simp
    rw [dif_pos H] at h
    change (lowerShift (K:=ℂ) a).mulVec (fun i => (M:Matrix (Fin a) (Fin (b+1)) ℂ) i j.castSucc) =
      (fun i => (M:Matrix (Fin a) (Fin (b+1)) ℂ) i j.succ) at h
    rw [←h,ih,Matrix.mulVec_mulVec,←pow_succ']
    rfl

theorem chainHom_first_column_kernel (a b : Nat) (M : chainHom a (b+1)) :
    (fun i => (M:Matrix (Fin a) (Fin (b+1)) ℂ) i 0)∈chainKernel a (b+1) := by
  change ((lowerShift (K:=ℂ) a)^(b+1)).mulVec _=0
  have h := chainHom_column_step a (b+1) M (Fin.last b)
  have H : ¬(Fin.last b).val+1<b+1 := by simp
  rw [dif_neg H,chainHom_column_formula,Matrix.mulVec_mulVec,←pow_succ'] at h
  exact h

noncomputable def chainFirstColumn (a b : Nat) :
    chainHom a (b+1) →ₗ[ℂ] chainKernel a (b+1) where
  toFun M := ⟨fun i => (M:Matrix (Fin a) (Fin (b+1)) ℂ) i 0,
    chainHom_first_column_kernel a b M⟩
  map_add' X Y := by apply Subtype.ext; funext i; rfl
  map_smul' c X := by apply Subtype.ext; funext i; rfl

theorem chainFirstColumn_injective (a b : Nat) :
    Function.Injective (chainFirstColumn a b) := by
  intro M N h
  apply Subtype.ext
  ext i j
  have h' : (fun i => (M:Matrix (Fin a) (Fin (b+1)) ℂ) i 0) =
      (fun i => (N:Matrix (Fin a) (Fin (b+1)) ℂ) i 0) := congrArg Subtype.val h
  exact congrFun ((chainHom_column_formula a b M j).trans
    ((congrArg (((lowerShift (K:=ℂ) a)^j.val).mulVec) h').trans
      (chainHom_column_formula a b N j).symm)) i

noncomputable def columnsFromKernel (a b : Nat) (v : Fin a→ℂ) :
    Matrix (Fin a) (Fin (b+1)) ℂ :=
  fun i j => ((lowerShift (K:=ℂ) a)^j.val).mulVec v i

theorem columnsFromKernel_mem (a b : Nat) (v : chainKernel a (b+1)) :
    columnsFromKernel a b v∈chainHom a (b+1) := by
  change lowerShift (K:=ℂ) a*columnsFromKernel a b v=columnsFromKernel a b v*lowerShift (K:=ℂ) (b+1)
  ext i j
  rw [mul_lowerShift_rect_apply]
  have H : (lowerShift (K:=ℂ) a*columnsFromKernel a b v) i j =
      ((lowerShift (K:=ℂ) a)*((lowerShift (K:=ℂ) a)^j.val)).mulVec v i := by
    rw [←Matrix.mulVec_mulVec]
    rfl
  rw [H,←pow_succ']
  by_cases hj : j.val+1<b+1
  · rw [dif_pos hj]
    rfl
  · rw [dif_neg hj]
    have he : j.val+1=b+1 := by have := j.isLt; omega
    rw [he]
    exact congrFun v.property i

theorem chainFirstColumn_surjective (a b : Nat) :
    Function.Surjective (chainFirstColumn a b) := by
  intro v
  refine ⟨⟨columnsFromKernel a b v,columnsFromKernel_mem a b v⟩,?_⟩
  apply Subtype.ext
  funext i
  change ((lowerShift (K:=ℂ) a)^(0:Nat)).mulVec (v : Fin a→ℂ) i=(v : Fin a→ℂ) i
  rw [pow_zero,Matrix.one_mulVec]

noncomputable def chainHomEquivKernel (a b : Nat) :
    chainHom a (b+1)≃ₗ[ℂ]chainKernel a (b+1) :=
  LinearEquiv.ofBijective (chainFirstColumn a b)
    ⟨chainFirstColumn_injective a b,chainFirstColumn_surjective a b⟩

/-- Lower-shift matrix powers read the coordinate b places earlier. -/
theorem lowerShift_pow_mulVec (a b : Nat) (v : Fin a→ℂ) (i : Fin a) :
    ((lowerShift (K:=ℂ) a)^b).mulVec v i =
      if h : b ≤ i.val then v ⟨i.val-b,by omega⟩ else 0 := by
  rw [lowerShift_eq_transpose,←Matrix.transpose_pow,AVCheck.Jordan.jordan_pow]
  unfold Matrix.mulVec dotProduct
  change (∑ j : Fin a,(if i.val=j.val+b then (1:ℂ) else 0)*v j)=_
  by_cases hi : b ≤ i.val
  · rw [dif_pos hi]
    let j : Fin a := ⟨i.val-b,by omega⟩
    have he : i.val=j.val+b := by dsimp [j]; omega
    rw [Finset.sum_eq_single j]
    · change (if i.val=j.val+b then (1:ℂ) else 0)*v j=v j
      rw [if_pos he,one_mul]
    · intro k hk hne
      have H : i.val≠k.val+b := by
        intro h
        apply hne
        apply Fin.ext
        dsimp [j]
        omega
      simp [H]
    · simp
  · rw [dif_neg hi]
    apply Finset.sum_eq_zero
    intro j hj
    have h : i.val≠j.val+b := by omega
    simp [h]

theorem mem_chainKernel_iff (a b : Nat) (v : Fin a→ℂ) :
    v∈chainKernel a b ↔ ∀ i : Fin a,i.val<a-b→v i=0 := by
  change ((lowerShift (K:=ℂ) a)^b).mulVec v=0 ↔ _
  constructor
  · intro h i hi
    let j : Fin a := ⟨i.val+b,by omega⟩
    have he := congrFun h j
    rw [lowerShift_pow_mulVec,dif_pos (by dsimp [j]; omega : b ≤ j.val)] at he
    have H : (⟨j.val-b,by omega⟩ : Fin a)=i := by
      apply Fin.ext
      dsimp [j]
      omega
    rwa [H] at he
  · intro h
    funext i
    rw [lowerShift_pow_mulVec]
    by_cases hi : b ≤ i.val
    · rw [dif_pos hi]
      exact h _ (by change i.val-b<a-b; have := i.isLt; omega)
    · rw [dif_neg hi]
      rfl

def kernelTailRestriction (a b : Nat) (v : chainKernel a b) :
    Fin (min a b)→ℂ :=
  fun i => (v : Fin a→ℂ) ⟨a-b+i.val,by have := i.isLt; omega⟩

def kernelTailExtension (a b : Nat) (v : Fin (min a b)→ℂ) : Fin a→ℂ :=
  fun i=> if h : a-b ≤ i.val then v ⟨i.val-(a-b),by
    have hlt := i.isLt
    omega⟩ else 0

theorem kernelTailExtension_mem (a b : Nat) (v : Fin (min a b)→ℂ) :
    kernelTailExtension a b v∈chainKernel a b := by
  apply (mem_chainKernel_iff a b _).mpr
  intro i hi
  simp [kernelTailExtension,show ¬a-b ≤ i.val by omega]

noncomputable def chainKernelEquivTail (a b : Nat) :
    chainKernel a b≃ₗ[ℂ](Fin (min a b)→ℂ) where
  toFun := kernelTailRestriction a b
  invFun := fun v => ⟨kernelTailExtension a b v,kernelTailExtension_mem a b v⟩
  left_inv := by
    intro v
    apply Subtype.ext
    funext i
    change kernelTailExtension a b (kernelTailRestriction a b v) i=(v : Fin a→ℂ) i
    by_cases hi : a-b ≤ i.val
    · simp only [kernelTailExtension,dif_pos hi,kernelTailRestriction]
      apply congrArg (v : Fin a→ℂ)
      apply Fin.ext
      change a-b+(i.val-(a-b))=i.val
      omega
    · simp only [kernelTailExtension,dif_neg hi]
      exact ((mem_chainKernel_iff a b _).mp v.property i (by omega)).symm
  right_inv := by
    intro v
    funext i
    change kernelTailExtension a b v ⟨a-b+i.val,by have := i.isLt; omega⟩=v i
    simp only [kernelTailExtension]
    have h : a-b ≤ a-b+i.val := by omega
    rw [dif_pos h]
    apply congrArg v
    apply Fin.ext
    change a-b+i.val-(a-b)=i.val
    omega
  map_add' x y := by funext i; rfl
  map_smul' c x := by funext i; rfl

theorem chainKernel_finrank (a b : Nat) :
    Module.finrank ℂ (chainKernel a b)=min a b := by
  rw [(chainKernelEquivTail a b).finrank_eq,Module.finrank_pi,Fintype.card_fin]

/-- Actual Hom(J_b,J_a) has complex dimension min(a,b). -/
theorem chainHom_finrank (a b : Nat) : Module.finrank ℂ (chainHom a b)=min a b := by
  cases b with
  | zero =>
    rw [Nat.min_zero]
    apply (finrank_zero_iff_forall_zero).mpr
    intro M
    apply Subtype.ext
    ext i j
    exact Fin.elim0 j
  | succ b =>
    rw [(chainHomEquivKernel a b).finrank_eq,chainKernel_finrank]

end ChainHomDimension

/-! Actual centralizers of collections of Jordan chains. The space of
intertwiners of a block-diagonal matrix is the product of the rectangular
intertwiner spaces of all pairs of blocks. Distinct eigenvalues force
the off-eigenvalue rectangular blocks to vanish. -/
section CentralizerBlocks
variable {a b : Type*} [Fintype a] [Fintype b]

noncomputable def matrixIntertwiner (A : Matrix a a ℂ) (B : Matrix b b ℂ) :
    Submodule ℂ (Matrix a b ℂ) where
  carrier := {X | A*X=X*B}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hx hy
    change A*X=X*B at hx
    change A*Y=Y*B at hy
    change A*(X+Y)=(X+Y)*B
    rw [Matrix.mul_add,Matrix.add_mul,hx,hy]
  smul_mem' := by
    intro z X hx
    change A*X=X*B at hx
    change A*(z • X)=(z • X)*B
    rw [Matrix.mul_smul,Matrix.smul_mul,hx]

noncomputable abbrev matrixCentralizer (A : Matrix a a ℂ) := matrixIntertwiner A A

variable [DecidableEq a] [DecidableEq b]

theorem rectangular_shift_pow (A : Matrix a a ℂ) (B : Matrix b b ℂ) (X : Matrix a b ℂ)
    (h : A*X=X*B) (z : ℂ) (q : Nat) :
    (A-z • 1)^q*X=X*(B-z • 1)^q := by
  have h₁ : (A-z • 1)*X=X*(B-z • 1) := by
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one,h]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ,pow_succ,Matrix.mul_assoc,h₁,←Matrix.mul_assoc,ih,Matrix.mul_assoc]

/-- A rectangular intertwiner vanishes when the first shifted matrix
is a unit and the second shifted matrix is nilpotent. -/
theorem matrixIntertwiner_eq_bot_of_shift (A : Matrix a a ℂ) (B : Matrix b b ℂ)
    (z : ℂ) (q : Nat) (hA : IsUnit (A-z • 1)) (hB : (B-z • 1)^q=0) :
    matrixIntertwiner A B=⊥ := by
  apply le_antisymm _ bot_le
  intro X hX
  change A*X=X*B at hX
  have H := rectangular_shift_pow A B X hX z q
  rw [hB,Matrix.mul_zero] at H
  obtain ⟨U,hU⟩ := hA.pow q
  rw [←hU] at H
  have he : (↑(U⁻¹) : Matrix a a ℂ)*(↑U : Matrix a a ℂ)=1 := U.inv_val
  have H' : X=0 := by
    calc
      X = ((↑(U⁻¹) : Matrix a a ℂ)*(↑U : Matrix a a ℂ))*X := by rw [he,Matrix.one_mul]
      _ = (↑(U⁻¹) : Matrix a a ℂ)*((↑U : Matrix a a ℂ)*X) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [H,Matrix.mul_zero]
  simp [H']

theorem jordanBlock_sub_same (n : Nat) (u : ℂ) :
    jordanBlock n u-u • 1=lowerShift (K:=ℂ) n := by
  unfold jordanBlock
  rw [add_sub_cancel_left]

theorem jordanBlock_sub_other_isUnit (n : Nat) {u v : ℂ} (h : u≠v) :
    IsUnit (jordanBlock n u-v • 1) := by
  rw [jordanBlock,add_sub_right_comm,←sub_smul]
  have H : IsNilpotent (lowerShift (K:=ℂ) n) := ⟨n,lowerShift_pow_zero n n (le_refl n)⟩
  apply H.isUnit_add_left_of_commute (scalarMatrix_isUnit _ (sub_ne_zero.mpr h))
  change lowerShift n*((u-v) • 1)=((u-v) • 1)*lowerShift n
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]

theorem same_eigen_intertwiner_eq (n l : Nat) (u : ℂ) :
    matrixIntertwiner (jordanBlock n u) (jordanBlock l u)=chainHom n l := by
  ext X
  change ((u • 1+lowerShift (K:=ℂ) n)*X=X*(u • 1+lowerShift (K:=ℂ) l)) ↔
    lowerShift (K:=ℂ) n*X=X*lowerShift (K:=ℂ) l
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  exact add_left_cancel_iff

theorem jordanBlock_intertwiner_finrank (n l : Nat) (u v : ℂ) :
    Module.finrank ℂ (matrixIntertwiner (jordanBlock n u) (jordanBlock l v)) =
      if u=v then min n l else 0 := by
  by_cases h : u=v
  · subst v
    rw [same_eigen_intertwiner_eq,if_pos rfl,chainHom_finrank]
  · rw [if_neg h,matrixIntertwiner_eq_bot_of_shift _ _ v l
      (jordanBlock_sub_other_isUnit n h) (by rw [jordanBlock_sub_same]; exact lowerShift_pow_zero l l (le_refl l)),
      finrank_bot]

end CentralizerBlocks

section BlockDiagonalCentralizer
set_option linter.unusedSectionVars false
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {d : I→Type*} [∀ i,Fintype (d i)] [∀ i,DecidableEq (d i)]

def matrixBlock (M : Matrix (Σ i,d i) (Σ i,d i) ℂ) (i j : I) :
    Matrix (d i) (d j) ℂ := fun a b => M ⟨i,a⟩ ⟨j,b⟩

def assembleBlocks (F : ∀ ij : I×I, Matrix (d ij.1) (d ij.2) ℂ) :
    Matrix (Σ i,d i) (Σ i,d i) ℂ :=
  fun x y => F (x.1,y.1) x.2 y.2

theorem blockDiagonal_mul_block
    (A : ∀ i,Matrix (d i) (d i) ℂ) (M : Matrix (Σ i,d i) (Σ i,d i) ℂ)
    (i j : I) :
    matrixBlock (Matrix.blockDiagonal' A*M) i j=A i*matrixBlock M i j := by
  ext a b
  change (Matrix.blockDiagonal' A*M) ⟨i,a⟩ ⟨j,b⟩=_
  rw [Matrix.mul_apply,Fintype.sum_sigma,Finset.sum_eq_single i,Matrix.mul_apply]
  · simp [matrixBlock,Matrix.blockDiagonal'_apply_eq]
  · intro k hk hne
    apply Finset.sum_eq_zero
    intro c hc
    change Matrix.blockDiagonal' A ⟨i,a⟩ ⟨k,c⟩ * M ⟨k,c⟩ ⟨j,b⟩=0
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ hne.symm,zero_mul]
  · simp

theorem mul_blockDiagonal_block
    (A : ∀ i,Matrix (d i) (d i) ℂ) (M : Matrix (Σ i,d i) (Σ i,d i) ℂ)
    (i j : I) :
    matrixBlock (M*Matrix.blockDiagonal' A) i j=matrixBlock M i j*A j := by
  ext a b
  change (M*Matrix.blockDiagonal' A) ⟨i,a⟩ ⟨j,b⟩=_
  rw [Matrix.mul_apply,Fintype.sum_sigma,Finset.sum_eq_single j,Matrix.mul_apply]
  · simp [matrixBlock,Matrix.blockDiagonal'_apply_eq]
  · intro k hk hne
    apply Finset.sum_eq_zero
    intro c hc
    change M ⟨i,a⟩ ⟨k,c⟩ * Matrix.blockDiagonal' A ⟨k,c⟩ ⟨j,b⟩=0
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ hne,mul_zero]
  · simp

theorem blockCentralizer_iff (A : ∀ i, Matrix (d i) (d i) ℂ)
    (M : Matrix (Σ i,d i) (Σ i,d i) ℂ) :
    M∈matrixCentralizer (Matrix.blockDiagonal' A) ↔
      ∀ i j,matrixBlock M i j∈matrixIntertwiner (A i) (A j) := by
  change Matrix.blockDiagonal' A*M=M*Matrix.blockDiagonal' A ↔
    ∀ i j,A i*matrixBlock M i j=matrixBlock M i j*A j
  constructor
  · intro h i j
    rw [←blockDiagonal_mul_block,←mul_blockDiagonal_block,h]
  · intro h
    ext x y
    rcases x with ⟨i,a⟩
    rcases y with ⟨j,b⟩
    have H := h i j
    rw [←blockDiagonal_mul_block,←mul_blockDiagonal_block] at H
    exact congrArg (fun X : Matrix (d i) (d j) ℂ => X a b) H

noncomputable def blockCentralizerEquiv (A : ∀ i,Matrix (d i) (d i) ℂ) :
    matrixCentralizer (Matrix.blockDiagonal' A) ≃ₗ[ℂ]
      (∀ ij : I×I, matrixIntertwiner (A ij.1) (A ij.2)) where
  toFun M ij := ⟨matrixBlock M ij.1 ij.2,(blockCentralizer_iff A _).mp M.property _ _⟩
  invFun f := ⟨assembleBlocks (fun ij => f ij), (blockCentralizer_iff A _).mpr (fun i j =>
    (f (i,j)).property)⟩
  left_inv := by
    intro M
    apply Subtype.ext
    ext x y
    rfl
  right_inv := by
    intro f
    funext ij
    apply Subtype.ext
    rfl
  map_add' X Y := by funext ij; apply Subtype.ext; rfl
  map_smul' c X := by funext ij; apply Subtype.ext; rfl

theorem blockCentralizer_finrank (A : ∀ i,Matrix (d i) (d i) ℂ) :
    Module.finrank ℂ (matrixCentralizer (Matrix.blockDiagonal' A)) =
      ∑ i,∑ j,Module.finrank ℂ (matrixIntertwiner (A i) (A j)) := by
  rw [(blockCentralizerEquiv A).finrank_eq,Module.finrank_pi_fintype,Fintype.sum_prod_type]

/-- Dimension of the actual centralizer of a direct sum of Jordan blocks.
Different eigenvalues contribute no cross-chain homomorphisms. -/
theorem blockJordanCentralizer_finrank (size : I→Nat) (u : I→ℂ) :
    Module.finrank ℂ (matrixCentralizer (Matrix.blockDiagonal'
      (fun i => jordanBlock (size i) (u i)))) =
      ∑ i,∑ j,if u i=u j then min (size i) (size j) else 0 := by
  rw [blockCentralizer_finrank]
  simp only [jordanBlock_intertwiner_finrank]

/-- For a single eigenvalue, this is exactly the pair-min formula of
the actual list of chain lengths in Section 6. -/
theorem listJordanCentralizer_finrank (rows : List Nat) (u : ℂ) :
    Module.finrank ℂ (matrixCentralizer (Matrix.blockDiagonal'
      (fun i : Fin rows.length => jordanBlock (rows.get i) u)))=
      pairMinSum rows rows := by
  rw [blockJordanCentralizer_finrank]
  simp only [if_true]
  unfold pairMinSum
  conv_rhs => rw [←List.ofFn_get rows]
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_def]

end BlockDiagonalCentralizer

/-! Arithmetic dimension of the full separated class centralizer.
Padding by extra zero-length rows changes neither the pair-min sum nor
the actual linear centralizer dimension. -/
section ProfileCentralizer

theorem list_sum_eq_of_prefix (xs ys : List Nat)
    (h : ∀ j,rowPrefix xs j=rowPrefix ys j) : xs.sum=ys.sum := by
  have H := h (xs.length+ys.length)
  unfold rowPrefix at H
  rwa [List.take_of_length_le (by omega : xs.length≤xs.length+ys.length),
    List.take_of_length_le (by omega : ys.length≤xs.length+ys.length)] at H

theorem centralizerLinear_eq_zero_of_sum_zero (xs : List Nat) (h : xs.sum=0) :
    centralizerLinear xs=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x+xs.sum=0 at h
    change x+2*xs.sum+centralizerLinear xs=0
    rw [ih (by omega)]
    omega

theorem centralizerLinear_eq_of_prefix (xs ys : List Nat)
    (h : ∀ j,rowPrefix xs j=rowPrefix ys j) :
    centralizerLinear xs=centralizerLinear ys := by
  induction xs generalizing ys with
  | nil =>
    have H := list_sum_eq_of_prefix [] ys h
    rw [centralizerLinear,centralizerLinear_eq_zero_of_sum_zero ys (by simpa using H.symm)]
  | cons x xs ih =>
    cases ys with
    | nil =>
      have H := list_sum_eq_of_prefix (x::xs) [] h
      rw [centralizerLinear_eq_zero_of_sum_zero _ (by simpa using H),centralizerLinear]
    | cons y ys =>
      have he : x=y := by have H := h 1; simpa [rowPrefix] using H
      have htail (j : Nat) : rowPrefix xs j=rowPrefix ys j := by
        have H := h (j+1)
        change x+rowPrefix xs j=y+rowPrefix ys j at H
        omega
      have hs := list_sum_eq_of_prefix xs ys htail
      rw [centralizerLinear,centralizerLinear,he,hs,ih ys htail]

theorem profileRows_prefix (p q m r H : Nat) (hr : r<p) (hq : 0<q) (hH : p≤H)
    (b : FixedLabel m r) (j : Nat) :
    rowPrefix (profileRows p q m r H b) j=min (fixedLabelSize p r m b) (j*q) := by
  rw [profileRows,rowPrefix_ofFn,←capped_row_prefix]
  have hzero : ∀ k,H≤k→cappedRow (fixedLabelSize p r m b) q k=0 := by
    intro k hk
    have hm : k≤k*q := by
      have h := Nat.mul_le_mul_left k (show 1≤q by omega)
      rwa [Nat.mul_one] at h
    have h := (fixedLabelSize_le p m r hr b).trans (hH.trans (hk.trans hm))
    simp [cappedRow,Nat.sub_eq_zero_of_le h]
  exact (sumRows_stable_of_zero_after _ H hzero j).symm

def centralizerClosed (h q : Nat) : Nat :=
  q*(h/q)*(h/q)+(2*(h/q)+1)*(h%q)

theorem profileRows_pairMinSum_closed (p q m r H : Nat) (hr : r<p) (hq : 0<q) (hH : p≤H)
    (b : FixedLabel m r) :
    pairMinSum (profileRows p q m r H b) (profileRows p q m r H b) =
      centralizerClosed (fixedLabelSize p r m b) q := by
  unfold centralizerClosed
  rw [←centralizer_of_cappedRows (fixedLabelSize p r m b) q hq]
  rw [pairMinSum_eq_linear _ (profileRows_descending p q m r H b),
    pairMinSum_eq_linear _ (cappedRows_descending _ _ hq)]
  apply centralizerLinear_eq_of_prefix
  intro j
  rw [profileRows_prefix p q m r H hr hq hH,cappedRows_prefix _ _ _ hq]

theorem profileBlock_center_finrank (p q m r H : Nat)
    (hr : r<p) (hq : 0<q) (hH : p≤H) (b : FixedLabel m r) (t : ℂ) :
    Module.finrank ℂ (matrixCentralizer (profileBlock p q m r H b t)) =
      centralizerClosed (fixedLabelSize p r m b) q := by
  rw [profileBlock,blockJordanCentralizer_finrank]
  simp only [if_true]
  rw [←profileRows_pairMinSum_closed p q m r H hr hq hH b]
  unfold pairMinSum profileRows
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_def]

theorem profileBlocks_intertwiner_offdiag (p q m r H : Nat)
    (t : FixedLabel m r→ℂ) (ht : Function.Injective t) {i j : FixedLabel m r} (h : i≠j) :
    matrixIntertwiner (profileBlock p q m r H i (t i)) (profileBlock p q m r H j (t j))=⊥ := by
  apply matrixIntertwiner_eq_bot_of_shift _ _ (t j) q
  · rw [profileBlock_eq,add_sub_right_comm,←sub_smul]
    exact shiftedPrimaryBlock_other_isUnit p q m r H t ht h
  · rw [profileBlock_eq,add_sub_cancel_left]
    exact profileNilpotent_pow_zero p q m r H j

/-- Actual linear centralizer dimension of the literal separated class
representative: m C_q(p)+C_q(r). -/
theorem fixedProfile_center_finrank (p q m r H : Nat)
    (hr : r<p) (hq : 0<q) (hH : p≤H) (t : FixedLabel m r→ℂ)
    (ht : Function.Injective t) :
    Module.finrank ℂ (matrixCentralizer (fixedProfileJordan p q m r H t)) =
      m*centralizerClosed p q+centralizerClosed r q := by
  change Module.finrank ℂ (matrixCentralizer
    (Matrix.blockDiagonal' (fun b => profileBlock p q m r H b (t b))))=_
  rw [blockCentralizer_finrank]
  have he (i : FixedLabel m r) :
      (∑ j,Module.finrank ℂ (matrixIntertwiner (profileBlock p q m r H i (t i))
        (profileBlock p q m r H j (t j))))=centralizerClosed (fixedLabelSize p r m i) q := by
    rw [Finset.sum_eq_single i]
    · exact profileBlock_center_finrank p q m r H hr hq hH i (t i)
    · intro j hj hne
      rw [profileBlocks_intertwiner_offdiag p q m r H t ht hne.symm,finrank_bot]
    · simp
  simp only [he]
  rw [Fintype.sum_sum_type]
  simp only [fixedLabelSize,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  by_cases h : r=0
  · simp [extraLabelCount,h,centralizerClosed]
  · simp [extraLabelCount,h]

end ProfileCentralizer

section CentralizerConjugacy
variable {D : Type*} [Fintype D] [DecidableEq D]

theorem conjMatrix_mul (U : (Matrix D D ℂ)ˣ) (A B : Matrix D D ℂ) :
    conjMatrix U (A*B)=conjMatrix U A*conjMatrix U B := by
  unfold conjMatrix
  have he : (↑U : Matrix D D ℂ)*(↑(U⁻¹) : Matrix D D ℂ)=1 := U.val_inv
  symm
  calc
    _ = (↑(U⁻¹) : Matrix D D ℂ)*A*
      (((↑U : Matrix D D ℂ)*(↑(U⁻¹) : Matrix D D ℂ))*B)*↑U := by
        simp only [mul_assoc]
    _ = _ := by rw [he,one_mul]; simp only [mul_assoc]

theorem conj_preserves_centralizer (U : (Matrix D D ℂ)ˣ) {A X : Matrix D D ℂ}
    (h : X∈matrixCentralizer A) : conjMatrix U X∈matrixCentralizer (conjMatrix U A) := by
  change A*X=X*A at h
  change conjMatrix U A*conjMatrix U X=conjMatrix U X*conjMatrix U A
  rw [←conjMatrix_mul,←conjMatrix_mul,h]

noncomputable def centralizerConjEquiv (U : (Matrix D D ℂ)ˣ) (A : Matrix D D ℂ) :
    matrixCentralizer A≃ₗ[ℂ]matrixCentralizer (conjMatrix U A) where
  toFun X := ⟨conjMatrix U X,conj_preserves_centralizer U X.property⟩
  invFun Y := ⟨conjMatrix U⁻¹ Y,by
    have h := conj_preserves_centralizer U⁻¹ Y.property
    rwa [conjMatrix_inverse_apply] at h⟩
  left_inv := by intro X; apply Subtype.ext; exact conjMatrix_inverse_apply U X
  right_inv := by
    intro Y
    apply Subtype.ext
    simpa only [inv_inv] using conjMatrix_inverse_apply U⁻¹ Y
  map_add' X Y := by
    apply Subtype.ext
    change conjMatrix U ((X : Matrix D D ℂ)+Y)=conjMatrix U X+conjMatrix U Y
    unfold conjMatrix
    rw [mul_add,add_mul]
  map_smul' z X := by
    apply Subtype.ext
    change conjMatrix U (z • (X : Matrix D D ℂ))=z • conjMatrix U X
    unfold conjMatrix
    rw [Matrix.mul_smul,Matrix.smul_mul]

theorem centralizer_finrank_orbit {A B : Matrix D D ℂ} (h : A∈matrixOrbit B) :
    Module.finrank ℂ (matrixCentralizer A)=Module.finrank ℂ (matrixCentralizer B) := by
  obtain ⟨X,hX,hAX⟩ := h
  obtain ⟨U,rfl⟩ := hX
  have he := conjMatrix_of_intertwining U A B hAX
  rw [←he]
  exact (centralizerConjEquiv U A).finrank_eq

/-- Actual endomorphism centralizer dimension for *every* matrix of
the trace-zero separated decomposition class, by conjugacy invariance.
The usual geometric statement that its invertible part is open then
gives the GL centralizer dimension used in the paper. -/
theorem fixedClass_center_finrank (p q m r H : Nat)
    (hr : r<p) (hq : 0<q) (hH : p≤H)
    (A : Matrix (FixedProfileIndex p q m r H) (FixedProfileIndex p q m r H) ℂ)
    (hA : A∈fixedTraceZeroSeparatedClass p q m r H) :
    Module.finrank ℂ (matrixCentralizer A)=m*centralizerClosed p q+centralizerClosed r q := by
  obtain ⟨_,t,ht,hOrb⟩ := hA
  rw [centralizer_finrank_orbit hOrb,fixedProfile_center_finrank p q m r H hr hq hH t ht]

end CentralizerConjugacy

/-! Actual centralizer and eigenvalue-space dimensions used for the
geometric corollary. The same centralizer dimension is found at the
maximal nilpotent orbit. The space of trace-zero eigenvalue parameters
is the kernel of one surjective linear functional. -/
section DimensionConsequences

variable {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

noncomputable def centralizerReindexEquiv (e : a≃b) (A : Matrix a a ℂ) :
    matrixCentralizer A≃ₗ[ℂ]matrixCentralizer (Matrix.reindex e e A) := by
  let E := Matrix.reindexAlgEquiv ℂ ℂ e
  change matrixCentralizer A ≃ₗ[ℂ] matrixCentralizer (E A)
  exact {
    toFun := fun X => ⟨E (X:Matrix a a ℂ),by
      change E A*E (X:Matrix a a ℂ)=E (X:Matrix a a ℂ)*E A
      rw [←map_mul,←map_mul,X.property]⟩
    invFun := fun Y => ⟨E.symm (Y:Matrix b b ℂ),by
      change A*E.symm (Y:Matrix b b ℂ)=E.symm (Y:Matrix b b ℂ)*A
      have h := congrArg E.symm Y.property
      simpa only [map_mul,AlgEquiv.symm_apply_apply] using h⟩
    left_inv := by
      intro X
      apply Subtype.ext
      exact E.symm_apply_apply _
    right_inv := by
      intro X
      apply Subtype.ext
      exact E.apply_symm_apply _
    map_add' := by
      intro X Y
      apply Subtype.ext
      exact map_add E _ _
    map_smul' := by
      intro c X
      apply Subtype.ext
      exact map_smul E c _ }

theorem partitionJordan_center_finrank (rows : List Nat) (n : Nat)
    (h : rows.sum=n) (u : ℂ) :
    Module.finrank ℂ (matrixCentralizer (partitionJordanOn rows n h u))=
      pairMinSum rows rows := by
  rw [partitionJordanOn,←(centralizerReindexEquiv (partitionIndexEquiv rows n h)
    (Matrix.blockDiagonal' (fun i : Fin rows.length => jordanBlock (rows.get i) u))).finrank_eq]
  exact listJordanCentralizer_finrank rows u

/-- At the induced maximal nilpotent partition in the manuscript the
actual linear centralizer dimension is the same as on the generic
separated class. -/
theorem maximalNilpotent_center_finrank (m p r q : Nat) (hq : 0<q) :
    Module.finrank ℂ (matrixCentralizer
      (partitionJordanOn (mergedOrbitRows p r q m) (m*p+r)
        (mergedOrbitRows_sum m p r q) 0)) = m*centralizerClosed p q+centralizerClosed r q := by
  rw [partitionJordan_center_finrank,mergedOrbit_centralizer_closed_formula m p r q hq]
  rfl

/-- The exact scalar trace functional on the parameter vector t. -/
noncomputable def eigenTraceFunctional (p m r : Nat) :
    (FixedLabel m r→ℂ)→ₗ[ℂ]ℂ where
  toFun t := ∑ b,(fixedLabelSize p r m b:ℂ)*t b
  map_add' x y := by
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring

theorem fixedProfile_trace_functional (p q m r H : Nat) (hr : r<p) (hq : 0<q)
    (hH : p≤H) (t : FixedLabel m r→ℂ) :
    Matrix.trace (fixedProfileJordan p q m r H t)=eigenTraceFunctional p m r t := by
  rw [fixedProfileJordan,Matrix.trace_blockDiagonal']
  change (∑ b, Matrix.trace (Matrix.blockDiagonal'
    (fun j : Fin H => jordanBlock (cappedRow (fixedLabelSize p r m b) q j.val) (t b)))) =
      ∑ b,(fixedLabelSize p r m b:ℂ)*t b
  apply Finset.sum_congr rfl
  intro b hb
  rw [Matrix.trace_blockDiagonal']
  simp only [jordanBlock_trace]
  rw [←Finset.sum_mul,←Nat.cast_sum,←sumRows_eq_finSum,capped_row_prefix]
  have hm : H≤H*q := by
    have hh := Nat.mul_le_mul_left H (show 1≤q by omega)
    rwa [Nat.mul_one] at hh
  rw [Nat.min_eq_left ((fixedLabelSize_le p m r hr b).trans (hH.trans hm))]

theorem eigenTraceFunctional_surjective (p m r : Nat) (hp : 0<p) (hm : 0<m) :
    Function.Surjective (eigenTraceFunctional p m r) := by
  intro z
  let b : FixedLabel m r := Sum.inl ⟨0,hm⟩
  let t : FixedLabel m r→ℂ := fun i => if i=b then z/(p:ℂ) else 0
  refine ⟨t,?_⟩
  change (∑ i,(fixedLabelSize p r m i:ℂ)*t i)=z
  rw [Finset.sum_eq_single b]
  · have hp' : (p:ℂ)≠0 := Nat.cast_ne_zero.mpr hp.ne'
    simp [b,t,fixedLabelSize]
    field_simp [hp']
  · intro i hi hne
    simp [t,hne]
  · simp

/-- The trace-zero parameter hyperplane has dimension m+δ−1. -/
theorem eigenTraceFunctional_ker_finrank (p m r : Nat) (hp : 0<p) (hm : 0<m) :
    Module.finrank ℂ (LinearMap.ker (eigenTraceFunctional p m r)) =
      m+extraLabelCount r-1 := by
  have hrange : LinearMap.range (eigenTraceFunctional p m r)=⊤ :=
    LinearMap.range_eq_top.mpr (eigenTraceFunctional_surjective p m r hp hm)
  have H := LinearMap.finrank_range_add_finrank_ker (eigenTraceFunctional p m r)
  rw [hrange,finrank_top,Module.finrank_self,Module.finrank_pi,Fintype.card_sum,
    Fintype.card_fin,Fintype.card_fin] at H
  omega

theorem fixedProfile_shift (p q m r H : Nat) (t : FixedLabel m r→ℂ) (z : ℂ) :
    fixedProfileJordan p q m r H t-z • 1=
      fixedProfileJordan p q m r H (fun b=>t b-z) := by
  change Matrix.blockDiagonal' (fun b=>profileBlock p q m r H b (t b))-z • 1=
      Matrix.blockDiagonal' (fun b=>profileBlock p q m r H b (t b-z))
  have E : z • (1 : Matrix (FixedProfileIndex p q m r H)
      (FixedProfileIndex p q m r H) ℂ) =
      Matrix.blockDiagonal' (z • (1 : ∀ b : FixedLabel m r,
        Matrix (ProfileBlockIndex p q m r H b) (ProfileBlockIndex p q m r H b) ℂ)) := by
    rw [Matrix.blockDiagonal'_smul,Matrix.blockDiagonal'_one]
  rw [E,←Matrix.blockDiagonal'_sub]
  apply congrArg Matrix.blockDiagonal'
  funext b
  change profileBlock p q m r H b (t b)-z • 1=profileBlock p q m r H b (t b-z)
  rw [profileBlock_eq,profileBlock_eq,add_sub_right_comm,←sub_smul]

/-- A trace-zero separated matrix actually exists, by taking different
integer eigenvalues and subtracting the weighted scalar mean. -/
theorem fixedTraceZeroSeparatedClass_nonempty (p q m r H : Nat)
    (hr : r<p) (hq : 0<q) (hH : p≤H) (hm : 0<m) :
    (fixedTraceZeroSeparatedClass (K:=ℂ) p q m r H).Nonempty := by
  let t : FixedLabel m r→ℂ := fun b=>((Fintype.equivFin (FixedLabel m r) b).val:ℂ)
  have ht : Function.Injective t := by
    intro a b h
    apply (Fintype.equivFin (FixedLabel m r)).injective
    apply Fin.ext
    exact Nat.cast_injective h
  letI : Nonempty (FixedProfileIndex p q m r H) := by
    apply Fintype.card_pos_iff.mp
    rw [fixedProfileIndex_card p q m r H hr hq hH]
    have h := Nat.mul_pos hm (show p>0 by omega)
    omega
  let A := fixedProfileJordan p q m r H t
  let z : ℂ := Matrix.trace A/(Fintype.card (FixedProfileIndex p q m r H):ℂ)
  let B := traceCorrect A
  have hB : B=fixedProfileJordan p q m r H (fun b=>t b-z) := fixedProfile_shift p q m r H t z
  refine ⟨B,traceCorrect_is_traceZero A,fun b=>t b-z,?_,?_⟩
  · intro i j hij
    exact ht (sub_left_inj.mp hij)
  · rw [hB]
    exact matrixOrbit_self _

end DimensionConsequences

/-! Nilpotent intersection of the actual common locus. Here the
single-primary Jordan presentation of a nilpotent matrix reads the
rank tests as dominance by the merged partition Lambda. -/
section NilpotentIntersection
open AVCheck.ActualMatrixCertificate AVCheck.Symbols

def singleNilpotentData (rows : List Nat) (m p r : Nat)
    (hr : r<p) (hs : descending rows) (ht : rows.sum=m*p+r) :
    PrimaryData Unit p where
  rows := fun _=>rows
  a := fun _=>m
  d := fun _=>r
  sorted := fun _=>hs
  size := fun _=>ht
  remainder := fun _=>hr

theorem singleNilpotent_tests_iff_dominance (rows : List Nat) (m p r q : Nat)
    (hr : r<p) (hq : 0<q) (hs : descending rows) (ht : rows.sum=m*p+r) :
    (SmallCondition (singleNilpotentData rows m p r hr hs ht) m q ∧
      HighCondition (singleNilpotentData rows m p r hr hs ht) r q) ↔
      ∀ j,rowPrefix rows j≤rowPrefix (mergedOrbitRows p r q m) j := by
  rw [common_zero_conditions_iff _ _ _ _ hq]
  · constructor
    · intro h j
      rw [mergedOrbitRows_prefix m p r q j hq]
      exact h.2.2 () j
    · intro h
      refine ⟨by simp [singleNilpotentData], fun _=>Or.inr rfl,?_⟩
      intro u j
      cases u
      change rowPrefix rows j≤sumRows (orbitRow m p r q) j
      rw [←mergedOrbitRows_prefix m p r q j hq]
      exact h j
  · simpa [singleNilpotentData] using ht

variable {D : Type*} [Fintype D] [DecidableEq D]

noncomputable def singleNilpotentIndexEquiv (rows : List Nat) (m p r : Nat)
    (hr : r<p) (hs : descending rows) (ht : rows.sum=m*p+r) :
    PrimaryJordanIndex (singleNilpotentData rows m p r hr hs ht)≃PartitionIndex rows where
  toFun x := x.2
  invFun x := ⟨(),x⟩
  left_inv := by rintro ⟨⟨⟩,x⟩; rfl
  right_inv := by intro x; rfl

theorem singleNilpotentBlocks_reindex (rows : List Nat) (m p r : Nat)
    (hr : r<p) (hs : descending rows) (ht : rows.sum=m*p+r) :
    Matrix.reindex (singleNilpotentIndexEquiv rows m p r hr hs ht)
      (singleNilpotentIndexEquiv rows m p r hr hs ht)
      (primaryJordanBlocks (singleNilpotentData rows m p r hr hs ht) (fun _=>0)) =
    Matrix.blockDiagonal' (fun j : Fin rows.length => jordanBlock (rows.get j) (0:ℂ)) := by
  ext x y
  change Matrix.blockDiagonal' (fun (_ : Unit) => Matrix.blockDiagonal' (fun j : Fin rows.length => jordanBlock (rows.get j) (0:ℂ))) ⟨(),x⟩ ⟨(),y⟩=_
  rw [Matrix.blockDiagonal'_apply_eq]

theorem nilpotentPresentation_of_jordan_orbit (A : Matrix D D ℂ)
    (rows : List Nat) (m p r : Nat) (hr : r<p) (hs : descending rows) (ht : rows.sum=m*p+r)
    (e : PartitionIndex rows≃D)
    (hA : A∈matrixOrbit (Matrix.reindex e e
      (Matrix.blockDiagonal' (fun j : Fin rows.length => jordanBlock (rows.get j) (0:ℂ))))) :
    PrimaryPresentation A (singleNilpotentData rows m p r hr hs ht) (fun _=>0) := by
  refine ⟨fun _ _ _ => Subsingleton.elim _ _, (singleNilpotentIndexEquiv rows m p r hr hs ht).trans e,?_⟩
  rw [reindex_trans_apply,singleNilpotentBlocks_reindex]
  exact hA

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- Given the proved all-level branch equality for the fixed
nonadmissible profile, the actual nilpotent matrix in Jordan form is
in the associated-variety locus exactly when its partition is dominated
by m ν_p(q)+ν_r(q). The single primary presentation may be furnished
by ordinary Jordan normal form, or by the explicit constructor above. -/
theorem actual_nilpotent_membership_iff_dominance
    (p q m r H : Nat) (hr : r<p) (hq : 0<q)
    (π : M→ₗ[ℂ] MvPolynomial
      (FixedProfileIndex p q m r H×FixedProfileIndex p q m r H) ℂ) (S T : Set M)
    (reads : MatrixSymbolTests p m r q π S T)
    (hmain : matrixSeedZero π (S∪T)∩traceZeroMatrices =
      polynomialClosure (fixedTraceZeroSeparatedClass (K:=ℂ) p q m r H))
    (rows : List Nat) (hs : descending rows) (ht : rows.sum=m*p+r)
    (A : Matrix (FixedProfileIndex p q m r H) (FixedProfileIndex p q m r H) ℂ)
    (hA : PrimaryPresentation A (singleNilpotentData rows m p r hr hs ht) (fun _=>0)) :
    A∈polynomialClosure (fixedTraceZeroSeparatedClass (K:=ℂ) p q m r H) ↔
      ∀ j,rowPrefix rows j≤rowPrefix (mergedOrbitRows p r q m) j := by
  let J := singleNilpotentData rows m p r hr hs ht
  have htrace : A∈traceZeroMatrices := by
    change Matrix.trace A=0
    rw [primaryPresentation_trace hA]
    simp
  rw [←hmain,matrixSeedZero_union,←singleNilpotent_tests_iff_dominance rows m p r q hr hq hs ht]
  constructor
  · intro h
    have hsmall := (reads.small Unit A J (fun _=>0) hA).mp h.1.1
    exact ⟨hsmall,(reads.high Unit A J (fun _=>0) hA hsmall).mp h.1.2⟩
  · rintro ⟨hsmall,hhigh⟩
    exact ⟨⟨(reads.small Unit A J (fun _=>0) hA).mpr hsmall,
      (reads.high Unit A J (fun _=>0) hA hsmall).mpr hhigh⟩,htrace⟩

/-- Concrete principal nilpotent membership gives the exact numerical
DS nonvanishing criterion in the nonadmissible range: q≥p. The DS
associated-variety source theorem identifies this membership with
nonvanishing of the actual reduction. -/
theorem actual_principal_membership_iff
    (p q m r H : Nat) (hr : r<p) (hq : 0<q) (hm : 0<m)
    (π : M→ₗ[ℂ] MvPolynomial
      (FixedProfileIndex p q m r H×FixedProfileIndex p q m r H) ℂ) (S T : Set M)
    (reads : MatrixSymbolTests p m r q π S T)
    (hmain : matrixSeedZero π (S∪T)∩traceZeroMatrices =
      polynomialClosure (fixedTraceZeroSeparatedClass (K:=ℂ) p q m r H))
    (A : Matrix (FixedProfileIndex p q m r H) (FixedProfileIndex p q m r H) ℂ)
    (hA : PrimaryPresentation A
      (singleNilpotentData [m*p+r] m p r hr (by simp [descending]) (by simp)) (fun _=>0)) :
    A∈polynomialClosure (fixedTraceZeroSeparatedClass (K:=ℂ) p q m r H) ↔ p≤q := by
  rw [actual_nilpotent_membership_iff_dominance p q m r H hr hq π S T reads hmain
    [m*p+r] (by simp [descending]) (by simp) A hA]
  simp_rw [mergedOrbitRows_prefix m p r q _ hq]
  rw [principal_dominance_iff (m*p+r) p q m r (by omega) hr rfl]
  have hp : p≤m*p+r := by
    have hh := Nat.mul_le_mul_right p (show 1≤m by omega)
    rw [Nat.one_mul] at hh
    omega
  rw [Nat.min_eq_left hp]

end NilpotentIntersection

end AVCheck.ActualSeparatedClass
