import AVCheck.ActualMultichain
import AVCheck.ActualBlockChoice
import AVCheck.ActualAlternantNormalization
import AVCheck.ActualCovariantReadout
import Mathlib.LinearAlgebra.Matrix.Reindex

namespace AVCheck.ActualSmallSymbol
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix
open Finset
open AVCheck.ActualAlternant AVCheck.ActualMultichain
open AVCheck.ActualBlockChoice
noncomputable section

variable {a n : ℕ}

/-- The chain label of a basis/slot index, after an actual enumeration
of the dependent union of the chains by Fin n. -/
def chainLabel {l : Fin a → ℕ} (e : ChainIndex l ≃ Fin n) (i : Fin n) : Fin a :=
  (e.symm i).1

def assignedPerm {l : Fin a → ℕ} (e f : ChainIndex l ≃ Fin n) (t : ChainPermFamily l) :
    Equiv.Perm (Fin n) :=
  f.symm.trans ((globalPerm t).trans e)

/-- Label compatibility for the true global permutation whose local
permutations in the chain blocks are given by t. -/
theorem assignedPerm_labels {l : Fin a → ℕ} (e f : ChainIndex l ≃ Fin n)
    (t : ChainPermFamily l) (i : Fin n) :
    chainLabel e (assignedPerm e f t i) = chainLabel f i := by
  simp [chainLabel, assignedPerm, globalPerm_label]

theorem assignedPerm_injective {l : Fin a → ℕ} (e f : ChainIndex l ≃ Fin n) :
    Function.Injective (assignedPerm e f) := by
  intro s t H
  apply globalPerm_injective l
  apply Equiv.ext
  intro k
  have he := congrArg (fun g : Equiv.Perm (Fin n) => e.symm (g (f k))) H
  simpa [assignedPerm] using he

theorem assignedPerm_surjective_compatible {l : Fin a → ℕ} (e f : ChainIndex l ≃ Fin n)
    (s : Equiv.Perm (Fin n)) (h : ∀ i, chainLabel e (s i) = chainLabel f i) :
    ∃ t : ChainPermFamily l, assignedPerm e f t = s := by
  let σ : Equiv.Perm (ChainIndex l) := f.trans (s.trans e.symm)
  have hσ : ∀ i, (σ i).1=i.1 := by
    intro k
    have hh := h (f k)
    simpa [σ,chainLabel] using hh
  obtain ⟨t,ht⟩ := (preserving_perm_iff σ).mp hσ
  refine ⟨t,?_⟩
  apply Equiv.ext
  intro i
  simp [assignedPerm,ht,σ]

/-- The sign of the assignment permutation times the product of the
actual chain signs; performed in ℂ after the actual integer sign
identity. -/
theorem assignedPerm_sign {l : Fin a → ℕ} (e f : ChainIndex l ≃ Fin n)
    (t : ChainPermFamily l) :
    (signScalar (assignedPerm e f t) : ℂ) =
      ((intSign (f.symm.trans e) : ℤ) : ℂ) *
        ∏ r, ((intSign (t r) : ℤ) : ℂ) := by
  have H : assignedPerm e f t = e.permCongr (globalPerm t) * f.symm.trans e := by
    apply Equiv.ext
    intro i
    simp [assignedPerm, Equiv.Perm.mul_apply]
  unfold signScalar
  change ((intSign (assignedPerm e f t):ℤ):ℂ) = _
  rw [H,intSign_mul]
  have hs : intSign (e.permCongr (globalPerm t)) = intSign (globalPerm t) := by
    simp [intSign,Equiv.Perm.sign_permCongr]
  rw [hs,globalPerm_sign,Int.cast_mul,Int.cast_prod,mul_comm]

/-- Actual projection for the chain assignment of the slots determined
by f and the ordinary basis enumeration e. -/
def chainProjection {l : Fin a → ℕ} (e f : ChainIndex l ≃ Fin n) :
    Fin n → Finset (Fin n) :=
  assignedSlots (chainLabel e) (chainLabel f)

def projectedAlt {l : Fin a → ℕ} (e f : ChainIndex l ≃ Fin n) : TensorCoord ℂ n n :=
  assignmentProjection (chainProjection e f) (ActualAlternant.alternant n)

/-- An actual Fin-indexed chain-assignment projection of the
alternating tensor is the sum over all the independent chain
permutation families. -/
theorem projectedAlt_family {l : Fin a → ℕ} (e f : ChainIndex l ≃ Fin n)
    (w : Fin n → Fin n) :
    projectedAlt e f w =
      ∑ t : ChainPermFamily l,
        if w = (assignedPerm e f t : Fin n → Fin n) then
          (signScalar (assignedPerm e f t) : ℂ) else 0 := by
  classical
  by_cases H : ∃ t : ChainPermFamily l, w = (assignedPerm e f t : Fin n → Fin n)
  · obtain ⟨t,rfl⟩ := H
    rw [projectedAlt,chainProjection,assignmentProjection_alternant_perm,
      if_pos (assignedPerm_labels e f t),Finset.sum_eq_single t]
    · simp
    · intro s hs hne
      apply if_neg
      intro h
      apply hne
      exact assignedPerm_injective e f (Equiv.ext fun k => congrFun h.symm k)
    · simp
  · have hz : (∑ t : ChainPermFamily l,
        if w = (assignedPerm e f t : Fin n → Fin n) then
          (signScalar (assignedPerm e f t) : ℂ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      exact if_neg (fun h => H ⟨t,h⟩)
    rw [hz,projectedAlt,ActualAlternant.assignmentProjection_apply]
    by_cases hpres : ∀ k, w k ∈ chainProjection e f k
    · rw [if_pos hpres]
      apply ActualAlternant.alternant_noninjective
      intro hi
      let s := Equiv.ofBijective w (Finite.injective_iff_bijective.mp hi)
      have hlabels : ∀ i, chainLabel e (s i)=chainLabel f i :=
        fun i => (assignedSlots_mem _ _ _ _).mp (hpres i)
      obtain ⟨t,ht⟩ := assignedPerm_surjective_compatible e f s hlabels
      exact H ⟨t, congrArg (fun g : Equiv.Perm (Fin n) => (g : Fin n → Fin n)) ht.symm⟩
    · exact if_neg hpres

/-- Matrix-coordinate expansion after this actual assignment projection. -/
theorem tensorAct_projectedAlt_expand {l : Fin a → ℕ} (e f : ChainIndex l ≃ Fin n)
    (X : Fin n → Matrix (Fin n) (Fin n) ℂ) (w : Fin n → Fin n) :
    tensorAct X (projectedAlt e f) w =
      ∑ t : ChainPermFamily l, (signScalar (assignedPerm e f t) : ℂ) *
        ∏ k, X k (w k) (assignedPerm e f t k) := by
  classical
  rw [ActualAlternant.tensorAct_apply]
  simp_rw [projectedAlt_family, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.sum_eq_single (assignedPerm e f t : Fin n → Fin n)]
  · simp [mul_comm]
  · intro j hj hne
    simp [hne]
  · simp


section VandermondeOrdering

def localSlot {l : Fin a → ℕ} (f : ChainIndex l ≃ Fin n) (r : Fin a) :
    Fin (l r) ↪ Fin n where
  toFun i := f ⟨r,i⟩
  inj' := by
    intro i j h
    have H := f.injective h
    injection H

def localPairs {l : Fin a → ℕ} (f : ChainIndex l ≃ Fin n) (r : Fin a) :
    Finset (Fin n × Fin n) :=
  (AVCheck.Small.orderedPairs (l r)).map ((localSlot f r).prodMap (localSlot f r))

/-- In the increasing enumeration of each assigned chain the actual
ordered pairs within that chain are exactly the disjoint pair sets
in the block Vandermondes. -/
theorem chainPairs_eq_localPairs {l : Fin a → ℕ} (f : ChainIndex l ≃ Fin n)
    (mono : ∀ r, StrictMono (localSlot f r)) :
    AVCheck.Small.chainPairs (chainLabel f) =
      Finset.univ.biUnion (localPairs f) := by
  classical
  ext ⟨i,j⟩
  constructor
  · intro h
    have hc := (Finset.mem_filter.mp h).2
    have hlt : i<j := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
    rcases hi : f.symm i with ⟨r,i'⟩
    rcases hj : f.symm j with ⟨v,j'⟩
    have H : r=v := by simpa [chainLabel,hi,hj] using hc
    subst v
    have hi' : f ⟨r,i'⟩ = i := by rw [←hi,Equiv.apply_symm_apply]
    have hj' : f ⟨r,j'⟩ = j := by rw [←hj,Equiv.apply_symm_apply]
    have hl : i'<j' := (mono r).lt_iff_lt.mp (by
      change f ⟨r,i'⟩ < f ⟨r,j'⟩
      rwa [hi',hj'])
    refine Finset.mem_biUnion.mpr ⟨r,mem_univ _,Finset.mem_map.mpr ?_⟩
    refine ⟨(i',j'),Finset.mem_filter.mpr ⟨mem_univ _,hl⟩,?_⟩
    change (f ⟨r,i'⟩,f ⟨r,j'⟩) = (i,j)
    rw [hi',hj']
  · intro h
    obtain ⟨r,hr,hm⟩ := Finset.mem_biUnion.mp h
    obtain ⟨⟨i',j'⟩,hij,H⟩ := Finset.mem_map.mp hm
    change (f ⟨r,i'⟩,f ⟨r,j'⟩) = (i,j) at H
    have hiE := congrArg Prod.fst H
    have hjE := congrArg Prod.snd H
    change f ⟨r,i'⟩ = i at hiE
    change f ⟨r,j'⟩ = j at hjE
    have hlt := (mono r) ((Finset.mem_filter.mp hij).2)
    change f ⟨r,i'⟩ < f ⟨r,j'⟩ at hlt
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨mem_univ _,by rwa [hiE,hjE] at hlt⟩,?_⟩
    rw [← hiE,← hjE]
    simp [chainLabel]

theorem localPairs_disjoint {l : Fin a → ℕ} (f : ChainIndex l ≃ Fin n) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin a))) (localPairs f) := by
  classical
  intro r hr v hv hne
  apply Finset.disjoint_left.mpr
  intro ij hi hj
  obtain ⟨⟨i,j⟩,hi',hiE⟩ := Finset.mem_map.mp hi
  obtain ⟨⟨k,l'⟩,hj',hjE⟩ := Finset.mem_map.mp hj
  change (f ⟨r,i⟩,f ⟨r,j⟩) = ij at hiE
  change (f ⟨v,k⟩,f ⟨v,l'⟩) = ij at hjE
  have hh := f.injective (congrArg Prod.fst (hiE.trans hjE.symm))
  exact hne (congrArg Sigma.fst hh)

theorem orderedPairs_det {I : Type*} [CommRing I] (k : ℕ) (x : Fin k → I) :
    (∏ ij ∈ AVCheck.Small.orderedPairs k, (x ij.2-x ij.1)) = (Matrix.vandermonde x).det := by
  classical
  rw [Matrix.det_vandermonde, AVCheck.Small.orderedPairs, Finset.prod_filter,
    ← Finset.univ_product_univ, Finset.prod_product]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← Finset.prod_filter]
  congr 1
  ext j; simp

/-- The actual global difference product of the Fin-indexed assigned
slots equals the product of the individual chain Vandermondes. -/
theorem chainDifferenceProduct_factor {l : Fin a → ℕ} (f : ChainIndex l ≃ Fin n)
    (mono : ∀ r, StrictMono (localSlot f r)) :
    AVCheck.Small.chainDifferenceProduct (chainLabel f)
      (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) ℂ)) =
      ∏ r, (Matrix.vandermonde (fun j : Fin (l r) =>
        (MvPolynomial.X (f ⟨r,j⟩) : MvPolynomial (Fin n) ℂ))).det := by
  classical
  rw [AVCheck.Small.chainDifferenceProduct,chainPairs_eq_localPairs f mono,
    Finset.prod_biUnion (localPairs_disjoint f)]
  apply Finset.prod_congr rfl
  intro r hr
  rw [localPairs, Finset.prod_map]
  exact orderedPairs_det (I := MvPolynomial (Fin n) ℂ) (l r)
    (fun j => MvPolynomial.X (f ⟨r,j⟩))

/-- The literal global difference product in the actual Fin-indexed
polynomial ring has exactly the expected sum of monomials over local
chain permutation families. -/
theorem chainDifferenceProduct_expand {l : Fin a → ℕ} (f : ChainIndex l ≃ Fin n)
    (mono : ∀ r, StrictMono (localSlot f r)) :
    AVCheck.Small.chainDifferenceProduct (chainLabel f)
      (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) ℂ)) =
      ∑ t : ChainPermFamily l,
        MvPolynomial.C (∏ r, ((intSign (t r):ℤ):ℂ)) *
          ∏ i : Fin n, (MvPolynomial.X i)^((t (f.symm i).1) (f.symm i).2).val := by
  classical
  rw [chainDifferenceProduct_factor f mono]
  have h (r : Fin a) : (Matrix.vandermonde (fun j : Fin (l r) =>
      (MvPolynomial.X (f ⟨r,j⟩) : MvPolynomial (Fin n) ℂ))).det =
      ∑ t : Equiv.Perm (Fin (l r)), MvPolynomial.C ((intSign t:ℤ):ℂ) *
      ∏ j : Fin (l r), (MvPolynomial.X (f ⟨r,j⟩))^(t j).val := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro t ht
    simp [intSign,Matrix.vandermonde_apply]
  simp_rw [h]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.prod_mul_distrib,map_prod]
  congr 1
  rw [← Equiv.prod_comp f (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℂ)^
    ((t (f.symm i).1) (f.symm i).2).val)]
  try simp only [Equiv.symm_apply_apply]
  rw [← Finset.univ_sigma_univ, Finset.prod_sigma]
  apply Finset.prod_congr rfl
  intro r hr
  apply Finset.prod_congr rfl
  intro j hj
  rw [Equiv.symm_apply_apply]

end VandermondeOrdering


section JordanShift

def finiteJordan {l : Fin a → ℕ} (e : ChainIndex l ≃ Fin n) (u : Fin a → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ e
    (Matrix.blockDiagonal' (fun r =>
      u r • (1 : Matrix (Fin (l r)) (Fin (l r)) ℂ) + ActualAlternant.shiftMatrix (l r) 1))

/-- The complete Jordan matrix shifted by the eigenvalue of a
specified chain. This preserves all Jordan-chain subspaces. -/
def shiftedJordan {l : Fin a → ℕ} (e : ChainIndex l ≃ Fin n) (u : Fin a → ℂ)
    (r : Fin a) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ e (Matrix.blockDiagonal' (fun k =>
    (u k-u r) • (1 : Matrix (Fin (l k)) (Fin (l k)) ℂ) +
      ActualAlternant.shiftMatrix (l k) 1))

theorem shiftedJordan_eq_sub {l : Fin a → ℕ} (e : ChainIndex l ≃ Fin n) (u : Fin a → ℂ)
    (r : Fin a) : shiftedJordan e u r = finiteJordan e u-u r • 1 := by
  unfold shiftedJordan finiteJordan
  rw [← map_one (Matrix.reindexAlgEquiv ℂ ℂ e),← map_smul,← map_sub]
  apply congrArg (Matrix.reindexAlgEquiv ℂ ℂ e)
  rw [← Matrix.blockDiagonal'_one,← Matrix.blockDiagonal'_smul,← Matrix.blockDiagonal'_sub]
  apply congrArg Matrix.blockDiagonal'
  funext k
  change (u k-u r) • (1 : Matrix (Fin (l k)) (Fin (l k)) ℂ) + _ =
    (u k • (1 : Matrix (Fin (l k)) (Fin (l k)) ℂ) + _) - u r • 1
  rw [sub_smul]
  abel

/-- The ordinary kth matrix power at positions in the chosen chain
is exactly the kth nilpotent shift, after subtracting that chain's
own eigenvalue. -/
theorem shiftedJordan_power_same_chain {l : Fin a → ℕ} (e : ChainIndex l ≃ Fin n)
    (u : Fin a → ℂ) (r : Fin a) (i j : Fin (l r)) (k : ℕ) :
    (shiftedJordan e u r ^ k) (e ⟨r,i⟩) (e ⟨r,j⟩) =
      (ActualAlternant.shiftMatrix (l r) k : Matrix _ _ ℂ) i j := by
  unfold shiftedJordan
  rw [← map_pow,← Matrix.blockDiagonal'_pow,Matrix.reindexAlgEquiv_apply]
  change Matrix.blockDiagonal' ((fun k' : Fin a =>
      (u k'-u r) • (1 : Matrix (Fin (l k')) (Fin (l k')) ℂ) +
      ActualAlternant.shiftMatrix (l k') 1)^k)
      (e.symm (e ⟨r,i⟩)) (e.symm (e ⟨r,j⟩)) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,Matrix.blockDiagonal'_apply_eq]
  simp [ActualAlternant.jordan_power]

def assignedBottom {l : Fin a → ℕ} (e f : ChainIndex l ≃ Fin n)
    (positive : ∀ r, 0<l r) (i : Fin n) : Fin n :=
  e ⟨(f.symm i).1,⟨0,positive _⟩⟩

/-- Exact bottom coordinate of the shifted ordinary matrix power at one
tensor slot, with arbitrary complex eigenvalues. -/
theorem shifted_bottom_entry {l : Fin a → ℕ} (e f : ChainIndex l ≃ Fin n)
    (u : Fin a → ℂ) (positive : ∀ r, 0<l r) (s t : ChainPermFamily l) (i : Fin n) :
    (shiftedJordan e u (chainLabel f i)^((t (f.symm i).1) (f.symm i).2).val)
      (assignedBottom e f positive i) (assignedPerm e f s i) =
      if ((s (f.symm i).1) (f.symm i).2).val =
        ((t (f.symm i).1) (f.symm i).2).val then 1 else 0 := by
  let k := f.symm i
  change (shiftedJordan e u k.1 ^ (t k.1 k.2).val)
    (e ⟨k.1,⟨0,positive k.1⟩⟩) (e ⟨k.1,s k.1 k.2⟩) =
      (if (s k.1 k.2).val=(t k.1 k.2).val then 1 else 0)
  rcases k with ⟨r,j⟩
  rw [shiftedJordan_power_same_chain]
  simp [ActualAlternant.shiftMatrix]

/-- Simultaneous bottom coefficient of all the ordinary shifted
Jordan slot powers: no contribution unless the families coincide. -/
theorem shifted_bottom_product {l : Fin a → ℕ} (e f : ChainIndex l ≃ Fin n)
    (u : Fin a → ℂ) (positive : ∀ r, 0<l r) (s t : ChainPermFamily l) :
    (∏ i : Fin n, (shiftedJordan e u (chainLabel f i)^((t (f.symm i).1) (f.symm i).2).val)
      (assignedBottom e f positive i) (assignedPerm e f s i)) = if s=t then 1 else 0 := by
  classical
  by_cases h : s=t
  · subst t
    simp [shifted_bottom_entry]
  · rw [if_neg h]
    obtain ⟨r,hr⟩ : ∃ r : Fin a, s r ≠ t r := by
      by_contra! h'; exact h (funext h')
    obtain ⟨i,hi⟩ : ∃ i : Fin (l r), (s r i).val ≠ (t r i).val := by
      by_contra! h'
      apply hr
      exact Equiv.ext fun i => Fin.ext (h' i)
    apply Finset.prod_eq_zero (mem_univ (f ⟨r,i⟩))
    rw [shifted_bottom_entry, Equiv.symm_apply_apply, if_neg hi]

/-- The shift of polynomial variables by the corresponding assigned
eigenvalues. -/
def shiftPoly {l : Fin a → ℕ} (f : ChainIndex l ≃ Fin n) (u : Fin a → ℂ) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  MvPolynomial.aeval (fun i => MvPolynomial.X i-MvPolynomial.C (u (chainLabel f i)))

/-- Actual Vandermonde differences inside a single assigned chain do
not change under subtracting that chain's eigenvalue from each slot. -/
theorem shiftPoly_chainDifferenceProduct {l : Fin a → ℕ} (f : ChainIndex l ≃ Fin n)
    (u : Fin a → ℂ) :
    shiftPoly f u (AVCheck.Small.chainDifferenceProduct (chainLabel f)
      (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) ℂ))) =
    AVCheck.Small.chainDifferenceProduct (chainLabel f)
      (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) ℂ)) := by
  classical
  unfold AVCheck.Small.chainDifferenceProduct
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro ij hij
  have he := (Finset.mem_filter.mp hij).2
  simp only [shiftPoly,map_sub,MvPolynomial.aeval_X]
  rw [he]
  abel

/-- Evaluating shifted variables in the actual ordinary Jordan matrix
equals evaluating the original polynomial in the actual per-slot
shifted ordinary Jordan matrices. -/
theorem slotEval_shifted {l : Fin a → ℕ} (e f : ChainIndex l ≃ Fin n)
    (u : Fin a → ℂ) :
    ActualAlternant.slotEval (fun i => shiftedJordan e u (chainLabel f i)) =
      (ActualAlternant.slotEval (fun _ : Fin n => finiteJordan e u)).comp (shiftPoly f u) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [ActualAlternant.slotEval_X, AlgHom.comp_apply, shiftPoly, MvPolynomial.aeval_X,
    map_sub,ActualAlternant.slotEval_X,← MvPolynomial.algebraMap_eq,AlgHom.commutes,
    Algebra.algebraMap_eq_smul_one]
  change AVCheck.ActualSlotLocalization.slotLiftHom (n:=n) i
      (shiftedJordan e u (chainLabel f i)) =
    AVCheck.ActualSlotLocalization.slotLiftHom (n:=n) i (finiteJordan e u) -
      u (chainLabel f i) • 1
  rw [shiftedJordan_eq_sub,map_sub,map_smul,map_one]

theorem slotEval_monomial_subset {m n : ℕ}
    (X : Fin m → Matrix (Fin n) (Fin n) ℂ) (d : Fin m → ℕ)
    (S : Finset (Fin m)) :
    ActualAlternant.slotEval X (∏ i ∈ S, (MvPolynomial.X i)^d i) =
      ActualAlternant.tensorMatrix (fun i => if i∈S then X i ^ d i else 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [ActualAlternant.tensorMatrix_one]
  | @insert i S hS IH =>
    rw [Finset.prod_insert hS,map_mul,map_pow,ActualAlternant.slotEval_X,IH]
    change ActualAlternant.tensorMatrix (ActualAlternant.slotFamily i (X i)) ^ d i *
      ActualAlternant.tensorMatrix _ = _
    rw [ActualAlternant.tensorSlot_pow, ActualAlternant.tensorMatrix_mul]
    apply congrArg ActualAlternant.tensorMatrix
    funext k
    by_cases h : k=i
    · subst k; simp [ActualAlternant.slotFamily,hS]
    · simp [ActualAlternant.slotFamily,h]

theorem slotEval_monomial {m n : ℕ}
    (X : Fin m → Matrix (Fin n) (Fin n) ℂ) (d : Fin m → ℕ) :
    ActualAlternant.slotEval X (∏ i, (MvPolynomial.X i)^d i) =
      ActualAlternant.tensorMatrix (fun i => X i ^ d i) := by
  rw [slotEval_monomial_subset]
  simp


/-- The exact complex all-bottom coefficient, using the actual
polynomial product and actual shifted Jordan matrices, is the
assignment sign times the product of the chain factorials. -/
theorem shifted_vandermonde_action_bottom {l : Fin a → ℕ}
    (e f : ChainIndex l ≃ Fin n) (u : Fin a → ℂ)
    (positive : ∀ r, 0<l r) (mono : ∀ r, StrictMono (localSlot f r)) :
    (ActualAlternant.slotEval (fun i => shiftedJordan e u (chainLabel f i))
      (AVCheck.Small.chainDifferenceProduct (chainLabel f)
        (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) ℂ))) *ᵥ projectedAlt e f)
      (assignedBottom e f positive) =
    ((intSign (f.symm.trans e):ℤ):ℂ) * ∏ r, (Nat.factorial (l r):ℂ) := by
  classical
  let X : Fin n → Matrix (Fin n) (Fin n) ℂ :=
    fun i => shiftedJordan e u (chainLabel f i)
  letI := ActualAlternant.slotModule X
  change ((AVCheck.Small.chainDifferenceProduct (chainLabel f)
    (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) ℂ))) • projectedAlt e f)
      (assignedBottom e f positive) = _
  rw [chainDifferenceProduct_expand f mono,Finset.sum_smul,Finset.sum_apply]
  have hterm (t : ChainPermFamily l) :
      ((MvPolynomial.C (∏ r, ((intSign (t r):ℤ):ℂ)) *
        ∏ i : Fin n, (MvPolynomial.X i)^((t (f.symm i).1) (f.symm i).2).val) •
          projectedAlt e f) (assignedBottom e f positive) =
        (∏ r, ((intSign (t r):ℤ):ℂ)) *
          tensorAct (fun i => X i ^ ((t (f.symm i).1) (f.symm i).2).val)
            (projectedAlt e f) (assignedBottom e f positive) := by
    rw [ActualAlternant.slotModule_smul,map_mul,slotEval_monomial,← MvPolynomial.algebraMap_eq,
      AlgHom.commutes,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,
      Matrix.smul_mulVec_assoc]
    rfl
  simp_rw [hterm,tensorAct_projectedAlt_expand,Finset.mul_sum]
  unfold X
  simp_rw [shifted_bottom_product]
  have H (t : ChainPermFamily l) :
      (∑ s : ChainPermFamily l, (∏ r, ((intSign (t r):ℤ):ℂ)) *
        ((signScalar (assignedPerm e f s) : ℂ) * (if s=t then 1 else 0))) =
        ((intSign (f.symm.trans e):ℤ):ℂ) := by
    rw [Finset.sum_eq_single t]
    · rw [if_pos rfl,mul_one,assignedPerm_sign]
      have he : (∏ r, ((intSign (t r):ℤ):ℂ)) * (∏ r, ((intSign (t r):ℤ):ℂ)) = 1 := by
        rw [← Int.cast_prod, ← Int.cast_mul,← globalPerm_sign,intSign_mul_self]
        simp
      rw [← mul_assoc,mul_comm (∏ r, ((intSign (t r):ℤ):ℂ))
        ((intSign (f.symm.trans e):ℤ):ℂ),mul_assoc,he,mul_one]
    · intro s hs hne; simp [hne]
    · simp
  simp only [H,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [Fintype.card_pi,Nat.cast_prod,mul_comm]
  simp [Fintype.card_perm]

/-- Literal Vandermonde polynomial of the assigned chains, evaluated
at the actual unshifted ordinary Jordan matrix with arbitrary complex
eigenvalues, has nonzero action on the actual projected ActualAlternant.alternant. -/
theorem vandermonde_action_nonzero {l : Fin a → ℕ}
    (e f : ChainIndex l ≃ Fin n) (u : Fin a → ℂ)
    (positive : ∀ r, 0<l r) (mono : ∀ r, StrictMono (localSlot f r)) :
    ActualAlternant.slotEval (fun _ : Fin n => finiteJordan e u)
      (AVCheck.Small.chainDifferenceProduct (chainLabel f)
        (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) ℂ))) *ᵥ projectedAlt e f ≠ 0 := by
  intro h
  have hs := congrFun h (assignedBottom e f positive)
  have H := shifted_vandermonde_action_bottom e f u positive mono
  rw [slotEval_shifted,AlgHom.comp_apply,shiftPoly_chainDifferenceProduct,hs] at H
  have hn : ((intSign (f.symm.trans e):ℤ):ℂ) ≠ 0 := by
    intro he
    have hsign : intSign (f.symm.trans e) ≠ 0 := by
      intro hh
      have := intSign_mul_self (f.symm.trans e)
      rw [hh,zero_mul] at this
      omega
    exact hsign (by exact_mod_cast he)
  have hf : (∏ r : Fin a,(Nat.factorial (l r):ℂ)) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr fun r _ => by exact_mod_cast Nat.factorial_ne_zero (l r)
  exact (mul_ne_zero hn hf) H.symm

theorem projectedAlt_fixed {l : Fin a → ℕ} (e f : ChainIndex l ≃ Fin n) :
    assignmentProjection (chainProjection e f) (projectedAlt e f) = projectedAlt e f := by
  classical
  funext w
  rw [ActualAlternant.assignmentProjection_apply,projectedAlt,
    ActualAlternant.assignmentProjection_apply]
  by_cases h : ∀ k,w k ∈ chainProjection e f k <;> simp [h]

theorem projectedAlt_nonzero {l : Fin a → ℕ} (e f : ChainIndex l ≃ Fin n) :
    projectedAlt e f ≠ 0 := by
  exact assignmentProjection_nonzero_of_perm (chainLabel e) (chainLabel f)
    (assignedPerm e f (fun r => 1)) (assignedPerm_labels e f _)

end JordanShift


section Necessity

theorem finiteJordan_sameLabel {l : Fin a → ℕ} (e : ChainIndex l ≃ Fin n)
    (u : Fin a → ℂ) (r : Fin a) (i j : Fin (l r)) :
    finiteJordan e u (e ⟨r,i⟩) (e ⟨r,j⟩) =
      (u r • (1 : Matrix (Fin (l r)) (Fin (l r)) ℂ) +
        ActualAlternant.shiftMatrix (A := ℂ) (l r) 1) i j := by
  rw [finiteJordan,Matrix.reindexAlgEquiv_apply]
  change Matrix.blockDiagonal' (fun r => u r • (1 : Matrix (Fin (l r)) (Fin (l r)) ℂ) +
    ActualAlternant.shiftMatrix (l r) 1) (e.symm (e ⟨r,i⟩)) (e.symm (e ⟨r,j⟩)) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,Matrix.blockDiagonal'_apply_eq]

theorem finiteJordan_crossLabel {l : Fin a → ℕ} (e : ChainIndex l ≃ Fin n)
    (u : Fin a → ℂ) (i j : Fin n) (h : chainLabel e i ≠ chainLabel e j) :
    finiteJordan e u i j = 0 := by
  rw [finiteJordan,Matrix.reindexAlgEquiv_apply]
  change Matrix.blockDiagonal' (fun r => u r • (1 : Matrix (Fin (l r)) (Fin (l r)) ℂ) +
    ActualAlternant.shiftMatrix (l r) 1) (e.symm i) (e.symm j) = 0
  exact Matrix.blockDiagonal'_apply_ne _ _ _ h

theorem finiteJordan_diag {l : Fin a → ℕ} (e : ChainIndex l ≃ Fin n)
    (u : Fin a → ℂ) (i : Fin n) :
    finiteJordan e u i i = u (chainLabel e i) := by
  let k := e.symm i
  have h : e k = i := e.apply_symm_apply i
  rw [← h]
  rcases k with ⟨r,j⟩
  rw [finiteJordan_sameLabel]
  simp [chainLabel,ActualAlternant.shiftMatrix]

theorem finiteJordan_upper {l : Fin a → ℕ} (e : ChainIndex l ≃ Fin n)
    (mono : ∀ r, StrictMono (localSlot e r)) (u : Fin a → ℂ) :
    ∀ i j, j < i → finiteJordan e u i j=0 := by
  intro i j h
  by_cases hc : chainLabel e i = chainLabel e j
  · rcases hi : e.symm i with ⟨r,i'⟩
    rcases hj : e.symm j with ⟨v,j'⟩
    have H : r=v := by simpa [chainLabel,hi,hj] using hc
    subst v
    have he : e ⟨r,i'⟩ = i := by rw [←hi,Equiv.apply_symm_apply]
    have hf : e ⟨r,j'⟩ = j := by rw [←hj,Equiv.apply_symm_apply]
    have hlocal : j' < i' := (mono r).lt_iff_lt.mp (by
      change e ⟨r,j'⟩ < e ⟨r,i'⟩
      rwa [hf,he])
    rw [← he,← hf,finiteJordan_sameLabel]
    have hv : j'.val ≠ i'.val+1 := by
      have hh : j'.val < i'.val := hlocal
      omega
    simp [Matrix.one_apply_ne (ne_of_gt hlocal),ActualAlternant.shiftMatrix,hv]
  · exact finiteJordan_crossLabel e u i j hc

theorem finiteJordan_projection_preserves {l : Fin a → ℕ} (e f : ChainIndex l ≃ Fin n)
    (u : Fin a → ℂ) (a' i j : Fin n)
    (h : (i ∈ chainProjection e f a' ∧ j ∉ chainProjection e f a') ∨
      (j ∈ chainProjection e f a' ∧ i ∉ chainProjection e f a')) :
    finiteJordan e u i j = 0 := by
  apply finiteJordan_crossLabel
  intro he
  rcases h with h | h
  · exact h.2 ((assignedSlots_mem _ _ _ _).mpr
      (he.symm.trans ((assignedSlots_mem _ _ _ _).mp h.1)))
  · exact h.2 ((assignedSlots_mem _ _ _ _).mpr
      (he.trans ((assignedSlots_mem _ _ _ _).mp h.1)))

theorem finiteJordan_projection_diag {l : Fin a → ℕ} (e f : ChainIndex l ≃ Fin n)
    (u : Fin a → ℂ) (a' i : Fin n) (hi : i ∈ chainProjection e f a') :
    finiteJordan e u i i = u (chainLabel f a') := by
  rw [finiteJordan_diag, (assignedSlots_mem _ _ _ _).mp hi]

/-- BGS intersection annihilation on the original full alternating
tensor passes to the actual assignment projection. -/
theorem projectedAlt_inherits_annihilator {l : Fin a → ℕ} (e f : ChainIndex l ≃ Fin n)
    (u : Fin a → ℂ) :
    actualAnnihilator (fun _ : Fin n => finiteJordan e u) (ActualAlternant.alternant n) ≤
      actualAnnihilator (fun _ : Fin n => finiteJordan e u) (projectedAlt e f) :=
  actualAnnihilator_projection (chainProjection e f) (fun _ => finiteJordan e u)
    (finiteJordan_projection_preserves e f u) _

theorem chainLabel_multiplicity {l : Fin a → ℕ} (f : ChainIndex l ≃ Fin n)
    (r : Fin a) : AVCheck.ActualBlockChoice.multiplicity (chainLabel f) r = l r := by
  classical
  have hs : (Finset.univ : Finset (Fin (l r))).map (localSlot f r) =
      Finset.univ.filter (fun i => chainLabel f i=r) := by
    ext i
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_map.mp h
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      change (f.symm (f ⟨r,j⟩)).1 = r
      simp
    · intro h
      rcases hi : f.symm i with ⟨v,j⟩
      have hv : v=r := by simpa [chainLabel,hi] using (mem_filter.mp h).2
      subst v
      exact mem_map.mpr ⟨j,mem_univ _,by
        change f ⟨r,j⟩ = i
        rw [←hi, Equiv.apply_symm_apply]⟩
  rw [AVCheck.ActualBlockChoice.multiplicity,← hs,card_map,card_univ,Fintype.card_fin]

section EigenvalueRanks

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C]
variable {m p : ℕ}

/-- Actual small-symbol rank necessity for all eigenvalue groups:
the field-specific Fin-indexed Vandermonde nonvanishing is proved here,
not left as a premise. The only external ideal input is the global
BGS intersection annihilating the true alternating tensor. -/
theorem actual_small_necessity {l : Fin a → ℕ} (e f : ChainIndex l ≃ Fin n)
    (positive : ∀ r, 0<l r) (basis_mono : ∀ r, StrictMono (localSlot e r))
    (slot_mono : ∀ r, StrictMono (localSlot f r))
    (chainEig : Fin a → U) (value : U → ℂ) (injective : Function.Injective value)
    (q : ℕ) (c : ℂ) (hp : 0<p) (hpq : Nat.Coprime p q) (hc0 : c≠0) (hc : (p:ℂ)*c=q)
    (r0 : ℕ) (hr : r0<p) (hn : n=p*m+r0)
    (choices : C → BlockChoice m p n)
    (ann : (⨅ t, choiceIdeal q c (choices t)) ≤
      actualAnnihilator (fun _ : Fin n => finiteJordan e (value ∘ chainEig)) (ActualAlternant.alternant n)) :
    let label := chainEig ∘ chainLabel f
    (∑ u : U, AVCheck.ActualBlockChoice.multiplicity label u / p) = m ∧
    (∑ u : U, AVCheck.ActualBlockChoice.multiplicity label u % p) = r0 ∧
    ∀ u : U, (∑ r ∈ Finset.univ.filter (fun r => chainEig r=u),
      (l r-q*(AVCheck.ActualBlockChoice.multiplicity label u/p))) ≤ AVCheck.ActualBlockChoice.multiplicity label u % p := by
  classical
  dsimp
  let X := fun _ : Fin n => finiteJordan e (value ∘ chainEig)
  let S := chainProjection e f
  let label := chainEig ∘ chainLabel f
  let v := projectedAlt e f
  have upper : ∀ a i j, j < i → X a i j=0 := by
    intro a i j h
    exact finiteJordan_upper e basis_mono _ i j h
  have diag : ∀ a i, i ∈ S a → X a i i = value (label a) :=
    finiteJordan_projection_diag e f _
  have preserves : ∀ a i j, (i∈S a ∧ j∉S a) ∨ (j∈S a ∧ i∉S a) → X a i j=0 :=
    finiteJordan_projection_preserves e f _
  have annP : (⨅ t, choiceIdeal q c (choices t)) ≤ actualAnnihilator X v :=
    ann.trans (projectedAlt_inherits_annihilator e f _)
  have fixed : assignmentProjection S v = v := projectedAlt_fixed e f
  have nonzero : v≠0 := projectedAlt_nonzero e f
  obtain ⟨t,good⟩ := exists_goodChoice_actual q c choices X upper S
    (fun i => value (label i)) diag preserves hp hpq hc0 hc v nonzero fixed annP
  have goodL := goodChoice_labels label value injective (choices t) good
  obtain ⟨hA,hD,hcap⟩ := exact_surviving_capacities hp r0 hr hn label (choices t) goodL
  refine ⟨hA,hD,?_⟩
  intro u
  have hrank := actual_rank_excess_bound q c choices X upper S label value injective diag
    preserves hp hpq hc0 hc r0 hr hn (chainLabel f) chainEig (fun _=>rfl)
      v fixed annP (vandermonde_action_nonzero e f _ positive slot_mono) u
  simpa only [chainLabel_multiplicity] using hrank

end EigenvalueRanks

end Necessity



section OrderedEnumeration

/-- A chain's increasing enumeration of its slots, obtained from an
arbitrary enumeration of the dependent chain basis. -/
def sortedLocal {l : Fin a → ℕ} (e : ChainIndex l ≃ Fin n) (r : Fin a) :
    Fin (l r) ↪o Fin n :=
  (Finset.univ.filter (fun i => chainLabel e i=r)).orderEmbOfFin (chainLabel_multiplicity e r)

theorem sortedLocal_label {l : Fin a → ℕ} (e : ChainIndex l ≃ Fin n)
    (r : Fin a) (i : Fin (l r)) :
    chainLabel e (sortedLocal e r i)=r := by
  unfold sortedLocal
  exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem
    (Finset.univ.filter (fun i => chainLabel e i=r)) (chainLabel_multiplicity e r) i)).2

/-- A genuine enumeration of the entire chain basis/assignment whose
restriction to each chain is increasing. It exists without any
monotonicity assumption on the initial enumeration. -/
def orderedEnumeration {l : Fin a → ℕ} (e : ChainIndex l ≃ Fin n) :
    ChainIndex l ≃ Fin n :=
  Equiv.ofBijective (fun k => sortedLocal e k.1 k.2) (by
    constructor
    · rintro ⟨r,i⟩ ⟨v,j⟩ h
      have hv : r=v := (sortedLocal_label e r i).symm.trans
        ((congrArg (chainLabel e) h).trans (sortedLocal_label e v j))
      subst v
      have hi : i=j := (sortedLocal e r).injective h
      subst j
      rfl
    · intro i
      let r := chainLabel e i
      have hmem : i ∈ Finset.univ.filter (fun i => chainLabel e i=r) := by simp [r]
      have hs : i ∈ Set.range (sortedLocal e r) := by
        unfold sortedLocal
        rw [Finset.range_orderEmbOfFin]
        exact hmem
      obtain ⟨j,hj⟩ := hs
      exact ⟨⟨r,j⟩,hj⟩)

theorem orderedEnumeration_mono {l : Fin a → ℕ} (e : ChainIndex l ≃ Fin n) (r : Fin a) :
    StrictMono (localSlot (orderedEnumeration e) r) :=
  (sortedLocal e r).strictMono

theorem orderedEnumeration_label {l : Fin a → ℕ} (e : ChainIndex l ≃ Fin n) (i : Fin n) :
    chainLabel (orderedEnumeration e) i = chainLabel e i := by
  let f := orderedEnumeration e
  let k := f.symm i
  have h : f k=i := f.apply_symm_apply i
  rw [←h]
  change (f.symm (f k)).1 = chainLabel e (f k)
  rw [Equiv.symm_apply_apply]
  exact (sortedLocal_label e k.1 k.2).symm

end OrderedEnumeration

section DirectSumConverse

/-- An ordinary block-diagonal matrix of arbitrary block sizes in
the actual finite basis (also allowing a zero residual block). -/
def finiteBlocks {l : Fin a → ℕ} (e : ChainIndex l ≃ Fin n)
    (T : ∀ r, Matrix (Fin (l r)) (Fin (l r)) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ e (Matrix.blockDiagonal' T)

theorem finiteBlocks_power_same {l : Fin a → ℕ} (e : ChainIndex l ≃ Fin n)
    (T : ∀ r, Matrix (Fin (l r)) (Fin (l r)) ℂ)
    (r : Fin a) (i j : Fin (l r)) (k : ℕ) :
    (finiteBlocks e T ^ k) (e ⟨r,i⟩) (e ⟨r,j⟩) = (T r ^ k) i j := by
  rw [finiteBlocks,← map_pow,← Matrix.blockDiagonal'_pow,Matrix.reindexAlgEquiv_apply]
  change Matrix.blockDiagonal' (T^k) (e.symm (e ⟨r,i⟩)) (e.symm (e ⟨r,j⟩)) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,Matrix.blockDiagonal'_apply_eq]
  rfl

theorem finiteBlocks_power_cross {l : Fin a → ℕ} (e : ChainIndex l ≃ Fin n)
    (T : ∀ r, Matrix (Fin (l r)) (Fin (l r)) ℂ)
    (i j : Fin n) (k : ℕ) (h : chainLabel e i ≠ chainLabel e j) :
    (finiteBlocks e T ^ k) i j = 0 := by
  rw [finiteBlocks,← map_pow,← Matrix.blockDiagonal'_pow,Matrix.reindexAlgEquiv_apply]
  change Matrix.blockDiagonal' (T^k) (e.symm i) (e.symm j) = _
  exact Matrix.blockDiagonal'_apply_ne _ _ _ h

def compatible {l : Fin a → ℕ} (e f : ChainIndex l ≃ Fin n) (w : Fin n → Fin n) : Prop :=
  ∀ i, chainLabel e (w i) = chainLabel f i

/-- Read the local output coordinate of the actual full tensor when
its block assignment is compatible. -/
def localOutput {l : Fin a → ℕ} (e f : ChainIndex l ≃ Fin n) (w : Fin n → Fin n)
    (h : compatible e f w) (r : Fin a) (j : Fin (l r)) : Fin (l r) :=
  (fiberEquiv l r).symm ⟨e.symm (w (f ⟨r,j⟩)), by
    have H := h (f ⟨r,j⟩)
    simpa [chainLabel] using H⟩

theorem localOutput_embed {l : Fin a → ℕ} (e f : ChainIndex l ≃ Fin n) (w : Fin n → Fin n)
    (h : compatible e f w) (r : Fin a) (j : Fin (l r)) :
    e ⟨r,localOutput e f w h r j⟩ = w (f ⟨r,j⟩) := by
  have he := (fiberEquiv l r).apply_symm_apply
    (⟨e.symm (w (f ⟨r,j⟩)), by
      have H := h (f ⟨r,j⟩)
      simpa [chainLabel] using H⟩ : {k : ChainIndex l // k.1=r})
  have hv := congrArg Subtype.val he
  change (⟨r,localOutput e f w h r j⟩ : ChainIndex l) = e.symm (w (f ⟨r,j⟩)) at hv
  rw [hv,Equiv.apply_symm_apply]

/-- The explicit actual block powers factor at a compatible output
coordinate as the product of ordinary block ActualAlternant.alternant readouts.  This
is the key tensor decomposition for the converse on a direct sum. -/
theorem tensorAct_blockPowers_factor {l : Fin a → ℕ} (e f : ChainIndex l ≃ Fin n)
    (T : ∀ r, Matrix (Fin (l r)) (Fin (l r)) ℂ) (d : Fin n → ℕ)
    (w : Fin n → Fin n) (hw : compatible e f w) :
    tensorAct (fun i => finiteBlocks e T ^ d i) (projectedAlt e f) w =
      ((intSign (f.symm.trans e):ℤ):ℂ) *
        ∏ r, tensorAct (fun j => T r ^ d (f ⟨r,j⟩))
          (ActualAlternant.alternant (l r)) (localOutput e f w hw r) := by
  classical
  rw [tensorAct_projectedAlt_expand]
  simp_rw [ActualAlternant.tensorAct_alternant_expand]
  rw [Fintype.prod_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [assignedPerm_sign,Finset.prod_mul_distrib,mul_assoc]
  congr 1
  congr 1
  rw [← Equiv.prod_comp f (fun k : Fin n =>
    (finiteBlocks e T ^ d k) (w k) (assignedPerm e f t k))]
  rw [← Finset.univ_sigma_univ, Finset.prod_sigma]
  apply Finset.prod_congr rfl
  intro r hr
  apply Finset.prod_congr rfl
  intro j hj
  have hinput : assignedPerm e f t (f ⟨r,j⟩) = e ⟨r,t r j⟩ := by
    simp [assignedPerm,globalPerm]
  rw [← localOutput_embed e f w hw r j,hinput,finiteBlocks_power_same]

/-- Any incompatible output coefficient of the true projected
ActualAlternant.alternant action by ordinary block powers vanishes. -/
theorem tensorAct_blockPowers_zero_of_incompatible {l : Fin a → ℕ}
    (e f : ChainIndex l ≃ Fin n) (T : ∀ r, Matrix (Fin (l r)) (Fin (l r)) ℂ)
    (d : Fin n → ℕ) (w : Fin n → Fin n) (hw : ¬ compatible e f w) :
    tensorAct (fun i => finiteBlocks e T ^ d i) (projectedAlt e f) w = 0 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, chainLabel e (w i) ≠ chainLabel f i := by
    by_contra! h; exact hw h
  rw [tensorAct_projectedAlt_expand]
  apply Finset.sum_eq_zero
  intro t ht
  have hcross : chainLabel e (w i) ≠ chainLabel e (assignedPerm e f t i) := by
    rw [assignedPerm_labels]; exact hi
  have hzero : (∏ k, (finiteBlocks e T ^ d k) (w k) (assignedPerm e f t k)) = 0 :=
    Finset.prod_eq_zero (mem_univ i) (finiteBlocks_power_cross e T _ _ _ hcross)
  rw [hzero,mul_zero]


/-- Extend a local block exponent by zero to all the other slots. -/
def extendExponent {l : Fin a → ℕ} (f : ChainIndex l ≃ Fin n)
    (r : Fin a) (d : Fin (l r) → ℕ) : Fin n → ℕ :=
  Function.extend (localSlot f r) d (fun _ => 0)

theorem extendExponent_at {l : Fin a → ℕ} (f : ChainIndex l ≃ Fin n)
    (r : Fin a) (d : Fin (l r) → ℕ) (j : Fin (l r)) :
    extendExponent f r d (f ⟨r,j⟩) = d j :=
  (localSlot f r).injective.extend_apply d _ j

theorem extendExponent_else {l : Fin a → ℕ} (f : ChainIndex l ≃ Fin n)
    (r b : Fin a) (d : Fin (l r) → ℕ) (j : Fin (l b)) (hne : b≠r) :
    extendExponent f r d (f ⟨b,j⟩) = 0 := by
  unfold extendExponent
  apply Function.extend_apply'
  rintro ⟨i,hi⟩
  change f ⟨r,i⟩ = f ⟨b,j⟩ at hi
  exact hne ((congrArg Sigma.fst (f.injective hi)).symm)

/-- Renaming the local monomial into actual block slots is precisely
the global monomial whose other slot exponents are zero. -/
theorem rename_full_monomial {l : Fin a → ℕ} (f : ChainIndex l ≃ Fin n)
    (r : Fin a) (d : Fin (l r) → ℕ) :
    MvPolynomial.rename (localSlot f r) (∏ j, (MvPolynomial.X j : MvPolynomial (Fin (l r)) ℂ)^d j) =
      ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℂ)^extendExponent f r d i := by
  classical
  simp only [map_prod,map_pow,MvPolynomial.rename_X]
  let S : Finset (Fin n) := univ.map (localSlot f r)
  calc
    _ = ∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) ℂ)^extendExponent f r d i := by
      unfold S
      rw [Finset.prod_map]
      apply Finset.prod_congr rfl
      intro j hj
      change (MvPolynomial.X (f ⟨r,j⟩) : MvPolynomial (Fin n) ℂ)^d j =
        (MvPolynomial.X (f ⟨r,j⟩))^extendExponent f r d (f ⟨r,j⟩)
      rw [extendExponent_at]
    _ = _ := by
      apply Finset.prod_subset (Finset.subset_univ S)
      intro i hi hS
      have he : ¬∃ j, localSlot f r j=i := by
        rintro ⟨j,hj⟩
        exact hS (mem_map.mpr ⟨j,mem_univ _,hj⟩)
      have hz : extendExponent f r d i=0 := Function.extend_apply' _ _ _ he
      rw [hz,pow_zero]

theorem full_monomial_eq {k : ℕ} (d : Fin k →₀ ℕ) (c : ℂ) :
    MvPolynomial.monomial d c = MvPolynomial.C c *
      ∏ i : Fin k, (MvPolynomial.X i)^d i := by
  classical
  rw [MvPolynomial.monomial_eq,Finsupp.prod]
  congr 1
  apply Finset.prod_subset (Finset.subset_univ d.support)
  intro i hi hn
  rw [Finsupp.not_mem_support_iff.mp hn,pow_zero]

theorem full_monomial_readout {m n : ℕ}
    (X : Fin m → Matrix (Fin n) (Fin n) ℂ) (d : Fin m → ℕ)
    (c : ℂ) (v : TensorCoord ℂ m n) (w : Fin m → Fin n) :
    (ActualAlternant.slotEval X (MvPolynomial.C c * ∏ i, (MvPolynomial.X i)^d i)
      *ᵥ v) w = c * tensorAct (fun i => X i^d i) v w := by
  rw [map_mul,slotEval_monomial,← MvPolynomial.algebraMap_eq,AlgHom.commutes,
    Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,Matrix.smul_mulVec_assoc]
  rfl

/-- The actual readout of a polynomial in a single selected block on
the projected tensor factors through the block's own ActualAlternant.alternant. All
other block alternants contribute a fixed scalar. -/
theorem renamed_local_eval_compatible {l : Fin a → ℕ}
    (e f : ChainIndex l ≃ Fin n)
    (T : ∀ b, Matrix (Fin (l b)) (Fin (l b)) ℂ)
    (r : Fin a) (P : MvPolynomial (Fin (l r)) ℂ)
    (w : Fin n → Fin n) (hw : compatible e f w) :
    (ActualAlternant.slotEval (fun _ : Fin n => finiteBlocks e T)
      (MvPolynomial.rename (localSlot f r) P) *ᵥ projectedAlt e f) w =
      (((intSign (f.symm.trans e):ℤ):ℂ) *
        ∏ b ∈ univ.erase r, ActualAlternant.alternant (l b) (localOutput e f w hw b)) *
        (ActualAlternant.slotEval (fun _ : Fin (l r) => T r) P *ᵥ ActualAlternant.alternant (l r))
          (localOutput e f w hw r) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [full_monomial_eq, map_mul, MvPolynomial.rename_C, rename_full_monomial]
    rw [full_monomial_readout,full_monomial_readout,tensorAct_blockPowers_factor e f T _ w hw]
    rw [← Finset.mul_prod_erase univ _ (mem_univ r)]
    have hlocal : (fun j : Fin (l r) => T r ^ extendExponent f r d (f ⟨r,j⟩)) =
        fun j => T r^d j := by
      funext j; rw [extendExponent_at]
    rw [hlocal]
    have hothers : ∀ b ∈ univ.erase r,
        tensorAct (fun j : Fin (l b) => T b ^ extendExponent f r d (f ⟨b,j⟩))
          (ActualAlternant.alternant (l b)) (localOutput e f w hw b) =
        ActualAlternant.alternant (l b) (localOutput e f w hw b) := by
      intro b hb
      have hz : (fun j : Fin (l b) => T b ^ extendExponent f r d (f ⟨b,j⟩)) =
          (fun _ => (1 : Matrix (Fin (l b)) (Fin (l b)) ℂ)) := by
        funext j
        rw [extendExponent_else f r b d j (ne_of_mem_erase hb),pow_zero]
      rw [hz,tensorAct_one]
    rw [Finset.prod_congr rfl hothers]
    ring
  | add P Q hP hQ =>
    simp only [map_add, Matrix.add_mulVec, Pi.add_apply, hP, hQ, mul_add]

/-- At incompatible output coordinates the actual readout of every
polynomial in a selected block vanishes. -/
theorem renamed_local_eval_incompatible {l : Fin a → ℕ}
    (e f : ChainIndex l ≃ Fin n)
    (T : ∀ b, Matrix (Fin (l b)) (Fin (l b)) ℂ)
    (r : Fin a) (P : MvPolynomial (Fin (l r)) ℂ)
    (w : Fin n → Fin n) (hw : ¬ compatible e f w) :
    (ActualAlternant.slotEval (fun _ : Fin n => finiteBlocks e T)
      (MvPolynomial.rename (localSlot f r) P) *ᵥ projectedAlt e f) w = 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [full_monomial_eq,map_mul,MvPolynomial.rename_C,rename_full_monomial,
      full_monomial_readout,tensorAct_blockPowers_zero_of_incompatible e f T _ w hw,mul_zero]
  | add P Q hP hQ => simp only [map_add,Matrix.add_mulVec,Pi.add_apply,hP,hQ,add_zero]

/-- The actual local annihilator of any one block's alternating
tensor lifts into the actual annihilator of the global projected
alternating tensor, by the two readout identities. -/
theorem renamed_local_annihilation {l : Fin a → ℕ}
    (e f : ChainIndex l ≃ Fin n)
    (T : ∀ b, Matrix (Fin (l b)) (Fin (l b)) ℂ)
    (r : Fin a) (P : MvPolynomial (Fin (l r)) ℂ)
    (kill : ActualAlternant.slotEval (fun _ : Fin (l r) => T r) P *ᵥ ActualAlternant.alternant (l r)=0) :
    ActualAlternant.slotEval (fun _ : Fin n => finiteBlocks e T)
      (MvPolynomial.rename (localSlot f r) P) *ᵥ projectedAlt e f = 0 := by
  classical
  funext w
  by_cases hw : compatible e f w
  · rw [renamed_local_eval_compatible e f T r P w hw,kill]
    simp
  · exact renamed_local_eval_incompatible e f T r P w hw


section GlobalConverse
variable {m p : ℕ}

/-- The actual disjoint collection of p-block slots corresponding to
a compatible direct-sum assignment. -/
def choiceFromBlocks {l : Fin a → ℕ} (f : ChainIndex l ≃ Fin n)
    (idx : Fin m ↪ Fin a) (size : ∀ b, l (idx b)=p) : BlockChoice m p n where
  toFun ij := f ⟨idx ij.1, Fin.cast (size ij.1).symm ij.2⟩
  inj' := by
    rintro ⟨b,i⟩ ⟨j,k⟩ H
    have he := f.injective H
    have hb : b=j := idx.injective (congrArg Sigma.fst he)
    subst j
    congr
    apply Fin.ext
    exact congrArg (fun x : ChainIndex l => x.2.val) he

/-- Lift the actual normalized block annihilation theorem, with its
literal block polynomials, to any chosen p-block of an arbitrary
direct sum. -/
theorem renamed_blockPolynomial_zero {l : Fin a → ℕ}
    (e f : ChainIndex l ≃ Fin n)
    (T : ∀ r, Matrix (Fin (l r)) (Fin (l r)) ℂ)
    (r : Fin a) (size : l r=p) (u : ℂ)
    (diag : ∀ i, T r i i=u) (upper : ∀ i j, j < i → T r i j=0)
    (q : ℕ) (hp : 0<p) (c : ℂ) (hc : (p:ℂ)*c=q)
    (nilp : (T r-u•(1 : Matrix (Fin (l r)) (Fin (l r)) ℂ))^q=0)
    (i : Fin p) :
    ActualAlternant.slotEval (fun _ : Fin n => finiteBlocks e T)
      (MvPolynomial.rename (fun j : Fin p => f ⟨r,Fin.cast size.symm j⟩)
        (AVCheck.ActualBlockNormalization.blockPolynomial q c i)) *ᵥ projectedAlt e f=0 := by
  subst p
  change ActualAlternant.slotEval (fun _ : Fin n => finiteBlocks e T)
    (MvPolynomial.rename (localSlot f r)
      (AVCheck.ActualBlockNormalization.blockPolynomial q c i)) *ᵥ projectedAlt e f=0
  apply renamed_local_annihilation
  exact AVCheck.ActualAlternantNormalization.blockPolynomial_action_zero
    (T r) u diag upper q hp c hc nilp i

/-- Every actual block generator for the compatible choice
annihilates the projected alternating tensor; no condition is put on
the direct-sum residual blocks. -/
theorem compatible_choice_annihilates {l : Fin a → ℕ}
    (e f : ChainIndex l ≃ Fin n)
    (T : ∀ r, Matrix (Fin (l r)) (Fin (l r)) ℂ)
    (idx : Fin m ↪ Fin a) (size : ∀ b, l (idx b)=p)
    (u : Fin m → ℂ)
    (diag : ∀ b i, T (idx b) i i=u b)
    (upper : ∀ b i j, j < i → T (idx b) i j=0)
    (q : ℕ) (hp : 0<p) (c : ℂ) (hc : (p:ℂ)*c=q)
    (nilp : ∀ b, (T (idx b)-u b•(1 : Matrix (Fin (l (idx b))) (Fin (l (idx b))) ℂ))^q=0) :
    choiceIdeal q c (choiceFromBlocks f idx size) ≤
      actualAnnihilator (fun _ : Fin n => finiteBlocks e T) (projectedAlt e f) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨b,i,rfl⟩
  apply (mem_actualAnnihilator _ _ _).mpr
  exact renamed_blockPolynomial_zero e f T (idx b) (size b)
    (u b) (diag b) (upper b) q hp c hc (nilp b) i

/-- The actual full alternating tensor is the sum of its projections
onto every block assignment; every output coordinate has exactly one
assignment label. -/
theorem alternant_sum_assignmentProjections {l : Fin a → ℕ}
    (e : ChainIndex l ≃ Fin n) :
    ∑ assign : Fin n → Fin a,
      assignmentProjection (assignedSlots (chainLabel e) assign) (ActualAlternant.alternant n : TensorCoord ℂ n n) =
      ActualAlternant.alternant n := by
  classical
  funext w
  rw [Finset.sum_apply]
  simp_rw [ActualAlternant.assignmentProjection_apply,assignedSlots_mem]
  rw [Finset.sum_eq_single (fun k => chainLabel e (w k))]
  · simp
  · intro assign ha hne
    apply if_neg
    intro H
    exact hne (funext fun k => (H k).symm)
  · simp

/-- BGS intersection annihilation on arbitrary direct sums of m
p-blocks satisfying Y^q=0 and arbitrary residual blocks, expressed
in actual tensor coordinates. A compatible assignment contributes
an actual choice and is killed by its ideal; an incompatible one
contributes zero. Sum every projection to recover full annihilation. -/
theorem actual_directSum_converse {l : Fin a → ℕ} (e : ChainIndex l ≃ Fin n)
    (T : ∀ r, Matrix (Fin (l r)) (Fin (l r)) ℂ)
    (idx : Fin m ↪ Fin a) (size : ∀ b, l (idx b)=p)
    (u : Fin m → ℂ)
    (diag : ∀ b i, T (idx b) i i=u b)
    (upper : ∀ b i j, j < i → T (idx b) i j=0)
    (q : ℕ) (hp : 0<p) (c : ℂ) (hc : (p:ℂ)*c=q)
    (nilp : ∀ b, (T (idx b)-u b•(1 : Matrix (Fin (l (idx b))) (Fin (l (idx b))) ℂ))^q=0) :
    (⨅ choices : BlockChoice m p n, choiceIdeal q c choices) ≤
      actualAnnihilator (fun _ : Fin n => finiteBlocks e T) (ActualAlternant.alternant n) := by
  classical
  let X := fun _ : Fin n => finiteBlocks e T
  letI := ActualAlternant.slotModule X
  change _ ≤ AVCheck.Small.tensorAnnihilator (ActualAlternant.alternant n)
  apply AVCheck.Small.sum_of_assignments_annihilates
    (ActualAlternant.alternant n)
    (fun assign : Fin n → Fin a =>
      assignmentProjection (assignedSlots (chainLabel e) assign) (ActualAlternant.alternant n))
  · exact alternant_sum_assignmentProjections e
  · intro assign
    change _ ≤ actualAnnihilator X
      (assignmentProjection (assignedSlots (chainLabel e) assign) (ActualAlternant.alternant n))
    by_cases H : ∃ s : Equiv.Perm (Fin n), ∀ i, chainLabel e (s i)=assign i
    · obtain ⟨s,hs⟩ := H
      let f := e.trans s.symm
      have he : chainLabel f=assign := by
        funext i
        simpa [f,chainLabel] using hs i
      rw [←he]
      change _ ≤ actualAnnihilator X (projectedAlt e f)
      exact (iInf_le (fun choices : BlockChoice m p n => choiceIdeal q c choices)
        (choiceFromBlocks f idx size)).trans
        (compatible_choice_annihilates e f T idx size u diag upper q hp c hc nilp)
    · rw [assignmentProjection_zero_of_no_perm (chainLabel e) assign H]
      intro P hP
      apply (mem_actualAnnihilator _ _ _).mpr
      exact Matrix.mulVec_zero _

end GlobalConverse

end DirectSumConverse


section CovariantLink
open AVCheck.ActualCovariantReadout

/-- Conjugation does not change the zero set of an actual
determinant-twisted covariant. Applied in both directions this
requires no additional tensor-module isomorphism premise. -/
theorem covariant_conjugate_zero_iff (F : LabelTuple n → MatrixPoly n)
    (heq : detTwistEquivariant F) (A g gi : Matrix (Fin n) (Fin n) ℂ)
    (h1 : g*gi=1) (h2 : gi*g=1) :
    covValue F (g*A*gi)=0 ↔ covValue F A=0 := by
  constructor
  · intro h
    have H := heq gi g (g*A*gi) h2 h1
    have E : gi*(g*A*gi)*g=A := by
      calc
        _ = (gi*g)*A*(gi*g) := by simp only [mul_assoc]
        _ = A := by simp [h2]
    rw [E,h,Matrix.mulVec_zero,smul_zero] at H
    exact H
  · intro h
    rw [heq g gi A h1 h2,h,Matrix.mulVec_zero,smul_zero]

variable {m p : ℕ}

/-- Explicit source-level bridge from the actual diagonal coordinate
ideal to the now verified small-symbol rank and residual tests.
The BGS/ES identification of the global ideal is retained as the
single ideal-theoretic literature identity. -/
theorem small_covariant_necessity {U : Type*} [Fintype U] [DecidableEq U]
    {l : Fin a → ℕ} (e : ChainIndex l ≃ Fin n)
    (positive : ∀ r,0<l r) (basis_mono : ∀ r, StrictMono (localSlot e r))
    (chainEig : Fin a → U) (value : U → ℂ) (injective : Function.Injective value)
    (q : ℕ) (c : ℂ) (hp : 0<p) (hpq : Nat.Coprime p q) (hc0 : c≠0) (hc : (p:ℂ)*c=q)
    (r0 : ℕ) (hr : r0<p) (hn : n=p*m+r0) (hn0 : 0<n)
    (F : LabelTuple n → MatrixPoly n) (heq : detTwistEquivariant F)
    (BGS : coordinateIdeal F =
      ⨅ choices : BlockChoice m p n, choiceIdeal q c choices)
    (A g gi : Matrix (Fin n) (Fin n) ℂ) (h1 : g*gi=1) (h2 : gi*g=1)
    (similar : A=g*finiteJordan e (value ∘ chainEig)*gi)
    (zero : covValue F A=0) :
    let label := chainEig ∘ chainLabel e
    (∑ u : U, AVCheck.ActualBlockChoice.multiplicity label u / p) = m ∧
    (∑ u : U, AVCheck.ActualBlockChoice.multiplicity label u % p) = r0 ∧
    ∀ u : U, (∑ r ∈ Finset.univ.filter (fun r => chainEig r=u),
      (l r-q*(AVCheck.ActualBlockChoice.multiplicity label u/p))) ≤
      AVCheck.ActualBlockChoice.multiplicity label u % p := by
  have hz : covValue F (finiteJordan e (value ∘ chainEig))=0 := by
    rw [similar] at zero
    exact (covariant_conjugate_zero_iff F heq _ g gi h1 h2).mp zero
  have ann := (covariant_zero_iff_coordinateIdeal_annihilates hn0 F heq _).mp hz
  rw [BGS] at ann
  exact actual_small_necessity e e positive basis_mono basis_mono chainEig value injective
    q c hp hpq hc0 hc r0 hr hn id ann

/-- The genuine small-symbol converse for arbitrary direct sums of
p-blocks with qth-power nilpotent part and arbitrary residual
blocks, after the stated BGS/ES ideal identity. -/
theorem small_covariant_directSum_converse {l : Fin a → ℕ} (e : ChainIndex l ≃ Fin n)
    (T : ∀ r, Matrix (Fin (l r)) (Fin (l r)) ℂ)
    (idx : Fin m ↪ Fin a) (size : ∀ b, l (idx b)=p)
    (u : Fin m → ℂ)
    (diag : ∀ b i, T (idx b) i i=u b)
    (upper : ∀ b i j, j < i → T (idx b) i j=0)
    (q : ℕ) (hp : 0<p) (c : ℂ) (hc : (p:ℂ)*c=q)
    (nilp : ∀ b, (T (idx b)-u b•(1 : Matrix (Fin (l (idx b))) (Fin (l (idx b))) ℂ))^q=0)
    (hn0 : 0<n) (F : LabelTuple n → MatrixPoly n) (heq : detTwistEquivariant F)
    (BGS : coordinateIdeal F =
      ⨅ choices : BlockChoice m p n, choiceIdeal q c choices)
    (A g gi : Matrix (Fin n) (Fin n) ℂ) (h1 : g*gi=1) (h2 : gi*g=1)
    (similar : A=g*finiteBlocks e T*gi) :
    covValue F A=0 := by
  rw [similar]
  apply (covariant_conjugate_zero_iff F heq _ g gi h1 h2).mpr
  apply (covariant_zero_iff_coordinateIdeal_annihilates hn0 F heq _).mpr
  rw [BGS]
  exact actual_directSum_converse e T idx size u diag upper q hp c hc nilp

end CovariantLink

end
end AVCheck.ActualSmallSymbol
