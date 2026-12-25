import AVCheck.ActualOccupancyCasimir
import AVCheck.ActualHighCollision

/-! Actual initial-value injectivity for polynomial solutions and
the Euler projection of the constructed symbol onto the concrete
top zero-weight kernel. -/

namespace AVCheck.ActualTopSymbol
noncomputable section
open scoped BigOperators
open AVCheck.High AVCheck.ActualHighCollision AVCheck.ActualSymmetric
open AVCheck.ActualSymmetricWeights AVCheck.ActualOccupancyCasimir
open AVCheck.ActualUniversalHigh AVCheck.Uniqueness
open Polynomial
variable {A E : Type*} [Fintype A] [DecidableEq A] [Fintype E]

/-- A true radial polynomial is determined by its value at a regular
diagonal point. Every target point is reached by the actual polynomial
affine path, even when the endpoint itself has collisions. -/
theorem radial_initial_zero (c : ℂ) (T : A→A→E→E→ℂ)
    (hT : ∀ i j e l,T i j e l=T j i e l) (f : E→MP A)
    (rad : RadialSolution c T f) (u : A→ℂ) (hu : Function.Injective u)
    (hzero : ∀ e,MvPolynomial.eval u (f e)=0) :
    f=0 := by
  funext e
  apply MvPolynomial.funext
  intro v
  have h := collision_zero_transport u v hu
    (collisionMatrix c T id u v) (groupedPath id u v f)
    (groupedPath_ODE c T f hT rad id u v hu)
    (fun e=>by simpa using hzero e) e
  simpa using h

def radialPolynomialSpace (c : ℂ) (T : A→A→E→E→ℂ) : Submodule ℂ (E→MP A) where
  carrier := {f | RadialSolution c T f}
  zero_mem' := by
    intro x hx i e
    simp [radialNumerator]
  add_mem' := by
    intro f g hf hg x hx i e
    change MvPolynomial.eval x (MvPolynomial.pderiv i (f e+g e))=_
    rw [map_add,map_add,hf x hx i e,hg x hx i e,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    unfold radialNumerator
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,map_add,add_div]
  smul_mem' := by
    intro a f hf x hx i e
    change MvPolynomial.eval x (MvPolynomial.pderiv i (a•f e))=_
    rw [MvPolynomial.smul_eq_C_mul,MvPolynomial.pderiv_C_mul,map_mul,MvPolynomial.eval_C,
      hf x hx i e,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    unfold radialNumerator
    simp only [Pi.smul_apply,MvPolynomial.smul_eq_C_mul,map_sum,map_mul,MvPolynomial.eval_C]
    rw [Finset.sum_div,Finset.sum_div,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    ring

def polynomialEvaluation (c : ℂ) (T : A→A→E→E→ℂ) (u : A→ℂ) :
    radialPolynomialSpace c T →ₗ[ℂ] (E→ℂ) where
  toFun f e := MvPolynomial.eval u (f.val e)
  map_add' f g := by funext e; exact map_add _ _ _
  map_smul' a f := by funext e; simp [MvPolynomial.smul_eq_C_mul,smul_eq_mul]

theorem radial_evaluation_injective (c : ℂ) (T : A→A→E→E→ℂ)
    (hT : ∀ i j e l,T i j e l=T j i e l) (u : A→ℂ) (hu : Function.Injective u) :
    Function.Injective (polynomialEvaluation c T u) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro f hf
  apply Subtype.ext
  apply radial_initial_zero c T hT f.val f.property u hu
  exact fun e=>congrFun (LinearMap.mem_ker.mp hf) e

/-- Actual polynomial radial solutions whose initial values lie in a
specified top zero-weight subspace. The inverse period-coordinate map
is constructed from the period basis, rather than being assumed. -/
theorem radial_period_basis_uniqueness
    {L s : ℕ} (hs : s≤L) (c : ℂ) (T : A→A→E→E→ℂ)
    (hT : ∀ i j e l,T i j e l=T j i e l)
    (u : A→ℂ) (hu : Function.Injective u)
    (W : Submodule ℂ (E→ℂ))
    (S : Submodule ℂ (radialPolynomialSpace c T))
    (hW : ∀ f : S,polynomialEvaluation c T u f.val ∈ W)
    (M : Exchange (K:=ℂ)) (hM : ExchangeData M)
    (R : ℕ→(supported (K:=ℂ) L s →ₗ[ℂ] supported (K:=ℂ) L s))
    (hrows : ActualExchangeRows L s M R)
    (periodBasis : supported (K:=ℂ) L s ≃ₗ[ℂ] W)
    (hloop : ∀ (f : S) i, i+1<L →
      periodBasis (R i (periodBasis.symm ⟨polynomialEvaluation c T u f.val,hW f⟩)) =
      ⟨polynomialEvaluation c T u f.val,hW f⟩) :
    Module.finrank ℂ S≤1 := by
  let eval : S→ₗ[ℂ] W :=
    { toFun f := ⟨polynomialEvaluation c T u f.val,hW f⟩
      map_add' f g := by apply Subtype.ext; exact map_add _ _ _
      map_smul' a f := by apply Subtype.ext; exact map_smul _ _ _ }
  let coord := periodBasis.symm.toLinearMap.comp eval
  have hinitial : Function.Injective eval := by
    intro f g h
    apply Subtype.ext
    apply radial_evaluation_injective c T hT u hu
    exact congrArg Subtype.val h
  apply polynomial_solution_finrank_le_one (K:=ℂ) (S:=↥S) (W:=↥W) hs hM R hrows coord periodBasis.toLinearMap eval
    periodBasis.injective hinitial
  · intro f
    simp [coord]
  · intro f i hi
    change periodBasis (periodBasis.symm (eval f))=periodBasis (R i (periodBasis.symm (eval f)))
    rw [LinearEquiv.apply_symm_apply]
    exact (hloop f i hi).symm


section TopProjection
variable {n s D : ℕ}

theorem scalarSeriesH_scale (p q : ℕ) (hp : 0<p) (x : Fin n→ℂ) (t : ℂ) (k : ℕ) :
    scalarSeriesH ((q:ℂ)/(p:ℂ)) (fun i=>t*x i) k =
      t^k*scalarSeriesH ((q:ℂ)/(p:ℂ)) x k := by
  rw [←operatorCoeff_diagonal p q hp,←operatorCoeff_diagonal p q hp]
  have he : diagonalEnd (fun i=>t*x i)=t•diagonalEnd x := by
    ext v i
    simp [diagonalEnd,smul_eq_mul,mul_assoc]
  rw [he,operatorCoeff_homogeneous p q hp]

theorem scalarB_scale (H : ℕ→ℂ) (x t : ℂ) (k : ℕ) :
    B (fun j=>t^j*H j) (t*x) k=t^k*B H x k := by
  induction k with
  | zero => simp [B_zero]
  | succ k ih =>
    rw [B_succ,B_succ,ih]
    simp only [smul_eq_mul,mul_one,pow_succ']
    ring

theorem actualDiagonalPoly_scale (p q : ℕ) (hp : 0<p)
    (mom : (Fin s→Fin (s*D+1))→ℂ) (coords : Fin s→Fin n) (x : Fin n→ℂ) (t : ℂ) :
    MvPolynomial.eval (fun i=>t*x i) (actualDiagonalPoly ((q:ℂ)/(p:ℂ)) mom coords) =
      t^(s*D)*MvPolynomial.eval x (actualDiagonalPoly ((q:ℂ)/(p:ℂ)) mom coords) := by
  rw [eval_actualDiagonalPoly,eval_actualDiagonalPoly,diagonalCoefficient,diagonalCoefficient,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α hα
  have h : scalarSeriesH ((q:ℂ)/(p:ℂ)) (fun i=>t*x i) =
      fun k=>t^k*scalarSeriesH ((q:ℂ)/(p:ℂ)) x k :=
    funext (scalarSeriesH_scale p q hp x t)
  simp_rw [h,scalarB_scale]
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,(mem_multiIndices α).mp hα]
  ring

/-- The genuine diagonal polynomial has precisely the Euler
eigenvalue sD, proved by differentiating its real polynomial scaling
identity along an affine ray. -/
theorem actualDiagonalPoly_euler (p q : ℕ) (hp : 0<p)
    (mom : (Fin s→Fin (s*D+1))→ℂ) (coords : Fin s→Fin n) (x : Fin n→ℂ) :
    ∑ i, x i * MvPolynomial.eval x
      (MvPolynomial.pderiv i (actualDiagonalPoly ((q:ℂ)/(p:ℂ)) mom coords)) =
      (s*D:ℕ)*MvPolynomial.eval x (actualDiagonalPoly ((q:ℂ)/(p:ℂ)) mom coords) := by
  let P := actualDiagonalPoly ((q:ℂ)/(p:ℂ)) mom coords
  let Q := affineHom (fun _ : Fin n=>0) x P
  have h : Q=Polynomial.C (MvPolynomial.eval x P)*Polynomial.X^(s*D) := by
    apply Polynomial.funext
    intro t
    simp only [Q,eval_affineHom,sub_zero,zero_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X]
    simp_rw [mul_comm (x _) t]
    rw [actualDiagonalPoly_scale p q hp mom coords x t]
    ring
  have h' := congrArg (fun F : Polynomial ℂ=> F.derivative.eval 1) h
  change (affineHom (fun _ : Fin n=>0) x P).derivative.eval 1=_ at h'
  rw [derivative_affineHom,eval_affineHom] at h'
  simp only [sub_zero,mul_one,zero_add,map_sum,map_mul,MvPolynomial.eval_C,
    Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add,
    Polynomial.derivative_pow,Polynomial.derivative_X,Polynomial.eval_one,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
    Polynomial.eval_X,one_pow,mul_one,nsmul_eq_mul] at h'
  linear_combination h'

theorem actualDiagonalPoly_same_occ (c : ℂ)
    (mom : (Fin s→Fin (s*D+1))→ℂ) (hmom : ∀ π a,mom (indexPerm π a)=mom a)
    (x y : Fin s→Fin n) (h : occurrence x=occurrence y) :
    actualDiagonalPoly c mom x=actualDiagonalPoly c mom y := by
  obtain ⟨π,hπ⟩ := (count_eq_iff_perm y x).mp (congrArg Subtype.val h.symm)
  have hxy : y=fun i=>x (π i) := funext (fun i=>(hπ i).symm)
  apply MvPolynomial.funext
  intro v
  rw [eval_actualDiagonalPoly,eval_actualDiagonalPoly,hxy]
  exact (diagonalCoefficient_perm _ _ mom hmom x π.symm).symm

/-- The actual diagonal polynomial, in the occupation basis. -/
def occDiagonalPoly (c : ℂ) (mom : (Fin s→Fin (s*D+1))→ℂ) (a : Occ n s) :
    MP (Fin n) := actualDiagonalPoly c mom (representative a)

theorem occDiagonalPoly_read (c : ℂ)
    (mom : (Fin s→Fin (s*D+1))→ℂ) (hmom : ∀ π a,mom (indexPerm π a)=mom a)
    (coords : Fin s→Fin n) :
    actualDiagonalPoly c mom coords=occDiagonalPoly c mom (occurrence coords) :=
  actualDiagonalPoly_same_occ c mom hmom coords (representative (occurrence coords))
    (by rw [representative_occurrence])

end TopProjection


section OccupancyTop
variable {n s D : ℕ}

theorem occurrenceCount_eq_count {k : ℕ} (coords : Fin k→Fin n) (i : Fin n) :
    occurrenceCount coords i=count coords i := by
  rw [count,Fintype.card_subtype,occurrenceCount]

theorem count_as_sum {k : ℕ} (coords : Fin k→Fin n) (i : Fin n) :
    count coords i=∑ j, if coords j=i then 1 else 0 := by
  rw [count,Fintype.card_subtype,Finset.sum_boole]
  simp

theorem count_update {k : ℕ} (coords : Fin k→Fin n) (a : Fin k) (j l : Fin n) :
    count (Function.update coords a j) l =
      count coords l-(if coords a=l then 1 else 0)+(if j=l then 1 else 0) := by
  rw [count_as_sum,count_as_sum]
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ a),
    ←Finset.sum_erase_add _ _ (Finset.mem_univ a)]
  have he : (∑ b ∈ Finset.univ.erase a, (if Function.update coords a j b=l then (1:ℕ) else 0)) =
      ∑ b ∈ Finset.univ.erase a, if coords b=l then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro b hb
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
  rw [he,Function.update_self]
  omega

theorem changedCoord_occurrence (coords : Fin (s+1)→Fin n) (i j : Fin n) :
    occurrence (changedCoord coords i j)=moveOcc (occurrence coords) i j := by
  classical
  by_cases h : ∃ a, coords a=i
  · have hi : 0<(occurrence coords).val i := by
      change 0<count coords i
      unfold count
      exact Fintype.card_pos_iff.mpr ⟨⟨Classical.choose h,Classical.choose_spec h⟩⟩
    rw [changedCoord,dif_pos h,moveOcc,dif_pos hi]
    apply Subtype.ext
    funext l
    change count (Function.update coords (Classical.choose h) j) l=_
    rw [count_update,Classical.choose_spec h,raiseOcc_apply,lowerOcc_apply]
    simp [occurrence,eq_comm]
  · have hi : ¬0<(occurrence coords).val i := by
      intro hpos
      change 0<count coords i at hpos
      obtain ⟨⟨a,ha⟩⟩ := Fintype.card_pos_iff.mp hpos
      exact h ⟨a,ha⟩
    rw [changedCoord,dif_neg h,moveOcc,dif_neg hi]

theorem actualPair_to_occ (c : ℂ)
    (mom : (Fin (s+1)→Fin ((s+1)*D+1))→ℂ) (hmom : ∀ π a,mom (indexPerm π a)=mom a)
    (x : Fin n→ℂ) (coords : Fin (s+1)→Fin n) (i j : Fin n) :
    MvPolynomial.eval x (radialNumerator c occupancyPairMatrix (actualDiagonalPoly c mom) i j coords) =
      c*rootPairValue (fun a=>MvPolynomial.eval x (occDiagonalPoly c mom a)) (occurrence coords) i j := by
  rw [occupancyPair_eval]
  simp only [occurrenceCount_eq_count]
  rw [occDiagonalPoly_read c mom hmom coords,
    occDiagonalPoly_read c mom hmom (changedCoord coords i j),
    occDiagonalPoly_read c mom hmom (changedCoord coords j i),
    changedCoord_occurrence,changedCoord_occurrence]
  unfold rootPairValue moveTerm
  change _ = c*((count coords i:ℂ)*((count coords j:ℂ)+1)*(_-_) +
    (count coords j:ℂ)*((count coords i:ℂ)+1)*(_-_))
  ring

theorem occ_rootPair_symm (f : Occ n (s+1)→ℂ) (a : Occ n (s+1)) (i j : Fin n) :
    rootPairValue f a i j=rootPairValue f a j i := by unfold rootPairValue; ring

/-- The actual polynomial solution satisfies the top-Casimir
constraint, using the genuine occupancy readout and Euler equation.
The degree condition is exactly D=c(n+s) for s+1 tensor factors. -/
theorem actualDiagonalPoly_top_kernel_regular (p q : ℕ) (hp : 0<p) (hq : 0<q)
    (hD : (D:ℂ)=((q:ℂ)/(p:ℂ))*((n:ℂ)+s)) (i0 : Fin n)
    (mom : (Fin (s+1)→Fin ((s+1)*D+1))→ℂ) (hmom : ∀ π a,mom (indexPerm π a)=mom a)
    (rad : ActualOccupancyRadial (n:=n) ((q:ℂ)/(p:ℂ)) mom)
    (x : Fin n→ℂ) (hx : Function.Injective x) :
    contraction (fun a=>MvPolynomial.eval x (occDiagonalPoly ((q:ℂ)/(p:ℂ)) mom a))=0 := by
  let c : ℂ := (q:ℂ)/(p:ℂ)
  let f : Occ n (s+1)→ℂ := fun a=>MvPolynomial.eval x (occDiagonalPoly c mom a)
  have hc : c≠0 := div_ne_zero (Nat.cast_ne_zero.mpr hq.ne') (Nat.cast_ne_zero.mpr hp.ne')
  apply top_from_euler i0 c hc f
  intro a
  let coords := representative a
  let d : Fin n→ℂ := fun i=>MvPolynomial.eval x
    (MvPolynomial.pderiv i (actualDiagonalPoly c mom coords))
  let t : Fin n→Fin n→ℂ := rootPairValue f a
  have hrad : ∀ i,d i=c • AVCheck.Symbols.rowSum (AVCheck.Symbols.flux x t) i := by
    intro i
    have he := actualOccupancyRadial_solution (n:=n) c mom rad x hx i coords
    change d i=∑ j,MvPolynomial.eval x (radialNumerator c occupancyPairMatrix (actualDiagonalPoly c mom) i j coords)/(x i-x j) at he
    rw [he]
    simp_rw [actualPair_to_occ c mom hmom,show occurrence coords=a from representative_occurrence a]
    simp only [AVCheck.Symbols.rowSum,AVCheck.Symbols.flux,smul_eq_mul,Finset.mul_sum, t, f]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hE := AVCheck.Symbols.radial_euler x d t c hx (occ_rootPair_symm f a)
    (rootPairValue_self f a) hrad
  have hhom := actualDiagonalPoly_euler p q hp mom coords x
  change (∑ i,x i*d i)=_ at hhom
  have hval : MvPolynomial.eval x (actualDiagonalPoly c mom coords)=f a := rfl
  rw [hval] at hhom
  simp only [smul_eq_mul] at hE
  rw [hhom] at hE
  simp only [Nat.cast_mul,Nat.cast_succ] at hE
  rw [hD] at hE
  change (c/2)*(∑ i,∑ j,rootPairValue f a i j)=_
  linear_combination -hE

/-- Actual contraction vanishes on every diagonal point, including
collisions, by polynomial density of the regular locus. -/
theorem actualDiagonalPoly_top_kernel (p q : ℕ) (hp : 0<p) (hq : 0<q)
    (hD : (D:ℂ)=((q:ℂ)/(p:ℂ))*((n:ℂ)+s)) (i0 : Fin n)
    (mom : (Fin (s+1)→Fin ((s+1)*D+1))→ℂ) (hmom : ∀ π a,mom (indexPerm π a)=mom a)
    (rad : ActualOccupancyRadial (n:=n) ((q:ℂ)/(p:ℂ)) mom)
    (x : Fin n→ℂ) :
    contraction (fun a=>MvPolynomial.eval x (occDiagonalPoly ((q:ℂ)/(p:ℂ)) mom a))=0 := by
  funext b
  let P : MP (Fin n) := ∑ i,MvPolynomial.C ((b.val i:ℂ)+1) *
      occDiagonalPoly ((q:ℂ)/(p:ℂ)) mom (raiseOcc b i)
  have hP : P=0 := by
    apply AVCheck.ActualRestriction.polynomial_zero_of_principal_open _
      (crossDenom (id : Fin n→Fin n)) (regularDiagonal_ne_zero (Fin n))
    intro y hy
    have hinj : Function.Injective y := by
      intro i j hij
      by_contra hne
      apply hy
      rw [eval_crossDenom]
      apply Finset.prod_eq_zero (i:=(i,j))
      · simp [crossPairs,hne]
      · exact sub_eq_zero.mpr hij
    have h := congrFun (actualDiagonalPoly_top_kernel_regular p q hp hq hD i0 mom hmom rad y hinj) b
    simpa [P,contraction] using h
  have he := congrArg (MvPolynomial.eval x) hP
  simpa [P,contraction] using he

end OccupancyTop


section ActualDiagonalWeights
variable {n s D : ℕ}

theorem diagonalEnd_conj_torus (x t : Fin n→ℂ) (ht : ∀ i,t i≠0) :
    (diagonalChange t ht).conjRingEquiv (diagonalEnd x)=diagonalEnd x := by
  apply LinearMap.ext
  intro v
  funext i
  rw [conj_eval]
  change t i*(x i*((t i)⁻¹*v i)) = x i*v i
  calc
    _ = (t i*(t i)⁻¹)*(x i*v i) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (ht i),one_mul]

/-- The genuine G diagonal value lies in the actual torus zero-weight
space of the symmetric-power endomorphism algebra. -/
def diagonalHighZeroWeight (p q : ℕ) (x : Fin n→ℂ)
    (mom : (Fin s→Fin (s*D+1))→ℂ) (hmom : ∀ π a,mom (indexPerm π a)=mom a) :
    zeroWeightEnd n s :=
  ⟨symmetricHigh (B (operatorCoeff p q (diagonalEnd x)) (diagonalEnd x)) mom hmom, by
    intro t ht v
    simpa only [diagonalEnd_conj_torus] using
      universalHigh_conj p q (diagonalEnd x) (diagonalChange t ht) mom hmom v⟩

theorem tensorCoord_highOperator_diag (H : ℕ→ℂ) (x : Fin n→ℂ)
    (mom : (Fin s→Fin (s*D+1))→ℂ) (row : Fin s→Fin n) (v : Tensor ℂ n s) :
    tensorCoord row (highOperator (B H (diagonalEnd x)) mom v) =
      diagonalCoefficient H x mom row*tensorCoord row v := by
  conv_lhs => rw [elementaryTensor_expansion v]
  rw [map_sum,map_sum]
  simp only [map_smul,highOperator_elementary_diagonal,tensorCoord_elementary,smul_eq_mul]
  classical
  rw [Finset.sum_eq_single row]
  · simp
    ring
  · intro b hb hne
    simp [Ne.symm hne]
  · simp

theorem diagonalHighZeroWeight_coords (p q : ℕ) (hp : 0<p) (x : Fin n→ℂ)
    (mom : (Fin s→Fin (s*D+1))→ℂ) (hmom : ∀ π a,mom (indexPerm π a)=mom a)
    (a : Occ n s) :
    zeroWeightCoords (diagonalHighZeroWeight p q x mom hmom) a =
      MvPolynomial.eval x (occDiagonalPoly ((q:ℂ)/(p:ℂ)) mom a) := by
  classical
  unfold zeroWeightCoords
  rw [coordinateEnd_eval]
  change tensorCoord (representative a) (highOperator (B (operatorCoeff p q (diagonalEnd x))
    (diagonalEnd x)) mom ((occupancyEquiv.symm (occUnit a)).val))=_
  rw [tensorCoord_highOperator_diag,operatorCoeff_diagonal p q hp]
  have he : tensorCoord (representative a) ((occupancyEquiv.symm (occUnit a)).val : Tensor ℂ n s)=1 := by
    change occupancyEquiv (occupancyEquiv.symm (occUnit a)) a=_
    rw [LinearEquiv.apply_symm_apply]
    simp [occUnit]
  rw [he,mul_one,occDiagonalPoly,eval_actualDiagonalPoly]

/-- The top zero-weight space, expressed intrinsically via the
explicit contraction on the true occupancy basis. -/
def actualTopWeight (n s : ℕ) : Submodule ℂ (zeroWeightEnd n (s+1)) :=
  LinearMap.ker (contraction.comp zeroWeightRead)

def actualTopWeight_equiv (n s : ℕ) :
    actualTopWeight n s ≃ₗ[ℂ] LinearMap.ker (contraction (n:=n) (s:=s)) where
  toFun x := ⟨zeroWeightEquiv x.val,x.property⟩
  invFun x := ⟨zeroWeightEquiv.symm x.val,by
    change contraction (zeroWeightEquiv (zeroWeightEquiv.symm x.val))=0
    rw [LinearEquiv.apply_symm_apply]
    exact x.property⟩
  left_inv x := by apply Subtype.ext; exact LinearEquiv.symm_apply_apply _ _
  right_inv x := by apply Subtype.ext; exact LinearEquiv.apply_symm_apply _ _
  map_add' x y := by apply Subtype.ext; exact map_add _ _ _
  map_smul' a x := by apply Subtype.ext; exact map_smul _ _ _

theorem actualTopWeight_dim (i0 : Fin n) :
    Module.finrank ℂ (actualTopWeight n s)=(n+s-1).choose (s+1) := by
  rw [(actualTopWeight_equiv n s).finrank_eq,contraction_ker_finrank_top i0]

theorem diagonalHighZeroWeight_in_top (p q : ℕ) (hp : 0<p) (hq : 0<q)
    (hD : (D:ℂ)=((q:ℂ)/(p:ℂ))*((n:ℂ)+s)) (i0 : Fin n)
    (mom : (Fin (s+1)→Fin ((s+1)*D+1))→ℂ) (hmom : ∀ π a,mom (indexPerm π a)=mom a)
    (rad : ActualOccupancyRadial (n:=n) ((q:ℂ)/(p:ℂ)) mom)
    (x : Fin n→ℂ) :
    diagonalHighZeroWeight p q x mom hmom∈actualTopWeight n s := by
  change contraction (zeroWeightCoords (diagonalHighZeroWeight p q x mom hmom))=0
  have he : zeroWeightCoords (diagonalHighZeroWeight p q x mom hmom)=
      fun a=>MvPolynomial.eval x (occDiagonalPoly ((q:ℂ)/(p:ℂ)) mom a) :=
    funext (diagonalHighZeroWeight_coords p q hp x mom hmom)
  rw [he]
  exact actualDiagonalPoly_top_kernel p q hp hq hD i0 mom hmom rad x

end ActualDiagonalWeights


section Proportional
variable {A E : Type*} [Fintype A] [DecidableEq A] [Fintype E]

/-- Two nonzero actual polynomial radial solutions are proportional
when their genuine initial period coordinates are fixed under each
adjacent exchange. Coordinates are obtained by inverting the period
basis. This is the final algebraic step of the high-symbol identification;
the nonzero period basis and horizontal exchange are analytic inputs. -/
theorem polynomial_radial_nonzero_proportional
    {L s : ℕ} (hs : s≤L) (c : ℂ) (T : A→A→E→E→ℂ)
    (hT : ∀ i j e l,T i j e l=T j i e l) (u : A→ℂ) (hu : Function.Injective u)
    (W : Submodule ℂ (E→ℂ)) (f g : radialPolynomialSpace c T) (hf : f≠0) (hg : g≠0)
    (hWf : polynomialEvaluation c T u f∈W) (hWg : polynomialEvaluation c T u g∈W)
    (M : Exchange (K:=ℂ)) (hM : ExchangeData M)
    (R : ℕ→(supported (K:=ℂ) L s →ₗ[ℂ] supported (K:=ℂ) L s))
    (hrows : ActualExchangeRows L s M R)
    (P : supported (K:=ℂ) L s ≃ₗ[ℂ] W)
    (hloopf : ∀ i,i+1<L→P (R i (P.symm ⟨polynomialEvaluation c T u f,hWf⟩))=
      ⟨polynomialEvaluation c T u f,hWf⟩)
    (hloopg : ∀ i,i+1<L→P (R i (P.symm ⟨polynomialEvaluation c T u g,hWg⟩))=
      ⟨polynomialEvaluation c T u g,hWg⟩) :
    ∃ lam : ℂ, lam≠0 ∧ g=lam•f := by
  let v := P.symm ⟨polynomialEvaluation c T u f,hWf⟩
  let w := P.symm ⟨polynomialEvaluation c T u g,hWg⟩
  have fixed (z : supported (K:=ℂ) L s)
      (hfix : ∀ i,i+1<L→P (R i z)=P z) : Fixed L s M z.val := by
    intro pre post h b hb hvalid
    have hbound : pre.length+1<L := by
      have he := hvalid.1
      simp only [pair,List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at he
      omega
    have he := P.injective (hfix pre.length hbound)
    have hrow := hrows z pre post h b hb hvalid
    rwa [he] at hrow
  have hv : Fixed L s M v.val := fixed v (fun i hi=>by
    rw [show P v=⟨polynomialEvaluation c T u f,hWf⟩ from P.apply_symm_apply _]
    exact hloopf i hi)
  have hw : Fixed L s M w.val := fixed w (fun i hi=>by
    rw [show P w=⟨polynomialEvaluation c T u g,hWg⟩ from P.apply_symm_apply _]
    exact hloopg i hi)
  have hvneq : v≠0 := by
    intro he
    apply hf
    apply radial_evaluation_injective c T hT u hu
    have hz : P v=0 := by rw [he,map_zero]
    change P (P.symm _) = 0 at hz
    rw [LinearEquiv.apply_symm_apply] at hz
    exact congrArg Subtype.val hz
  have hcanon : v.val (canon L s)≠0 := by
    intro he
    apply hvneq
    apply Subtype.ext
    funext l
    by_cases hl : Valid L s l
    · exact fixed_zero_of_canon hs hM hv he l hl
    · exact v.property l hl
  let lam := w.val (canon L s)/v.val (canon L s)
  have hcoord : w=lam•v := by
    apply Subtype.ext
    funext l
    by_cases hl : Valid L s l
    · exact fixed_proportional hs hM hv hw hcanon l hl
    · change w.val l=lam*v.val l
      rw [w.property l hl,v.property l hl,mul_zero]
  have hfg : g=lam•f := by
    apply radial_evaluation_injective c T hT u hu
    have he := congrArg P hcoord
    rw [map_smul] at he
    have hv' : P v=⟨polynomialEvaluation c T u f,hWf⟩ := P.apply_symm_apply _
    have hw' : P w=⟨polynomialEvaluation c T u g,hWg⟩ := P.apply_symm_apply _
    rw [hv',hw'] at he
    rw [map_smul]
    exact congrArg Subtype.val he
  have hl : lam≠0 := by
    intro he
    apply hg
    rw [hfg,he,zero_smul]
  exact ⟨lam,hl,hfg⟩

end Proportional


end
end AVCheck.ActualTopSymbol
