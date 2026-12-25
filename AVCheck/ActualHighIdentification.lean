import AVCheck.ActualTopCircle
import AVCheck.ActualCovariantReadout
import AVCheck.ActualRestriction
import AVCheck.ActualPeriodCoordinates

/-! Identification of the actual circular high symbol with the source
highest-weight polynomial covariant. The actual occupancy basis,
contraction, circular moments, radial matrices and regular diagonal
density are used throughout. -/

namespace AVCheck.ActualHighIdentification
noncomputable section
open scoped BigOperators
open Finset AVCheck.High AVCheck.ActualSymmetric AVCheck.ActualSymmetricWeights
open AVCheck.ActualOccupancyCasimir AVCheck.ActualTopSymbol AVCheck.ActualTopCircle
open AVCheck.ActualHighCollision AVCheck.ActualHighCircleBridge AVCheck.ActualUniversalHigh
open AVCheck.ActualCovariantReadout AVCheck.ActualRestriction
open AVCheck.Uniqueness

set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

section OccupancyRadial
variable {n s D : ℕ}

/-- The actual root-pair action on the genuine occupation basis,
with the matrix obtained by applying it to each unit basis vector. -/
def rootPairMap (i j : Fin n) : (Occ n (s+1)→ℂ)→ₗ[ℂ](Occ n (s+1)→ℂ) where
  toFun f a := rootPairValue f a i j
  map_add' f g := by
    funext a
    simp only [rootPairValue,moveTerm,Pi.add_apply]
    ring
  map_smul' c f := by
    funext a
    simp only [rootPairValue,moveTerm,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

def occPairMatrix (i j : Fin n) (a b : Occ n (s+1)) : ℂ :=
  rootPairMap i j (occUnit b) a

theorem occPairMatrix_symm (i j : Fin n) (a b : Occ n (s+1)) :
    occPairMatrix i j a b = occPairMatrix j i a b :=
  occ_rootPair_symm (occUnit b) a i j

theorem occPairMatrix_apply (i j : Fin n) (f : Occ n (s+1)→ℂ) (a : Occ n (s+1)) :
    (∑ b, occPairMatrix i j a b*f b) = rootPairValue f a i j := by
  have H := congrArg (fun g : Occ n (s+1)→ℂ => rootPairMap i j g a)
    (occUnit_expansion f)
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at H
  change (∑ b, f b*occPairMatrix i j a b)=_ at H
  simpa only [mul_comm] using H

theorem occPair_radialNumerator (c : ℂ) (f : Occ n (s+1)→MP (Fin n))
    (x : Fin n→ℂ) (i j : Fin n) (a : Occ n (s+1)) :
    MvPolynomial.eval x (radialNumerator c occPairMatrix f i j a) =
      c*rootPairValue (fun b=>MvPolynomial.eval x (f b)) a i j := by
  simp only [radialNumerator,map_sum,map_mul,MvPolynomial.eval_C,mul_assoc,←mul_sum]
  rw [occPairMatrix_apply]

/-- Transport the proved circular polynomial radial equation from
ordered tensor labels to the true occupation basis. -/
theorem occDiagonalPoly_radial (c : ℂ)
    (mom : (Fin (s+1)→Fin ((s+1)*D+1))→ℂ)
    (hmom : ∀ π a,mom (indexPerm π a)=mom a)
    (rad : ActualOccupancyRadial (n:=n) c mom) :
    RadialSolution c (occPairMatrix (n:=n)) (occDiagonalPoly c mom) := by
  intro x hx i a
  have H := actualOccupancyRadial_solution c mom rad x hx i (representative a)
  change MvPolynomial.eval x (MvPolynomial.pderiv i (occDiagonalPoly c mom a))=_ at H
  rw [H]
  apply Finset.sum_congr rfl
  intro j hj
  rw [actualPair_to_occ c mom hmom,representative_occurrence,occPair_radialNumerator]

/-- The explicit top zero-weight space in the occupancy coordinates
used by the actual period basis. -/
abbrev TopCoords (n s : ℕ) :=
  LinearMap.ker (contraction (n:=n) (s:=s))

def circleOccPolynomial (p q n s D : ℕ) :
    Occ n (s+1)→MP (Fin n) :=
  occDiagonalPoly (D:=D) ((q:ℂ)/(p:ℂ)) (actualCircleMom ((q:ℝ)/(p:ℝ)))

theorem circleOcc_radial (p q : ℕ) (hp : 0<p) (hq : 0<q)
    (hD : (D:ℝ)=((q:ℝ)/(p:ℝ))*((n:ℝ)+s)) :
    RadialSolution ((q:ℂ)/(p:ℂ)) occPairMatrix (circleOccPolynomial p q n s D) := by
  apply occDiagonalPoly_radial _ _ (actualCircleMom_perm _)
  have hc : 0<((q:ℝ)/(p:ℝ)) := by positivity
  have hD' : (D:ℝ)=((q:ℝ)/(p:ℝ))*((n:ℝ)+((s+1:ℕ):ℝ)-1) := by
    rw [hD]
    push_cast
    ring
  have h := actualCircleMom_radial_row ((q:ℝ)/(p:ℝ)) hc hD' (by omega)
    (actualRowExpansion_proved _ n)
  simpa only [Complex.ofReal_div,Complex.ofReal_natCast] using h

theorem circleOcc_top (p q : ℕ) (hp : 0<p) (hq : 0<q)
    (hD : (D:ℝ)=((q:ℝ)/(p:ℝ))*((n:ℝ)+s)) (i0 : Fin n) (x : Fin n→ℂ) :
    (fun a=>MvPolynomial.eval x (circleOccPolynomial p q n s D a)) ∈ TopCoords n s := by
  have h := actualCircle_in_top p q hp hq hD i0 x
  change contraction (zeroWeightCoords (diagonalHighZeroWeight p q x
    (actualCircleMom ((q:ℝ)/(p:ℝ))) (actualCircleMom_perm _)))=0 at h
  have he := funext (diagonalHighZeroWeight_coords (n:=n) (s:=s+1) (D:=D) p q hp x
    (actualCircleMom ((q:ℝ)/(p:ℝ))) (actualCircleMom_perm _))
  rw [he] at h
  exact h

/-- Euler identity for any scalar polynomial whose literal scaling
has the indicated integer degree. -/
theorem polynomial_euler_from_scale (P : MP (Fin n)) (d : ℕ)
    (hom : ∀ x : Fin n→ℂ, ∀ t : ℂ,
      MvPolynomial.eval (fun i=>t*x i) P=t^d*MvPolynomial.eval x P)
    (x : Fin n→ℂ) :
    ∑ i,x i*MvPolynomial.eval x (MvPolynomial.pderiv i P) =
      (d:ℂ)*MvPolynomial.eval x P := by
  let Q := affineHom (fun _ : Fin n=>0) x P
  have h : Q=Polynomial.C (MvPolynomial.eval x P)*Polynomial.X^d := by
    apply Polynomial.funext
    intro t
    simp only [Q,eval_affineHom,sub_zero,zero_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X]
    simp_rw [mul_comm (x _) t]
    rw [hom]
    ring
  have h' := congrArg (fun F : Polynomial ℂ => F.derivative.eval 1) h
  change (affineHom (fun _ : Fin n=>0) x P).derivative.eval 1=_ at h'
  rw [derivative_affineHom,eval_affineHom] at h'
  simp only [sub_zero,mul_one,zero_add,map_sum,map_mul,MvPolynomial.eval_C,
    Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add,
    Polynomial.derivative_pow,Polynomial.derivative_X,Polynomial.eval_one,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X,one_pow,mul_one,nsmul_eq_mul] at h'
  linear_combination h'

/-- Homogeneity of the actual source polynomial and the zero-weight
radial equation force its image into the true top contraction kernel.
This uses the verified occupancy Casimir spectrum, not an extra
top-projection assumption. -/
theorem occRadial_top_from_homogeneous (c : ℂ) (hc : c≠0)
    (f : Occ n (s+1)→MP (Fin n)) (rad : RadialSolution c occPairMatrix f)
    (hD : (D:ℂ)=c*((n:ℂ)+s))
    (hom : ∀ a x (t:ℂ), MvPolynomial.eval (fun i=>t*x i) (f a) =
      t^((s+1)*D)*MvPolynomial.eval x (f a))
    (i0 : Fin n) (x : Fin n→ℂ) (hx : Function.Injective x) :
    (fun a=>MvPolynomial.eval x (f a)) ∈ TopCoords n s := by
  let g : Occ n (s+1)→ℂ := fun a=>MvPolynomial.eval x (f a)
  change contraction g=0
  apply top_from_euler i0 c hc g
  intro a
  let d : Fin n→ℂ := fun i=>MvPolynomial.eval x (MvPolynomial.pderiv i (f a))
  let t : Fin n→Fin n→ℂ := rootPairValue g a
  have hrad : ∀ i,d i=c • AVCheck.Symbols.rowSum (AVCheck.Symbols.flux x t) i := by
    intro i
    change MvPolynomial.eval x (MvPolynomial.pderiv i (f a))=_
    rw [rad x hx i a]
    simp_rw [occPair_radialNumerator]
    simp only [AVCheck.Symbols.rowSum,AVCheck.Symbols.flux,smul_eq_mul,Finset.mul_sum,t,g]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hE := AVCheck.Symbols.radial_euler x d t c hx (occ_rootPair_symm g a)
    (rootPairValue_self g a) hrad
  have hhom := polynomial_euler_from_scale (f a) ((s+1)*D) (hom a) x
  change (∑ i,x i*d i)=((s+1)*D:ℕ)*g a at hhom
  simp only [smul_eq_mul] at hE
  rw [hhom] at hE
  simp only [Nat.cast_mul,Nat.cast_succ] at hE
  rw [hD] at hE
  change (c/2)*(∑ i,∑ j,rootPairValue g a i j)=_
  linear_combination -hE

end OccupancyRadial

section PolynomialCovariant
variable {n s D : ℕ}

/-- An entry of an actual symmetric-power endomorphism in the true
finite occupation basis. -/
def highEntry (F : Module.End ℂ (symmetricSubspace ℂ n s))
    (row col : Occ n s) : ℂ :=
  coordinateEnd F (occUnit col) row

theorem highEntry_zero (row col : Occ n s) :
    highEntry (0 : Module.End ℂ (symmetricSubspace ℂ n s)) row col=0 := by
  simp [highEntry,coordinateEnd]

theorem highEntry_add (F G : Module.End ℂ (symmetricSubspace ℂ n s))
    (row col : Occ n s) :
    highEntry (F+G) row col=highEntry F row col+highEntry G row col := by
  simp [highEntry,coordinateEnd_eval,LinearMap.add_apply,map_add]

theorem highEntry_smul (a : ℂ) (F : Module.End ℂ (symmetricSubspace ℂ n s))
    (row col : Occ n s) :
    highEntry (a•F) row col=a*highEntry F row col := by
  simp [highEntry,coordinateEnd_eval,LinearMap.smul_apply,map_smul,smul_eq_mul]

theorem highEntry_ext {F G : Module.End ℂ (symmetricSubspace ℂ n s)}
    (h : ∀ row col,highEntry F row col=highEntry G row col) : F=G := by
  apply (occupancyEquiv (n:=n) (s:=s)).conjRingEquiv.injective
  change coordinateEnd F=coordinateEnd G
  apply LinearMap.ext
  intro v
  funext a
  conv_lhs => rw [←occUnit_expansion v]
  conv_rhs => rw [←occUnit_expansion v]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro b hb
  rw [show coordinateEnd F (occUnit b) a=coordinateEnd G (occUnit b) a from h a b]

/-- Actual source covariant, with every matrix coefficient represented
by its genuine multivariate polynomial in the entries of X.
The equivariance is the ordinary GL_n action on the actual symmetric
power, not an abstract test map. -/
structure HighPolynomialCovariant (n s : ℕ) where
  value : Module.End ℂ (Fin n→ℂ) → Module.End ℂ (symmetricSubspace ℂ n s)
  polynomial : Occ n s→Occ n s→MP (Fin n×Fin n)
  evaluation : ∀ T row col,
    MvPolynomial.eval (fun ij=>(LinearMap.toMatrix' T) ij.1 ij.2) (polynomial row col) =
      highEntry (value T) row col
  equivariant : ∀ T (e : (Fin n→ℂ) ≃ₗ[ℂ] (Fin n→ℂ)),
    value (e.conjRingEquiv T) =
      (symmetricChange e).conjRingEquiv (value T)

/-- A diagonal value of any true equivariant covariant belongs to
the actual zero-weight endomorphism space. -/
def HighPolynomialCovariant.diagonalValue (F : HighPolynomialCovariant n s)
    (x : Fin n→ℂ) : zeroWeightEnd n s :=
  ⟨F.value (diagonalEnd x), by
    intro t ht v
    have h := F.equivariant (diagonalEnd x) (diagonalChange t ht)
    rw [diagonalEnd_conj_torus] at h
    have H := LinearMap.congr_fun h (symmetricChange (diagonalChange t ht) v)
    change F.value (diagonalEnd x) (symmetricChange (diagonalChange t ht) v) =
      symmetricChange (diagonalChange t ht)
        (F.value (diagonalEnd x)
          ((symmetricChange (diagonalChange t ht)).symm
            (symmetricChange (diagonalChange t ht) v))) at H
    rw [LinearEquiv.symm_apply_apply] at H
    exact H⟩

/-- The actual zero-weight readout is itself obtained by polynomial
restriction on each diagonal matrix coordinate. -/
def HighPolynomialCovariant.diagonalPolynomial (F : HighPolynomialCovariant n s)
    (a : Occ n s) : MP (Fin n) :=
  restrictDiagonal (F.polynomial a a)

theorem HighPolynomialCovariant.eval_diagonalPolynomial
    (F : HighPolynomialCovariant n s) (x : Fin n→ℂ) (a : Occ n s) :
    MvPolynomial.eval x (F.diagonalPolynomial a) =
      zeroWeightCoords (F.diagonalValue x) a := by
  rw [HighPolynomialCovariant.diagonalPolynomial,eval_restrictDiagonal]
  have H := F.evaluation (diagonalEnd x) a a
  rw [toMatrix_diagonalEnd] at H
  exact H

theorem highSymmetricConj_smul (e : (Fin n→ℂ) ≃ₗ[ℂ] (Fin n→ℂ))
    (a : ℂ) (F : Module.End ℂ (symmetricSubspace ℂ n s)) :
    (symmetricChange e).conjRingEquiv (a•F)=a•(symmetricChange e).conjRingEquiv F := by
  apply LinearMap.ext
  intro v
  change symmetricChange e ((a•F) ((symmetricChange e).symm v)) =
    a•symmetricChange e (F ((symmetricChange e).symm v))
  rw [LinearMap.smul_apply,map_smul]

/-- Equality on actual diagonal readout coordinates gives equality
of diagonal covariants, since the zero-weight weight spaces are
one-dimensional and the readout is injective. -/
theorem HighPolynomialCovariant.diagonal_proportional
    (F G : HighPolynomialCovariant n s) (a : ℂ)
    (h : F.diagonalPolynomial = a•G.diagonalPolynomial) (x : Fin n→ℂ) :
    F.value (diagonalEnd x) = a•G.value (diagonalEnd x) := by
  have H : F.diagonalValue x = a•G.diagonalValue x := by
    apply zeroWeightRead_injective
    funext b
    change zeroWeightCoords (F.diagonalValue x) b=
      zeroWeightCoords (a•G.diagonalValue x) b
    rw [←F.eval_diagonalPolynomial]
    have he := congrFun h b
    rw [he]
    change MvPolynomial.eval x (a•G.diagonalPolynomial b)=
      highEntry (a•G.value (diagonalEnd x)) b b
    rw [highEntry_smul,MvPolynomial.smul_eq_C_mul,map_mul,MvPolynomial.eval_C,
      G.eval_diagonalPolynomial]
    rfl
  exact congrArg Subtype.val H

/-- Actual regular semisimple density extends a proportionality
of diagonal covariants to every matrix. The proof takes the difference
of the genuine entry polynomials and uses the explicit regularity
test, not an assumed global identity. -/
theorem HighPolynomialCovariant.proportional_of_diagonal (hn : 0<n)
    (F G : HighPolynomialCovariant n s) (a : ℂ)
    (hdiag : ∀ x, F.value (diagonalEnd x)=a•G.value (diagonalEnd x)) :
    ∀ T, F.value T=a•G.value T := by
  have hp (row col : Occ n s) :
      F.polynomial row col - MvPolynomial.C a * G.polynomial row col=0 := by
    apply polynomial_zero_of_principal_open _ (regularPolynomial n) (regularPolynomial_ne_zero n)
    intro x hx
    let A := coordsMatrix n x
    have hcoord : matrixCoords n A=x := matrixCoords_coordsMatrix n x
    have hdet : (Polynomial.aeval A A.charpoly.derivative).det≠0 := by
      have H := eval_regularPolynomial n A
      rw [hcoord] at H
      exact H ▸ hx
    obtain ⟨d,g,gi,hd,hg,hgi,hA⟩ := diagonalize_regular n hn A hdet
    let e := matrixLinearEquiv g gi hg hgi
    have he : e.conjRingEquiv (diagonalEnd d)=A.mulVecLin := by
      rw [←diagonal_mulVecLin_eq,matrixLinearEquiv_conj,←hA]
    have heq : F.value A.mulVecLin=a•G.value A.mulVecLin := by
      rw [←he,F.equivariant,G.equivariant,hdiag,highSymmetricConj_smul]
    have hF := F.evaluation A.mulVecLin row col
    have hG := G.evaluation A.mulVecLin row col
    rw [toMatrix_mulVecLin] at hF hG
    change MvPolynomial.eval (matrixCoords n A) _=_ at hF hG
    rw [hcoord] at hF hG
    rw [map_sub,map_mul,MvPolynomial.eval_C,hF,hG,heq,highEntry_smul,sub_self]
  intro T
  apply highEntry_ext
  intro row col
  have H := congrArg
    (MvPolynomial.eval (fun ij : Fin n×Fin n=>(LinearMap.toMatrix' T) ij.1 ij.2)) (hp row col)
  rw [map_sub,map_mul,map_zero,MvPolynomial.eval_C,F.evaluation,G.evaluation,sub_eq_zero] at H
  rw [highEntry_smul]
  exact H

theorem HighPolynomialCovariant.proportional_of_diagonalPolynomial (hn : 0<n)
    (F G : HighPolynomialCovariant n s) (a : ℂ)
    (h : F.diagonalPolynomial=a•G.diagonalPolynomial) :
    ∀ T,F.value T=a•G.value T :=
  F.proportional_of_diagonal hn G a (F.diagonal_proportional G a h)

/-- AJM nonvanishing of the genuine source covariant forces
nonvanishing of the actual polynomial diagonal restriction. -/
theorem HighPolynomialCovariant.diagonalPolynomial_ne_zero (hn : 0<n)
    (F : HighPolynomialCovariant n s) (hne : ∃ T,F.value T≠0) :
    F.diagonalPolynomial≠0 := by
  intro hz
  have he : F.diagonalPolynomial=(0:ℂ)•F.diagonalPolynomial := by rw [zero_smul,hz]
  obtain ⟨T,hT⟩ := hne
  exact hT (by simpa using F.proportional_of_diagonalPolynomial hn F 0 he T)

/-- A genuine polynomial covariant for the universal symmetric-power
construction, using the already proved operator root polynomial. -/
def constructedHighCovariant (p q : ℕ) (mom : (Fin s→Fin (s*D+1))→ℂ)
    (hmom : ∀ π a,mom (indexPerm π a)=mom a) : HighPolynomialCovariant n s where
  value T := universalHigh p q T mom hmom
  polynomial row col :=
    universalTensorReadout p q mom ((occupancyEquiv.symm (occUnit col)).val)
      (representative row)
  evaluation T row col := by
    rw [eval_universalTensorReadout,highEntry,coordinateEnd_eval]
    rfl
  equivariant T e := universalHigh_conj_eq p q T e mom hmom

theorem constructedHighCovariant_diagonalPolynomial (p q : ℕ) (hp : 0<p)
    (mom : (Fin s→Fin (s*D+1))→ℂ) (hmom : ∀ π a,mom (indexPerm π a)=mom a) :
    (constructedHighCovariant (n:=n) p q mom hmom).diagonalPolynomial =
      occDiagonalPoly ((q:ℂ)/(p:ℂ)) mom := by
  funext a
  apply MvPolynomial.funext
  intro x
  rw [HighPolynomialCovariant.eval_diagonalPolynomial]
  exact diagonalHighZeroWeight_coords p q hp x mom hmom a

/-- Source high symbol data furnished by the highest-weight generator:
its occurrence in the homogeneous degree, the genuine radial equation,
and AJM nonvanishing. The top Casimir property will be *deduced*. -/
structure HighSymbolSource (n s D p q : ℕ) where
  covariant : HighPolynomialCovariant n (s+1)
  homogeneous : ∀ (T : Module.End ℂ (Fin n→ℂ)) (t : ℂ),
    covariant.value (t•T)=t^((s+1)*D)•covariant.value T
  radial : RadialSolution ((q:ℂ)/(p:ℂ)) occPairMatrix covariant.diagonalPolynomial
  nonzero : ∃ T,covariant.value T≠0

theorem HighSymbolSource.diagonal_homogeneous (p q : ℕ)
    (F : HighSymbolSource n s D p q) :
    ∀ a x (t : ℂ), MvPolynomial.eval (fun i=>t*x i) (F.covariant.diagonalPolynomial a) =
      t^((s+1)*D)*MvPolynomial.eval x (F.covariant.diagonalPolynomial a) := by
  intro a x t
  rw [F.covariant.eval_diagonalPolynomial,F.covariant.eval_diagonalPolynomial]
  change highEntry (F.covariant.value (diagonalEnd (fun i=>t*x i))) a a =
    t^((s+1)*D)*highEntry (F.covariant.value (diagonalEnd x)) a a
  have h : diagonalEnd (fun i=>t*x i)=t•diagonalEnd x := by
    ext v i
    simp [diagonalEnd,smul_eq_mul,mul_assoc]
  rw [h,F.homogeneous,highEntry_smul]

theorem HighSymbolSource.diagonal_top (p q : ℕ) (hp : 0<p) (hq : 0<q)
    (hD : (D:ℂ)=((q:ℂ)/(p:ℂ))*((n:ℂ)+s)) (F : HighSymbolSource n s D p q)
    (i0 : Fin n) (x : Fin n→ℂ) (hx : Function.Injective x) :
    (fun a=>MvPolynomial.eval x (F.covariant.diagonalPolynomial a)) ∈ TopCoords n s :=
  occRadial_top_from_homogeneous ((q:ℂ)/(p:ℂ))
    (div_ne_zero (Nat.cast_ne_zero.mpr hq.ne') (Nat.cast_ne_zero.mpr hp.ne'))
    F.covariant.diagonalPolynomial F.radial hD (F.diagonal_homogeneous p q) i0 x hx

end PolynomialCovariant

section ActualPermutation
variable {n s : ℕ}

/-- The ordinary permutation of the defining representation's labels. -/
def labelPermutation (π : Equiv.Perm (Fin n)) : (Fin n→ℂ) ≃ₗ[ℂ] (Fin n→ℂ) where
  toFun v i := v (π.symm i)
  invFun v i := v (π i)
  left_inv v := by funext i; simp
  right_inv v := by funext i; simp
  map_add' v w := rfl
  map_smul' c v := rfl

def permOcc (π : Equiv.Perm (Fin n)) (a : Occ n s) : Occ n s :=
  occurrence (π ∘ representative a)

theorem labelPermutation_diagonal (π : Equiv.Perm (Fin n)) (x : Fin n→ℂ) :
    (labelPermutation π).conjRingEquiv (diagonalEnd x)=diagonalEnd (x ∘ π.symm) := by
  apply LinearMap.ext
  intro v
  funext i
  rw [conj_eval]
  simp [labelPermutation,diagonalEnd]

theorem tensorCoord_labelPermutation (π : Equiv.Perm (Fin n))
    (v : Tensor ℂ n s) (coords : Fin s→Fin n) :
    tensorCoord coords (tensorChange (labelPermutation π) v)=
      tensorCoord (π.symm ∘ coords) v := by
  induction v using PiTensorProduct.induction_on with
  | smul_tprod a v =>
    simp only [map_smul,tensorChange,PiTensorProduct.congr_tprod,tensorCoord_tprod]
    rfl
  | add v w hv hw => simp [hv,hw]

theorem weightRead_permOcc (π : Equiv.Perm (Fin n))
    (a : Occ n s) (v : symmetricSubspace ℂ n s) :
    weightRead (symmetricChange (labelPermutation π) v) (permOcc π a) =
      weightRead v a := by
  have h : occurrence (π ∘ representative a)=permOcc π a := rfl
  change tensorCoord (representative (permOcc π a))
    ((symmetricChange (labelPermutation π) v).val)=_
  rw [symmetric_tensor_coordinate_occ
    (symmetricChange (labelPermutation π) v)
    (representative (permOcc π a)) (π ∘ representative a)]
  · change tensorCoord (π ∘ representative a) (tensorChange (labelPermutation π) v.val)=_
    rw [tensorCoord_labelPermutation]
    change tensorCoord (π.symm ∘ (π ∘ representative a)) v.val=_
    have he : π.symm ∘ (π ∘ representative a)=representative a := by
      funext i
      simp
    rw [he]
    rfl
  · rw [representative_occurrence,h]

/-- The action of a diagonal zero-weight operator on the coordinate
lines is multiplication by its diagonal occupancy readout. -/
theorem weightRead_zeroWeight_apply (F : zeroWeightEnd n s)
    (v : symmetricSubspace ℂ n s) (a : Occ n s) :
    weightRead (F.val v) a=zeroWeightCoords F a*weightRead v a := by
  have h := congrFun (LinearMap.congr_fun (coordinateEnd_zeroWeight_diagonal F)
    (occupancyEquiv v)) a
  rw [coordinateEnd_eval,LinearEquiv.symm_apply_apply] at h
  exact h

/-- The precise Weyl-equivariance of any polynomial zero-weight
diagonal readout (labels are permuted, not tensor slots). -/
def OccPermutationEquivariant (f : Occ n s→MP (Fin n)) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)) (a : Occ n s) (x : Fin n→ℂ),
    MvPolynomial.eval (x ∘ π.symm) (f (permOcc π a))=MvPolynomial.eval x (f a)

theorem HighPolynomialCovariant.diagonal_equivariant (F : HighPolynomialCovariant n s) :
    OccPermutationEquivariant F.diagonalPolynomial := by
  intro π a x
  rw [F.eval_diagonalPolynomial,F.eval_diagonalPolynomial]
  let v := occupancyEquiv.symm (occUnit a)
  let E := symmetricChange (s:=s) (labelPermutation π)
  have hv : weightRead v a=1 := by
    change occupancyEquiv (occupancyEquiv.symm (occUnit a)) a=_
    rw [LinearEquiv.apply_symm_apply]
    simp [occUnit]
  have h := F.equivariant (diagonalEnd x) (labelPermutation π)
  rw [labelPermutation_diagonal] at h
  have he := LinearMap.congr_fun h (E v)
  change F.value (diagonalEnd (x ∘ π.symm)) (E v) =
      E (F.value (diagonalEnd x) (E.symm (E v))) at he
  rw [LinearEquiv.symm_apply_apply] at he
  have H := congrArg (fun w : symmetricSubspace ℂ n s=>weightRead w (permOcc π a)) he
  change weightRead ((F.diagonalValue (x ∘ π.symm)).val (E v)) (permOcc π a) =
    weightRead (E ((F.diagonalValue x).val v)) (permOcc π a) at H
  rw [weightRead_zeroWeight_apply,show E = symmetricChange (labelPermutation π) from rfl,
    weightRead_permOcc,weightRead_permOcc,weightRead_zeroWeight_apply,hv,mul_one,mul_one] at H
  exact H

end ActualPermutation

section CircleNonzero
open AVCheck.ActualHighSeries AVCheck.ActualBinomialSeries
variable {n : ℕ}

/-- Literal cited Morris identity at the actual normalized moments.
This is the only integral source premise in the circular detector. -/
def MorrisHigh (p q m r : ℕ) : Prop :=
  ∀ A : ℕ, (m+1)*q ≤ A →
    (psiPoly (p-r+1) ((m+1)*q) (actualCircleMom ((q:ℝ)/(p:ℝ)))).eval (A : ℂ) =
      (-1 : ℂ)^((p-r+1)*((m+1)*q)) * ∏ j ∈ Finset.range (p-r+1),
        risingF (1+(A:ℂ)-((m+1)*q:ℕ)+(j:ℂ)*(q:ℂ)/(p:ℂ)) ((m+1)*q) /
          risingF (1+(j:ℂ)*(q:ℂ)/(p:ℂ)) ((m+1)*q)

def circleHighCovariant (n p q m r : ℕ) :
    HighPolynomialCovariant n (p-r+1) :=
  constructedHighCovariant p q
    (actualCircleMom (D:=(m+1)*q) ((q:ℝ)/(p:ℝ))) (actualCircleMom_perm _)

theorem circleHighCovariant_diag (n p q m r : ℕ) (hp : 0<p) :
    (circleHighCovariant n p q m r).diagonalPolynomial =
      circleOccPolynomial p q n (p-r) ((m+1)*q) :=
  constructedHighCovariant_diagonalPolynomial p q hp _ _

theorem circleHighCovariant_value (n p q m r : ℕ)
    (T : Module.End ℂ (Fin n→ℂ)) :
    (circleHighCovariant n p q m r).value T =
      universalHigh p q T (actualCircleMom (D:=(m+1)*q) ((q:ℝ)/(p:ℝ)))
        (actualCircleMom_perm _) := rfl

theorem singleOne_series (c : ℂ) (i0 : Fin n) :
    scalarSeriesH c (fun i : Fin n=>if i=i0 then 1 else 0)=binomialH c := by
  funext k
  rw [scalarSeriesH,genProduct,Finset.prod_eq_single i0]
  · rw [if_pos rfl,genSeries_coeff]
    simp
  · intro j hj hne
    simp [hne,genSeries_zero_root]
  · simp

/-- Nonvanishing at the actual two-eigenvalue matrix with one
eigenvalue one and all others zero.  The Morris formula at ℓ=1
and the proved remainder arithmetic establish this, not an input. -/
theorem circleOcc_nonzero (p q m r : ℕ) (hn : n=m*p+r)
    (hp : 0<p) (hq : 0<q) (hc : p.Coprime q) (hr : 2≤r) (hrp : r<p)
    (hMorris : MorrisHigh p q m r) :
    circleOccPolynomial p q n (p-r) ((m+1)*q)≠0 := by
  have hn' : 0<n := by omega
  let i0 : Fin n := ⟨0,hn'⟩
  let x : Fin n→ℂ := fun i=>if i=i0 then 1 else 0
  let coords : Fin (p-r+1)→Fin n := fun _=>i0
  let mom := actualCircleMom (s:=p-r+1) (D:=(m+1)*q) ((q:ℝ)/(p:ℝ))
  have hcoeff : diagonalCoefficient (scalarSeriesH ((q:ℂ)/(p:ℂ)) x) x mom coords≠0 := by
    rw [show scalarSeriesH ((q:ℂ)/(p:ℂ)) x=binomialH ((q:ℂ)/(p:ℂ)) from singleOne_series _ i0]
    rw [diagonalCoefficient_binomial_ones _ _ _ _ (by intro j; simp [coords,x])]
    have h := psi_two_eigenvalues_ne_zero_iff (K:=ℂ) p q m r 1 hp hq hc
      (by omega) hrp (by omega) (by omega) mom hMorris
    simp only [Nat.cast_one,one_mul] at h
    apply h.mpr
    rw [Nat.mod_eq_of_lt (by omega : 1<p)]
    omega
  intro hz
  have h := congrFun hz (occurrence coords)
  have hpol : actualDiagonalPoly ((q:ℂ)/(p:ℂ)) mom coords =
      circleOccPolynomial p q n (p-r) ((m+1)*q) (occurrence coords) :=
    occDiagonalPoly_read _ mom (actualCircleMom_perm _) coords
  rw [←hpol] at h
  have he := congrArg (MvPolynomial.eval x) h
  rw [eval_actualDiagonalPoly] at he
  exact hcoeff (by simpa using he)

/-- The exact homogeneous parameter relation D=c(n+s−1) at the
paper's high generator degree and s=p-r+1 tensor factors. -/
theorem highDegree_relation (p q m r : ℕ) (hn : n=m*p+r) (hp : 0<p) (hrp : r<p) :
    (((m+1)*q:ℕ):ℝ)=((q:ℝ)/(p:ℝ))*((n:ℝ)+((p-r:ℕ):ℝ)) := by
  have hp' : (p:ℝ)≠0 := by exact_mod_cast hp.ne'
  have H : n+(p-r)=m*p+p := by omega
  have H' : (n:ℝ)+((p-r:ℕ):ℝ)=(m:ℝ)*(p:ℝ)+(p:ℝ) := by exact_mod_cast H
  rw [H']
  push_cast
  field_simp
  <;> ring

end CircleNonzero

section PeriodRecognition
variable {n s D : ℕ}

/-- Literal period coordinates at a common regular base. The
fixedness premise concerns only single-valued Weyl-equivariant
polynomial radial solutions in the actual top contraction kernel.
It is precisely the remaining horizontal comparison of the appendix,
not a uniqueness or proportionality assumption. -/
structure HighPeriodSystem (n s : ℕ) (c : ℂ) where
  base : Fin n→ℂ
  regular : Function.Injective base
  exchange : Exchange (K:=ℂ)
  exchangeData : ExchangeData exchange
  rows : ℕ→(supported (K:=ℂ) (n-1) (s+1) →ₗ[ℂ] supported (K:=ℂ) (n-1) (s+1))
  rowData : ActualExchangeRows (n-1) (s+1) exchange rows
  basis : supported (K:=ℂ) (n-1) (s+1) ≃ₗ[ℂ] TopCoords n s
  loop : ∀ (f : radialPolynomialSpace c (occPairMatrix (n:=n) (s:=s)))
    (hf : polynomialEvaluation c occPairMatrix base f ∈ TopCoords n s),
    OccPermutationEquivariant f.val →
    ∀ i, i+1<n-1 →
      basis (rows i (basis.symm ⟨polynomialEvaluation c occPairMatrix base f,hf⟩)) =
      ⟨polynomialEvaluation c occPairMatrix base f,hf⟩

/-- The actual period basis is constructible from the ordinary
omit-endpoint period minor, not assumed as a free coordinate
isomorphism. The exact supported-space and contraction dimensions
are those proved by ActualPeriodCoordinates. -/
local instance (L r : ℕ) : DecidableEq (Composition L r) := Classical.decEq _

def highPeriodSystem_from_minor (L s : ℕ) (c : ℂ)
    (base : Fin (L+1)→ℂ) (regular : Function.Injective base)
    (exchange : Exchange (K:=ℂ)) (exchangeData : ExchangeData exchange)
    (R : ℕ→(supported (K:=ℂ) L (s+1)→ₗ[ℂ] supported (K:=ℂ) L (s+1)))
    (rowData : ActualExchangeRows L (s+1) exchange R)
    (columns : Composition L (s+1)→Occ (L+1) (s+1)→ℂ)
    (hTop : ∀ a,contraction (columns a)=0)
    (hdet : (AVCheck.ActualPeriodCoordinates.periodMinor L s columns).det≠0)
    (loop : ∀ (f : radialPolynomialSpace c (occPairMatrix (n:=L+1) (s:=s)))
      (hf : polynomialEvaluation c occPairMatrix base f ∈ TopCoords (L+1) s),
      OccPermutationEquivariant f.val →
      ∀ i,i+1<L →
      (AVCheck.ActualPeriodCoordinates.periodBasis_from_minor L s columns hTop hdet)
        (R i ((AVCheck.ActualPeriodCoordinates.periodBasis_from_minor L s columns hTop hdet).symm
          ⟨polynomialEvaluation c occPairMatrix base f,hf⟩)) =
        ⟨polynomialEvaluation c occPairMatrix base f,hf⟩) :
    HighPeriodSystem (L+1) s c := by
  exact {
    base := base
    regular := regular
    exchange := exchange
    exchangeData := exchangeData
    rows := R
    rowData := rowData
    basis := AVCheck.ActualPeriodCoordinates.periodBasis_from_minor L s columns hTop hdet
    loop := loop }

/-- Global recognition of the genuine source high symbol. Both
diagonal polynomial solutions are nonzero, homogeneous and in the
actual top contraction kernel. Their true period coordinates lie
in the common fixed subspace; the finite exchange argument yields
a nonzero scalar, and regular semisimple density extends it to every
matrix. -/
theorem highSymbol_identify (p q m r : ℕ) (hn : n=m*p+r)
    (hp : 0<p) (hq : 0<q) (hc : p.Coprime q) (hr : 2≤r) (hrp : r<p) (hpn : p<n)
    (F : HighSymbolSource n (p-r) ((m+1)*q) p q)
    (period : HighPeriodSystem n (p-r) ((q:ℂ)/(p:ℂ)))
    (hMorris : MorrisHigh p q m r) :
    ∃ lam : ℂ, lam≠0 ∧ ∀ T, F.covariant.value T =
      lam•(circleHighCovariant n p q m r).value T := by
  have hnp : 0<n := by omega
  have hs : p-r+1≤n-1 := by omega
  have hDR := highDegree_relation p q m r hn hp hrp
  have hD : (((m+1)*q:ℕ):ℂ)=((q:ℂ)/(p:ℂ))*((n:ℂ)+((p-r:ℕ):ℂ)) := by
    have h := congrArg Complex.ofReal hDR
    simpa only [Complex.ofReal_natCast,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_add] using h
  let f : radialPolynomialSpace ((q:ℂ)/(p:ℂ))
      (occPairMatrix (n:=n) (s:=p-r)) :=
    ⟨circleOccPolynomial p q n (p-r) ((m+1)*q),circleOcc_radial p q hp hq hDR⟩
  let g : radialPolynomialSpace ((q:ℂ)/(p:ℂ))
      (occPairMatrix (n:=n) (s:=p-r)) :=
    ⟨F.covariant.diagonalPolynomial,F.radial⟩
  have hf : f≠0 := by
    intro h
    exact circleOcc_nonzero p q m r hn hp hq hc hr hrp hMorris (congrArg Subtype.val h)
  have hg : g≠0 := by
    intro h
    exact F.covariant.diagonalPolynomial_ne_zero hnp F.nonzero (congrArg Subtype.val h)
  let i0 : Fin n := ⟨0,hnp⟩
  have hfTop : polynomialEvaluation ((q:ℂ)/(p:ℂ)) occPairMatrix period.base f ∈ TopCoords n (p-r) :=
    circleOcc_top p q hp hq hDR i0 period.base
  have hgTop : polynomialEvaluation ((q:ℂ)/(p:ℂ)) occPairMatrix period.base g ∈ TopCoords n (p-r) :=
    F.diagonal_top p q hp hq hD i0 period.base period.regular
  have hfEq : OccPermutationEquivariant f.val := by
    change OccPermutationEquivariant (circleOccPolynomial p q n (p-r) ((m+1)*q))
    rw [←circleHighCovariant_diag n p q m r hp]
    exact (circleHighCovariant n p q m r).diagonal_equivariant
  have hgEq : OccPermutationEquivariant g.val := F.covariant.diagonal_equivariant
  obtain ⟨lam,hlam,hfg⟩ := polynomial_radial_nonzero_proportional hs _
    occPairMatrix occPairMatrix_symm period.base period.regular
    (TopCoords n (p-r)) f g hf hg hfTop hgTop period.exchange period.exchangeData
    period.rows period.rowData period.basis
    (period.loop f hfTop hfEq) (period.loop g hgTop hgEq)
  refine ⟨lam,hlam,F.covariant.proportional_of_diagonalPolynomial hnp
    (circleHighCovariant n p q m r) lam ?_⟩
  rw [circleHighCovariant_diag n p q m r hp]
  exact congrArg Subtype.val hfg

end PeriodRecognition

section SourceHighTest
open AVCheck.CommonLocus AVCheck.ActualPrimaryLocus AVCheck.ActualHighPrimary AVCheck.ActualHighSeries
variable {I : Type*} [Fintype I] [DecidableEq I] {p n : ℕ}
variable (J : PrimaryData I p)
variable {M : I→Type*} [∀ i,AddCommGroup (M i)] [∀ i,Module ℂ (M i)]
variable (N : ∀ i,Module.End ℂ (M i)) (BJ : JordanIdentifications J M N)
variable [∀ i,FiniteDimensional ℂ (M i)]
include BJ

/-- A globally identified source covariant has precisely the actual
primary high vanishing locus on the small-symbol zero locus. This
interface can be used directly by the matrix-symbol certificate. -/
theorem highCovariant_primary_zero_iff
    (e : (Fin n→ℂ) ≃ₗ[ℂ] ((i:I)→M i))
    (T : Module.End ℂ (Fin n→ℂ)) (u : I→ℂ) (hu : Function.Injective u)
    (m r q : ℕ) (hp : 0<p) (hq : 0<q) (hc : p.Coprime q)
    (hr : 2≤r) (hrp : r<p)
    (hT : ∀ i w,e (T w) i=shiftedBlock N u i (e w i))
    (total : ∑ i, (J.rows i).sum=m*p+r)
    (hsize : ∀ i,0<(J.rows i).sum)
    (hsmall : ActualSmall J M N m q)
    (F : HighPolynomialCovariant n (p-r+1))
    (lam : ℂ) (hlam : lam≠0)
    (hId : F.value T=lam•(circleHighCovariant n p q m r).value T)
    (hMorris : MorrisHigh p q m r) :
    F.value T=0 ↔ ActualHigh J M N r q := by
  rw [hId,smul_eq_zero]
  simp only [hlam,false_or]
  rw [circleHighCovariant_value,universalHigh,operatorCoeff_eq_primary J N BJ e T u hT q hp]
  exact full_primary_highCircle_proved_zero_iff J N BJ e T u hu m r q hp hq hc hr hrp
    hT total hsize hsmall hMorris

/-- Full source-symbol test using the actual polynomial, period
recognition and the complete internally proved circular high test.
No source high-zero identity is assumed. -/
theorem highSymbol_primary_zero_iff
    (e : (Fin n→ℂ) ≃ₗ[ℂ] ((i:I)→M i))
    (T : Module.End ℂ (Fin n→ℂ)) (u : I→ℂ) (hu : Function.Injective u)
    (m r q : ℕ) (hp : 0<p) (hq : 0<q) (hc : p.Coprime q)
    (hr : 2≤r) (hrp : r<p) (hpn : p<n)
    (hT : ∀ i w,e (T w) i=shiftedBlock N u i (e w i))
    (total : ∑ i, (J.rows i).sum=m*p+r)
    (hsize : ∀ i,0<(J.rows i).sum)
    (hsmall : ActualSmall J M N m q)
    (F : HighSymbolSource n (p-r) ((m+1)*q) p q)
    (period : HighPeriodSystem n (p-r) ((q:ℂ)/(p:ℂ)))
    (hMorris : MorrisHigh p q m r) :
    F.covariant.value T=0 ↔ ActualHigh J M N r q := by
  have hcard := Fintype.card_congr (jointFinEquiv J N BJ e)
  rw [Fintype.card_fin,Fintype.card_sigma] at hcard
  simp_rw [jointIndex_card_inner J,total] at hcard
  obtain ⟨lam,hlam,hId⟩ := highSymbol_identify p q m r hcard hp hq hc hr hrp hpn
    F period hMorris
  exact highCovariant_primary_zero_iff J N BJ e T u hu m r q hp hq hc hr hrp hT
    total hsize hsmall F.covariant lam hlam (hId T) hMorris

end SourceHighTest



end
end AVCheck.ActualHighIdentification
