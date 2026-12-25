import AVCheck.ActualHighSeries
import AVCheck.ActualRestriction
import AVCheck.ActualUniversalHigh

/-! Actual polynomial grouping and collision paths for the high-symbol
radial system, retaining only the stated radial differential identity. -/

namespace AVCheck.ActualHighCollision
open scoped BigOperators
open Finset AVCheck.High AVCheck.ActualHighPrimary AVCheck.ActualHighSeries
open AVCheck.ActualBinomialSeries AVCheck.ActualSymmetric
noncomputable section
set_option linter.unusedSectionVars false

section GroupedRadial
variable {A I E : Type*} [Fintype A] [DecidableEq A]
  [Fintype I] [DecidableEq I] [Fintype E]

abbrev MP (A : Type*) := MvPolynomial A ℂ

def diffPoly (ij : A × A) : MP A := MvPolynomial.X ij.1 - MvPolynomial.X ij.2

def crossPairs (g : A → I) : Finset (A × A) :=
  univ.filter (fun ij => g ij.1 ≠ g ij.2)

def crossDenom (g : A → I) : MP A := ∏ ij ∈ crossPairs g, diffPoly ij

def crossRemoved (g : A → I) (ij : A × A) : MP A :=
  ∏ kl ∈ (crossPairs g).erase ij, diffPoly kl

theorem crossDenom_factor (g : A → I) (i j : A) (h : g i ≠ g j) :
    diffPoly (i,j) * crossRemoved g (i,j) = crossDenom g := by
  apply Finset.mul_prod_erase
  simp [crossPairs,h]

theorem eval_crossDenom (g : A → I) (x : A → ℂ) :
    MvPolynomial.eval x (crossDenom g) =
      ∏ ij ∈ crossPairs g, (x ij.1-x ij.2) := by
  simp [crossDenom,diffPoly]

theorem eval_crossDenom_ne_zero (g : A → I) (x : A → ℂ)
    (h : ∀ i j, g i ≠ g j → x i ≠ x j) :
    MvPolynomial.eval x (crossDenom g) ≠ 0 := by
  rw [eval_crossDenom,Finset.prod_ne_zero_iff]
  intro ij hij
  exact sub_ne_zero.mpr (h ij.1 ij.2 (Finset.mem_filter.mp hij).2)

/-- The regular locus of all distinct diagonal entries is a nonempty
principal open. -/
theorem regularDiagonal_ne_zero (A : Type*) [Fintype A] [DecidableEq A] :
    crossDenom (id : A → A) ≠ 0 := by
  let x : A → ℂ := fun i => ((Fintype.equivFin A i).val:ℂ)
  have hx : Function.Injective x := by
    intro i j h
    apply (Fintype.equivFin A).injective
    apply Fin.ext
    change ((Fintype.equivFin A i).val:ℂ) = ((Fintype.equivFin A j).val:ℂ) at h
    exact_mod_cast h
  intro hz
  have hn := eval_crossDenom_ne_zero id x (fun i j hij => hx.ne hij)
  exact hn (by simp [hz])

def radialNumerator (c : ℂ) (T : A → A → E → E → ℂ)
    (f : E → MP A) (i j : A) (e : E) : MP A :=
  ∑ l, MvPolynomial.C (c*T i j e l)*f l

/-- A literal zero-weight polynomial radial solution, with pair
operators symmetric in the two root labels, as in (2.4). -/
def RadialSolution (c : ℂ) (T : A → A → E → E → ℂ)
    (f : E → MP A) : Prop :=
  ∀ x : A → ℂ, Function.Injective x → ∀ i e,
    MvPolynomial.eval x (MvPolynomial.pderiv i (f e)) =
      ∑ j, MvPolynomial.eval x (radialNumerator c T f i j e)/(x i-x j)

/-- Contract with groupwise-constant slopes. Internal pair terms cancel
on the genuinely regular locus before any specialization. -/
theorem radial_group_contract (c : ℂ) (T : A → A → E → E → ℂ)
    (f : E → MP A) (hT : ∀ i j e l, T i j e l=T j i e l)
    (rad : RadialSolution c T f) (g : A → I) (h : I → ℂ)
    (x : A → ℂ) (hx : Function.Injective x) (e : E) :
    (∑ i, h (g i) * MvPolynomial.eval x (MvPolynomial.pderiv i (f e))) =
      ∑ i, ∑ j, if g i=g j then 0 else
        ((h (g i)-h (g j))/2) *
          (MvPolynomial.eval x (radialNumerator c T f i j e)/(x i-x j)) := by
  let t : A → A → ℂ := fun i j => MvPolynomial.eval x (radialNumerator c T f i j e)
  have ht : ∀ i j, t i j=t j i := by
    intro i j
    simp [t,radialNumerator,hT i j]
  let B := AVCheck.Symbols.flux x t
  have ha := AVCheck.Symbols.flux_antisymm x t ht
  have he := AVCheck.Symbols.halfPair_eq_tracePair (fun i => h (g i)) B ha
  simp only [AVCheck.Symbols.halfPair,AVCheck.Symbols.tracePair,
    AVCheck.Symbols.rowSum,smul_eq_mul,B,AVCheck.Symbols.flux,t] at he
  simp_rw [rad x hx]
  have H (i j : A) : MvPolynomial.eval x (radialNumerator c T f i j e)/(x i-x j) =
      (x i-x j)⁻¹*MvPolynomial.eval x (radialNumerator c T f i j e) := by ring
  simp_rw [H]
  rw [← he]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs with hij
  · rw [hij,sub_self,zero_mul,mul_zero]
  · ring

def groupContractPoly (g : A → I) (h : I → ℂ) (F : MP A) : MP A :=
  ∑ i, MvPolynomial.C (h (g i)) * MvPolynomial.pderiv i F

/-- The grouped differential equation after clearing precisely the
cross-group (never internal) denominators. Density proves this identity
in the multivariate polynomial ring itself. -/
theorem grouped_radial_polynomial (c : ℂ) (T : A → A → E → E → ℂ)
    (f : E → MP A) (hT : ∀ i j e l, T i j e l=T j i e l)
    (rad : RadialSolution c T f) (g : A → I) (h : I → ℂ) (e : E) :
    crossDenom g * groupContractPoly g h (f e) =
      ∑ i, ∑ j, if g i=g j then 0 else
        MvPolynomial.C ((h (g i)-h (g j))/2) *
          crossRemoved g (i,j) * radialNumerator c T f i j e := by
  rw [← sub_eq_zero]
  apply AVCheck.ActualRestriction.polynomial_zero_of_principal_open _
    (crossDenom (id : A → A)) (regularDiagonal_ne_zero A)
  intro x hx
  have hinj : Function.Injective x := by
    intro i j hij
    by_contra hne
    apply hx
    rw [eval_crossDenom]
    apply Finset.prod_eq_zero (i := (i,j))
    · simp [crossPairs,hne]
    · exact sub_eq_zero.mpr hij
  rw [map_sub,sub_eq_zero,map_mul,groupContractPoly,map_sum]
  simp only [map_mul,MvPolynomial.eval_C]
  rw [radial_group_contract c T f hT rad g h x hinj e,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs with hne
  · simp
  · simp only [map_mul,MvPolynomial.eval_C]
    have hf := congrArg (MvPolynomial.eval x) (crossDenom_factor g i j hne)
    simp only [map_mul,diffPoly,map_sub,MvPolynomial.eval_X] at hf
    rw [← hf]
    have hdiff : x i-x j ≠ 0 := sub_ne_zero.mpr (hinj.ne (fun he => hne (congrArg g he)))
    field_simp
    <;> ring

/-- Specialize the polynomial identity at repeated entries.  Provided
the group eigenvalues are pairwise distinct its only denominators are
nonzero; no evaluation at an internal pole is required. -/
theorem grouped_radial_eval (c : ℂ) (T : A → A → E → E → ℂ)
    (f : E → MP A) (hT : ∀ i j e l, T i j e l=T j i e l)
    (rad : RadialSolution c T f) (g : A → I) (h : I → ℂ)
    (u : I → ℂ) (hu : Function.Injective u) (e : E) :
    (∑ i, h (g i) * MvPolynomial.eval (u ∘ g) (MvPolynomial.pderiv i (f e))) =
      ∑ i, ∑ j, if g i=g j then 0 else
        ((h (g i)-h (g j))/2) *
          (MvPolynomial.eval (u ∘ g) (radialNumerator c T f i j e)/(u (g i)-u (g j))) := by
  let x := u ∘ g
  have hn := eval_crossDenom_ne_zero g x (fun i j hij => hu.ne hij)
  apply mul_left_cancel₀ hn
  have H := congrArg (MvPolynomial.eval x)
    (grouped_radial_polynomial c T f hT rad g h e)
  simp only [map_mul,groupContractPoly,map_sum,MvPolynomial.eval_C] at H
  rw [H,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs with hne
  · simp
  · simp only [map_mul,MvPolynomial.eval_C]
    have hf := congrArg (MvPolynomial.eval x) (crossDenom_factor g i j hne)
    simp only [map_mul,diffPoly,map_sub,MvPolynomial.eval_X] at hf
    rw [← hf]
    have hdiff : u (g i)-u (g j) ≠ 0 := sub_ne_zero.mpr (hu.ne hne)
    change _ = ((u (g i)-u (g j))*_) * _
    field_simp
    <;> ring


/-- Literal substitution of each coordinate by its own affine-line
parameter. -/
def affineHom (x y : A → ℂ) : MP A →+* Polynomial ℂ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => affinePath (x i) (y i))

@[simp] theorem affineHom_X (x y : A → ℂ) (i : A) :
    affineHom x y (MvPolynomial.X i) = affinePath (x i) (y i) :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem affinePath_eval (x y t : ℂ) :
    (affinePath x y).eval t = x+(y-x)*t := by simp [affinePath]

theorem eval_affineHom (x y : A → ℂ) (P : MP A) (t : ℂ) :
    (affineHom x y P).eval t =
      MvPolynomial.eval (fun i => x i+(y i-x i)*t) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [affineHom]
  | add P Q hP hQ => simp only [map_add,Polynomial.eval_add,hP,hQ]
  | mul_X P i hP => rw [map_mul,Polynomial.eval_mul,hP,affineHom_X,affinePath_eval,
      map_mul,MvPolynomial.eval_X]

theorem weighted_pderiv_X (h : A → ℂ) (i : A) :
    (∑ j, MvPolynomial.C (h j) * MvPolynomial.pderiv j (MvPolynomial.X i : MP A)) =
      MvPolynomial.C (h i) := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hne
    rw [MvPolynomial.pderiv_X_of_ne hne.symm,mul_zero]
  · simp

theorem weighted_pderiv_mul_X (h : A → ℂ) (P : MP A) (i : A) :
    (∑ j, MvPolynomial.C (h j) * MvPolynomial.pderiv j (P*MvPolynomial.X i)) =
      (∑ j, MvPolynomial.C (h j)*MvPolynomial.pderiv j P)*MvPolynomial.X i +
        P*MvPolynomial.C (h i) := by
  simp only [MvPolynomial.pderiv_mul,mul_add,Finset.sum_add_distrib,
    mul_assoc, ←Finset.sum_mul]
  rw [←weighted_pderiv_X h i, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  · apply Finset.sum_congr rfl
    intro j hj
    ring

theorem derivative_affineHom (x y : A → ℂ) (P : MP A) :
    (affineHom x y P).derivative =
      affineHom x y (∑ i, MvPolynomial.C (y i-x i)*MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [affineHom,MvPolynomial.pderiv_C]
  | add P Q hP hQ => simp only [map_add,Polynomial.derivative_add,mul_add,
      Finset.sum_add_distrib,hP,hQ]
  | mul_X P i hP =>
    rw [weighted_pderiv_mul_X]
    simp only [(affineHom x y).map_mul,(affineHom x y).map_add,
      Polynomial.derivative_mul,hP,affineHom_X]
    simp [affineHom,affinePath]
    <;> ring

/-- Grouped affine path using the very diagonal polynomials, not an
arbitrary vector of path readouts. -/
def groupedPath (g : A → I) (u v : I → ℂ) (f : E → MP A) (e : E) : Polynomial ℂ :=
  affineHom (u ∘ g) (v ∘ g) (f e)

def groupDiff (u v : I → ℂ) (ij : I × I) : Polynomial ℂ :=
  affinePath (u ij.1) (v ij.1)-affinePath (u ij.2) (v ij.2)

def groupRemoved (u v : I → ℂ) (ij : I × I) : Polynomial ℂ :=
  ∏ kl ∈ (crossPairs (id : I → I)).erase ij, groupDiff u v kl

theorem collisionDenom_factor (u v : I → ℂ) (i j : I) (h : i≠j) :
    groupDiff u v (i,j) * groupRemoved u v (i,j) = collisionDenominator u v := by
  change groupDiff u v (i,j)*groupRemoved u v (i,j) =
    ∏ kl ∈ crossPairs (id : I → I), groupDiff u v kl
  apply Finset.mul_prod_erase
  simp [crossPairs,h]

theorem eval_collisionDenominator_inj (u v : I → ℂ) (t : ℂ)
    (h : (collisionDenominator u v).eval t ≠ 0) :
    Function.Injective (fun i => u i+(v i-u i)*t) := by
  intro i j hij
  by_contra hne
  apply h
  rw [collisionDenominator,Polynomial.eval_prod]
  apply Finset.prod_eq_zero (i := (i,j))
  · simp [hne]
  · simp only [Polynomial.eval_sub,affinePath_eval]
    exact sub_eq_zero.mpr hij

/-- Cleared ODE coefficients, using the product over distinct groups
exactly once per ordered group pair, not a discriminant of the
original potentially repeated entries. -/
def collisionMatrix (c : ℂ) (T : A → A → E → E → ℂ)
    (g : A → I) (u v : I → ℂ) (e l : E) : Polynomial ℂ :=
  ∑ i, ∑ j, if g i=g j then 0 else
    Polynomial.C (((v (g i)-u (g i))-(v (g j)-u (g j)))/2 * (c*T i j e l)) *
      groupRemoved u v (g i,g j)

/-- A polynomial identity follows from vanishing away from the finite
zero locus of any nonzero polynomial. -/
theorem polynomial_eq_of_open (P Q D : Polynomial ℂ) (hD : D≠0)
    (h : ∀ t, D.eval t ≠ 0 → P.eval t=Q.eval t) : P=Q := by
  rw [←sub_eq_zero]
  have hz : (P-Q)*D=0 := by
    apply Polynomial.zero_of_eval_zero
    intro t
    simp only [Polynomial.eval_mul,Polynomial.eval_sub]
    by_cases ht : D.eval t=0
    · simp [ht]
    · simp [h t ht]
  exact (mul_eq_zero.mp hz).resolve_right hD

theorem groupedPath_ODE (c : ℂ) (T : A → A → E → E → ℂ)
    (f : E → MP A) (hT : ∀ i j e l, T i j e l=T j i e l)
    (rad : RadialSolution c T f) (g : A → I)
    (u v : I → ℂ) (hu : Function.Injective u) (e : E) :
    collisionDenominator u v*(groupedPath g u v f e).derivative =
      ∑ l, collisionMatrix c T g u v e l * groupedPath g u v f l := by
  apply polynomial_eq_of_open _ _ (collisionDenominator u v)
  · intro hz
    exact collisionDenominator_nonzero u v hu (by simp [hz])
  intro t ht
  let w : I → ℂ := fun i => u i+(v i-u i)*t
  have hw : Function.Injective w := eval_collisionDenominator_inj u v t ht
  simp only [Polynomial.eval_mul,Polynomial.eval_finset_sum,groupedPath,
    derivative_affineHom,eval_affineHom,map_sum,map_mul,MvPolynomial.eval_C,
    Function.comp_apply]
  change (collisionDenominator u v).eval t *
      (∑ i, (v (g i)-u (g i))*MvPolynomial.eval (w ∘ g)
        (MvPolynomial.pderiv i (f e))) =
      ∑ l, (collisionMatrix c T g u v e l).eval t * MvPolynomial.eval (w ∘ g) (f l)
  rw [grouped_radial_eval c T f hT rad g (fun i=>v i-u i) w hw e]
  simp only [collisionMatrix,Polynomial.eval_finset_sum]
  rw [Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs with hij
  · simp
  · simp only [Polynomial.eval_mul,Polynomial.eval_C,radialNumerator,map_sum,map_mul,
      MvPolynomial.eval_C]
    have hfactor := congrArg (Polynomial.eval t)
      (collisionDenom_factor u v (g i) (g j) hij)
    simp only [Polynomial.eval_mul,groupDiff,Polynomial.eval_sub,affinePath_eval] at hfactor
    change (w (g i)-w (g j)) * (groupRemoved u v (g i,g j)).eval t =
      (collisionDenominator u v).eval t at hfactor
    rw [←hfactor,Finset.sum_div,mul_sum,mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    have hdiff : w (g i)-w (g j) ≠ 0 := sub_ne_zero.mpr (hw.ne hij)
    field_simp
    <;> ring

@[simp] theorem groupedPath_zero (g : A → I) (u v : I → ℂ) (f : E → MP A) (e : E) :
    (groupedPath g u v f e).eval 0 = MvPolynomial.eval (u ∘ g) (f e) := by
  simp [groupedPath,eval_affineHom]
  rfl

@[simp] theorem groupedPath_one (g : A → I) (u v : I → ℂ) (f : E → MP A) (e : E) :
    (groupedPath g u v f e).eval 1 = MvPolynomial.eval (v ∘ g) (f e) := by
  have h : (fun i : A => u (g i)+(v (g i)-u (g i))*1) = v ∘ g := by
    funext i
    simp only [Function.comp_apply]
    ring
  simp only [groupedPath,eval_affineHom,Function.comp_apply,h]

end GroupedRadial

section ActualDiagonalPolynomial

variable {n s D p : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

/-- The coefficients of the genuine generalized binomial power series,
now in the ring of polynomials in the actual diagonal entries. -/
def diagonalPolyH (c : ℂ) (k : ℕ) : MP (Fin n) :=
  PowerSeries.coeff (MP (Fin n)) k (genProduct c (fun i : Fin n => MvPolynomial.X i))

def scalarSeriesH (c : ℂ) (x : Fin n → ℂ) (k : ℕ) : ℂ :=
  PowerSeries.coeff ℂ k (genProduct c x)

theorem eval_diagonalPolyH (c : ℂ) (x : Fin n → ℂ) (k : ℕ) :
    MvPolynomial.eval x (diagonalPolyH c k) = scalarSeriesH c x k := by
  rw [diagonalPolyH,scalarSeriesH,←PowerSeries.coeff_map]
  congr 1
  rw [genProduct,map_prod,genProduct]
  apply Finset.prod_congr rfl
  intro i hi
  have H := genSeries_map (MvPolynomial.aeval x) c (MvPolynomial.X i)
  simpa only [MvPolynomial.coe_aeval_eq_eval,MvPolynomial.aeval_X] using H

def diagonalPolyB (c : ℂ) (i : Fin n) (a : ℕ) : MP (Fin n) :=
  ∑ k ∈ Finset.range (a+1), diagonalPolyH c k * MvPolynomial.X i ^ (a-k)

theorem eval_diagonalPolyB (c : ℂ) (x : Fin n → ℂ) (i : Fin n) (a : ℕ) :
    MvPolynomial.eval x (diagonalPolyB c i a) = B (scalarSeriesH c x) (x i) a := by
  simp [diagonalPolyB,B_eq_sum,eval_diagonalPolyH,smul_eq_mul]

/-- The actual high diagonal polynomial in every ordered tensor
coordinate. Its values agree on reorderings, as follows separately
from the symmetric tensor construction. -/
def actualDiagonalPoly (c : ℂ)
    (mom : (Fin s → Fin (s*D+1)) → ℂ) (coords : Fin s → Fin n) :
    MP (Fin n) :=
  ∑ a ∈ multiIndices s D, MvPolynomial.C (mom a) *
    ∏ i : Fin s, diagonalPolyB c (coords i) (a i).val

theorem eval_actualDiagonalPoly (c : ℂ)
    (mom : (Fin s → Fin (s*D+1)) → ℂ) (coords : Fin s → Fin n) (x : Fin n → ℂ) :
    MvPolynomial.eval x (actualDiagonalPoly c mom coords) =
      diagonalCoefficient (scalarSeriesH c x) x mom coords := by
  simp [actualDiagonalPoly,diagonalCoefficient,eval_diagonalPolyB]

variable (J : AVCheck.CommonLocus.PrimaryData I p)
variable (σ : Fin n ≃ JointIndex J)

def labelGroup (i : Fin n) : I := (σ i).1

theorem scalarSeriesH_group (c : ℂ) (u : I → ℂ) :
    scalarSeriesH c (u ∘ labelGroup J σ) = primarySeriesCoeff J c u := by
  funext k
  rw [scalarSeriesH,primarySeriesCoeff,primarySeries,genProduct,genProduct]
  congr 1
  exact σ.prod_comp (fun j => genSeries c (u j.1))

theorem eval_actualDiagonalPoly_group (c : ℂ) (u : I → ℂ)
    (mom : (Fin s → Fin (s*D+1)) → ℂ) (coords : Fin s → Fin n) :
    MvPolynomial.eval (u ∘ labelGroup J σ) (actualDiagonalPoly c mom coords) =
      diagonalCoefficient (primarySeriesCoeff J c u) (u ∘ labelGroup J σ) mom coords := by
  rw [eval_actualDiagonalPoly,scalarSeriesH_group]

theorem labelGroup_surj (hsize : ∀ i,0 < (J.rows i).sum) :
    Function.Surjective (labelGroup J σ) := by
  intro i
  have hc : 0 < Fintype.card (AVCheck.ActualJordanRank.Index (J.rows i).get) := by
    rw [jointIndex_card_inner J]
    exact hsize i
  let j := Classical.choice (Fintype.card_pos_iff.mp hc)
  exact ⟨σ.symm ⟨i,j⟩,by simp [labelGroup]⟩

def selectedCoord (hsize : ∀ i,0 < (J.rows i).sum) (b : I) :
    Fin n := Classical.choose (labelGroup_surj J σ hsize b)

theorem selectedCoord_group (hsize : ∀ i,0 < (J.rows i).sum) (b : I) :
    labelGroup J σ (selectedCoord J σ hsize b)=b :=
  Classical.choose_spec (labelGroup_surj J σ hsize b)

/-- Build the precise R3 collision chart from the actual diagonal
polynomials, affine paths, group clearing, and genuine two-eigenvalue
endpoint evaluation. No path/endpoint identity is an input. -/
def actualCollisionReadouts (q m r : ℕ) (u : I → ℂ) (hu : Function.Injective u)
    (hsize : ∀ i,0 < (J.rows i).sum)
    (mom : (Fin (p-r+1) → Fin ((p-r+1)*((m+1)*q)+1)) → ℂ)
    (T : Fin n → Fin n → (Fin (p-r+1) → Fin n) → (Fin (p-r+1) → Fin n) → ℂ)
    (hT : ∀ i j e l, T i j e l=T j i e l)
    (rad : RadialSolution ((q:ℂ)/(p:ℂ)) T
      (actualDiagonalPoly ((q:ℂ)/(p:ℂ)) mom)) :
    CollisionReadouts (E:=Fin (p-r+1) → Fin n) p q m r u J.a J.d mom := by
  let f := actualDiagonalPoly (n:=n) ((q:ℂ)/(p:ℂ)) mom
  let v : I → I → ℂ := fun b i => if i=b then 1 else 0
  let coords : I → Fin (p-r+1) → Fin n := fun b _ => selectedCoord J σ hsize b
  apply collisionReadouts_of_diagonal_endpoint J q m r u mom
    (fun b => groupedPath (labelGroup J σ) u (v b) f)
    (fun b => collisionMatrix ((q:ℂ)/(p:ℂ)) T (labelGroup J σ) u (v b))
    coords (fun b => v b ∘ labelGroup J σ) coords
  · intro b i
    simp [v,coords,selectedCoord_group]
  · intro b e
    exact groupedPath_ODE _ T f hT rad _ u (v b) hu e
  · intro b
    rw [groupedPath_one,eval_actualDiagonalPoly_group]

theorem actualCollisionReadouts_initial (q m r : ℕ) (u : I → ℂ) (hu : Function.Injective u)
    (hsize : ∀ i,0 < (J.rows i).sum)
    (mom : (Fin (p-r+1) → Fin ((p-r+1)*((m+1)*q)+1)) → ℂ)
    (T : Fin n → Fin n → (Fin (p-r+1) → Fin n) → (Fin (p-r+1) → Fin n) → ℂ)
    (hT : ∀ i j e l, T i j e l=T j i e l)
    (rad : RadialSolution ((q:ℂ)/(p:ℂ)) T
      (actualDiagonalPoly ((q:ℂ)/(p:ℂ)) mom))
    (b : I) (coords : Fin (p-r+1) → Fin n) :
    ((actualCollisionReadouts J σ q m r u hu hsize mom T hT rad).path b coords).eval 0 =
      diagonalCoefficient (primarySeriesCoeff J ((q:ℂ)/(p:ℂ)) u)
        (u ∘ labelGroup J σ) mom coords := by
  change (groupedPath (labelGroup J σ) u (fun i=>if i=b then 1 else 0)
    (actualDiagonalPoly ((q:ℂ)/(p:ℂ)) mom) coords).eval 0=_
  rw [groupedPath_zero,eval_actualDiagonalPoly_group]

end ActualDiagonalPolynomial

section JordanScaling
open AVCheck.ActualJordanRank AVCheck.Jordan AVCheck.CommonLocus AVCheck.ActualPrimaryLocus
variable {I : Type*} [Fintype I] [DecidableEq I] {p n : ℕ}
variable (J : PrimaryData I p)

def jointNilpotent : Matrix (JointIndex J) (JointIndex J) ℂ :=
  jointJordanMatrix J (fun _ => 0)

def jointSemisimple (u : I → ℂ) : Matrix (JointIndex J) (JointIndex J) ℂ :=
  Matrix.diagonal (fun i => u i.1)

theorem jointJordan_eq_semisimple_add (u : I → ℂ) :
    jointJordanMatrix J u = jointSemisimple J u + jointNilpotent J := by
  ext i j
  rcases i with ⟨i,k,x⟩
  rcases j with ⟨j,l,y⟩
  by_cases h : i=j
  · subst j
    simp only [jointJordanMatrix,Matrix.blockDiagonal'_apply_eq,Matrix.add_apply,
      jointNilpotent,zero_smul,add_zero,jointSemisimple,Matrix.diagonal_apply]
    by_cases he : (⟨k,x⟩ : Index (J.rows i).get)=⟨l,y⟩
    · cases he
      simp [Matrix.one_apply]
      <;> ring
    · have hne : (⟨i,⟨k,x⟩⟩ : JointIndex J) ≠ ⟨i,⟨l,y⟩⟩ := by
        intro H
        exact he (eq_of_heq (Sigma.mk.inj_iff.mp H).2)
      simp [he,hne,Matrix.one_apply]
  · have hne : (⟨i,⟨k,x⟩⟩ : JointIndex J) ≠ ⟨j,⟨l,y⟩⟩ := by
      intro H
      exact h (congrArg Sigma.fst H)
    simp [jointJordanMatrix,jointNilpotent,jointSemisimple,
      Matrix.blockDiagonal'_apply_ne _ _ _ h,hne]

/-- Every nonzero entry of the actual nilpotent Jordan matrix rises
by exactly one in the chain height, in column minus row convention. -/
theorem jointNilpotent_step (i j : JointIndex J)
    (h : jointNilpotent J i j ≠ 0) : jointHeight J j=jointHeight J i+1 := by
  rcases i with ⟨i,k,x⟩
  rcases j with ⟨j,l,y⟩
  by_cases h₁ : i=j
  · subst j
    by_cases h₂ : k=l
    · subst l
      change y.val=x.val+1
      by_contra hn
      apply h
      simp [jointNilpotent,jointJordanMatrix,blockJordan,jordan,shift,
        Matrix.blockDiagonal'_apply_eq,hn]
    · exfalso
      apply h
      simp [jointNilpotent,jointJordanMatrix,blockJordan,
        Matrix.blockDiagonal'_apply_eq,Matrix.blockDiagonal'_apply_ne _ _ _ h₂]
  · exfalso
    apply h
    simp [jointNilpotent,jointJordanMatrix,Matrix.blockDiagonal'_apply_ne _ _ _ h₁]

def jointScale (z : ℂ) : Matrix (JointIndex J) (JointIndex J) ℂ :=
  Matrix.diagonal (fun i => z^(jointHeight J i))

def jointFamily (u : I → ℂ) (z : ℂ) : Matrix (JointIndex J) (JointIndex J) ℂ :=
  jointSemisimple J u + z • jointNilpotent J

theorem jointFamily_zero (u : I → ℂ) : jointFamily J u 0=jointSemisimple J u := by
  simp [jointFamily]

theorem jointFamily_one (u : I → ℂ) : jointFamily J u 1=jointJordanMatrix J u := by
  simp [jointFamily,jointJordan_eq_semisimple_add]

/-- Literal Jordan-chain scaling. At every nonzero parameter the
diagonal scaling is invertible, and the family is conjugate to the
original operator; the identity itself holds even at zero. -/
theorem jointScale_intertwines (u : I → ℂ) (z : ℂ) :
    jointJordanMatrix J u * jointScale J z =
      jointScale J z * jointFamily J u z := by
  ext i j
  unfold jointScale
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,jointJordan_eq_semisimple_add]
  simp only [jointFamily,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases he : i=j
  · subst j
    have hn : jointNilpotent J i i=0 := by
      by_contra h
      have := jointNilpotent_step J i i h
      omega
    simp [hn,jointSemisimple]
    ring
  · have hs : jointSemisimple J u i j=0 := by simp [jointSemisimple,he]
    rw [hs,zero_add,zero_add]
    by_cases hn : jointNilpotent J i j=0
    · simp [hn]
    · rw [jointNilpotent_step J i j hn,pow_succ]
      ring

theorem jointScale_inverse (z : ℂ) (hz : z≠0) :
    jointScale J z * jointScale J z⁻¹ = 1 := by
  rw [jointScale,jointScale,Matrix.diagonal_mul_diagonal]
  simp only [←mul_pow,mul_inv_cancel₀ hz,one_pow,Matrix.diagonal_one]

theorem jointScale_conjugation (u : I → ℂ) (z : ℂ) (hz : z≠0) :
    jointScale J z⁻¹ * jointJordanMatrix J u * jointScale J z =
      jointFamily J u z := by
  have H := jointScale_inverse J z⁻¹ (inv_ne_zero hz)
  rw [inv_inv] at H
  rw [mul_assoc,jointScale_intertwines,←mul_assoc,H,one_mul]

variable (σ : Fin n ≃ JointIndex J)

def finJordan (u : I → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (jointJordanMatrix J u).submatrix σ σ

def finFamily (u : I → ℂ) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (jointFamily J u z).submatrix σ σ

theorem finFamily_zero (u : I → ℂ) :
    finFamily J σ u 0 = Matrix.diagonal (u ∘ labelGroup J σ) := by
  rw [finFamily,jointFamily_zero]
  ext i j
  simp only [jointSemisimple,Matrix.submatrix_apply,Matrix.diagonal_apply,
    Function.comp_apply,labelGroup]
  by_cases h : i=j
  · subst j
    simp
  · simp [h,σ.injective.ne h]

theorem finFamily_one (u : I → ℂ) :
    finFamily J σ u 1=finJordan J σ u := by
  simp [finFamily,jointFamily_one,finJordan]

def finScale (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun i => z^(jointHeight J (σ i)))

theorem finScale_intertwines (u : I → ℂ) (z : ℂ) :
    finJordan J σ u * finScale J σ z = finScale J σ z * finFamily J σ u z := by
  ext i j
  have h := congrArg (fun A : Matrix (JointIndex J) (JointIndex J) ℂ => A (σ i) (σ j))
    (jointScale_intertwines J u z)
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,finScale,finJordan,finFamily,
    Matrix.submatrix_apply] 
  simpa only [Matrix.mul_diagonal,Matrix.diagonal_mul,jointScale] using h

theorem finScale_inverse (z : ℂ) (hz : z≠0) :
    finScale J σ z * finScale J σ z⁻¹ = 1 := by
  rw [finScale,finScale,Matrix.diagonal_mul_diagonal]
  simp only [←mul_pow,mul_inv_cancel₀ hz,one_pow,Matrix.diagonal_one]

end JordanScaling

section HighEquivariance
variable {n s D : ℕ}

/-- The simultaneous change of basis in every actual tensor factor. -/
def tensorBasisChange (e : (Fin n→ℂ) ≃ₗ[ℂ] (Fin n→ℂ)) :
    Tensor ℂ n s ≃ₗ[ℂ] Tensor ℂ n s :=
  PiTensorProduct.congr (fun _ : Fin s => e)

theorem tensorBasisChange_permute (e : (Fin n→ℂ) ≃ₗ[ℂ] (Fin n→ℂ))
    (π : Equiv.Perm (Fin s)) (t : Tensor ℂ n s) :
    tensorBasisChange e (permute π t) = permute π (tensorBasisChange e t) :=
  PiTensorProduct.map_reindex (fun _ : Fin s => e.toLinearMap) π t

theorem tensorBasisChange_symm (e : (Fin n→ℂ) ≃ₗ[ℂ] (Fin n→ℂ))
    (t : Tensor ℂ n s) :
    (tensorBasisChange e).symm t = tensorBasisChange e.symm t := rfl

theorem tensorBasisChange_mem (e : (Fin n→ℂ) ≃ₗ[ℂ] (Fin n→ℂ))
    (t : Tensor ℂ n s) (ht : t ∈ symmetricSubspace ℂ n s) :
    tensorBasisChange e t ∈ symmetricSubspace ℂ n s := by
  rw [mem_symmetricSubspace] at ht ⊢
  intro π
  rw [←tensorBasisChange_permute,ht π]

/-- Equivariance of the full, actual finite symmetric-power
expression under a linear basis change intertwining the operators. -/
theorem highOperator_intertwines (H : ℕ→ℂ)
    (T S : Module.End ℂ (Fin n→ℂ))
    (e : (Fin n→ℂ) ≃ₗ[ℂ] (Fin n→ℂ))
    (h : ∀ v, e (T v)=S (e v))
    (mom : (Fin s → Fin (s*D+1))→ℂ) (t : Tensor ℂ n s) :
    tensorBasisChange e (highOperator (B H T) mom t) =
      highOperator (B H S) mom (tensorBasisChange e t) := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod a v =>
    simp only [map_smul,highOperator_tprod,tensorBasisChange,
      PiTensorProduct.congr_tprod,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    congr 1
    apply congrArg (PiTensorProduct.tprod ℂ)
    funext i
    exact B_intertwines H T S e.toLinearMap h _ _
  | add x y hx hy => simp [hx,hy]

theorem symmetricHigh_zero_conjugate (H : ℕ→ℂ)
    (T S : Module.End ℂ (Fin n→ℂ)) (e : (Fin n→ℂ) ≃ₗ[ℂ] (Fin n→ℂ))
    (h : ∀ v, e (T v)=S (e v))
    (mom : (Fin s → Fin (s*D+1))→ℂ) (hmom : ∀ π a, mom (indexPerm π a)=mom a)
    (hz : symmetricHigh (B H T) mom hmom = 0) :
    symmetricHigh (B H S) mom hmom = 0 := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change highOperator (B H S) mom v.val = 0
  let w := (tensorBasisChange e).symm v.val
  have hw : w ∈ symmetricSubspace ℂ n s := by
    rw [show w = tensorBasisChange e.symm v.val from tensorBasisChange_symm e _]
    exact tensorBasisChange_mem e.symm v.val v.property
  have hW := LinearMap.congr_fun hz ⟨w,hw⟩
  have hzW : highOperator (B H T) mom w = 0 := congrArg Subtype.val hW
  have he := highOperator_intertwines H T S e h mom w
  rw [hzW,map_zero] at he
  simpa [w] using he.symm

end HighEquivariance

section AmbientJordan
open AVCheck.CommonLocus AVCheck.ActualPrimaryLocus
variable {I : Type*} [Fintype I] [DecidableEq I] {p n : ℕ}
variable (J : PrimaryData I p)
variable {M : I → Type*} [∀ i,AddCommGroup (M i)] [∀ i,Module ℂ (M i)]
variable (N : ∀ i,Module.End ℂ (M i)) (BJ : JordanIdentifications J M N)

def coordinateEquiv (σ : Fin n ≃ JointIndex J) :
    (JointIndex J→ℂ) ≃ₗ[ℂ] (Fin n→ℂ) where
  toFun v i := v (σ i)
  invFun v i := v (σ.symm i)
  left_inv v := by funext i; simp
  right_inv v := by funext i; simp
  map_add' x y := rfl
  map_smul' c x := rfl

def jointFinEquiv (e : (Fin n→ℂ) ≃ₗ[ℂ] ((i:I)→M i)) :
    Fin n ≃ JointIndex J := by
  have h := (combinedPrimaryCoords J N BJ e).finrank_eq
  rw [Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card] at h
  exact Fintype.equivOfCardEq h

/-- Actual ambient coordinates are obtained by combining the supplied
primary Jordan bases and the automatically justified finite indexing. -/
def ambientCoords (e : (Fin n→ℂ) ≃ₗ[ℂ] ((i:I)→M i))
    (σ : Fin n ≃ JointIndex J) :
    (Fin n→ℂ) ≃ₗ[ℂ] (Fin n→ℂ) :=
  (combinedPrimaryCoords J N BJ e).trans (coordinateEquiv J σ)

theorem ambientCoords_intertwines
    (e : (Fin n→ℂ) ≃ₗ[ℂ] ((i:I)→M i)) (σ : Fin n ≃ JointIndex J)
    (T : Module.End ℂ (Fin n→ℂ)) (u : I→ℂ)
    (hT : ∀ i w, e (T w) i = shiftedBlock N u i (e w i))
    (w : Fin n→ℂ) :
    ambientCoords J N BJ e σ (T w) =
      (finJordan J σ u).mulVecLin (ambientCoords J N BJ e σ w) := by
  have h := LinearMap.congr_fun (combinedPrimaryCoords_conj J N BJ e T u hT)
    (combinedPrimaryCoords J N BJ e w)
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply] at h
  funext i
  change combinedPrimaryCoords J N BJ e (T w) (σ i) =
    (finJordan J σ u).mulVec (fun j=>combinedPrimaryCoords J N BJ e w (σ j)) i
  rw [h]
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,finJordan,Matrix.submatrix_apply]
  exact (Equiv.sum_comp σ (fun j => jointJordanMatrix J u (σ i) j *
    combinedPrimaryCoords J N BJ e w j)).symm

/-- Invertible matrix scaling gives a real linear equivalence on the
ambient space. -/
def finScaleEquiv (σ : Fin n ≃ JointIndex J) (z : ℂ) (hz : z≠0) :
    (Fin n→ℂ) ≃ₗ[ℂ] (Fin n→ℂ) :=
  LinearEquiv.ofLinear (finScale J σ z).mulVecLin (finScale J σ z⁻¹).mulVecLin
    (by rw [←Matrix.mulVecLin_mul,finScale_inverse J σ z hz,Matrix.mulVecLin_one])
    (by
      have H := finScale_inverse J σ z⁻¹ (inv_ne_zero hz)
      rw [inv_inv] at H
      rw [←Matrix.mulVecLin_mul,H,Matrix.mulVecLin_one])

theorem finScaleEquiv_intertwines (σ : Fin n ≃ JointIndex J) (u : I→ℂ)
    (z : ℂ) (hz : z≠0) (v : Fin n→ℂ) :
    finScaleEquiv J σ z hz ((finFamily J σ u z).mulVecLin v) =
      (finJordan J σ u).mulVecLin (finScaleEquiv J σ z hz v) := by
  change (finScale J σ z).mulVecLin ((finFamily J σ u z).mulVecLin v) =
    (finJordan J σ u).mulVecLin ((finScale J σ z).mulVecLin v)
  rw [←LinearMap.comp_apply,←LinearMap.comp_apply,←Matrix.mulVecLin_mul,
    ←Matrix.mulVecLin_mul,finScale_intertwines]

end AmbientJordan

section UniversalClosure
open AVCheck.ActualUniversalHigh AVCheck.CommonLocus AVCheck.ActualPrimaryLocus
variable {n s D p : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

/-- The same universal high operator as in the determinant-root
construction. -/
def universalHigh (p q : ℕ) (T : Module.End ℂ (Fin n→ℂ))
    (mom : (Fin s→Fin (s*D+1))→ℂ) (hmom : ∀ π a,mom (indexPerm π a)=mom a) :
    Module.End ℂ (symmetricSubspace ℂ n s) :=
  symmetricHigh (B (operatorCoeff p q T) T) mom hmom

theorem universalHigh_zero_conjugate (p q : ℕ)
    (T S : Module.End ℂ (Fin n→ℂ)) (e : (Fin n→ℂ) ≃ₗ[ℂ] (Fin n→ℂ))
    (h : ∀ v, e (T v)=S (e v))
    (mom : (Fin s→Fin (s*D+1))→ℂ) (hmom : ∀ π a,mom (indexPerm π a)=mom a)
    (hz : universalHigh p q T mom hmom=0) :
    universalHigh p q S mom hmom=0 := by
  have he : e.conjRingEquiv T=S := by
    apply LinearMap.ext
    intro v
    rw [←e.apply_symm_apply v,conj_eval,h]
    simp
  have hc := operatorCoeff_conj p q T e
  rw [he] at hc
  rw [universalHigh,hc]
  exact symmetricHigh_zero_conjugate _ T S e h mom hmom hz

theorem toMatrix_diagonalEnd (x : Fin n→ℂ) :
    LinearMap.toMatrix' (diagonalEnd x) = Matrix.diagonal x := by
  ext i j
  rw [LinearMap.toMatrix'_apply]
  by_cases hij : i=j
  · subst j
    simp [diagonalEnd,Matrix.diagonal_apply,Pi.single_apply]
  · simp [diagonalEnd,Matrix.diagonal_apply,Pi.single_apply,hij]

theorem diagonal_mulVecLin_eq (x : Fin n→ℂ) :
    (Matrix.diagonal x).mulVecLin=diagonalEnd x := by
  apply LinearMap.ext
  intro v
  funext i
  simp [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.diagonal_apply,diagonalEnd]

theorem diagonal_characteristic_series (x : Fin n→ℂ) :
    (operatorDetPoly (diagonalEnd x):PowerSeries ℂ)=ordinaryProduct x := by
  rw [operatorDetPoly_eq_matrix,toMatrix_diagonalEnd,charpolyRev_as_series]
  have h : (1-(PowerSeries.X:PowerSeries ℂ) •
    (Matrix.diagonal x).map (PowerSeries.C ℂ)) =
    Matrix.diagonal (fun i=>1-PowerSeries.C ℂ (x i)*PowerSeries.X) := by
    ext i j
    by_cases hij : i=j <;>
      simp [Matrix.one_apply,Matrix.diagonal_apply,Matrix.smul_apply,hij,smul_eq_mul,mul_comm]
  rw [h,Matrix.det_diagonal,ordinaryProduct]

theorem operatorCoeff_diagonal (p q : ℕ) (hp : 0<p) (x : Fin n→ℂ) :
    operatorCoeff p q (diagonalEnd x) =
      scalarSeriesH ((q:ℂ)/(p:ℂ)) x := by
  have h : operatorSeries p q (diagonalEnd x) =
      genProduct ((q:ℂ)/(p:ℂ)) x := by
    apply normalized_formal_root_unique_alg (K:=ℂ) _ _ p hp
    · exact operatorSeries_const _ _ _
    · exact genProduct_const _ _
    · rw [operatorSeries_power p q hp,diagonal_characteristic_series,genProduct_power_relation p q]
      have hp' : (p:ℂ)≠0 := by exact_mod_cast hp.ne'
      field_simp
  funext k
  rw [operatorCoeff,h,scalarSeriesH]

/-- Polynomial tensor coordinate of the high operator at any fixed input
tensor, expanding it in the proved genuine tensor basis. -/
def universalTensorReadout (p q : ℕ)
    (mom : (Fin s→Fin (s*D+1))→ℂ)
    (v : Tensor ℂ n s) (row : Fin s→Fin n) : MP (Fin n × Fin n) :=
  ∑ col : Fin s→Fin n, MvPolynomial.C (tensorCoord col v) *
    universalHighEntry p q mom row col

theorem eval_universalTensorReadout (p q : ℕ)
    (mom : (Fin s→Fin (s*D+1))→ℂ)
    (v : Tensor ℂ n s) (row : Fin s→Fin n)
    (T : Module.End ℂ (Fin n→ℂ)) :
    MvPolynomial.eval (fun ij=>(LinearMap.toMatrix' T) ij.1 ij.2)
      (universalTensorReadout p q mom v row) =
        tensorCoord row (highOperator (B (operatorCoeff p q T) T) mom v) := by
  simp only [universalTensorReadout,map_sum,map_mul,MvPolynomial.eval_C,
    universalHighEntry_evaluate]
  conv_rhs => rw [elementaryTensor_expansion v]
  simp only [map_sum,map_smul,smul_eq_mul]

variable (J : PrimaryData I p) (σ : Fin n ≃ JointIndex J)

theorem finFamily_entry (u : I→ℂ) (z : ℂ) (i j : Fin n) :
    finFamily J σ u z i j =
      finFamily J σ u 0 i j + (finFamily J σ u 1 i j - finFamily J σ u 0 i j)*z := by
  simp only [finFamily,jointFamily,Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,zero_mul,one_mul,add_zero]
  ring

theorem toMatrix_mulVecLin (A : Matrix (Fin n) (Fin n) ℂ) :
    LinearMap.toMatrix' A.mulVecLin=A := by
  ext i j
  rw [LinearMap.toMatrix'_apply]
  simp [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Pi.single_apply]

/-- The polynomial readout along the actual Jordan-chain scaling
family, with the scalar parameter retained as an algebraic variable. -/
def scalingReadout (q : ℕ) (u : I→ℂ)
    (mom : (Fin s→Fin (s*D+1))→ℂ)
    (v : Tensor ℂ n s) (row : Fin s→Fin n) : Polynomial ℂ :=
  affineHom (fun ij=>finFamily J σ u 0 ij.1 ij.2)
    (fun ij=>finFamily J σ u 1 ij.1 ij.2) (universalTensorReadout p q mom v row)

theorem eval_scalingReadout (q : ℕ) (u : I→ℂ)
    (mom : (Fin s→Fin (s*D+1))→ℂ)
    (v : Tensor ℂ n s) (row : Fin s→Fin n) (z : ℂ) :
    (scalingReadout J σ q u mom v row).eval z =
      tensorCoord row (highOperator
        (B (operatorCoeff p q (finFamily J σ u z).mulVecLin)
          (finFamily J σ u z).mulVecLin) mom v) := by
  rw [scalingReadout,eval_affineHom,←eval_universalTensorReadout,toMatrix_mulVecLin]
  congr 1
  apply congrArg MvPolynomial.eval
  funext ij
  exact (finFamily_entry J σ u z ij.1 ij.2).symm

/-- The actual universal polynomial map is zero on the semisimple
part whenever it is zero on the full Jordan matrix. All nonzero
scalings are conjugate; the specialization at zero is certified
by the finite-root property for actual scalar polynomials. -/
theorem universalHigh_semisimple_zero (q : ℕ) (u : I→ℂ)
    (mom : (Fin s→Fin (s*D+1))→ℂ) (hmom : ∀ π a,mom (indexPerm π a)=mom a)
    (hz : universalHigh p q (finJordan J σ u).mulVecLin mom hmom=0) :
    universalHigh p q (diagonalEnd (u ∘ labelGroup J σ)) mom hmom=0 := by
  have hZ (z : ℂ) (hne : z≠0) :
      universalHigh p q (finFamily J σ u z).mulVecLin mom hmom=0 := by
    apply universalHigh_zero_conjugate p q (finJordan J σ u).mulVecLin _
      (finScaleEquiv J σ z hne).symm _ mom hmom hz
    intro v
    apply (finScaleEquiv J σ z hne).injective
    rw [LinearEquiv.apply_symm_apply,finScaleEquiv_intertwines,LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change highOperator (B (operatorCoeff p q (diagonalEnd _)) (diagonalEnd _)) mom v.val=0
  apply (tensorCoordinates (K:=ℂ)).injective
  funext row
  simp only [tensorCoordinates_apply,map_zero]
  have H : scalingReadout J σ q u mom v.val row=0 := by
    apply polynomial_eq_of_open _ _ Polynomial.X Polynomial.X_ne_zero
    intro z hz
    simp only [Polynomial.eval_X] at hz
    rw [Polynomial.eval_zero,eval_scalingReadout]
    have h := congrArg Subtype.val (LinearMap.congr_fun (hZ z hz) v)
    change highOperator (B (operatorCoeff p q (finFamily J σ u z).mulVecLin)
      (finFamily J σ u z).mulVecLin) mom v.val=0 at h
    rw [h,map_zero]
  have he := congrArg (Polynomial.eval 0) H
  rw [eval_scalingReadout,finFamily_zero,diagonal_mulVecLin_eq,Polynomial.eval_zero] at he
  exact he

end UniversalClosure

section HighTest
open AVCheck.ActualUniversalHigh AVCheck.CommonLocus AVCheck.ActualPrimaryLocus
variable {n s D p : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
variable (J : PrimaryData I p)
variable {M : I → Type*} [∀ i,AddCommGroup (M i)] [∀ i,Module ℂ (M i)]
variable (N : ∀ i,Module.End ℂ (M i)) (BJ : JordanIdentifications J M N)
variable [∀ i,FiniteDimensional ℂ (M i)]
include BJ

/-- Starting at a zero of the actual high symbol, every genuine
diagonal readout of its semisimple part is zero. Both the conjugation
and the polynomial limit have been proved above. -/
theorem primaryHigh_semisimple_readout_zero
    (e : (Fin n→ℂ) ≃ₗ[ℂ] ((i:I)→M i)) (σ : Fin n ≃ JointIndex J)
    (T : Module.End ℂ (Fin n→ℂ)) (u : I→ℂ)
    (hT : ∀ i w,e (T w) i=shiftedBlock N u i (e w i)) (q : ℕ) (hp : 0<p)
    (mom : (Fin s→Fin (s*D+1))→ℂ) (hmom : ∀ π a,mom (indexPerm π a)=mom a)
    (hz : primaryHigh J ((q:ℂ)/(p:ℂ)) u T mom hmom=0)
    (coords : Fin s→Fin n) :
    diagonalCoefficient (primarySeriesCoeff J ((q:ℂ)/(p:ℂ)) u)
      (u ∘ labelGroup J σ) mom coords=0 := by
  have hU : universalHigh p q T mom hmom=0 := by
    rw [universalHigh,operatorCoeff_eq_primary J N BJ e T u hT q hp]
    exact hz
  have hJ := universalHigh_zero_conjugate p q T (finJordan J σ u).mulVecLin
    (ambientCoords J N BJ e σ) (ambientCoords_intertwines J N BJ e σ T u hT)
    mom hmom hU
  have hS := universalHigh_semisimple_zero J σ q u mom hmom hJ
  rw [universalHigh,operatorCoeff_diagonal p q hp,scalarSeriesH_group J σ] at hS
  let v : symmetricSubspace ℂ n s := ⟨symmetrizedBasis coords,symmetrizedBasis_mem coords⟩
  have hv : v≠0 := by
    intro h
    exact symmetrizedBasis_ne_zero coords (congrArg Subtype.val h)
  have he := LinearMap.congr_fun hS v
  change symmetricHigh _ mom hmom
    ⟨symmetrizedBasis coords,symmetrizedBasis_mem coords⟩=0 at he
  rw [symmetricHigh_diagonal_symmetrized] at he
  exact (smul_eq_zero.mp he).resolve_right hv

/-- Full primary high test with actual diagonal polynomial, grouped
radial restriction, affine collision path, semisimple initial zero
and actual generalized binomial root. Remaining local assumptions
are the original regular radial solution, pair symmetry, scalar
translation invariance, and the literal integer Morris formula. -/
theorem full_primary_highCollision_zero_iff
    (e : (Fin n→ℂ) ≃ₗ[ℂ] ((i:I)→M i))
    (T : Module.End ℂ (Fin n→ℂ))
    (u : I → ℂ) (hu : Function.Injective u)
    (m r q : ℕ) (hp : 0<p) (hq : 0<q) (hc : p.Coprime q)
    (hr : 2≤r) (hrp : r<p)
    (hT : ∀ i w, e (T w) i = shiftedBlock N u i (e w i))
    (total : ∑ i, (J.rows i).sum = m*p+r)
    (hsize : ∀ i, 0<(J.rows i).sum)
    (hsmall : ActualSmall J M N m q)
    (mom : (Fin (p-r+1) → Fin ((p-r+1)*((m+1)*q)+1)) → ℂ)
    (hmom : ∀ π a, mom (indexPerm π a) = mom a)
    (hnorm : mom (constantIndex (p-r+1) ((m+1)*q) (by omega : 0<p-r+1)) = 1)
    (hTranslate : ∀ z : ℂ, primaryHigh J ((q:ℂ)/(p:ℂ)) (fun i=>u i-z)
      (T-z•1) mom hmom = primaryHigh J ((q:ℂ)/(p:ℂ)) u T mom hmom)
    (radT : Fin n → Fin n → (Fin (p-r+1) → Fin n) → (Fin (p-r+1) → Fin n) → ℂ)
    (hRadT : ∀ i j a b, radT i j a b = radT j i a b)
    (rad : RadialSolution ((q:ℂ)/(p:ℂ)) radT (actualDiagonalPoly ((q:ℂ)/(p:ℂ)) mom))
    (hMorris : ∀ A : ℕ, (m+1)*q ≤ A →
      (psiPoly (p-r+1) ((m+1)*q) mom).eval (A : ℂ) =
      (-1 : ℂ)^((p-r+1)*((m+1)*q)) * ∏ j ∈ Finset.range (p-r+1),
        risingF (1+(A:ℂ)-((m+1)*q:ℕ)+(j:ℂ)*(q:ℂ)/(p:ℂ)) ((m+1)*q) /
          risingF (1+(j:ℂ)*(q:ℂ)/(p:ℂ)) ((m+1)*q)) :
    primaryHigh J ((q:ℂ)/(p:ℂ)) u T mom hmom = 0 ↔ ActualHigh J M N r q := by
  let σ := jointFinEquiv J N BJ e
  let C := actualCollisionReadouts J σ q m r u hu hsize mom radT hRadT rad
  apply full_primary_highSeries_zero_iff J N BJ e T u hu m r q hp hq hc hr hrp hT
    total hsize hsmall mom hmom hnorm hTranslate C _ hMorris
  intro hz b coords
  change ((actualCollisionReadouts J σ q m r u hu hsize mom radT hRadT rad).path b coords).eval 0=0
  rw [actualCollisionReadouts_initial]
  exact primaryHigh_semisimple_readout_zero J N BJ e σ T u hT q hp mom hmom hz coords

end HighTest

section Translation
open AVCheck.ActualUniversalHigh AVCheck.ActualRestriction
variable {n s D p : ℕ}

/-- The simultaneous translation direction has no radial pole at all:
all ordered pair terms are internal to the single group and cancel. -/
theorem radial_total_derivative_zero
    (c : ℂ) (T : Fin n→Fin n→(Fin s→Fin n)→(Fin s→Fin n)→ℂ)
    (f : (Fin s→Fin n)→MP (Fin n))
    (hT : ∀ i j a b,T i j a b=T j i a b)
    (rad : RadialSolution c T f) (e : Fin s→Fin n) :
    (∑ i, MvPolynomial.pderiv i (f e))=0 := by
  have H := grouped_radial_polynomial c T f hT rad (fun _=>()) (fun _=>1) e
  simpa [crossDenom,crossPairs,groupContractPoly] using H

/-- A polynomial radial solution is scalar-translation invariant
without any highest-weight uniqueness assumption. -/
theorem radial_translation (c : ℂ)
    (T : Fin n→Fin n→(Fin s→Fin n)→(Fin s→Fin n)→ℂ)
    (f : (Fin s→Fin n)→MP (Fin n))
    (hT : ∀ i j a b,T i j a b=T j i a b)
    (rad : RadialSolution c T f) (x : Fin n→ℂ) (z : ℂ) (e : Fin s→Fin n) :
    MvPolynomial.eval (fun i=>x i+z) (f e)=MvPolynomial.eval x (f e) := by
  let y : Fin n→ℂ := fun i=>x i+z
  have hd : (affineHom x y (f e)).derivative=0 := by
    rw [derivative_affineHom]
    have H : ∀ i, y i-x i=z := by intro i; simp [y]
    simp_rw [H,←Finset.mul_sum,radial_total_derivative_zero c T f hT rad e,mul_zero,map_zero]
  have hC := Polynomial.eq_C_of_derivative_eq_zero hd
  have he := congrArg (Polynomial.eval 1) hC
  have hz := congrArg (Polynomial.eval 0) hC
  simp only [Polynomial.eval_C] at he hz
  rw [← hz] at he
  simpa [eval_affineHom,y] using he

theorem universalHigh_diagonal_translation (p q : ℕ) (hp : 0<p)
    (mom : (Fin s→Fin (s*D+1))→ℂ) (hmom : ∀ π a,mom (indexPerm π a)=mom a)
    (radT : Fin n→Fin n→(Fin s→Fin n)→(Fin s→Fin n)→ℂ)
    (hRadT : ∀ i j a b,radT i j a b=radT j i a b)
    (rad : RadialSolution ((q:ℂ)/(p:ℂ)) radT (actualDiagonalPoly ((q:ℂ)/(p:ℂ)) mom))
    (x : Fin n→ℂ) (z : ℂ) :
    universalHigh p q (diagonalEnd (fun i=>x i+z)) mom hmom=
      universalHigh p q (diagonalEnd x) mom hmom := by
  have hd (coords : Fin s→Fin n) :
      diagonalCoefficient (operatorCoeff p q (diagonalEnd (fun i=>x i+z))) (fun i=>x i+z) mom coords =
      diagonalCoefficient (operatorCoeff p q (diagonalEnd x)) x mom coords := by
    rw [operatorCoeff_diagonal p q hp,operatorCoeff_diagonal p q hp,
      ←eval_actualDiagonalPoly,←eval_actualDiagonalPoly]
    exact radial_translation _ radT _ hRadT rad x z coords
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change highOperator (B (operatorCoeff p q (diagonalEnd _)) (diagonalEnd _)) mom v.val =
    highOperator (B (operatorCoeff p q (diagonalEnd _)) (diagonalEnd _)) mom v.val
  conv_lhs => rw [elementaryTensor_expansion v.val]
  conv_rhs => rw [elementaryTensor_expansion v.val]
  simp only [map_sum,map_smul,highOperator_elementary_diagonal,hd]

theorem diagonalEnd_translate (x : Fin n→ℂ) (z : ℂ) :
    diagonalEnd (fun i=>x i+z) = diagonalEnd x + z • 1 := by
  apply LinearMap.ext
  intro v
  funext i
  simp [diagonalEnd,add_mul,smul_eq_mul]

def matrixLinearEquiv (g gi : Matrix (Fin n) (Fin n) ℂ)
    (hg : g*gi=1) (hgi : gi*g=1) :
    (Fin n→ℂ) ≃ₗ[ℂ] (Fin n→ℂ) :=
  LinearEquiv.ofLinear g.mulVecLin gi.mulVecLin
    (by rw [←Matrix.mulVecLin_mul,hg,Matrix.mulVecLin_one])
    (by rw [←Matrix.mulVecLin_mul,hgi,Matrix.mulVecLin_one])

theorem matrixLinearEquiv_conj (g gi : Matrix (Fin n) (Fin n) ℂ)
    (hg : g*gi=1) (hgi : gi*g=1) (A : Matrix (Fin n) (Fin n) ℂ) :
    (matrixLinearEquiv g gi hg hgi).conjRingEquiv A.mulVecLin =
      (g*A*gi).mulVecLin := by
  rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_mul]
  rfl

theorem universalHigh_conj_eq (p q : ℕ)
    (T : Module.End ℂ (Fin n→ℂ)) (e : (Fin n→ℂ) ≃ₗ[ℂ] (Fin n→ℂ))
    (mom : (Fin s→Fin (s*D+1))→ℂ) (hmom : ∀ π a,mom (indexPerm π a)=mom a) :
    universalHigh p q (e.conjRingEquiv T) mom hmom=
      (symmetricChange e).conjRingEquiv (universalHigh p q T mom hmom) := by
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := (symmetricChange e).surjective v
  change _ = (symmetricChange e) ((universalHigh p q T mom hmom)
    ((symmetricChange e).symm ((symmetricChange e) w)))
  rw [LinearEquiv.symm_apply_apply]
  exact universalHigh_conj p q T e mom hmom w

theorem universalHigh_translation_regular (p q : ℕ) (hp : 0<p) (hn : 0<n)
    (mom : (Fin s→Fin (s*D+1))→ℂ) (hmom : ∀ π a,mom (indexPerm π a)=mom a)
    (radT : Fin n→Fin n→(Fin s→Fin n)→(Fin s→Fin n)→ℂ)
    (hRadT : ∀ i j a b,radT i j a b=radT j i a b)
    (rad : RadialSolution ((q:ℂ)/(p:ℂ)) radT (actualDiagonalPoly ((q:ℂ)/(p:ℂ)) mom))
    (A : Matrix (Fin n) (Fin n) ℂ)
    (ha : (Polynomial.aeval A A.charpoly.derivative).det ≠ 0) (z : ℂ) :
    universalHigh p q (A.mulVecLin+z•1) mom hmom=universalHigh p q A.mulVecLin mom hmom := by
  obtain ⟨d,g,gi,hd,hg,hgi,hA⟩ := diagonalize_regular n hn A ha
  let e := matrixLinearEquiv g gi hg hgi
  have he : e.conjRingEquiv (diagonalEnd d)=A.mulVecLin := by
    rw [←diagonal_mulVecLin_eq,matrixLinearEquiv_conj]
    rw [←hA]
  rw [←he]
  have hz : e.conjRingEquiv (diagonalEnd d+z•1) =
      e.conjRingEquiv (diagonalEnd d)+z•1 := by
    rw [map_add]
    congr 1
    apply LinearMap.ext
    intro w
    change e ((z • (1 : Module.End ℂ (Fin n→ℂ))) (e.symm w)) = _
    simp
  rw [←hz,universalHigh_conj_eq,universalHigh_conj_eq,
    ←diagonalEnd_translate,universalHigh_diagonal_translation p q hp mom hmom radT hRadT rad]

def shiftPolynomial (z : ℂ) : MP (Fin n×Fin n)→+*MP (Fin n×Fin n) :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun ij=>MvPolynomial.X ij+
    MvPolynomial.C (if ij.1=ij.2 then z else 0))

theorem eval_shiftPolynomial (z : ℂ) (x : Fin n×Fin n→ℂ) (P : MP (Fin n×Fin n)) :
    MvPolynomial.eval x (shiftPolynomial z P)=
      MvPolynomial.eval (fun ij=>x ij+(if ij.1=ij.2 then z else 0)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [shiftPolynomial]
  | add P Q hP hQ => simp only [map_add,hP,hQ]
  | mul_X P a hP =>
    rw [map_mul,map_mul,hP,map_mul]
    simp [shiftPolynomial]

theorem toMatrix_scalar_shift (T : Module.End ℂ (Fin n→ℂ)) (z : ℂ) :
    LinearMap.toMatrix' (T+z•1)=LinearMap.toMatrix' T+z•1 := by
  change LinearMap.toMatrixAlgEquiv' (T+z•1)=LinearMap.toMatrixAlgEquiv' T+z•1
  simp

theorem matrixCoords_scalar_shift (T : Module.End ℂ (Fin n→ℂ)) (z : ℂ) :
    (fun ij : Fin n×Fin n=>(LinearMap.toMatrix' (T+z•1)) ij.1 ij.2) =
      fun ij=>(LinearMap.toMatrix' T) ij.1 ij.2+(if ij.1=ij.2 then z else 0) := by
  funext ij
  rw [toMatrix_scalar_shift]
  simp [Matrix.add_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,mul_ite]

/-- Translation invariance of the actual universal high symbol on
all operators, deduced from the original radial equation and
regular semisimple polynomial density. -/
theorem universalHigh_translation (p q : ℕ) (hp : 0<p) (hn : 0<n)
    (mom : (Fin s→Fin (s*D+1))→ℂ) (hmom : ∀ π a,mom (indexPerm π a)=mom a)
    (radT : Fin n→Fin n→(Fin s→Fin n)→(Fin s→Fin n)→ℂ)
    (hRadT : ∀ i j a b,radT i j a b=radT j i a b)
    (rad : RadialSolution ((q:ℂ)/(p:ℂ)) radT (actualDiagonalPoly ((q:ℂ)/(p:ℂ)) mom))
    (T : Module.End ℂ (Fin n→ℂ)) (z : ℂ) :
    universalHigh p q (T+z•1) mom hmom=universalHigh p q T mom hmom := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply (tensorCoordinates (K:=ℂ)).injective
  funext row
  simp only [tensorCoordinates_apply]
  let P := universalTensorReadout p q mom v.val row
  have hpz : shiftPolynomial z P-P=0 := by
    apply polynomial_zero_of_principal_open _ (regularPolynomial n) (regularPolynomial_ne_zero n)
    intro x hx
    let A := coordsMatrix n x
    have hac : matrixCoords n A=x := matrixCoords_coordsMatrix n x
    have ha : (Polynomial.aeval A A.charpoly.derivative).det ≠ 0 := by
      have H := eval_regularPolynomial n A
      rw [hac] at H
      exact H ▸ hx
    have H := universalHigh_translation_regular p q hp hn mom hmom radT hRadT rad A ha z
    have H' := congrArg (fun w : symmetricSubspace ℂ n s=>tensorCoord row w.val)
      (LinearMap.congr_fun H v)
    change tensorCoord row (highOperator (B (operatorCoeff p q (A.mulVecLin+z•1))
      (A.mulVecLin+z•1)) mom v.val)=
      tensorCoord row (highOperator (B (operatorCoeff p q A.mulVecLin) A.mulVecLin) mom v.val) at H'
    rw [←eval_universalTensorReadout,←eval_universalTensorReadout,matrixCoords_scalar_shift,
      toMatrix_mulVecLin] at H'
    change MvPolynomial.eval (fun ij=>matrixCoords n A ij+
      (if ij.1=ij.2 then z else 0)) P = MvPolynomial.eval (matrixCoords n A) P at H'
    rw [hac] at H'
    rw [map_sub,eval_shiftPolynomial,H',sub_self]
  have he := congrArg (MvPolynomial.eval (fun ij : Fin n×Fin n=>(LinearMap.toMatrix' T) ij.1 ij.2)) hpz
  rw [map_sub,map_zero,sub_eq_zero,eval_shiftPolynomial,←matrixCoords_scalar_shift] at he
  simpa only [P,eval_universalTensorReadout] using he

end Translation

section ActualOccupancy
variable {n s D : ℕ}

def occurrenceCount (coords : Fin s→Fin n) (i : Fin n) : ℕ :=
  (univ.filter (fun a=>coords a=i)).card

/-- A changed monomial with one unit of i replaced by j.  If the
source is empty the corresponding coefficient is zero. -/
def changedCoord (coords : Fin s→Fin n) (i j : Fin n) : Fin s→Fin n :=
  if h : ∃ a, coords a=i then Function.update coords (Classical.choose h) j else coords

def occupancyPairMatrix (i j : Fin n) (coords col : Fin s→Fin n) : ℂ :=
  (occurrenceCount coords i:ℂ)*(1+(occurrenceCount coords j:ℂ))*
    ((if coords=col then 1 else 0)-(if changedCoord coords i j=col then 1 else 0)) +
  (occurrenceCount coords j:ℂ)*(1+(occurrenceCount coords i:ℂ))*
    ((if coords=col then 1 else 0)-(if changedCoord coords j i=col then 1 else 0))

theorem occupancyPairMatrix_symm (i j : Fin n) (coords col : Fin s→Fin n) :
    occupancyPairMatrix i j coords col=occupancyPairMatrix j i coords col := by
  simp only [occupancyPairMatrix]
  exact add_comm _ _

/-- The occupancy matrix acting on polynomial coordinates is exactly the
two replacement terms in the paper, including empty-source cases. -/
theorem occupancyPair_eval (c : ℂ)
    (f : (Fin s→Fin n)→MP (Fin n)) (x : Fin n→ℂ)
    (i j : Fin n) (coords : Fin s→Fin n) :
    MvPolynomial.eval x (radialNumerator c occupancyPairMatrix f i j coords) =
      c * ((occurrenceCount coords i:ℂ)*(1+(occurrenceCount coords j:ℂ))*
        (MvPolynomial.eval x (f coords)-MvPolynomial.eval x (f (changedCoord coords i j)))+
      (occurrenceCount coords j:ℂ)*(1+(occurrenceCount coords i:ℂ))*
        (MvPolynomial.eval x (f coords)-MvPolynomial.eval x (f (changedCoord coords j i)))) := by
  let a : ℂ := (occurrenceCount coords i:ℂ)*(1+(occurrenceCount coords j:ℂ))
  let b : ℂ := (occurrenceCount coords j:ℂ)*(1+(occurrenceCount coords i:ℂ))
  let F := fun k => MvPolynomial.eval x (f k)
  simp only [radialNumerator,map_sum,map_mul,MvPolynomial.eval_C,occupancyPairMatrix]
  change (∑ k, c*(a*((if coords=k then 1 else 0)-(if changedCoord coords i j=k then 1 else 0))+
    b*((if coords=k then 1 else 0)-(if changedCoord coords j i=k then 1 else 0)))*F k) = _
  have H (l : Fin s→Fin n) : (∑ k, (if l=k then (1:ℂ) else 0)*F k)=F l := by
    simp [ite_mul]
  calc
    _ = ∑ k, ((c*a)*((if coords=k then 1 else 0)*F k) -
      (c*a)*((if changedCoord coords i j=k then 1 else 0)*F k) +
      (c*b)*((if coords=k then 1 else 0)*F k) -
      (c*b)*((if changedCoord coords j i=k then 1 else 0)*F k)) := by
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,H,a,b,F]
      ring

/-- The exact regular diagonal radial solution from §4, expressed
with literal occupancy changes in ordered tensor coordinates. -/
def ActualOccupancyRadial (c : ℂ) (mom : (Fin s→Fin (s*D+1))→ℂ) : Prop :=
  ∀ x : Fin n→ℂ, Function.Injective x → ∀ i coords,
    MvPolynomial.eval x (MvPolynomial.pderiv i (actualDiagonalPoly c mom coords)) =
      ∑ j ∈ univ.erase i, c *
      ((occurrenceCount coords i:ℂ)*(1+(occurrenceCount coords j:ℂ))*
        (MvPolynomial.eval x (actualDiagonalPoly c mom coords)-
          MvPolynomial.eval x (actualDiagonalPoly c mom (changedCoord coords i j)))+
      (occurrenceCount coords j:ℂ)*(1+(occurrenceCount coords i:ℂ))*
        (MvPolynomial.eval x (actualDiagonalPoly c mom coords)-
          MvPolynomial.eval x (actualDiagonalPoly c mom (changedCoord coords j i))))/(x i-x j)

theorem actualOccupancyRadial_solution (c : ℂ) (mom : (Fin s→Fin (s*D+1))→ℂ)
    (rad : ActualOccupancyRadial (n:=n) c mom) :
    RadialSolution c (occupancyPairMatrix (n:=n)) (actualDiagonalPoly c mom) := by
  intro x hx i coords
  rw [rad x hx i coords]
  simp_rw [occupancyPair_eval c]
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),sub_self,div_zero,add_zero]

end ActualOccupancy

section HighTestFinal
open AVCheck.ActualUniversalHigh AVCheck.CommonLocus AVCheck.ActualPrimaryLocus
variable {n s D p : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
variable (J : PrimaryData I p)
variable {M : I → Type*} [∀ i,AddCommGroup (M i)] [∀ i,Module ℂ (M i)]
variable (N : ∀ i,Module.End ℂ (M i)) (BJ : JordanIdentifications J M N)
variable [∀ i,FiniteDimensional ℂ (M i)]
include BJ

theorem primaryHigh_translation_radial
    (e : (Fin n→ℂ) ≃ₗ[ℂ] ((i:I)→M i))
    (T : Module.End ℂ (Fin n→ℂ)) (u : I→ℂ)
    (hT : ∀ i w,e (T w) i=shiftedBlock N u i (e w i)) (q : ℕ) (hp : 0<p) (hn : 0<n)
    (mom : (Fin s→Fin (s*D+1))→ℂ) (hmom : ∀ π a,mom (indexPerm π a)=mom a)
    (rad : ActualOccupancyRadial (n:=n) ((q:ℂ)/(p:ℂ)) mom) :
    ∀ z : ℂ, primaryHigh J ((q:ℂ)/(p:ℂ)) (fun i=>u i-z) (T-z•1) mom hmom =
      primaryHigh J ((q:ℂ)/(p:ℂ)) u T mom hmom := by
  intro z
  have hshift : ∀ i w,e ((T-z•1) w) i=shiftedBlock N (fun i=>u i-z) i (e w i) := by
    intro i w
    simp only [LinearMap.sub_apply,map_sub,LinearMap.smul_apply,Module.End.one_apply,
      map_smul,Pi.sub_apply,Pi.smul_apply,hT,shiftedBlock,LinearMap.add_apply,sub_smul]
    rw [add_sub_assoc]
  have h := universalHigh_translation p q hp hn mom hmom occupancyPairMatrix
    occupancyPairMatrix_symm (actualOccupancyRadial_solution _ mom rad) T (-z)
  have hs : T+(-z)•(1 : Module.End ℂ (Fin n→ℂ))=T-z•1 := by
    apply LinearMap.ext
    intro w
    funext i
    simp [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,sub_eq_add_neg]
  rw [hs] at h
  rw [universalHigh,universalHigh,operatorCoeff_eq_primary J N BJ e (T-z•1) _ hshift q hp,
    operatorCoeff_eq_primary J N BJ e T u hT q hp] at h
  exact h

/-- Complete internal high-locus calculation. The only remaining
analytic inputs are the explicit regular radial identity for the
actual diagonal polynomial and the integer-parameter Morris formula.
No arbitrary path, initial-zero, pair-symmetry, or translation
assumption remains. -/
theorem full_primary_highOccupancy_zero_iff
    (e : (Fin n→ℂ) ≃ₗ[ℂ] ((i:I)→M i))
    (T : Module.End ℂ (Fin n→ℂ))
    (u : I → ℂ) (hu : Function.Injective u)
    (m r q : ℕ) (hp : 0<p) (hq : 0<q) (hc : p.Coprime q)
    (hr : 2≤r) (hrp : r<p)
    (hT : ∀ i w, e (T w) i = shiftedBlock N u i (e w i))
    (total : ∑ i, (J.rows i).sum = m*p+r)
    (hsize : ∀ i, 0<(J.rows i).sum)
    (hsmall : ActualSmall J M N m q)
    (mom : (Fin (p-r+1) → Fin ((p-r+1)*((m+1)*q)+1)) → ℂ)
    (hmom : ∀ π a, mom (indexPerm π a) = mom a)
    (hnorm : mom (constantIndex (p-r+1) ((m+1)*q) (by omega : 0<p-r+1)) = 1)
    (rad : ActualOccupancyRadial (n:=n) ((q:ℂ)/(p:ℂ)) mom)
    (hMorris : ∀ A : ℕ, (m+1)*q ≤ A →
      (psiPoly (p-r+1) ((m+1)*q) mom).eval (A : ℂ) =
      (-1 : ℂ)^((p-r+1)*((m+1)*q)) * ∏ j ∈ Finset.range (p-r+1),
        risingF (1+(A:ℂ)-((m+1)*q:ℕ)+(j:ℂ)*(q:ℂ)/(p:ℂ)) ((m+1)*q) /
          risingF (1+(j:ℂ)*(q:ℂ)/(p:ℂ)) ((m+1)*q)) :
    primaryHigh J ((q:ℂ)/(p:ℂ)) u T mom hmom = 0 ↔ ActualHigh J M N r q := by
  have hcard := Fintype.card_congr (jointFinEquiv J N BJ e)
  rw [Fintype.card_fin,Fintype.card_sigma] at hcard
  simp_rw [jointIndex_card_inner J,total] at hcard
  have hn : 0<n := by omega
  exact full_primary_highCollision_zero_iff J N BJ e T u hu m r q hp hq hc hr hrp hT
    total hsize hsmall mom hmom hnorm
    (primaryHigh_translation_radial J N BJ e T u hT q hp hn mom hmom rad)
    occupancyPairMatrix occupancyPairMatrix_symm (actualOccupancyRadial_solution _ mom rad) hMorris

end HighTestFinal








end
end AVCheck.ActualHighCollision
