import AVCheck.ActualHighSeries
import Mathlib.LinearAlgebra.Matrix.MvPolynomial

/-! A genuine characteristic fractional root over the universal matrix
coefficient ring. It is constructed coefficient by coefficient and
evaluates to the ordinary primary-eigenvalue series. This removes the
need to assume polynomial dependence on eigenvalues or on entries. -/

namespace AVCheck.ActualUniversalHigh
noncomputable section
open scoped BigOperators Matrix
open Polynomial AVCheck.ActualHighPrimary AVCheck.ActualHighSeries AVCheck.High
variable {R : Type*} [CommRing R] [Algebra ℂ R]

theorem polynomial_coeff_mul_congr {a b c d : R[X]} {k : ℕ}
    (hab : ∀ j≤k, a.coeff j=b.coeff j)
    (hcd : ∀ j≤k, c.coeff j=d.coeff j) :
    (a*c).coeff k=(b*d).coeff k := by
  rw [Polynomial.coeff_mul,Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have he := Finset.mem_antidiagonal.mp hij
  rw [hab _ (by omega),hcd _ (by omega)]

theorem polynomial_coeff_pow_congr {a b : R[X]} {k : ℕ}
    (hab : ∀ j≤k,a.coeff j=b.coeff j) (p : ℕ) :
    (a^p).coeff k=(b^p).coeff k := by
  induction p generalizing k with
  | zero => simp
  | succ p ih =>
    rw [pow_succ,pow_succ]
    exact polynomial_coeff_mul_congr (fun j hj=>ih (fun l hl=>hab l (le_trans hl hj))) hab

theorem coeff_mul_diff_at {f g t : R[X]} {n : ℕ}
    (h : ∀ k<n, f.coeff k=g.coeff k) :
    (f*t).coeff n=(g*t).coeff n+(f.coeff n-g.coeff n)*t.coeff 0 := by
  rw [Polynomial.coeff_mul,Polynomial.coeff_mul]
  have hsub : (∑ x ∈ Finset.antidiagonal n, f.coeff x.1*t.coeff x.2) -
      (∑ x ∈ Finset.antidiagonal n, g.coeff x.1*t.coeff x.2) =
      (f.coeff n-g.coeff n)*t.coeff 0 := by
    rw [←Finset.sum_sub_distrib,Finset.sum_eq_single (n,0)]
    · simp [sub_mul]
    · intro b hb hn
      have he := Finset.mem_antidiagonal.mp hb
      have hk : b.1<n := by
        by_contra! h'
        apply hn
        exact Prod.ext (by omega) (by omega)
      rw [h _ hk,sub_self]
    · intro hn
      exact False.elim (hn (Finset.mem_antidiagonal.mpr (by simp)))
  linear_combination hsub

theorem monomial_change_coeff_lt (A : R[X]) (n : ℕ) (a : R) (k : ℕ) (hk : k<n) :
    (A+monomial n a).coeff k=A.coeff k := by
  rw [Polynomial.coeff_add,Polynomial.coeff_monomial,if_neg (by omega),add_zero]

theorem monomial_change_coeff_pow_lt (A : R[X]) (n : ℕ) (a : R) (k : ℕ)
    (hk : k<n) (p : ℕ) : ((A+monomial n a)^p).coeff k=(A^p).coeff k :=
  polynomial_coeff_pow_congr (fun j hj=>monomial_change_coeff_lt A n a j (by omega)) p

theorem monomial_change_coeff_pow (A : R[X]) (n : ℕ) (hn : 0<n) (a : R)
    (hconst : A.coeff 0=1) (p : ℕ) :
    ((A+monomial n a)^p).coeff n=(A^p).coeff n+(p:R)*a := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ,mul_add,Polynomial.coeff_add,pow_succ]
    rw [coeff_mul_diff_at (t:=A) (fun k hk=>monomial_change_coeff_pow_lt A n a k hk p),
      ih,hconst]
    have hh : (((A+monomial n a)^p)*monomial n a).coeff n=a := by
      have h := Polynomial.coeff_mul_monomial ((A+monomial n a)^p) n 0 a
      rw [zero_add] at h
      rw [h,Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_pow,Polynomial.eval_add,
        Polynomial.eval_monomial,←Polynomial.coeff_zero_eq_eval_zero,hconst,zero_pow hn.ne',mul_zero,add_zero,one_pow,one_mul]
    rw [hh,Nat.cast_succ]
    ring

/-- At step n the exact root coefficients through degree n have
already been determined. Since p is an invertible complex scalar,
the next coefficient is obtained by one triangular correction. -/
def rootApprox (p : ℕ) (Q : R[X]) : ℕ → R[X]
  | 0 => 1
  | n+1 =>
    rootApprox p Q n +
      monomial (n+1) ((algebraMap ℂ R ((p:ℂ)⁻¹))*
        (Q.coeff (n+1)-((rootApprox p Q n)^p).coeff (n+1)))

theorem rootApprox_const (p : ℕ) (Q : R[X]) (n : ℕ) :
    (rootApprox p Q n).coeff 0=1 := by
  induction n with
  | zero => simp [rootApprox]
  | succ n ih =>
    rw [rootApprox,monomial_change_coeff_lt _ _ _ _ (by omega),ih]

theorem rootApprox_step_coeff (p : ℕ) (Q : R[X]) (n k : ℕ) (hk : k≤n) :
    (rootApprox p Q (n+1)).coeff k=(rootApprox p Q n).coeff k := by
  rw [rootApprox,monomial_change_coeff_lt _ _ _ _ (by omega)]

theorem rootApprox_stable (p : ℕ) (Q : R[X]) (n N k : ℕ)
    (hk : k≤n) (hn : n≤N) :
    (rootApprox p Q N).coeff k=(rootApprox p Q n).coeff k := by
  induction N with
  | zero =>
    have he : n=0 := by omega
    rw [he]
  | succ N ih =>
    by_cases h : n=N+1
    · rw [h]
    · rw [rootApprox_step_coeff _ _ _ _ (by omega),ih (by omega)]

theorem rootApprox_power_coeff (p : ℕ) (hp : 0<p) (Q : R[X]) (hQ : Q.coeff 0=1)
    (n : ℕ) : ∀ k≤n, ((rootApprox p Q n)^p).coeff k=Q.coeff k := by
  induction n with
  | zero =>
    intro k hk
    have : k=0 := by omega
    subst k
    simp [rootApprox,hQ]
  | succ n ih =>
    intro k hk
    by_cases h : k≤n
    · rw [polynomial_coeff_pow_congr (fun j hj=>rootApprox_step_coeff p Q n j (le_trans hj h)) p]
      exact ih _ h
    · have he : k=n+1 := by omega
      subst k
      rw [rootApprox,monomial_change_coeff_pow _ _ (by omega) _ (rootApprox_const _ _ _)]
      have hpK : (p:ℂ)≠0 := Nat.cast_ne_zero.mpr hp.ne'
      have hpR : (p:R)*algebraMap ℂ R ((p:ℂ)⁻¹)=1 := by
        rw [← map_natCast (algebraMap ℂ R),←map_mul,mul_inv_cancel₀ hpK,map_one]
      rw [←mul_assoc,hpR,one_mul]
      ring

def normalizedRoot (p : ℕ) (Q : R[X]) : PowerSeries R :=
  PowerSeries.mk fun k => (rootApprox p Q k).coeff k

theorem normalizedRoot_coeff (p : ℕ) (Q : R[X]) (k : ℕ) :
    PowerSeries.coeff R k (normalizedRoot p Q)=(rootApprox p Q k).coeff k := by
  simp [normalizedRoot,PowerSeries.coeff_mk]

theorem normalizedRoot_constant (p : ℕ) (Q : R[X]) :
    PowerSeries.constantCoeff R (normalizedRoot p Q)=1 := by
  rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,normalizedRoot_coeff,rootApprox_const]

theorem series_coeff_pow_congr {a b : PowerSeries R} {k : ℕ}
    (hab : ∀ j≤k,PowerSeries.coeff R j a=PowerSeries.coeff R j b) (p : ℕ) :
    PowerSeries.coeff R k (a^p)=PowerSeries.coeff R k (b^p) := by
  induction p generalizing k with
  | zero => simp
  | succ p ih =>
    rw [pow_succ,pow_succ,PowerSeries.coeff_mul,PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    have he := Finset.mem_antidiagonal.mp hij
    rw [ih (fun j hj=>hab j (by omega)),hab _ (by omega)]

theorem normalizedRoot_power (p : ℕ) (hp : 0<p) (Q : R[X]) (hQ : Q.coeff 0=1) :
    normalizedRoot p Q ^p=(Q:PowerSeries R) := by
  apply PowerSeries.ext
  intro k
  have h : ∀ j≤k,PowerSeries.coeff R j (normalizedRoot p Q)=
      PowerSeries.coeff R j (rootApprox p Q k : PowerSeries R) := by
    intro j hj
    rw [normalizedRoot_coeff,Polynomial.coeff_coe,rootApprox_stable p Q j k j le_rfl hj]
  rw [series_coeff_pow_congr h p,←Polynomial.coe_pow,Polynomial.coeff_coe,Polynomial.coeff_coe]
  exact rootApprox_power_coeff p hp Q hQ k k le_rfl

section Map
variable {S : Type*} [CommRing S] [Algebra ℂ S]
theorem rootApprox_map (f : R →ₐ[ℂ] S) (p : ℕ) (Q : R[X]) (n : ℕ) :
    (rootApprox p Q n).map f.toRingHom=rootApprox p (Q.map f.toRingHom) n := by
  induction n with
  | zero => simp [rootApprox]
  | succ n ih =>
    simp only [rootApprox,Polynomial.map_add,Polynomial.map_monomial,map_mul,map_sub,ih,
      Polynomial.coeff_map,←Polynomial.map_pow]
    have he : f.toRingHom ((algebraMap ℂ R) ((p:ℂ)⁻¹))=algebraMap ℂ S ((p:ℂ)⁻¹) := AlgHom.commutes f _
    rw [he]
    have hh := congrArg (fun P : S[X] => (P^p).coeff (n+1)) ih
    change ((rootApprox p Q n).map f.toRingHom ^ p).coeff (n+1)=_ at hh
    rw [←Polynomial.map_pow,Polynomial.coeff_map] at hh
    rw [hh]

theorem normalizedRoot_map (f : R →ₐ[ℂ] S) (p : ℕ) (Q : R[X]) :
    PowerSeries.map f.toRingHom (normalizedRoot p Q)=normalizedRoot p (Q.map f.toRingHom) := by
  apply PowerSeries.ext
  intro k
  rw [PowerSeries.coeff_map,normalizedRoot_coeff,normalizedRoot_coeff,←rootApprox_map f p Q k,Polynomial.coeff_map]
end Map


section MatrixRoot
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem charpolyRev_map {S : Type*} [CommRing S] (f : R →+* S) (A : Matrix ι ι R) :
    (A.charpolyRev).map f=(A.map f).charpolyRev := by
  unfold Matrix.charpolyRev
  rw [←Polynomial.coe_mapRingHom,RingHom.map_det]
  congr 1
  ext i j
  by_cases he : i=j <;> simp [Matrix.one_apply,he,Matrix.smul_apply,smul_eq_mul]

/-- A normalized characteristic root built on the actual matrix,
with no chosen eigenvalues. -/
def matrixSeries (p q : ℕ) (A : Matrix ι ι R) : PowerSeries R :=
  normalizedRoot p (A.charpolyRev^q)

def matrixCoeff (p q : ℕ) (A : Matrix ι ι R) (j : ℕ) : R :=
  PowerSeries.coeff R j (matrixSeries p q A)

theorem matrixSeries_const (p q : ℕ) (A : Matrix ι ι R) :
    PowerSeries.constantCoeff R (matrixSeries p q A)=1 :=
  normalizedRoot_constant _ _

theorem matrixSeries_power (p q : ℕ) (hp : 0<p) (A : Matrix ι ι R) :
    matrixSeries p q A^p=(A.charpolyRev:PowerSeries R)^q := by
  rw [matrixSeries,normalizedRoot_power p hp]
  · exact Polynomial.coe_pow _
  · simp [Polynomial.coeff_zero_eq_eval_zero]

theorem matrixSeries_map {S : Type*} [CommRing S] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (p q : ℕ) (A : Matrix ι ι R) :
    PowerSeries.map f.toRingHom (matrixSeries p q A)=matrixSeries p q (A.map f) := by
  rw [matrixSeries,normalizedRoot_map,Polynomial.map_pow,charpolyRev_map]
  rfl

theorem matrixCoeff_map {S : Type*} [CommRing S] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (p q : ℕ) (A : Matrix ι ι R) (j : ℕ) :
    f (matrixCoeff p q A j)=matrixCoeff p q (A.map f) j := by
  change f.toRingHom (PowerSeries.coeff R j (matrixSeries p q A))=_
  rw [←PowerSeries.coeff_map,matrixSeries_map]
  rfl

/-- The coefficient in the characteristic binomial series is the
evaluation of this explicit polynomial in all matrix entries. -/
def universalCoeff (p q j : ℕ) : MvPolynomial (ι×ι) ℂ :=
  matrixCoeff p q (Matrix.mvPolynomialX ι ι ℂ) j

theorem universalCoeff_evaluate (p q j : ℕ) (A : Matrix ι ι ℂ) :
    MvPolynomial.eval (fun ij=>A ij.1 ij.2) (universalCoeff p q j)=matrixCoeff p q A j := by
  change (MvPolynomial.aeval (fun ij:ι×ι=>A ij.1 ij.2)) (universalCoeff p q j)=_
  rw [universalCoeff,matrixCoeff_map]
  congr 1
  ext i j
  simp

theorem charpolyRev_as_series (A : Matrix ι ι R) :
    (A.charpolyRev : PowerSeries R)=
      (1 - (PowerSeries.X:PowerSeries R) • A.map (PowerSeries.C R)).det := by
  unfold Matrix.charpolyRev
  change Polynomial.coeToPowerSeries.ringHom (Matrix.det (1-(Polynomial.X:R[X]) • A.map Polynomial.C)) = _
  rw [RingHom.map_det]
  congr 1
  ext i j : 1
  by_cases h : i=j <;>
    simp [Matrix.one_apply,h,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem rescale_constant (a b : R) :
    PowerSeries.rescale a (PowerSeries.C R b)=PowerSeries.C R b := by
  apply PowerSeries.ext
  intro k
  rw [PowerSeries.coeff_rescale,PowerSeries.coeff_C]
  split_ifs with hk
  · subst k
    simp
  · simp

theorem charpolyRev_rescale (A : Matrix ι ι R) (a : R) :
    ((a•A).charpolyRev:PowerSeries R)=
      PowerSeries.rescale a (A.charpolyRev:PowerSeries R) := by
  rw [charpolyRev_as_series,charpolyRev_as_series,RingHom.map_det]
  congr 1
  ext i j : 1
  by_cases h : i=j <;>
    simp [Matrix.one_apply,h,Matrix.smul_apply,smul_eq_mul,map_mul,PowerSeries.rescale_X,
      rescale_constant] <;> ring

theorem matrixSeries_rescale (p q : ℕ) (hp : 0<p) (A : Matrix ι ι R) (a : R) :
    matrixSeries p q (a•A)=PowerSeries.rescale a (matrixSeries p q A) := by
  apply normalized_formal_root_unique_alg (K:=ℂ) _ _ p hp
  · exact matrixSeries_const _ _ _
  · rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_rescale,pow_zero,one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,matrixSeries_const]
  · rw [matrixSeries_power p q hp,←map_pow,matrixSeries_power p q hp,charpolyRev_rescale,map_pow]

theorem matrixCoeff_homogeneous (p q : ℕ) (hp : 0<p) (A : Matrix ι ι R) (a : R) (j : ℕ) :
    matrixCoeff p q (a•A) j=a^j*matrixCoeff p q A j := by
  rw [matrixCoeff,matrixSeries_rescale p q hp,PowerSeries.coeff_rescale]
  rfl

end MatrixRoot

section MatrixOperator
open AVCheck.CommonLocus AVCheck.ActualPrimaryLocus

def operatorSeries {n : ℕ} (p q : ℕ) (T : Module.End ℂ (Fin n→ℂ)) :
    PowerSeries ℂ := matrixSeries p q (LinearMap.toMatrix' T)

def operatorCoeff {n : ℕ} (p q : ℕ) (T : Module.End ℂ (Fin n→ℂ)) (j : ℕ) : ℂ :=
  PowerSeries.coeff ℂ j (operatorSeries p q T)

theorem operatorSeries_const {n : ℕ} (p q : ℕ) (T : Module.End ℂ (Fin n→ℂ)) :
    PowerSeries.constantCoeff ℂ (operatorSeries p q T)=1 := matrixSeries_const _ _ _

theorem operatorSeries_power {n : ℕ} (p q : ℕ) (hp : 0<p) (T : Module.End ℂ (Fin n→ℂ)) :
    operatorSeries p q T^p=(operatorDetPoly T:PowerSeries ℂ)^q := by
  rw [operatorSeries,matrixSeries_power p q hp,operatorDetPoly_eq_matrix]

theorem operatorSeries_conj {n : ℕ} (p q : ℕ)
    (T : Module.End ℂ (Fin n→ℂ)) (e : (Fin n→ℂ) ≃ₗ[ℂ] (Fin n→ℂ)) :
    operatorSeries p q (e.conjRingEquiv T)=operatorSeries p q T := by
  unfold operatorSeries matrixSeries
  have h : (LinearMap.toMatrix' (e.conjRingEquiv T)).charpolyRev=(LinearMap.toMatrix' T).charpolyRev := by
    rw [←operatorDetPoly_eq_matrix,←operatorDetPoly_eq_matrix,operatorDetPoly,operatorDetPoly]
    change (e.conj T).charpoly.reverse=T.charpoly.reverse
    rw [LinearEquiv.charpoly_conj]
  rw [h]

theorem operatorCoeff_conj {n : ℕ} (p q : ℕ)
    (T : Module.End ℂ (Fin n→ℂ)) (e : (Fin n→ℂ) ≃ₗ[ℂ] (Fin n→ℂ)) :
    operatorCoeff p q (e.conjRingEquiv T)=operatorCoeff p q T := by
  funext j
  rw [operatorCoeff,operatorSeries_conj,operatorCoeff]

theorem operatorCoeff_homogeneous {n : ℕ} (p q : ℕ) (hp : 0<p)
    (T : Module.End ℂ (Fin n→ℂ)) (a : ℂ) (j : ℕ) :
    operatorCoeff p q (a•T) j=a^j*operatorCoeff p q T j := by
  change matrixCoeff p q (LinearMap.toMatrix' (a•T)) j=_
  rw [map_smul,matrixCoeff_homogeneous p q hp]
  rfl

variable {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ}
variable (J : PrimaryData I p)
variable {M : I→Type*} [∀ i,AddCommGroup (M i)] [∀ i,Module ℂ (M i)]

/-- The eigenvalue model already proved in R3 is literally the
universal coefficient polynomial evaluated on the matrix. -/
theorem operatorSeries_eq_primary {n : ℕ}
    (N : ∀ i,Module.End ℂ (M i)) (BJ : JordanIdentifications J M N)
    (e : (Fin n→ℂ) ≃ₗ[ℂ] ((i:I)→M i)) (T : Module.End ℂ (Fin n→ℂ))
    (u : I→ℂ) (hT : ∀ i w,e (T w) i=shiftedBlock N u i (e w i)) (q : ℕ) (hp : 0<p) :
    operatorSeries p q T=primarySeries J ((q:ℂ)/(p:ℂ)) u := by
  apply normalized_formal_root_unique_alg (K:=ℂ) _ _ p hp
  · exact operatorSeries_const _ _ _
  · exact AVCheck.ActualBinomialSeries.genProduct_const _ _
  · rw [operatorSeries_power p q hp,←primarySeries_mk,
      primarySeries_actual_power_relation J N BJ e T u hT q hp]

theorem operatorCoeff_eq_primary {n : ℕ}
    (N : ∀ i,Module.End ℂ (M i)) (BJ : JordanIdentifications J M N)
    (e : (Fin n→ℂ) ≃ₗ[ℂ] ((i:I)→M i)) (T : Module.End ℂ (Fin n→ℂ))
    (u : I→ℂ) (hT : ∀ i w,e (T w) i=shiftedBlock N u i (e w i)) (q : ℕ) (hp : 0<p) :
    operatorCoeff p q T=primarySeriesCoeff J ((q:ℂ)/(p:ℂ)) u := by
  funext j
  rw [operatorCoeff,operatorSeries_eq_primary J N BJ e T u hT q hp,primarySeriesCoeff]

end MatrixOperator

section UniversalOperator
open AVCheck.ActualSymmetric

variable {n s D : ℕ}

def matrixB {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : ℕ) (A : Matrix ι ι R) (j : ℕ) : Matrix ι ι R :=
  ∑ k ∈ Finset.range (j+1), (matrixCoeff p q A k) • A^(j-k)

theorem matrixB_map {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Type*} [CommRing S] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (p q : ℕ) (A : Matrix ι ι R) (j : ℕ) :
    (matrixB p q A j).map f=matrixB p q (A.map f) j := by
  change f.toRingHom.mapMatrix _=_
  rw [matrixB,map_sum,matrixB]
  apply Finset.sum_congr rfl
  intro k hk
  have he : f.toRingHom.mapMatrix (matrixCoeff p q A k • A^(j-k)) =
      f (matrixCoeff p q A k) • f.toRingHom.mapMatrix (A^(j-k)) := by
    ext a b
    simp [Matrix.smul_apply,smul_eq_mul]
  rw [he,matrixCoeff_map, map_pow]
  rfl

theorem matrixB_actual (p q : ℕ) (T : Module.End ℂ (Fin n→ℂ)) (j : ℕ) :
    LinearMap.toMatrix' (B (operatorCoeff p q T) T j)=matrixB p q (LinearMap.toMatrix' T) j := by
  change LinearMap.toMatrixAlgEquiv' (B (operatorCoeff p q T) T j)=_
  rw [B_eq_sum,map_sum,matrixB]
  apply Finset.sum_congr rfl
  intro k hk
  rw [map_smul,map_pow]
  rfl

/-- The polynomial for every standard tensor coordinate of G.
It is constructed over the universal matrix ring by the actual B_i
and the finite tensor-product formula in the paper. -/
def universalHighEntry (p q : ℕ)
    (mom : (Fin s→Fin (s*D+1))→ℂ) (row col : Fin s→Fin n) :
    MvPolynomial (Fin n × Fin n) ℂ :=
  ∑ a ∈ multiIndices s D, MvPolynomial.C (mom a) *
    ∏ i, matrixB p q (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ) (a i).val (row i) (col i)

theorem universalHighEntry_evaluate (p q : ℕ)
    (mom : (Fin s→Fin (s*D+1))→ℂ) (row col : Fin s→Fin n)
    (T : Module.End ℂ (Fin n→ℂ)) :
    MvPolynomial.eval (fun ij=>(LinearMap.toMatrix' T) ij.1 ij.2) (universalHighEntry p q mom row col) =
      tensorCoord row (highOperator (B (operatorCoeff p q T) T) mom (elementaryTensor col)) := by
  rw [elementaryTensor,highOperator_tprod,map_sum]
  simp only [map_smul,smul_eq_mul,tensorCoord_tprod,universalHighEntry,map_sum,map_mul,map_prod,MvPolynomial.eval_C]
  apply Finset.sum_congr rfl
  intro a ha
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  let f : MvPolynomial (Fin n×Fin n) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval (fun ij:Fin n×Fin n=>(LinearMap.toMatrix' T) ij.1 ij.2)
  change f (matrixB p q (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ) (a i).val (row i) (col i))=_
  change ((matrixB p q (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ) (a i).val).map f) (row i) (col i)=_
  rw [matrixB_map]
  have he : (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).map f=LinearMap.toMatrix' T := by
    ext k l
    simp [f]
  rw [he,←matrixB_actual,LinearMap.toMatrix'_apply]
  rfl

theorem conj_eval (e : (Fin n→ℂ) ≃ₗ[ℂ] (Fin n→ℂ)) (F : Module.End ℂ (Fin n→ℂ)) (v : Fin n→ℂ) :
    e.conjRingEquiv F v=e (F (e.symm v)) := rfl

theorem B_operatorCoeff_conj (p q : ℕ) (T : Module.End ℂ (Fin n→ℂ))
    (e : (Fin n→ℂ) ≃ₗ[ℂ] (Fin n→ℂ)) (j : ℕ) :
    B (operatorCoeff p q (e.conjRingEquiv T)) (e.conjRingEquiv T) j =
      e.conjRingEquiv (B (operatorCoeff p q T) T j) := by
  rw [operatorCoeff_conj]
  induction j with
  | zero =>
    simp only [B_zero]
    ext v i
    change (_ : ℂ)=_
    simp [conj_eval,LinearMap.comp_apply]
  | succ j ih =>
    rw [B_succ,B_succ,ih,map_add,map_mul]
    congr 1
    ext v i
    simp [conj_eval,LinearMap.comp_apply]

theorem B_operatorCoeff_homogeneous (p q : ℕ) (hp : 0<p)
    (T : Module.End ℂ (Fin n→ℂ)) (a : ℂ) (j : ℕ) :
    B (operatorCoeff p q (a•T)) (a•T) j =
      a^j • B (operatorCoeff p q T) T j := by
  induction j with
  | zero =>
    rw [B_zero,B_zero,operatorCoeff_homogeneous p q hp,pow_zero,one_mul,one_smul]
  | succ j ih =>
    rw [B_succ,B_succ,operatorCoeff_homogeneous p q hp,ih,smul_add,smul_mul_assoc,
      mul_smul_comm,smul_smul,smul_smul,pow_succ']
    
/-- The actual diagonal action of a basis equivalence on the indexed
tensor powers; not an abstract equivariance premise. -/
def tensorChange (e : (Fin n→ℂ) ≃ₗ[ℂ] (Fin n→ℂ)) :
    Tensor ℂ n s ≃ₗ[ℂ] Tensor ℂ n s := PiTensorProduct.congr (fun _ : Fin s=>e)

theorem tensorChange_permute (e : (Fin n→ℂ) ≃ₗ[ℂ] (Fin n→ℂ))
    (π : Equiv.Perm (Fin s)) (t : Tensor ℂ n s) :
    tensorChange e (permute π t)=permute π (tensorChange e t) := by
  have h : (tensorChange e).toLinearMap.comp (permute π).toLinearMap =
      (permute π).toLinearMap.comp (tensorChange e).toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    simp [tensorChange,permute,LinearMap.compMultilinearMap_apply]
  exact LinearMap.congr_fun h t

def symmetricChange (e : (Fin n→ℂ) ≃ₗ[ℂ] (Fin n→ℂ)) :
    symmetricSubspace ℂ n s ≃ₗ[ℂ] symmetricSubspace ℂ n s where
  toFun v := ⟨tensorChange e v.val, by
    intro π
    rw [←tensorChange_permute, v.property π]⟩
  invFun v := ⟨tensorChange e.symm v.val, by
    intro π
    rw [←tensorChange_permute, v.property π]⟩
  left_inv v := by
    apply Subtype.ext
    change (tensorChange e.symm) (tensorChange e v.val)=v.val
    have h : (tensorChange (s:=s) e.symm)= (tensorChange (s:=s) e).symm := by
      apply LinearEquiv.toLinearMap_injective
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro f
      simp [tensorChange,LinearMap.compMultilinearMap_apply]
    rw [h,LinearEquiv.symm_apply_apply]
  right_inv v := by
    apply Subtype.ext
    change (tensorChange e) (tensorChange e.symm v.val)=v.val
    have h : (tensorChange (s:=s) e.symm)= (tensorChange (s:=s) e).symm := by
      apply LinearEquiv.toLinearMap_injective
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro f
      simp [tensorChange,LinearMap.compMultilinearMap_apply]
    rw [h,LinearEquiv.apply_symm_apply]
  map_add' v w := by apply Subtype.ext; exact map_add _ _ _
  map_smul' c v := by apply Subtype.ext; exact map_smul _ _ _

theorem tensorChange_factorOperator (e : (Fin n→ℂ) ≃ₗ[ℂ] (Fin n→ℂ))
    (F : ℕ→Module.End ℂ (Fin n→ℂ)) (a : Fin s→Fin (s*D+1)) (t : Tensor ℂ n s) :
    factorOperator (fun j=>e.conjRingEquiv (F j)) a (tensorChange e t)=
       tensorChange e (factorOperator F a t) := by
  have h : (factorOperator (fun j=>e.conjRingEquiv (F j)) a).comp (tensorChange e).toLinearMap =
      (tensorChange e).toLinearMap.comp (factorOperator F a) := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    simp [tensorChange,factorOperator,LinearMap.compMultilinearMap_apply,
      conj_eval,LinearMap.comp_apply]
  exact LinearMap.congr_fun h t

theorem tensorChange_highOperator (e : (Fin n→ℂ) ≃ₗ[ℂ] (Fin n→ℂ))
    (F : ℕ→Module.End ℂ (Fin n→ℂ)) (mom : (Fin s→Fin (s*D+1))→ℂ) (t : Tensor ℂ n s) :
    highOperator (fun j=>e.conjRingEquiv (F j)) mom (tensorChange e t)=
      tensorChange e (highOperator F mom t) := by
  simp only [highOperator,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    tensorChange_factorOperator]

theorem universalHigh_conj (p q : ℕ) (T : Module.End ℂ (Fin n→ℂ))
    (e : (Fin n→ℂ) ≃ₗ[ℂ] (Fin n→ℂ)) (mom : (Fin s→Fin (s*D+1))→ℂ)
    (hmom : ∀ π a,mom (indexPerm π a)=mom a) (v : symmetricSubspace ℂ n s) :
    symmetricHigh (B (operatorCoeff p q (e.conjRingEquiv T)) (e.conjRingEquiv T)) mom hmom
      (symmetricChange e v)=
    symmetricChange e (symmetricHigh (B (operatorCoeff p q T) T) mom hmom v) := by
  apply Subtype.ext
  change highOperator _ _ (tensorChange e v.val)=tensorChange e (highOperator _ _ v.val)
  have h : B (operatorCoeff p q (e.conjRingEquiv T)) (e.conjRingEquiv T) =
      fun j=>e.conjRingEquiv (B (operatorCoeff p q T) T j) :=
    funext (B_operatorCoeff_conj p q T e)
  rw [h,tensorChange_highOperator]

theorem universalHigh_homogeneous (p q : ℕ) (hp : 0<p)
    (T : Module.End ℂ (Fin n→ℂ)) (a : ℂ)
    (mom : (Fin s→Fin (s*D+1))→ℂ)
    (hmom : ∀ π α,mom (indexPerm π α)=mom α) :
    symmetricHigh (B (operatorCoeff p q (a•T)) (a•T)) mom hmom =
      a^(s*D) • symmetricHigh (B (operatorCoeff p q T) T) mom hmom := by
  ext v : 1
  apply Subtype.ext
  change highOperator _ _ v.val=a^(s*D) • highOperator _ _ v.val
  unfold highOperator
  rw [LinearMap.sum_apply,LinearMap.sum_apply,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro α hα
  simp only [LinearMap.smul_apply]
  have hfac : factorOperator (B (operatorCoeff p q (a•T)) (a•T)) α =
      a^(s*D) • factorOperator (B (operatorCoeff p q T) T) α := by
    unfold factorOperator
    simp_rw [B_operatorCoeff_homogeneous p q hp T a]
    change (PiTensorProduct.mapMultilinear ℂ _ _) (fun i=>a^(α i).val • _) = _
    rw [MultilinearMap.map_smul_univ,Finset.prod_pow_eq_pow_sum,(mem_multiIndices α).mp hα]
    rfl
  rw [hfac,LinearMap.smul_apply,smul_comm (mom α)]

end UniversalOperator

end
end AVCheck.ActualUniversalHigh
