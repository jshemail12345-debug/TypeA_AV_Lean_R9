import AVCheck.ActualHighCollision
import AVCheck.ActualCircularIntegral
import Mathlib.Order.Interval.Set.Infinite

/-! Transfer the actual circle-integral radial identity to the literal
finite high diagonal polynomials. The sole boundary here is their
pointwise Laurent coefficient identification on the convergent disk. -/

namespace AVCheck.ActualHighCircleBridge
open scoped BigOperators
open Finset Polynomial AVCheck.ActualHighCollision
open AVCheck.ActualSymmetric AVCheck.High
open TypeAAV.ActualCircularIntegral TypeAAV.ActualRadial TypeAAV.ActualCircle
noncomputable section
set_option linter.unusedSectionVars false

section PolynomialDisk
variable {A : Type*} [Fintype A] [DecidableEq A]

theorem polynomial_disk_zero (P : MP A)
    (hP : ∀ x : A→ℂ, (∀ i, ‖x i‖<1) → MvPolynomial.eval x P=0) :
    P=0 := by
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  let M : ℝ := 1+∑ i, ‖x i‖
  have hM : 0<M := by
    have h := Finset.sum_nonneg (fun i (_ : i ∈ (univ:Finset A))=>norm_nonneg (x i))
    dsimp [M]
    linarith
  let δ : ℝ := M⁻¹
  have hδ : 0<δ := inv_pos.mpr hM
  let Q := affineHom (fun _=>0) x P
  have hQ : Q=0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have H := (Set.Ioo_infinite hδ).image (f:=Complex.ofReal) Complex.ofReal_injective.injOn
    apply H.mono
    rintro z ⟨t,ht,rfl⟩
    change Q.eval (t:ℂ)=0
    rw [show Q = affineHom (fun _=>0) x P from rfl,eval_affineHom]
    simp only [sub_zero,zero_add]
    apply hP
    intro i
    have hle : ‖x i‖ ≤ ∑ j, ‖x j‖ :=
      Finset.single_le_sum (fun j _=>norm_nonneg (x j)) (Finset.mem_univ i)
    have hi : ‖x i‖<M := by dsimp [M]; linarith
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1]
    have htm : M*t<1 := by
      have h := mul_lt_mul_of_pos_left ht.2 hM
      simpa [δ,mul_inv_cancel₀ hM.ne'] using h
    exact lt_trans (mul_lt_mul_of_pos_right hi ht.1) htm
  have H := congrArg (Polynomial.eval 1) hQ
  simpa [Q,eval_affineHom] using H

theorem polynomial_disk_regular_zero (P : MP A)
    (hP : ∀ x : A→ℂ, Function.Injective x → (∀ i,‖x i‖<1) →
      MvPolynomial.eval x P=0) :
    P=0 := by
  have h : P*crossDenom (id : A→A)=0 := by
    apply polynomial_disk_zero
    intro x hx
    rw [map_mul]
    by_cases hi : Function.Injective x
    · simp [hP x hi hx]
    · have hz : MvPolynomial.eval x (crossDenom (id : A→A))=0 := by
        by_contra hne
        apply hi
        intro i j hij
        by_contra hne'
        apply hne
        rw [eval_crossDenom]
        apply Finset.prod_eq_zero (i:=(i,j))
        · simp [crossPairs,hne']
        · exact sub_eq_zero.mpr hij
      simp [hz]
  exact (mul_eq_zero.mp h).resolve_right (regularDiagonal_ne_zero A)

end PolynomialDisk

section RadialExtension
variable {A E : Type*} [Fintype A] [DecidableEq A] [Fintype E]

/-- A radial identity certified on the regular convergent disk
extends to every regular diagonal, because the actual polynomial
identity after clearing denominators is determined on the disk. -/
theorem radial_of_disk (c : ℂ) (T : A→A→E→E→ℂ) (f : E→MP A)
    (h : ∀ x : A→ℂ, Function.Injective x → (∀ i, ‖x i‖<1) → ∀ i e,
      MvPolynomial.eval x (MvPolynomial.pderiv i (f e)) =
        ∑ j, MvPolynomial.eval x (radialNumerator c T f i j e)/(x i-x j)) :
    RadialSolution c T f := by
  intro x hx i e
  let Q := crossDenom (id : A→A)
  have H : Q * MvPolynomial.pderiv i (f e) =
      ∑ j, if i=j then 0 else crossRemoved id (i,j)*radialNumerator c T f i j e := by
    rw [←sub_eq_zero]
    apply polynomial_disk_regular_zero
    intro y hy hdy
    rw [map_sub,sub_eq_zero,map_mul,h y hy hdy,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs with hij
    · subst j
      simp
    · have hf := congrArg (MvPolynomial.eval y) (crossDenom_factor (id : A→A) i j hij)
      simp only [Q,map_mul,diffPoly,map_sub,MvPolynomial.eval_X] at hf ⊢
      rw [←hf]
      have hd : y i-y j ≠ 0 := sub_ne_zero.mpr (hy.ne hij)
      field_simp
      <;> ring
  have hQ : MvPolynomial.eval x Q ≠ 0 := eval_crossDenom_ne_zero id x (fun _ _ h=>hx.ne h)
  apply mul_left_cancel₀ hQ
  have H' := congrArg (MvPolynomial.eval x) H
  rw [map_mul,map_sum] at H'
  rw [H',Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs with hij
  · subst j
    simp
  · have hf := congrArg (MvPolynomial.eval x) (crossDenom_factor (id : A→A) i j hij)
    simp only [Q,map_mul,diffPoly,map_sub,MvPolynomial.eval_X] at hf ⊢
    rw [←hf]
    have hd : x i-x j ≠ 0 := sub_ne_zero.mpr (hx.ne hij)
    field_simp
    <;> ring

end RadialExtension

section IntegralBridge
variable {n s D : ℕ}

theorem eval_update_hasDerivAt (P : MP (Fin n)) (x : Fin n→ℂ) (i : Fin n) :
    HasDerivAt (fun z => MvPolynomial.eval (Function.update x i z) P)
      (MvPolynomial.eval x (MvPolynomial.pderiv i P)) (x i) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa [MvPolynomial.pderiv_C] using (hasDerivAt_const (x i) a)
  | add P Q hP hQ =>
    simpa only [map_add] using hP.add hQ
  | mul_X P j hP =>
    by_cases hij : i=j
    · subst j
      simpa [MvPolynomial.pderiv_mul,Function.update_self,
        MvPolynomial.pderiv_X_self,Function.update_eq_self, mul_comm,add_comm] using
        hP.mul (hasDerivAt_id (x i))
    · simpa [MvPolynomial.pderiv_mul,Function.update_of_ne (Ne.symm hij),
        MvPolynomial.pderiv_X_of_ne (Ne.symm hij),Function.update_eq_self,mul_comm] using
        hP.mul_const (x j)

theorem occurrenceCount_eq (l : Fin (s+1)→Fin n) (i : Fin n) :
    occurrenceCount l i = (occurrences l i).card := rfl

theorem changedCoord_eq (l : Fin (s+1)→Fin n) (i j : Fin n) :
    changedCoord l i j = changedLabels (s+1) l i j := rfl

/-- Exactly one analytic-to-polynomial input remains: the actual
finite homogeneous Laurent integral evaluation on the disk.
The circle ODE, derivative of each real polynomial coordinate,
and extension off the convergent disk are checked here. -/
theorem circleIdentification_radial
    (c : ℝ) (hc : 0<c)
    (hD : (D:ℝ)=c*((n:ℝ)+((s+1:ℕ):ℝ)-1))
    (mom : (Fin (s+1)→Fin ((s+1)*D+1))→ℂ)
    (ident : ∀ x : Fin n→ℂ, (∀ i, ‖x i‖<1) → ∀ l,
      normalizedCircleSolution (s+1) c D x l =
        MvPolynomial.eval x (actualDiagonalPoly (c:ℂ) mom l)) :
    ActualOccupancyRadial (n:=n) (c:ℂ) mom := by
  have hext : RadialSolution (c:ℂ) (occupancyPairMatrix (n:=n))
      (actualDiagonalPoly (c:ℂ) mom) := by
    apply radial_of_disk
    intro x hx hdx i l
    have hC := normalizedCircleSolution_radial s c hc D x l i (by simpa using hD) hdx hx
    have heq : (fun z=>MvPolynomial.eval (Function.update x i z)
      (actualDiagonalPoly (c:ℂ) mom l)) =ᶠ[nhds (x i)]
      (fun z=>normalizedCircleSolution (s+1) c D (Function.update x i z) l) := by
      filter_upwards [Metric.ball_mem_nhds (x i) (sub_pos.mpr (hdx i))] with z hz
      apply (ident _ _ l).symm
      intro j
      by_cases hji : j=i
      · subst j
        rw [Function.update_self]
        have hdist : ‖z-x i‖ < 1-‖x i‖ := by
          simpa [Metric.mem_ball,dist_eq_norm] using hz
        calc
          ‖z‖ = ‖z-x i+x i‖ := by rw [sub_add_cancel]
          _ ≤ ‖z-x i‖+‖x i‖ := norm_add_le _ _
          _ < 1 := by linarith
      · simpa [Function.update_of_ne hji] using hdx j
    have H := (eval_update_hasDerivAt (actualDiagonalPoly (c:ℂ) mom l) x i).unique
      (hC.congr_of_eventuallyEq heq)
    rw [H,radialAction,Finset.mul_sum]
    simp_rw [ident x hdx,←occurrenceCount_eq,←changedCoord_eq,occupancyPair_eval (c:ℂ)]
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),sub_self,div_zero,add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  intro x hx i l
  rw [hext x hx i l]
  simp_rw [occupancyPair_eval]
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),sub_self,div_zero,add_zero]

end IntegralBridge

section ActualMoments
variable {n s D : ℕ}

/-- The actual normalized circular moment for each finite coefficient
tuple: angular exponents are D-i since the original z is y⁻¹. -/
def actualCircleMom (c : ℝ) (a : Fin s→Fin (s*D+1)) : ℂ :=
  normalizedCircleAverage s c
    (angularMonomial s (fun j => (D:ℤ)-((a j).val:ℤ)))

theorem actualCircleMom_perm (c : ℝ) (π : Equiv.Perm (Fin s))
    (a : Fin s→Fin (s*D+1)) :
    actualCircleMom c (indexPerm π a)=actualCircleMom c a := by
  unfold actualCircleMom angularMonomial
  have H (θ : Fin s→ℝ) :
      (∏ j, point (θ j)^((D:ℤ)-((indexPerm π a j).val:ℤ))) =
      ∏ j, point ((θ ∘ π) j)^((D:ℤ)-((a j).val:ℤ)) := by
    rw [←Equiv.prod_comp π (fun j => point (θ j)^((D:ℤ)-((indexPerm π a j).val:ℤ)))]
    simp [Function.comp_apply]
  simp_rw [H]
  exact normalizedCircleAverage_perm s c (fun θ=>∏ j, point (θ j)^((D:ℤ)-((a j).val:ℤ))) π

theorem actualCircleMom_normalized (c : ℝ) (hc : 0<c) (hs : 0<s) :
    actualCircleMom c (constantIndex s D hs)=1 := by
  cases s with
  | zero => omega
  | succ s =>
    unfold actualCircleMom angularMonomial constantIndex
    simp only [sub_self,zpow_zero,Finset.prod_const_one]
    exact normalizedCircleAverage_one s c hc

/-- The literal coefficient for the generating function with
one reciprocal kernel in each tensor variable. -/
def highSeriesCoeff (c : ℝ) (x : Fin n→ℂ) (l : Fin s→Fin n)
    (α : Fin s→ℕ) : ℂ :=
  ∏ a, B (scalarSeriesH (c:ℂ) x) (x (l a)) (α a)

/-- The unbounded natural exponent tuple on the finite shell is
canonically identified with the bounded tuple indexing G_X. -/
theorem shell_eq_actualDiagonal (c : ℝ) (x : Fin n→ℂ) (l : Fin s→Fin n) :
    (∑ α ∈ degreeShell s D, highSeriesCoeff c x l α *
      normalizedCircleAverage s c (angularMonomial s (fun a => (D:ℤ)-(α a:ℤ)))) =
      MvPolynomial.eval x (actualDiagonalPoly (c:ℂ) (actualCircleMom (D:=D) c) l) := by
  rw [eval_actualDiagonalPoly,diagonalCoefficient]
  symm
  apply Finset.sum_bij (fun a _ => fun i=> (a i).val)
  · intro a ha
    exact (mem_degreeShell s D _).mpr ((mem_multiIndices a).mp ha)
  · intro a ha b hb h
    funext i
    exact Fin.ext (congrFun h i)
  · intro α hα
    have hsum := (mem_degreeShell s D α).mp hα
    let a : Fin s→Fin (s*D+1) := fun i=>⟨α i,by
      have h := Finset.single_le_sum (fun j _=>Nat.zero_le (α j)) (Finset.mem_univ i)
      omega⟩
    exact ⟨a, (mem_multiIndices a).mpr hsum, rfl⟩
  · intro a ha
    simp [highSeriesCoeff,actualCircleMom,mul_comm]

/-- The exact scalar binomial/geometric generating expansion is the
only remaining analytic identity. Given it, actual circle moments
give the high diagonal polynomial, not an arbitrary solution. -/
def ActualGeneratingExpansion (c : ℝ) (n s D : ℕ) : Prop :=
  ∀ (x : Fin n→ℂ) (l : Fin s→Fin n), (∀ i, ‖x i‖<1) →
    Summable (fun α => ‖highSeriesCoeff c x l α‖) ∧
    ∀ θ, generatingObservable s c D x l θ =
      ∑' α, highSeriesCoeff c x l α *
        angularMonomial s (fun a=>(D:ℤ)-(α a:ℤ)) θ

theorem generatingExpansion_identification (c : ℝ) (hc : 0<c)
    (expn : ActualGeneratingExpansion c n (s+1) D)
    (x : Fin n→ℂ) (hx : ∀ i, ‖x i‖<1) (l : Fin (s+1)→Fin n) :
    normalizedCircleSolution (s+1) c D x l =
      MvPolynomial.eval x (actualDiagonalPoly (c:ℂ) (actualCircleMom (D:=D) c) l) := by
  rw [normalizedCircleSolution_eq_shell s D c hc x l hx _ (expn x l hx).1 (expn x l hx).2]
  exact shell_eq_actualDiagonal c x l

theorem actualCircleMom_radial (c : ℝ) (hc : 0<c)
    (hD : (D:ℝ)=c*((n:ℝ)+(s:ℝ)-1))
    (hs : 0<s) (expn : ActualGeneratingExpansion c n s D) :
    ActualOccupancyRadial (n:=n) (c:ℂ) (actualCircleMom (s:=s) (D:=D) c) := by
  cases s with
  | zero => omega
  | succ s =>
    apply circleIdentification_radial c hc hD
    intro x hx l
    exact generatingExpansion_identification c hc expn x hx l

end ActualMoments

section RowExpansion
variable {n s D : ℕ}

/-- The precise final analytic input, entirely a scalar, one-variable
binomial times geometric power-series identity on the convergent disk.
All tensor, circle integration, normalization and shell steps are
already proved independently. -/
def ActualRowExpansion (c : ℝ) (n : ℕ) : Prop :=
  ∀ (x : Fin n→ℂ) (i : Fin n), (∀ j, ‖x j‖<1) →
    Summable (fun k => ‖B (scalarSeriesH (c:ℂ) x) (x i) k‖) ∧
    ∀ t : ℝ, (∏ j, binomialFactor c t (x j))/(1-x i/point t) =
      ∑' k, B (scalarSeriesH (c:ℂ) x) (x i) k * (point t)^(-(k:ℤ))

theorem rowExpansion_identification (c : ℝ) (hc : 0<c) (row : ActualRowExpansion c n)
    (x : Fin n→ℂ) (hx : ∀ i, ‖x i‖<1) (l : Fin (s+1)→Fin n) :
    normalizedCircleSolution (s+1) c D x l =
      MvPolynomial.eval x (actualDiagonalPoly (c:ℂ) (actualCircleMom (D:=D) c) l) := by
  rw [normalizedCircleSolution_eq_row_shell s D c hc x l hx
    (fun a=>B (scalarSeriesH (c:ℂ) x) (x (l a)))
    (fun a=>(row x (l a) hx).1) (fun a=>(row x (l a) hx).2)]
  exact shell_eq_actualDiagonal c x l

theorem actualCircleMom_radial_row (c : ℝ) (hc : 0<c)
    (hD : (D:ℝ)=c*((n:ℝ)+(s:ℝ)-1))
    (hs : 0<s) (row : ActualRowExpansion c n) :
    ActualOccupancyRadial (n:=n) (c:ℂ) (actualCircleMom (s:=s) (D:=D) c) := by
  cases s with
  | zero => omega
  | succ s =>
    apply circleIdentification_radial c hc hD
    intro x hx l
    exact rowExpansion_identification c hc row x hx l

/-- The scalar series input itself is discharged by the true Cauchy
Taylor-binomial plus geometric product theorem. -/
theorem actualRowExpansion_proved (c : ℝ) (n : ℕ) :
    ActualRowExpansion c n := by
  intro x i hx
  constructor
  · exact (actual_B_row_series c x (x i) hx (hx i) 0).2
  · intro t
    exact (actual_B_row_series c x (x i) hx (hx i) t).1.tsum_eq.symm

end RowExpansion




section ActualCircularHighTest
open AVCheck.CommonLocus AVCheck.ActualHighPrimary AVCheck.ActualHighSeries
open AVCheck.ActualPrimaryLocus
variable {n p : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
variable (J : PrimaryData I p)
variable {M : I → Type*} [∀ i,AddCommGroup (M i)] [∀ i,Module ℂ (M i)]
variable (N : ∀ i,Module.End ℂ (M i)) (BJ : JordanIdentifications J M N)
variable [∀ i,FiniteDimensional ℂ (M i)]
include BJ

/-- The actual circular high symbol, with its genuinely normalized
moment functional. Kernel verification reduces its vanishing criterion
precisely to the scalar binomial series identity and the cited
integer-parameter Morris evaluation. -/
theorem full_primary_highCircle_zero_iff
    (e : (Fin n→ℂ) ≃ₗ[ℂ] ((i:I)→M i))
    (T : Module.End ℂ (Fin n→ℂ))
    (u : I → ℂ) (hu : Function.Injective u)
    (m r q : ℕ) (hp : 0<p) (hq : 0<q) (hc : p.Coprime q)
    (hr : 2≤r) (hrp : r<p)
    (hT : ∀ i w, e (T w) i = shiftedBlock N u i (e w i))
    (total : ∑ i, (J.rows i).sum = m*p+r)
    (hsize : ∀ i, 0<(J.rows i).sum)
    (hsmall : ActualSmall J M N m q)
    (row : ActualRowExpansion ((q:ℝ)/(p:ℝ)) n)
    (hMorris : ∀ A : ℕ, (m+1)*q ≤ A →
      (psiPoly (p-r+1) ((m+1)*q) (actualCircleMom ((q:ℝ)/(p:ℝ)))).eval (A : ℂ) =
      (-1 : ℂ)^((p-r+1)*((m+1)*q)) * ∏ j ∈ Finset.range (p-r+1),
        risingF (1+(A:ℂ)-((m+1)*q:ℕ)+(j:ℂ)*(q:ℂ)/(p:ℂ)) ((m+1)*q) /
          risingF (1+(j:ℂ)*(q:ℂ)/(p:ℂ)) ((m+1)*q)) :
    primaryHigh (s:=p-r+1) (D:=(m+1)*q) J ((q:ℂ)/(p:ℂ)) u T (actualCircleMom ((q:ℝ)/(p:ℝ)))
      (actualCircleMom_perm ((q:ℝ)/(p:ℝ))) = 0 ↔ ActualHigh J M N r q := by
  have hcard := Fintype.card_congr (jointFinEquiv J N BJ e)
  rw [Fintype.card_fin,Fintype.card_sigma] at hcard
  simp_rw [jointIndex_card_inner J,total] at hcard
  have hcpos : 0<(q:ℝ)/(p:ℝ) := by positivity
  have hp' : (p:ℝ)≠0 := by exact_mod_cast hp.ne'
  have hns : n+(p-r+1)=m*p+p+1 := by omega
  have hns' : ((n:ℝ)+((p-r+1:ℕ):ℝ))=((m:ℝ)*(p:ℝ)+(p:ℝ)+1) := by exact_mod_cast hns
  have hD : (((m+1)*q:ℕ):ℝ)=(q:ℝ)/(p:ℝ)*((n:ℝ)+((p-r+1:ℕ):ℝ)-1) := by
    rw [hns']
    push_cast
    field_simp
    <;> ring
  apply full_primary_highOccupancy_zero_iff J N BJ e T u hu m r q hp hq hc hr hrp hT total hsize
    hsmall _ _ (actualCircleMom_normalized _ hcpos (by omega)) _ hMorris
  have H := actualCircleMom_radial_row ((q:ℝ)/(p:ℝ)) hcpos hD (by omega) row
  simpa only [Complex.ofReal_div,Complex.ofReal_natCast] using H

theorem full_primary_highCircle_proved_zero_iff
    (e : (Fin n→ℂ) ≃ₗ[ℂ] ((i:I)→M i))
    (T : Module.End ℂ (Fin n→ℂ))
    (u : I → ℂ) (hu : Function.Injective u)
    (m r q : ℕ) (hp : 0<p) (hq : 0<q) (hc : p.Coprime q)
    (hr : 2≤r) (hrp : r<p)
    (hT : ∀ i w, e (T w) i = shiftedBlock N u i (e w i))
    (total : ∑ i, (J.rows i).sum = m*p+r)
    (hsize : ∀ i, 0<(J.rows i).sum)
    (hsmall : ActualSmall J M N m q)
    (hMorris : ∀ A : ℕ, (m+1)*q ≤ A →
      (psiPoly (p-r+1) ((m+1)*q) (actualCircleMom ((q:ℝ)/(p:ℝ)))).eval (A : ℂ) =
      (-1 : ℂ)^((p-r+1)*((m+1)*q)) * ∏ j ∈ Finset.range (p-r+1),
        risingF (1+(A:ℂ)-((m+1)*q:ℕ)+(j:ℂ)*(q:ℂ)/(p:ℂ)) ((m+1)*q) /
          risingF (1+(j:ℂ)*(q:ℂ)/(p:ℂ)) ((m+1)*q)) :
    primaryHigh (s:=p-r+1) (D:=(m+1)*q) J ((q:ℂ)/(p:ℂ)) u T (actualCircleMom ((q:ℝ)/(p:ℝ)))
      (actualCircleMom_perm ((q:ℝ)/(p:ℝ))) = 0 ↔ ActualHigh J M N r q := by
  exact full_primary_highCircle_zero_iff J N BJ e T u hu m r q hp hq hc hr hrp hT
    total hsize hsmall (actualRowExpansion_proved _ n) hMorris

end ActualCircularHighTest


end
end AVCheck.ActualHighCircleBridge
