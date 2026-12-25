import AVCheck.ActualHighIdentification
import Mathlib.Analysis.ODE.Gronwall
import AVCheck.ActualTransportODE
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Horizontal comparison on actual regular paths. The polynomial
solution satisfies the genuine path ODE by the multivariate chain
rule. Grönwall proves uniqueness and the endpoint row permutation
then gives the fixed period coordinates. -/

namespace AVCheck.ActualHighExchangePath
noncomputable section
open scoped BigOperators
open Finset Set AVCheck.High AVCheck.ActualHighCollision
open AVCheck.ActualSymmetricWeights AVCheck.ActualOccupancyCasimir
open AVCheck.ActualTopSymbol AVCheck.ActualHighIdentification AVCheck.Uniqueness
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

section PolynomialPath
variable {A : Type*} [Fintype A] [DecidableEq A]

/-- True real-parameter chain rule for evaluating a multivariate
complex polynomial along a curve, including one-sided derivatives
at the endpoints of a differentiable path segment. -/
theorem eval_path_hasDerivWithinAt (P : MP A) (γ : ℝ→A→ℂ)
    (v : A→ℂ) (t : ℝ) (S : Set ℝ)
    (hγ : ∀ i,HasDerivWithinAt (fun τ=>γ τ i) (v i) S t) :
    HasDerivWithinAt (fun τ=>MvPolynomial.eval (γ τ) P)
      (∑ i,v i*MvPolynomial.eval (γ t) (MvPolynomial.pderiv i P)) S t := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa [MvPolynomial.pderiv_C] using (hasDerivWithinAt_const t S a)
  | add P Q hP hQ =>
    simpa only [map_add,mul_add,Finset.sum_add_distrib] using hP.add hQ
  | mul_X P i hP =>
    have H := congrArg (MvPolynomial.eval (γ t)) (weighted_pderiv_mul_X v P i)
    simp only [map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X] at H
    simp only [map_mul,MvPolynomial.eval_X]
    rw [H]
    simp only [map_add,map_mul,map_sum,MvPolynomial.eval_X,MvPolynomial.eval_C]
    simpa only [mul_comm,add_comm,MvPolynomial.eval_X] using hP.mul (hγ i)

theorem eval_path_continuousOn (P : MP A) (γ : ℝ→A→ℂ) (S : Set ℝ)
    (hγ : ∀ i,ContinuousOn (fun τ=>γ τ i) S) :
    ContinuousOn (fun τ=>MvPolynomial.eval (γ τ) P) S := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (continuous_const.continuousOn (s:=S) : ContinuousOn (fun _ : ℝ => a) S)
  | add P Q hP hQ => simpa only [map_add] using hP.add hQ
  | mul_X P i hP => simpa only [map_mul,MvPolynomial.eval_X] using hP.mul (hγ i)

end PolynomialPath

section OccupancyPath
variable {n s : ℕ}

/-- Full path connection matrix after substitution of the genuine
position and tangent of the path into the regular radial equation. -/
def radialPathMatrix (c : ℂ) (x v : Fin n→ℂ) (a b : Occ n (s+1)) : ℂ :=
  ∑ i,∑ j, v i*(c*occPairMatrix i j a b)/(x i-x j)

def radialPathLinear (c : ℂ) (x v : Fin n→ℂ) :
    (Occ n (s+1)→ℂ)→ₗ[ℂ](Occ n (s+1)→ℂ) where
  toFun f a := ∑ b,radialPathMatrix c x v a b*f b
  map_add' f g := by funext a; simp [mul_add,Finset.sum_add_distrib]
  map_smul' c' f := by
    funext a
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    ring

theorem radialPathLinear_apply (c : ℂ) (x v : Fin n→ℂ) (f : Occ n (s+1)→ℂ)
    (a : Occ n (s+1)) :
    radialPathLinear c x v f a =
      ∑ i,v i*(∑ j,c*rootPairValue f a i j/(x i-x j)) := by
  change (∑ b,(∑ i,∑ j,v i*(c*occPairMatrix i j a b)/(x i-x j))*f b)=_
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [←occPairMatrix_apply i j f a]
  have H : v i*(c*(∑ b,occPairMatrix i j a b*f b))/(x i-x j) =
      ∑ b,v i*(c*occPairMatrix i j a b)/(x i-x j)*f b := by
    rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro b hb
    ring
  rw [←H]
  ring

theorem radialPathLinear_norm_le (c : ℂ) (x v : Fin n→ℂ)
    (B : ℝ) (hB : 0≤B)
    (bound : ∀ a b : Occ n (s+1), ‖radialPathMatrix c x v a b‖≤B)
    (f : Occ n (s+1)→ℂ) :
    ‖radialPathLinear c x v f‖≤(Fintype.card (Occ n (s+1)):ℝ)*B*‖f‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro a
  change ‖∑ b,radialPathMatrix c x v a b*f b‖≤_
  calc
    _ ≤ ∑ b,‖radialPathMatrix c x v a b*f b‖ := norm_sum_le _ _
    _ ≤ ∑ b,B*‖f‖ := by
      apply Finset.sum_le_sum
      intro b hb
      rw [norm_mul]
      exact mul_le_mul (bound a b) (norm_le_pi_norm f b) (norm_nonneg _) hB
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul,mul_assoc]

/-- Actual regular path, with only the bounded connection condition
needed for uniqueness. One-sided derivatives allow a finite
concatenation of smooth geometric segments. -/
structure HighRegularPath (n s : ℕ) (c : ℂ) where
  position : ℝ→Fin n→ℂ
  velocity : ℝ→Fin n→ℂ
  continuous : ∀ i,ContinuousOn (fun t=>position t i) (Set.Icc 0 1)
  differentiable : ∀ t∈Set.Ico 0 1,∀ i,
    HasDerivWithinAt (fun τ=>position τ i) (velocity t i) (Set.Ici t) t
  regular : ∀ t∈Set.Icc 0 1,Function.Injective (position t)
  uniformBound : ℝ
  uniformBound_nonneg : 0≤uniformBound
  coefficient_bound : ∀ t∈Set.Ico 0 1,∀ a b : Occ n (s+1),
    ‖radialPathMatrix c (position t) (velocity t) a b‖≤uniformBound

def polynomialPath (f : Occ n (s+1)→MP (Fin n)) (γ : ℝ→Fin n→ℂ) :
    ℝ→Occ n (s+1)→ℂ :=
  fun t a=>MvPolynomial.eval (γ t) (f a)

theorem polynomialPath_continuous (c : ℂ) (P : HighRegularPath n s c)
    (f : Occ n (s+1)→MP (Fin n)) :
    ContinuousOn (polynomialPath f P.position) (Set.Icc 0 1) := by
  rw [continuousOn_pi]
  intro a
  exact eval_path_continuousOn (f a) P.position _ P.continuous

theorem polynomialPath_horizontal (c : ℂ) (P : HighRegularPath n s c)
    (f : Occ n (s+1)→MP (Fin n)) (rad : RadialSolution c occPairMatrix f)
    (t : ℝ) (ht : t∈Set.Ico 0 1) :
    HasDerivWithinAt (polynomialPath f P.position)
      (radialPathLinear c (P.position t) (P.velocity t) (polynomialPath f P.position t)) (Set.Ici t) t := by
  apply hasDerivWithinAt_pi.mpr
  intro a
  rw [radialPathLinear_apply]
  have H := eval_path_hasDerivWithinAt (f a) P.position (P.velocity t) t _ (P.differentiable t ht)
  have hr := P.regular t ⟨ht.1,le_of_lt ht.2⟩
  simp_rw [rad (P.position t) hr,occPair_radialNumerator] at H
  exact H

/-- Grönwall comparison on the actual occupancy vector space along a
regular path.  It applies to the true connection, not a hypothetical
period-uniqueness statement. -/
theorem horizontal_path_unique (c : ℂ) (P : HighRegularPath n s c)
    (f g : ℝ→Occ n (s+1)→ℂ)
    (hf : ContinuousOn f (Set.Icc 0 1)) (hg : ContinuousOn g (Set.Icc 0 1))
    (df : ∀ t∈Set.Ico 0 1,HasDerivWithinAt f
      (radialPathLinear c (P.position t) (P.velocity t) (f t)) (Set.Ici t) t)
    (dg : ∀ t∈Set.Ico 0 1,HasDerivWithinAt g
      (radialPathLinear c (P.position t) (P.velocity t) (g t)) (Set.Ici t) t)
    (h0 : f 0=g 0) :
    ∀ t∈Set.Icc 0 1,f t=g t := by
  let K : ℝ := (Fintype.card (Occ n (s+1)):ℝ)*P.uniformBound
  have H := norm_le_gronwallBound_of_norm_deriv_right_le (δ:=0) (K:=K) (ε:=0)
    (hf.sub hg) (fun t ht=>(df t ht).sub (dg t ht)) (by simp [h0]) (by
      intro t ht
      rw [←map_sub]
      simpa [K] using radialPathLinear_norm_le c (P.position t) (P.velocity t)
        P.uniformBound P.uniformBound_nonneg (P.coefficient_bound t ht) (f t-g t))
  intro t ht
  have Ht := H t ht
  rw [gronwallBound_ε0_δ0] at Ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp Ht)


/-- Continuous regular positions on a compact interval and a bounded
velocity give a uniform bound for the actual radial connection.
In particular the bound is not an independent ODE assumption. -/
def HighRegularPath.of_boundedVelocity (c : ℂ)
    (γ v : ℝ→Fin n→ℂ)
    (hγ : ∀ i,ContinuousOn (fun t=>γ t i) (Set.Icc 0 1))
    (hv : ∀ t∈Set.Ico 0 1,∀ i, HasDerivWithinAt (fun τ=>γ τ i) (v t i) (Set.Ici t) t)
    (hr : ∀ t∈Set.Icc 0 1,Function.Injective (γ t))
    (V : ℝ) (hV : 0≤V) (hbounded : ∀ t∈Set.Ico 0 1,∀ i,‖v t i‖≤V) :
    HighRegularPath n s c := by
  let invDiff : ℝ→(Fin n×Fin n)→ℂ := fun t ij=>(γ t ij.1-γ t ij.2)⁻¹
  have hc : ContinuousOn invDiff (Set.Icc 0 1) := by
    rw [continuousOn_pi]
    intro ij
    by_cases hij : ij.1=ij.2
    · simpa [invDiff,hij] using
        (continuous_const.continuousOn (s:=Set.Icc (0:ℝ) 1) : ContinuousOn (fun _ : ℝ=>(0:ℂ)) _)
    · exact (hγ ij.1).sub (hγ ij.2) |>.inv₀ (fun t ht=>sub_ne_zero.mpr ((hr t ht).ne hij))
  let bnd := Classical.choose (isCompact_Icc.exists_bound_of_continuousOn hc)
  have hbnd : ∀ t∈Set.Icc 0 1,‖invDiff t‖≤bnd :=
    Classical.choose_spec (isCompact_Icc.exists_bound_of_continuousOn hc)
  have hbn : 0≤bnd := le_trans (norm_nonneg _) (hbnd 0 (by norm_num))
  let C0 : Occ n (s+1)→Occ n (s+1)→ℝ :=
    fun a b=>∑ i : Fin n,∑ j : Fin n,‖c*occPairMatrix i j a b‖
  let C : ℝ := ∑ a : Occ n (s+1),∑ b : Occ n (s+1),C0 a b
  have hC0 (a b : Occ n (s+1)) : 0≤C0 a b := by dsimp [C0]; positivity
  have hC : 0≤C := Finset.sum_nonneg fun a _=>Finset.sum_nonneg fun b _=>hC0 a b
  have hcoef (a b : Occ n (s+1)) : C0 a b≤C := by
    calc
      _ ≤ ∑ j : Occ n (s+1), C0 a j :=
        Finset.single_le_sum (fun j _=>hC0 a j) (Finset.mem_univ b)
      _ ≤ C := Finset.single_le_sum (fun i _=>Finset.sum_nonneg fun j _=>hC0 i j) (Finset.mem_univ a)
  refine {
    position := γ
    velocity := v
    continuous := hγ
    differentiable := hv
    regular := hr
    uniformBound := V*C*bnd
    uniformBound_nonneg := by positivity
    coefficient_bound := ?_ }
  intro t ht a b
  have ht' : t∈Set.Icc 0 1 := ⟨ht.1,le_of_lt ht.2⟩
  have hinv (i j : Fin n) : ‖(γ t i-γ t j)⁻¹‖≤bnd :=
    (norm_le_pi_norm (invDiff t) (i,j)).trans (hbnd t ht')
  have hentry (i j : Fin n) :
      ‖v t i*(c*occPairMatrix i j a b)/(γ t i-γ t j)‖≤V*‖c*occPairMatrix i j a b‖*bnd := by
    rw [div_eq_mul_inv,norm_mul,norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hbounded t ht i) (norm_nonneg _))
      (hinv i j) (norm_nonneg _) (by positivity)
  rw [radialPathMatrix]
  calc
    ‖∑ i,∑ j,v t i*(c*occPairMatrix i j a b)/(γ t i-γ t j)‖ ≤
      ∑ i,‖∑ j,v t i*(c*occPairMatrix i j a b)/(γ t i-γ t j)‖ := norm_sum_le _ _
    _ ≤ ∑ i,∑ j,V*‖c*occPairMatrix i j a b‖*bnd := by
      apply Finset.sum_le_sum
      intro i hi
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj=>hentry i j)
    _ = V*C0 a b*bnd := by simp only [C0,Finset.sum_mul,Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcoef a b) hV) hbn

/-- A C¹ regular path is a special case: velocity boundedness follows
from continuity and compactness. -/
def HighRegularPath.of_continuousVelocity (c : ℂ)
    (γ v : ℝ→Fin n→ℂ)
    (hγ : ∀ i,ContinuousOn (fun t=>γ t i) (Set.Icc 0 1))
    (hv : ∀ t∈Set.Ico 0 1,∀ i, HasDerivWithinAt (fun τ=>γ τ i) (v t i) (Set.Ici t) t)
    (hr : ∀ t∈Set.Icc 0 1,Function.Injective (γ t))
    (hvc : ∀ i,ContinuousOn (fun t=>v t i) (Set.Icc 0 1)) :
    HighRegularPath n s c := by
  have H : ContinuousOn v (Set.Icc 0 1) := continuousOn_pi.mpr hvc
  let V := Classical.choose (isCompact_Icc.exists_bound_of_continuousOn H)
  have hV : ∀ t∈Set.Icc 0 1,‖v t‖≤V :=
    Classical.choose_spec (isCompact_Icc.exists_bound_of_continuousOn H)
  apply HighRegularPath.of_boundedVelocity c γ v hγ hv hr V
    (le_trans (norm_nonneg _) (hV 0 (by norm_num)))
  intro t ht i
  exact (norm_le_pi_norm (v t) i).trans (hV t ⟨ht.1,le_of_lt ht.2⟩)

end OccupancyPath

section PeriodTransport
variable {n s : ℕ}

/-- A literal exchange comparison: regular path of punctures, the
actual continued period columns, and the endpoint after restoring
the permuted row labels. The path ODE is explicit on every column
combination. No fixed coefficient is assumed. -/
structure HighExchangeTransport (n s : ℕ) (c : ℂ)
    (base : Fin n→ℂ)
    (basis : supported (K:=ℂ) (n-1) (s+1) ≃ₗ[ℂ] TopCoords n s)
    (R : supported (K:=ℂ) (n-1) (s+1)→ₗ[ℂ] supported (K:=ℂ) (n-1) (s+1)) where
  path : HighRegularPath n s c
  permutation : Equiv.Perm (Fin n)
  initial : path.position 0=base
  terminal : path.position 1=base ∘ permutation.symm
  transport : ℝ→supported (K:=ℂ) (n-1) (s+1)→ₗ[ℂ](Occ n (s+1)→ℂ)
  continuous : ∀ v,ContinuousOn (fun t=>transport t v) (Set.Icc 0 1)
  horizontal : ∀ t∈Set.Ico 0 1,∀ v,
    HasDerivWithinAt (fun τ=>transport τ v)
      (radialPathLinear c (path.position t) (path.velocity t) (transport t v)) (Set.Ici t) t
  initial_columns : ∀ v,transport 0 v=(basis v).val
  terminal_columns : ∀ v a,transport 1 v (permOcc permutation a)=(basis (R v)).val a

/-- The exchange fixes a polynomial radial solution's actual period
coefficients. This uses the real path comparison and actual Weyl
equivariance, plus the stated endpoint transport of the known columns. -/
theorem HighExchangeTransport.fixed (c : ℂ) (base : Fin n→ℂ)
    (basis : supported (K:=ℂ) (n-1) (s+1) ≃ₗ[ℂ] TopCoords n s)
    (R : supported (K:=ℂ) (n-1) (s+1)→ₗ[ℂ] supported (K:=ℂ) (n-1) (s+1))
    (P : HighExchangeTransport n s c base basis R)
    (f : radialPolynomialSpace c (occPairMatrix (n:=n) (s:=s)))
    (hf : polynomialEvaluation c occPairMatrix base f∈TopCoords n s)
    (heq : OccPermutationEquivariant f.val) :
    basis (R (basis.symm ⟨polynomialEvaluation c occPairMatrix base f,hf⟩)) =
      ⟨polynomialEvaluation c occPairMatrix base f,hf⟩ := by
  let v := basis.symm ⟨polynomialEvaluation c occPairMatrix base f,hf⟩
  have hv : basis v=⟨polynomialEvaluation c occPairMatrix base f,hf⟩ :=
    basis.apply_symm_apply _
  have h0 : polynomialPath f.val P.path.position 0=P.transport 0 v := by
    rw [P.initial_columns,hv]
    funext a
    change MvPolynomial.eval (P.path.position 0) (f.val a)=MvPolynomial.eval base (f.val a)
    rw [P.initial]
  have H := horizontal_path_unique c P.path
    (polynomialPath f.val P.path.position) (fun t=>P.transport t v)
    (polynomialPath_continuous c P.path f.val) (P.continuous v)
    (fun t ht=>polynomialPath_horizontal c P.path f.val f.property t ht)
    (fun t ht=>P.horizontal t ht v) h0 1 (by norm_num)
  change polynomialPath f.val P.path.position 1 = P.transport 1 v at H
  apply Subtype.ext
  funext a
  change (basis (R v)).val a=MvPolynomial.eval base (f.val a)
  rw [←P.terminal_columns,←H]
  change MvPolynomial.eval (P.path.position 1) (f.val (permOcc P.permutation a))=_
  rw [P.terminal]
  exact heq P.permutation a base

/-- Produce the actual period system required by the source
identification from genuine horizontal path transports. Its loop
property is now a theorem instead of an assumed fixedness condition. -/
def highPeriodSystem_from_transports (n s : ℕ) (c : ℂ)
    (base : Fin n→ℂ) (regular : Function.Injective base)
    (exchange : Exchange (K:=ℂ)) (exchangeData : ExchangeData exchange)
    (R : ℕ→(supported (K:=ℂ) (n-1) (s+1)→ₗ[ℂ] supported (K:=ℂ) (n-1) (s+1)))
    (rowData : ActualExchangeRows (n-1) (s+1) exchange R)
    (basis : supported (K:=ℂ) (n-1) (s+1) ≃ₗ[ℂ] TopCoords n s)
    (path : ∀ i,i+1<n-1→HighExchangeTransport n s c base basis (R i)) :
    HighPeriodSystem n s c where
  base := base
  regular := regular
  exchange := exchange
  exchangeData := exchangeData
  rows := R
  rowData := rowData
  basis := basis
  loop f hf he i hi := (path i hi).fixed c base basis (R i) f hf he


section ActualColumnFamilies
open AVCheck.ActualPeriodCoordinates
local instance (L t : ℕ) : DecidableEq (Composition L t) := Classical.decEq _

/-- True coordinate unit in the supported coefficient carrier. -/
def supportedUnit {L t : ℕ} (a : Composition L t) : supported (K:=ℂ) L t :=
  (supportedEquiv L t).symm (fun b=>if b=a then 1 else 0)

theorem supportedUnit_eval {L t : ℕ} (a b : Composition L t) :
    (supportedUnit a).val b.val=(if b=a then 1 else 0) := by
  change supportedEquiv L t ((supportedEquiv L t).symm (fun b=>if b=a then 1 else 0)) b=_
  rw [LinearEquiv.apply_symm_apply]

theorem supportedUnit_expansion {L t : ℕ} (v : supported (K:=ℂ) L t) :
    (∑ a : Composition L t, v.val a.val • supportedUnit a)=v := by
  apply supportedRestrict_injective L t
  funext b
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change (∑ a : Composition L t,v.val a.val*(supportedUnit a).val b.val)=v.val b.val
  simp only [supportedUnit_eval,mul_ite,mul_one,mul_zero]
  simp [Finset.sum_ite_eq]

/-- Columnwise transport assembles to a true linear map from the
supported coefficient vectors, with no assumed linear combination
derivative. -/
def columnTransport (C : Composition (n-1) (s+1)→ℝ→(Occ n (s+1)→ℂ))
    (t : ℝ) : supported (K:=ℂ) (n-1) (s+1)→ₗ[ℂ](Occ n (s+1)→ℂ) where
  toFun v := ∑ a, v.val a.val • C a t
  map_add' v w := by
    change (∑ a : Composition (n-1) (s+1),(v.val a.val+w.val a.val)•C a t)=_
    simp only [add_smul,Finset.sum_add_distrib]
  map_smul' c v := by
    change (∑ a : Composition (n-1) (s+1),(c*v.val a.val)•C a t)=_
    simp only [smul_smul,Finset.smul_sum]
    rfl

/-- Only differentiability and endpoint transport of individual
actual period columns are required. The general linear-combination
horizontal data follow by the finite sum rules. -/
def HighExchangeTransport.of_columns (c : ℂ) (base : Fin n→ℂ)
    (basis : supported (K:=ℂ) (n-1) (s+1) ≃ₗ[ℂ] TopCoords n s)
    (R : supported (K:=ℂ) (n-1) (s+1)→ₗ[ℂ] supported (K:=ℂ) (n-1) (s+1))
    (P : HighRegularPath n s c) (π : Equiv.Perm (Fin n))
    (h0 : P.position 0=base) (h1 : P.position 1=base ∘ π.symm)
    (C : Composition (n-1) (s+1)→ℝ→(Occ n (s+1)→ℂ))
    (hcont : ∀ a, ContinuousOn (C a) (Set.Icc 0 1))
    (hhor : ∀ t∈Set.Ico 0 1,∀ a,
      HasDerivWithinAt (C a) (radialPathLinear c (P.position t) (P.velocity t) (C a t)) (Set.Ici t) t)
    (hinit : ∀ a,C a 0=(basis (supportedUnit a)).val)
    (hend : ∀ a b,C a 1 (permOcc π b)=(basis (R (supportedUnit a))).val b) :
    HighExchangeTransport n s c base basis R := by
  refine {
    path := P
    permutation := π
    initial := h0
    terminal := h1
    transport := columnTransport C
    continuous := ?_
    horizontal := ?_
    initial_columns := ?_
    terminal_columns := ?_ }
  · intro v
    change ContinuousOn (fun t=>∑ a : Composition (n-1) (s+1), v.val a.val • C a t) _
    apply continuousOn_finset_sum
    intro a ha
    exact continuousOn_const.smul (hcont a)
  · intro t ht v
    change HasDerivWithinAt (fun τ=>∑ a : Composition (n-1) (s+1), v.val a.val • C a τ)
      (radialPathLinear c (P.position t) (P.velocity t)
        (∑ a : Composition (n-1) (s+1),v.val a.val • C a t)) _ _
    simp only [map_sum,map_smul]
    exact HasDerivWithinAt.sum (fun a _=>(hhor t ht a).const_smul (v.val a.val))
  · intro v
    change (∑ a : Composition (n-1) (s+1),v.val a.val • C a 0)=(basis v).val
    simp_rw [hinit]
    have H := congrArg Subtype.val (congrArg basis (supportedUnit_expansion v))
    simpa only [map_sum,map_smul,Submodule.coe_sum,Submodule.coe_smul] using H
  · intro v b
    change (∑ a : Composition (n-1) (s+1),v.val a.val • C a 1) (permOcc π b)=_
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hend]
    have H := congrArg (fun u : supported (K:=ℂ) (n-1) (s+1)=>(basis (R u)).val b)
      (supportedUnit_expansion v)
    simpa only [map_sum,map_smul,Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using H

/-- The period basis obtained from the actual omit-endpoint minor
returns exactly the given column when applied to a supported unit. -/
theorem periodBasis_from_minor_unit (L s : ℕ)
    (columns : Composition L (s+1)→Occ (L+1) (s+1)→ℂ)
    (hTop : ∀ a,contraction (columns a)=0)
    (hdet : (periodMinor L s columns).det≠0) (a : Composition L (s+1)) :
    (periodBasis_from_minor L s columns hTop hdet (supportedUnit a)).val=columns a := by
  change (∑ b : Composition L (s+1),(supportedUnit a).val b.val•columns b)=columns a
  rw [Finset.sum_eq_single a]
  · simp [supportedUnit_eval]
  · intro b hb hne
    simp [supportedUnit_eval,hne]
  · simp

/-- In particular, an exchange of the actual period columns
determined by the nonsingular minor constructs the needed transport
without postulating either an independent basis or combined-column
horizontal derivative. -/
def HighExchangeTransport.from_minor_columns (L s : ℕ) (c : ℂ) (base : Fin (L+1)→ℂ)
    (columns : Composition L (s+1)→Occ (L+1) (s+1)→ℂ)
    (hTop : ∀ a,contraction (columns a)=0) (hdet : (periodMinor L s columns).det≠0)
    (R : supported (K:=ℂ) L (s+1)→ₗ[ℂ] supported (K:=ℂ) L (s+1))
    (P : HighRegularPath (L+1) s c) (π : Equiv.Perm (Fin (L+1)))
    (h0 : P.position 0=base) (h1 : P.position 1=base ∘ π.symm)
    (C : Composition L (s+1)→ℝ→Occ (L+1) (s+1)→ℂ)
    (hcont : ∀ a,ContinuousOn (C a) (Set.Icc 0 1))
    (hhor : ∀ t∈Set.Ico 0 1,∀ a,HasDerivWithinAt (C a)
      (radialPathLinear c (P.position t) (P.velocity t) (C a t)) (Set.Ici t) t)
    (hinit : ∀ a,C a 0=columns a)
    (hend : ∀ a b,C a 1 (permOcc π b)=
      (periodBasis_from_minor L s columns hTop hdet (R (supportedUnit a))).val b) :
    HighExchangeTransport (L+1) s c base (periodBasis_from_minor L s columns hTop hdet) R :=
  HighExchangeTransport.of_columns c base _ R P π h0 h1 C hcont hhor
    (fun a=>(hinit a).trans (periodBasis_from_minor_unit L s columns hTop hdet a).symm) hend

end ActualColumnFamilies

section AnalyticContinuation
open AVCheck.ActualTransportODE AVCheck.ActualHorizontalTransport
local instance (L t : ℕ) : DecidableEq (Composition L t) := Classical.decEq _

/-- Exact comparison data before the continuation in the exponent.
The endpoint branch integrals are analytic for Re c>0, and actual
horizontal path integrals are compared only at real c>2. This is
strictly weaker than assuming horizontal transport at the final
nonintegral parameter. -/
structure HighAnalyticExchange (n s : ℕ) (c : ℂ)
    (base : Fin n→ℂ)
    (basis : supported (K:=ℂ) (n-1) (s+1) ≃ₗ[ℂ] TopCoords n s)
    (R : supported (K:=ℂ) (n-1) (s+1)→ₗ[ℂ] supported (K:=ℂ) (n-1) (s+1)) where
  position : ℝ→Fin n→ℂ
  velocity : ℝ→Fin n→ℂ
  position_continuous : ContinuousOn position (Set.Icc 0 1)
  velocity_continuous : ContinuousOn velocity (Set.Icc 0 1)
  regular : ∀ t∈Set.Icc 0 1,Function.Injective (position t)
  differentiable : ∀ t∈Set.Ioo 0 1,∀ i,
    HasDerivAt (fun τ=>position τ i) (velocity t i) t
  permutation : Equiv.Perm (Fin n)
  initial_position : position 0=base
  terminal_position : position 1=base ∘ permutation.symm
  initial : Composition (n-1) (s+1)→ℂ→Occ n (s+1)→ℂ
  endpoint : Composition (n-1) (s+1)→ℂ→Occ n (s+1)→ℂ
  initial_analytic : ∀ a,AnalyticOnNhd ℂ (initial a) rightHalfPlane
  endpoint_analytic : ∀ a,AnalyticOnNhd ℂ (endpoint a) rightHalfPlane
  horizontal_real : ∀ a (r : ℝ),2<r →
    ∃ U : ℝ→Occ n (s+1)→ℂ,
      RadialPathSolution 1 position velocity occPairMatrix (r:ℂ) U ∧
        U 0=initial a r ∧ U 1=endpoint a r
  initial_column : ∀ a,initial a c=(basis (supportedUnit a)).val
  endpoint_column : ∀ a b,endpoint a c (permOcc permutation b)=(basis (R (supportedUnit a))).val b

/-- The actual Picard transport at the final nonintegral parameter
takes each genuine period column to the continued endpoint, as a
consequence of the complex-parameter identity theorem. -/
theorem HighAnalyticExchange.column_transport (c : ℂ) (hc : c∈rightHalfPlane)
    (base : Fin n→ℂ)
    (basis : supported (K:=ℂ) (n-1) (s+1) ≃ₗ[ℂ] TopCoords n s)
    (R : supported (K:=ℂ) (n-1) (s+1)→ₗ[ℂ] supported (K:=ℂ) (n-1) (s+1))
    (P : HighAnalyticExchange n s c base basis R)
    (a : Composition (n-1) (s+1)) :
    transport (radialPathOperator 1 P.position P.velocity occPairMatrix)
      c 1 (basis (supportedUnit a)).val = P.endpoint a c := by
  have H := radialPath_horizontal_analytic_continuation 1 (by norm_num)
    P.position P.velocity occPairMatrix P.position_continuous P.velocity_continuous P.regular
    (P.initial a) (P.endpoint a) (P.initial_analytic a) (P.endpoint_analytic a)
    (P.horizontal_real a) hc
  change P.endpoint a c = transport (radialPathOperator 1 P.position P.velocity occPairMatrix)
    c 1 (P.initial a c) at H
  rw [P.initial_column] at H
  exact H.symm

theorem HighAnalyticExchange.combination_transport (c : ℂ) (hc : c∈rightHalfPlane)
    (base : Fin n→ℂ)
    (basis : supported (K:=ℂ) (n-1) (s+1) ≃ₗ[ℂ] TopCoords n s)
    (R : supported (K:=ℂ) (n-1) (s+1)→ₗ[ℂ] supported (K:=ℂ) (n-1) (s+1))
    (P : HighAnalyticExchange n s c base basis R)
    (w : supported (K:=ℂ) (n-1) (s+1)) (b : Occ n (s+1)) :
    transport (radialPathOperator 1 P.position P.velocity occPairMatrix)
      c 1 (basis w).val (permOcc P.permutation b) = (basis (R w)).val b := by
  conv_lhs => rw [←supportedUnit_expansion w]
  conv_rhs => rw [←supportedUnit_expansion w]
  simp only [map_sum,map_smul,Submodule.coe_sum,Submodule.coe_smul,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [P.column_transport c hc base basis R a,P.endpoint_column]

/-- Single-valued Weyl-equivariant polynomial solutions have fixed
period coordinates under the genuine holomorphically continued
exchange.  All ODE uniqueness and continuation steps are internal
theorems; only the concrete transported-column endpoint comparison
and real-c horizontal identity are supplied as geometric data. -/
theorem HighAnalyticExchange.fixed (c : ℂ) (hc : c∈rightHalfPlane)
    (base : Fin n→ℂ)
    (basis : supported (K:=ℂ) (n-1) (s+1) ≃ₗ[ℂ] TopCoords n s)
    (R : supported (K:=ℂ) (n-1) (s+1)→ₗ[ℂ] supported (K:=ℂ) (n-1) (s+1))
    (P : HighAnalyticExchange n s c base basis R)
    (f : radialPolynomialSpace c (occPairMatrix (n:=n) (s:=s)))
    (hf : polynomialEvaluation c occPairMatrix base f∈TopCoords n s)
    (heq : OccPermutationEquivariant f.val) :
    basis (R (basis.symm ⟨polynomialEvaluation c occPairMatrix base f,hf⟩)) =
      ⟨polynomialEvaluation c occPairMatrix base f,hf⟩ := by
  let w := basis.symm ⟨polynomialEvaluation c occPairMatrix base f,hf⟩
  have hw : basis w=⟨polynomialEvaluation c occPairMatrix base f,hf⟩ :=
    basis.apply_symm_apply _
  have H := polynomial_radialPath_transport 1 (by norm_num) P.position P.velocity
    occPairMatrix c f.val P.position_continuous P.velocity_continuous P.regular P.differentiable
    f.property (show (1:ℝ)∈Set.Icc 0 1 by norm_num)
  change (fun a=>MvPolynomial.eval (P.position 1) (f.val a)) =
    transport (radialPathOperator 1 P.position P.velocity occPairMatrix) c 1
      (fun a=>MvPolynomial.eval (P.position 0) (f.val a)) at H
  rw [P.initial_position,P.terminal_position] at H
  have hstart : (fun a=>MvPolynomial.eval base (f.val a))=(basis w).val :=
    (congrArg Subtype.val hw).symm
  rw [hstart] at H
  apply Subtype.ext
  funext b
  change (basis (R w)).val b=MvPolynomial.eval base (f.val b)
  rw [←P.combination_transport c hc base basis R w b,←H]
  exact heq P.permutation b base

def highPeriodSystem_from_analytic_transports (n s : ℕ) (c : ℂ) (hc : c∈rightHalfPlane)
    (base : Fin n→ℂ) (regular : Function.Injective base)
    (exchange : Exchange (K:=ℂ)) (exchangeData : ExchangeData exchange)
    (R : ℕ→(supported (K:=ℂ) (n-1) (s+1)→ₗ[ℂ] supported (K:=ℂ) (n-1) (s+1)))
    (rowData : ActualExchangeRows (n-1) (s+1) exchange R)
    (basis : supported (K:=ℂ) (n-1) (s+1) ≃ₗ[ℂ] TopCoords n s)
    (paths : ∀ i,i+1<n-1→HighAnalyticExchange n s c base basis (R i)) :
    HighPeriodSystem n s c where
  base := base
  regular := regular
  exchange := exchange
  exchangeData := exchangeData
  rows := R
  rowData := rowData
  basis := basis
  loop f hf he i hi := (paths i hi).fixed c hc base basis (R i) f hf he

end AnalyticContinuation

section PiecewiseAnalytic
open AVCheck.ActualTransportODE AVCheck.ActualHorizontalTransport
local instance (L t : ℕ) : DecidableEq (Composition L t) := Classical.decEq _

/-- One actual regular smooth segment of a finite exchange motion. -/
structure ConcreteRadialStage (n : ℕ) where
  duration : ℝ
  duration_nonneg : 0≤duration
  position : ℝ→Fin n→ℂ
  velocity : ℝ→Fin n→ℂ
  position_continuous : ContinuousOn position (Set.Icc 0 duration)
  velocity_continuous : ContinuousOn velocity (Set.Icc 0 duration)
  regular : ∀ t∈Set.Icc 0 duration,Function.Injective (position t)
  differentiable : ∀ t∈Set.Ioo 0 duration,∀ i,HasDerivAt (fun τ=>position τ i) (velocity t i) t

def ConcreteRadialStage.operator (s : ℕ) (P : ConcreteRadialStage n) :
    TransportStage (Occ n (s+1)→ℂ) :=
  makeRadialStage P.duration P.duration_nonneg P.position P.velocity occPairMatrix
    P.position_continuous P.velocity_continuous P.regular

/-- Position matching across all stages, including the initial and final
configuration, before row labels are restored. -/
def PositionsJoin : List (ConcreteRadialStage n) → (Fin n→ℂ) → (Fin n→ℂ) → Prop
  | [], x, y => x=y
  | P::Ps, x, y => P.position 0=x ∧ PositionsJoin Ps (P.position P.duration) y

theorem polynomial_followsStages (c : ℂ) (paths : List (ConcreteRadialStage n))
    (x y : Fin n→ℂ) (hjoin : PositionsJoin paths x y)
    (f : Occ n (s+1)→MP (Fin n)) (rad : RadialSolution c occPairMatrix f) :
    FollowsStages c (paths.map (ConcreteRadialStage.operator s))
      (fun a=>MvPolynomial.eval x (f a)) (fun a=>MvPolynomial.eval y (f a)) := by
  induction paths generalizing x y with
  | nil =>
    change x=y at hjoin
    subst y
    rfl
  | cons P Ps ih =>
    obtain ⟨hP,hPs⟩ := hjoin
    have h := polynomial_radialPathSolution P.duration P.position P.velocity occPairMatrix c f
      P.position_continuous P.regular P.differentiable rad
    refine ⟨(fun t a=>MvPolynomial.eval (P.position t) (f a)), h.1, ?_, ?_, ?_⟩
    · ext a
      change MvPolynomial.eval (P.position 0) (f a)=MvPolynomial.eval x (f a)
      rw [hP]
    · intro t ht
      exact radialPathSolution_hasDerivAt _ _ _ _ _ _ h t ht
    · exact ih _ y hPs

/-- Finite piecewise smooth exchange geometry with literal analytic
weighted-period endpoints. The only horizontal input is the
real-c>2 sequence of genuine path derivatives on the finite stages. -/
structure HighPiecewiseExchange (n s : ℕ) (c : ℂ)
    (base : Fin n→ℂ)
    (basis : supported (K:=ℂ) (n-1) (s+1) ≃ₗ[ℂ] TopCoords n s)
    (R : supported (K:=ℂ) (n-1) (s+1)→ₗ[ℂ] supported (K:=ℂ) (n-1) (s+1)) where
  stages : List (ConcreteRadialStage n)
  permutation : Equiv.Perm (Fin n)
  joins : PositionsJoin stages base (base ∘ permutation.symm)
  initial : Composition (n-1) (s+1)→ℂ→Occ n (s+1)→ℂ
  endpoint : Composition (n-1) (s+1)→ℂ→Occ n (s+1)→ℂ
  initial_analytic : ∀ a,AnalyticOnNhd ℂ (initial a) rightHalfPlane
  endpoint_analytic : ∀ a,AnalyticOnNhd ℂ (endpoint a) rightHalfPlane
  horizontal_real : ∀ a (r : ℝ),2<r →
    FollowsStages (r:ℂ) (stages.map (ConcreteRadialStage.operator s))
      (initial a r) (endpoint a r)
  initial_column : ∀ a,initial a c=(basis (supportedUnit a)).val
  endpoint_column : ∀ a b,endpoint a c (permOcc permutation b)=(basis (R (supportedUnit a))).val b

theorem HighPiecewiseExchange.column_transport (c : ℂ) (hc : c∈rightHalfPlane)
    (base : Fin n→ℂ)
    (basis : supported (K:=ℂ) (n-1) (s+1) ≃ₗ[ℂ] TopCoords n s)
    (R : supported (K:=ℂ) (n-1) (s+1)→ₗ[ℂ] supported (K:=ℂ) (n-1) (s+1))
    (P : HighPiecewiseExchange n s c base basis R) (a : Composition (n-1) (s+1)) :
    chainTransport (P.stages.map (ConcreteRadialStage.operator s))
      c (basis (supportedUnit a)).val=P.endpoint a c := by
  have H := chainTransport_horizontal_continuation (P.stages.map (ConcreteRadialStage.operator s))
    (P.initial a) (P.endpoint a) (P.initial_analytic a) (P.endpoint_analytic a) (P.horizontal_real a) hc
  change P.endpoint a c = chainTransport (P.stages.map (ConcreteRadialStage.operator s)) c
    (P.initial a c) at H
  rw [P.initial_column] at H
  exact H.symm

theorem HighPiecewiseExchange.combination_transport (c : ℂ) (hc : c∈rightHalfPlane)
    (base : Fin n→ℂ)
    (basis : supported (K:=ℂ) (n-1) (s+1) ≃ₗ[ℂ] TopCoords n s)
    (R : supported (K:=ℂ) (n-1) (s+1)→ₗ[ℂ] supported (K:=ℂ) (n-1) (s+1))
    (P : HighPiecewiseExchange n s c base basis R)
    (w : supported (K:=ℂ) (n-1) (s+1)) (b : Occ n (s+1)) :
    chainTransport (P.stages.map (ConcreteRadialStage.operator s))
      c (basis w).val (permOcc P.permutation b)=(basis (R w)).val b := by
  conv_lhs => rw [←supportedUnit_expansion w]
  conv_rhs => rw [←supportedUnit_expansion w]
  simp only [map_sum,map_smul,Submodule.coe_sum,Submodule.coe_smul,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [P.column_transport c hc base basis R a,P.endpoint_column]

/-- Piecewise horizontal transport followed by the actual exchange
matrix fixes the genuine polynomial period coordinates. The proof
does not require a globally differentiable parametrization. -/
theorem HighPiecewiseExchange.fixed (c : ℂ) (hc : c∈rightHalfPlane)
    (base : Fin n→ℂ)
    (basis : supported (K:=ℂ) (n-1) (s+1) ≃ₗ[ℂ] TopCoords n s)
    (R : supported (K:=ℂ) (n-1) (s+1)→ₗ[ℂ] supported (K:=ℂ) (n-1) (s+1))
    (P : HighPiecewiseExchange n s c base basis R)
    (f : radialPolynomialSpace c (occPairMatrix (n:=n) (s:=s)))
    (hf : polynomialEvaluation c occPairMatrix base f∈TopCoords n s)
    (heq : OccPermutationEquivariant f.val) :
    basis (R (basis.symm ⟨polynomialEvaluation c occPairMatrix base f,hf⟩)) =
      ⟨polynomialEvaluation c occPairMatrix base f,hf⟩ := by
  let w := basis.symm ⟨polynomialEvaluation c occPairMatrix base f,hf⟩
  have hw : basis w=⟨polynomialEvaluation c occPairMatrix base f,hf⟩ :=
    basis.apply_symm_apply _
  have H := followsStages_eq_transport c (P.stages.map (ConcreteRadialStage.operator s)) _ _
    (polynomial_followsStages c P.stages base _ P.joins f.val f.property)
  have hstart : (fun a=>MvPolynomial.eval base (f.val a))=(basis w).val :=
    (congrArg Subtype.val hw).symm
  rw [hstart] at H
  apply Subtype.ext
  funext b
  change (basis (R w)).val b=MvPolynomial.eval base (f.val b)
  rw [←P.combination_transport c hc base basis R w b,←H]
  exact heq P.permutation b base

def highPeriodSystem_from_piecewise_transports (n s : ℕ) (c : ℂ) (hc : c∈rightHalfPlane)
    (base : Fin n→ℂ) (regular : Function.Injective base)
    (exchange : Exchange (K:=ℂ)) (exchangeData : ExchangeData exchange)
    (R : ℕ→(supported (K:=ℂ) (n-1) (s+1)→ₗ[ℂ] supported (K:=ℂ) (n-1) (s+1)))
    (rowData : ActualExchangeRows (n-1) (s+1) exchange R)
    (basis : supported (K:=ℂ) (n-1) (s+1) ≃ₗ[ℂ] TopCoords n s)
    (paths : ∀ i,i+1<n-1→HighPiecewiseExchange n s c base basis (R i)) :
    HighPeriodSystem n s c where
  base := base
  regular := regular
  exchange := exchange
  exchangeData := exchangeData
  rows := R
  rowData := rowData
  basis := basis
  loop f hf he i hi := (paths i hi).fixed c hc base basis (R i) f hf he

/-- Use actual weighted-period endpoints, whose analyticity is proved
in the transport module, to supply the piecewise exchange comparison.
No abstract analytic columns are assumed. -/
def HighPiecewiseExchange.of_weightedEndpoints {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (c : ℂ) (base : Fin n→ℂ)
    (basis : supported (K:=ℂ) (n-1) (s+1) ≃ₗ[ℂ] TopCoords n s)
    (R : supported (K:=ℂ) (n-1) (s+1)→ₗ[ℂ] supported (K:=ℂ) (n-1) (s+1))
    (paths : List (ConcreteRadialStage n)) (π : Equiv.Perm (Fin n))
    (joins : PositionsJoin paths base (base ∘ π.symm))
    (initial : Composition (n-1) (s+1)→WeightedPeriodEndpoint (Occ n (s+1)) X)
    (endpoint : Composition (n-1) (s+1)→WeightedPeriodEndpoint (Occ n (s+1)) Y)
    (hreal : ∀ a (r : ℝ),2<r →
      FollowsStages (r:ℂ) (paths.map (ConcreteRadialStage.operator s))
        ((initial a).value r) ((endpoint a).value r))
    (h0 : ∀ a,(initial a).value c=(basis (supportedUnit a)).val)
    (h1 : ∀ a b,(endpoint a).value c (permOcc π b)=(basis (R (supportedUnit a))).val b) :
    HighPiecewiseExchange n s c base basis R where
  stages := paths
  permutation := π
  joins := joins
  initial a := (initial a).value
  endpoint a := (endpoint a).value
  initial_analytic a := weightedPeriodEndpoint_holomorphic (initial a)
  endpoint_analytic a := weightedPeriodEndpoint_holomorphic (endpoint a)
  horizontal_real := hreal
  initial_column := h0
  endpoint_column := h1

end PiecewiseAnalytic


end PeriodTransport
end
end AVCheck.ActualHighExchangePath
