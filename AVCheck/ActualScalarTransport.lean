import AVCheck.ActualHighExchangePath
import AVCheck.ActualMovingContour

/-! Exact common complex scalar motion of the punctures. The radial
matrix contracts to the literal occupancy Casimir; on the
contraction-zero top space it is a scalar, giving the actual
exponential inverse-rotation transport. -/
namespace AVCheck.ActualScalarTransport
noncomputable section
open Set Filter Complex
open scoped Topology BigOperators
open AVCheck.ActualTransportODE AVCheck.ActualHighExchangePath
open AVCheck.ActualHighIdentification AVCheck.ActualTopSymbol
open AVCheck.ActualSymmetricWeights AVCheck.ActualOccupancyCasimir
open AVCheck.ActualMovingContour.ExchangeParams
set_option maxHeartbeats 300000

variable {d n : ℕ}

/-- Literal Euler contraction of the symmetric root-pair action,
valid for every occupation vector, without a top hypothesis. -/
theorem occupancy_euler_contraction (x : Fin d→ℂ) (hx : Function.Injective x)
    (f : Occ d (n+1)→ℂ) (a : Occ d (n+1)) :
    (∑ i, ∑ j∈Finset.univ.erase i,
      (x i/(x i-x j))*rootPairValue f a i j) = occupancyCasimir f a := by
  classical
  let T : Fin d→Fin d→ℂ := fun i j => rootPairValue f a i j
  let D : Fin d→ℂ := fun i => AVCheck.Symbols.rowSum (AVCheck.Symbols.flux x T) i
  have H := AVCheck.Symbols.radial_euler x D T (1:ℂ) hx
    (occ_rootPair_symm f a) (rootPairValue_self f a) (fun i=>by simp [D])
  simp only [D,AVCheck.Symbols.rowSum,AVCheck.Symbols.flux,smul_eq_mul] at H
  change (∑ i, x i*∑ j, (x i-x j)⁻¹*rootPairValue f a i j) =
    (1/2:ℂ)*(∑ i,∑ j,rootPairValue f a i j) at H
  rw [rootPairValue_sum] at H
  calc
    _ = ∑ i, x i*∑ j, (x i-x j)⁻¹*rootPairValue f a i j := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_erase_add Finset.univ
        (fun j=> (x i-x j)⁻¹*rootPairValue f a i j) (Finset.mem_univ i)]
      simp only [sub_self,inv_zero,zero_mul,add_zero,Finset.mul_sum,div_eq_mul_inv,mul_assoc]
    _ = _ := by linear_combination H

/-- Common exponential scalar path; the moving velocity is the
literal derivative, not a prescribed scalar connection. -/
def scalarPosition (ell : ℂ) (x : Fin d→ℂ) (t : ℝ) (i : Fin d) : ℂ :=
  Complex.exp ((t:ℂ)*ell)*x i

def scalarVelocity (ell : ℂ) (x : Fin d→ℂ) (t : ℝ) (i : Fin d) : ℂ :=
  ell*scalarPosition ell x t i

theorem scalarPosition_continuous (ell : ℂ) (x : Fin d→ℂ) :
    Continuous (scalarPosition ell x) := by
  apply continuous_pi
  intro i
  unfold scalarPosition
  fun_prop

theorem scalarVelocity_continuous (ell : ℂ) (x : Fin d→ℂ) :
    Continuous (scalarVelocity ell x) := by
  apply continuous_pi
  intro i
  exact continuous_const.mul ((continuous_apply i).comp (scalarPosition_continuous ell x))

theorem scalarPosition_injective (ell : ℂ) (x : Fin d→ℂ) (hx : Function.Injective x) (t : ℝ) :
    Function.Injective (scalarPosition ell x t) := by
  intro i j hij
  apply hx
  exact mul_left_cancel₀ (Complex.exp_ne_zero ((t:ℂ)*ell)) hij

theorem scalarPosition_hasDerivAt (ell : ℂ) (x : Fin d→ℂ) (t : ℝ) (i : Fin d) :
    HasDerivAt (fun s => scalarPosition ell x s i) (scalarVelocity ell x t i) t := by
  have H := (hasDerivAt_ofReal t).mul_const ell
  have E := (Complex.hasDerivAt_exp ((t:ℂ)*ell)).hasFDerivAt.restrictScalars ℝ
  have H' := (E.comp_hasDerivAt t H).mul_const (x i)
  convert H' using 1
  · simp [scalarVelocity,scalarPosition]
    ring

def scalarConcreteStage (ell : ℂ) (x : Fin d→ℂ) (hx : Function.Injective x) :
    ConcreteRadialStage d where
  duration := 1
  duration_nonneg := zero_le_one
  position := scalarPosition ell x
  velocity := scalarVelocity ell x
  position_continuous := (scalarPosition_continuous ell x).continuousOn
  velocity_continuous := (scalarVelocity_continuous ell x).continuousOn
  regular := fun t _ => scalarPosition_injective ell x hx t
  differentiable := fun t _ i => scalarPosition_hasDerivAt ell x t i

@[simp] theorem scalarPosition_zero (ell : ℂ) (x : Fin d→ℂ) :
    scalarPosition ell x 0=x := by funext i; simp [scalarPosition]

@[simp] theorem scalarPosition_one (ell : ℂ) (x : Fin d→ℂ) :
    scalarPosition ell x 1=Complex.exp ell • x := by funext i; simp [scalarPosition,Pi.smul_apply,smul_eq_mul]

theorem scalarConcreteStage_join (ell : ℂ) (x : Fin d→ℂ) (hx : Function.Injective x) :
    PositionsJoin [scalarConcreteStage ell x hx] x (Complex.exp ell • x) := by
  exact ⟨scalarPosition_zero ell x,scalarPosition_one ell x⟩

/-- Cancellation of the common scalar from the actual puncture
coefficient. The only remaining factor is the logarithmic speed ℓ. -/
theorem scalarVelocity_ratio (ell : ℂ) (x : Fin d→ℂ) (hx : Function.Injective x)
    (t : ℝ) (i j : Fin d) (hij : i≠j) :
    scalarVelocity ell x t i/(scalarPosition ell x t i-scalarPosition ell x t j) =
      ell*(x i/(x i-x j)) := by
  unfold scalarVelocity scalarPosition
  rw [← mul_sub]
  have hn : x i-x j≠0 := sub_ne_zero.mpr (hx.ne hij)
  field_simp [Complex.exp_ne_zero ((t:ℂ)*ell),hn]
  ring

/-- Exact actual scalar-motion radial operator, on any row. -/
theorem scalarRadialOperator_casimir (ell : ℂ) (x : Fin d→ℂ) (hx : Function.Injective x)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (f : Occ d (n+1)→ℂ) (a : Occ d (n+1)) :
    radialPathOperator 1 (scalarPosition ell x) (scalarVelocity ell x) occPairMatrix t f a =
      ell*occupancyCasimir f a := by
  rw [radialPathOperator_apply 1 _ _ _ t ht]
  simp_rw [occPairMatrix_apply]
  calc
    _ = ell*(∑ i, ∑ j∈Finset.univ.erase i, (x i/(x i-x j))*rootPairValue f a i j) := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [scalarVelocity_ratio ell x hx t i j (Ne.symm (Finset.mem_erase.mp hj).1)]
      ring
    _ = _ := by rw [occupancy_euler_contraction x hx]

/-- On the actual contraction-zero top space the Casimir
eigenvalue is (n+1)(d+n). -/
theorem scalarRadialOperator_top (ell : ℂ) (x : Fin d→ℂ) (hx : Function.Injective x)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (f : Occ d (n+1)→ℂ)
    (hf : contraction f=0) :
    radialPathOperator 1 (scalarPosition ell x) (scalarVelocity ell x) occPairMatrix t f =
      (ell*(((n:ℂ)+1)*((d:ℂ)+n))) • f := by
  funext a
  rw [scalarRadialOperator_casimir ell x hx t ht,occupancyCasimir_factorization,hf,map_zero,
      Pi.zero_apply,sub_zero,Pi.smul_apply,smul_eq_mul]
  ring

/-- Actual exponential solution on the top space during common
scalar motion. No inferred eigenvector equation is assumed. -/
def scalarTopCurve (ell c : ℂ) (f : Occ d (n+1)→ℂ) (t : ℝ) : Occ d (n+1)→ℂ :=
  Complex.exp ((t:ℂ)*(c*ell*(((n:ℂ)+1)*((d:ℂ)+n)))) • f

theorem scalarTopCurve_zero (ell c : ℂ) (f : Occ d (n+1)→ℂ) :
    scalarTopCurve ell c f 0=f := by simp [scalarTopCurve]

theorem scalarTopCurve_one (ell c : ℂ) (f : Occ d (n+1)→ℂ) :
    scalarTopCurve ell c f 1=Complex.exp (c*ell*(((n:ℂ)+1)*((d:ℂ)+n))) • f := by
  simp [scalarTopCurve]

theorem scalarTopCurve_top (ell c : ℂ) (f : Occ d (n+1)→ℂ)
    (hf : contraction f=0) (t : ℝ) :
    contraction (scalarTopCurve ell c f t)=0 := by
  simp [scalarTopCurve,hf]

theorem scalarTopCurve_radialPathSolution (ell c : ℂ) (x : Fin d→ℂ) (hx : Function.Injective x)
    (f : Occ d (n+1)→ℂ) (hf : contraction f=0) :
    RadialPathSolution 1 (scalarPosition ell x) (scalarVelocity ell x) occPairMatrix c
      (scalarTopCurve ell c f) := by
  let K := c*ell*(((n:ℂ)+1)*((d:ℂ)+n))
  constructor
  · apply Continuous.continuousOn
    apply continuous_pi
    intro a
    change Continuous (fun t : ℝ => Complex.exp ((t:ℂ)*K)*f a)
    fun_prop
  · intro t ht a
    have H := (hasDerivAt_ofReal t).mul_const K
    have E := (Complex.hasDerivAt_exp ((t:ℂ)*K)).hasFDerivAt.restrictScalars ℝ
    have H' := (E.comp_hasDerivAt t H).mul_const (f a)
    have Hb := scalarRadialOperator_top ell x hx t ⟨ht.1.le,ht.2.le⟩
      (scalarTopCurve ell c f t) (scalarTopCurve_top ell c f hf t)
    rw [← radialPathOperator_apply 1 _ _ _ t ⟨ht.1.le,ht.2.le⟩,Hb]
    convert H' using 1
    · simp [scalarTopCurve,K,Pi.smul_apply,smul_eq_mul]
      ring

/-- Exact scalar stage transport on the true top space. -/
theorem scalarConcreteStage_top_transport (ell c : ℂ) (x : Fin d→ℂ) (hx : Function.Injective x)
    (f : Occ d (n+1)→ℂ) (hf : contraction f=0) :
    stageTransport ((scalarConcreteStage ell x hx).operator n) c f =
      Complex.exp (c*ell*(((n:ℂ)+1)*((d:ℂ)+n))) • f := by
  have H := radialPath_transport 1 (by norm_num) (scalarPosition ell x) (scalarVelocity ell x)
    occPairMatrix (scalarPosition_continuous ell x).continuousOn (scalarVelocity_continuous ell x).continuousOn
    (fun t _ => scalarPosition_injective ell x hx t) c _
    (scalarTopCurve_radialPathSolution ell c x hx f hf)
    (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  rw [scalarTopCurve_zero,scalarTopCurve_one] at H
  exact H.symm

theorem scalarConcreteStage_top_followsStages (ell c : ℂ) (x : Fin d→ℂ) (hx : Function.Injective x)
    (f : Occ d (n+1)→ℂ) (hf : contraction f=0) :
    FollowsStages c ([(scalarConcreteStage ell x hx).operator n]) f
      (Complex.exp (c*ell*(((n:ℂ)+1)*((d:ℂ)+n))) • f) := by
  have h := scalarTopCurve_radialPathSolution ell c x hx f hf
  refine ⟨scalarTopCurve ell c f,h.1,scalarTopCurve_zero ell c f,?_,?_⟩
  · intro t ht
    exact radialPathSolution_hasDerivAt _ _ _ _ _ _ h t ht
  · exact scalarTopCurve_one ell c f

end
end AVCheck.ActualScalarTransport
