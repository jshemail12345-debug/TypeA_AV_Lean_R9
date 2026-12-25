import AVCheck.ActualBinomialSeries

/-! The actual generalized-binomial characteristic series from the
    primary eigenvalues, and its integration into the high symbol.
    No characteristic-root coefficient identity or fractional-power
    equation is assumed. -/

namespace AVCheck.ActualHighSeries

open scoped BigOperators
open AVCheck.High AVCheck.ActualSymmetric AVCheck.ActualHighPrimary
open AVCheck.CommonLocus AVCheck.ActualPrimaryLocus AVCheck.ActualBinomialSeries
open Polynomial

variable {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E] {p : ℕ}
variable (J : PrimaryData I p)

def eigenvalueCopies (u : I → ℂ) : JointIndex J → ℂ := fun x => u x.1

/-- Literal generalized binomial product with each eigenvalue
    occurring once for every coordinate of its primary space. -/
noncomputable def primarySeries (c : ℂ) (u : I → ℂ) : PowerSeries ℂ :=
  genProduct c (eigenvalueCopies J u)

noncomputable def primarySeriesCoeff (c : ℂ) (u : I → ℂ) : ℕ → ℂ :=
  fun i => PowerSeries.coeff ℂ i (primarySeries J c u)

theorem ordinaryPrimary_eq_detFactor (u : I → ℂ) :
    ordinaryProduct (eigenvalueCopies J u) =
      (primaryDetFactor u (fun i => (J.rows i).sum) : PowerSeries ℂ) := by
  rw [ordinaryProduct,Fintype.prod_sigma,primaryDetFactor,
    ←Polynomial.coeToPowerSeries.ringHom_apply,map_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp only [eigenvalueCopies,Finset.prod_const,Finset.card_univ,jointIndex_card_inner,
    Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_pow,Polynomial.coe_sub,
    Polynomial.coe_one,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X]

theorem primarySeries_mk (c : ℂ) (u : I → ℂ) :
    PowerSeries.mk (primarySeriesCoeff J c u) = primarySeries J c u := by
  apply PowerSeries.ext
  intro k
  rw [PowerSeries.coeff_mk]
  rfl

theorem primarySeries_const (c : ℂ) (u : I → ℂ) :
    primarySeriesCoeff J c u 0 = 1 := by
  rw [primarySeriesCoeff,PowerSeries.coeff_zero_eq_constantCoeff_apply,primarySeries]
  exact genProduct_const _ _

/-- The characteristic series has the exact defining rational-power
    relation, proven for the actual generalized binomial product. -/
theorem primarySeries_power_relation (q : ℕ) (hp : 0<p) (u : I → ℂ) :
    (PowerSeries.mk (primarySeriesCoeff J ((q:ℂ)/(p:ℂ)) u))^p =
      (primaryDetFactor u (fun i => (J.rows i).sum) : PowerSeries ℂ)^q := by
  rw [primarySeries_mk,primarySeries,
    genProduct_power_relation p q _ (by
      have h : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      field_simp) _,
    ordinaryPrimary_eq_detFactor]

variable {M : I → Type*} [∀ i,AddCommGroup (M i)] [∀ i,Module ℂ (M i)]

/-- The power relation holds with the actual det(1-zT), via the real
    Jordan decomposition determinant theorem. -/
theorem primarySeries_actual_power_relation {n : ℕ}
    (N : ∀ i,Module.End ℂ (M i)) (BJ : JordanIdentifications J M N)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] ((i:I) → M i))
    (T : Module.End ℂ (Fin n→ℂ)) (u : I → ℂ)
    (hT : ∀ i w, e (T w) i = shiftedBlock N u i (e w i))
    (q : ℕ) (hp : 0<p) :
    (PowerSeries.mk (primarySeriesCoeff J ((q:ℂ)/(p:ℂ)) u))^p =
      (operatorDetPoly T : PowerSeries ℂ)^q := by
  rw [actual_primary_det_factor J N BJ e T u hT]
  exact primarySeries_power_relation J q hp u

/-- In the concentrated case, identify the actual generalized binomial
    series after shift with the finite characteristic root coefficients.
    This discharges the hCoeff proof obligation by the actual determinant
    and normalized-root uniqueness, not an external fractional-power rule. -/
theorem primarySeries_shifted_coeff {n : ℕ}
    (N : ∀ i,Module.End ℂ (M i)) (BJ : JordanIdentifications J M N)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] ((i:I) → M i))
    (T : Module.End ℂ (Fin n→ℂ)) (u : I → ℂ)
    (hT : ∀ i w, e (T w) i = shiftedBlock N u i (e w i))
    (q : ℕ) (hp : 0<p) (b : I)
    (hd : ∀ i≠b, J.d i=0) :
    primarySeriesCoeff J ((q:ℂ)/(p:ℂ)) (fun i => u i-u b) =
      rootCoeff (blockRoots (fun i => u i-u b) J.a q b) := by
  apply actual_shifted_H_coeff J N BJ e T u hT q hp b hd
  · exact primarySeries_const J _ _
  · exact primarySeries_actual_power_relation J N BJ e (T-u b•1)
      (fun i => u i-u b) (shifted_primary_intertwining e T N u b hT) q hp

theorem genSeries_zero_root (c : ℂ) : genSeries c (0:ℂ) = 1 := by
  apply PowerSeries.ext
  intro k
  rw [genSeries_coeff,PowerSeries.coeff_one]
  cases k with
  | zero => simp [binomialH,binomEval_zero]
  | succ k => simp

/-- At the two-eigenvalue collision the actual primary generalized
    product is the single binomial series with exponent ℓc. -/
theorem primarySeries_collision (c : ℂ) (b : I) :
    primarySeries J c (fun j => if j=b then 1 else 0) =
      genSeries (((J.rows b).sum:ℂ)*c) (1:ℂ) := by
  rw [primarySeries,genProduct,Fintype.prod_sigma]
  simp only [eigenvalueCopies,Finset.prod_const,Finset.card_univ,jointIndex_card_inner]
  rw [Finset.prod_eq_single b]
  · simp only [if_pos rfl, if_true, Finset.prod_const, Finset.card_univ, jointIndex_card_inner]
    exact (genSeries_nsmul ((J.rows b).sum) c (1:ℂ)).symm
  · intro j hj hne
    simp [hne,genSeries_zero_root]
  · simp

theorem primarySeriesCoeff_collision (c : ℂ) (b : I) :
    primarySeriesCoeff J c (fun j => if j=b then 1 else 0) =
      binomialH (((J.rows b).sum:ℂ)*c) := by
  funext k
  rw [primarySeriesCoeff,primarySeries_collision,genSeries_coeff]
  simp

/-- The endpoint ψ identity is derived from the actual primary
    generalized binomial series and the actual diagonal readout,
    whenever the selected tensor monomial is supported at eigenvalue
    one at the collision. -/
theorem collision_diagonal_endpoint {n : ℕ}
    (q m r : ℕ) (b : I)
    (x : Fin n → ℂ)
    (mom : (Fin (p-r+1) → Fin ((p-r+1)*((m+1)*q)+1)) → ℂ)
    (coords : Fin (p-r+1) → Fin n)
    (hx : ∀ i, x (coords i)=1) :
    diagonalCoefficient
      (primarySeriesCoeff J ((q:ℂ)/(p:ℂ)) (fun j => if j=b then 1 else 0))
      x mom coords =
      (psiPoly (p-r+1) ((m+1)*q) mom).eval
        (((p*J.a b+J.d b:ℕ):ℂ)*((q:ℂ)/(p:ℂ))-1) := by
  rw [primarySeriesCoeff_collision, diagonalCoefficient_binomial_ones _ _ _ _ hx]
  simp only [J.size, Nat.cast_add, Nat.cast_mul]
  ring_nf

/-- Construct the grouped radial collision chart from its actual
    diagonal tensor-coordinate endpoint (not from an assumed ψ
    evaluation). The ψ identity is derived. -/
def collisionReadouts_of_diagonal_endpoint {n : ℕ}
    (q m r : ℕ) (u : I → ℂ)
    (mom : (Fin (p-r+1) → Fin ((p-r+1)*((m+1)*q)+1)) → ℂ)
    (path : I → E → Polynomial ℂ) (matrix : I → E → E → Polynomial ℂ)
    (selected : I → E)
    (x : I → Fin n → ℂ) (coords : I → Fin (p-r+1) → Fin n)
    (hx : ∀ b i, x b (coords b i)=1)
    (radial_eq : ∀ i j, collisionDenominator u (fun k => if k=i then 1 else 0)
        *(path i j).derivative = ∑ l, matrix i j l*path i l)
    (endpoint : ∀ b, (path b (selected b)).eval 1 =
        diagonalCoefficient
          (primarySeriesCoeff J ((q:ℂ)/(p:ℂ)) (fun j => if j=b then 1 else 0))
          (x b) mom (coords b)) :
    CollisionReadouts (E:=E) p q m r u J.a J.d mom where
  path := path
  matrix := matrix
  selected := selected
  radial_eq := radial_eq
  endpoint b := (endpoint b).trans (collision_diagonal_endpoint J q m r b
    (x b) mom (coords b) (hx b))

variable [∀ i,FiniteDimensional ℂ (M i)]

/-- State the exact high operator through actual primary series. -/
noncomputable def primaryHigh {n s D : ℕ}
    (c : ℂ) (u : I → ℂ) (T : Module.End ℂ (Fin n→ℂ))
    (mom : (Fin s → Fin (s*D+1)) → ℂ)
    (hmom : ∀ π a, mom (indexPerm π a)=mom a) :
    Module.End ℂ (symmetricSubspace ℂ n s) :=
  symmetricHigh (B (primarySeriesCoeff J c u) T) mom hmom

/-- The full primary high-symbol test with the actual generalized
    binomial product and the actual ambient determinant over all
    primary components. The old characteristic-coefficient source
    assumption and p-th-power assumption are discharged. Remaining
    local premises are scalar-translation invariance, grouped radial
    readout and initial zero, and the precise integer Morris identity. -/
theorem full_primary_highSeries_zero_iff {n : ℕ}
    (N : ∀ i,Module.End ℂ (M i)) (BJ : JordanIdentifications J M N)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] ((i:I) → M i))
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
    (C : CollisionReadouts (E:=E) p q m r u J.a J.d mom)
    (hstart : primaryHigh J ((q:ℂ)/(p:ℂ)) u T mom hmom = 0 →
      ∀ i j, (C.path i j).eval 0 = 0)
    (hMorris : ∀ A : ℕ, (m+1)*q ≤ A →
      (psiPoly (p-r+1) ((m+1)*q) mom).eval (A : ℂ) =
      (-1 : ℂ)^((p-r+1)*((m+1)*q)) * ∏ j ∈ Finset.range (p-r+1),
        risingF (1+(A:ℂ)-((m+1)*q:ℕ)+(j:ℂ)*(q:ℂ)/(p:ℂ)) ((m+1)*q) /
          risingF (1+(j:ℂ)*(q:ℂ)/(p:ℂ)) ((m+1)*q)) :
    primaryHigh J ((q:ℂ)/(p:ℂ)) u T mom hmom = 0 ↔ ActualHigh J M N r q := by
  have htest (b : I) (hb : J.d b=r) :
      primaryHigh J ((q:ℂ)/(p:ℂ)) u T mom hmom = 0 ↔ ActualHigh J M N r q := by
    rw [←hTranslate (u b),primaryHigh,
      primarySeries_shifted_coeff J N BJ e T u hT q hp b
        (other_residual_zero J r (residual_sum J m r total hsmall.1) b hb)]
    exact actual_primary_shifted_high_zero_iff (by omega) J N BJ e T u hu
      m r q hr hT total hsmall b hb mom hmom hnorm
  constructor
  · intro hz
    have hsum := residual_sum J m r total hsmall.1
    have hpos (i : I) : 0 < p*J.a i+J.d i := by
      simpa [J.size i,Nat.mul_comm] using hsize i
    obtain ⟨b,hb,_⟩ := concentration_from_collisionReadouts p q m r hp hq hc
      (by omega) hrp u hu J.a J.d hsmall.1 hsum hpos mom C (hstart hz) hMorris
    exact (htest b hb).mp hz
  · intro h
    have hb : ∃ b, J.d b=r := by
      rcases h with hr'|⟨b,hb,_⟩
      · omega
      · exact ⟨b,hb⟩
    obtain ⟨b,hb⟩ := hb
    exact (htest b hb).mpr h

/-- If the highest-weight symbol is identified up to a nonzero scalar
    with the actual high operator (the polynomial uniqueness step), its
    scalar-translation invariance transfers to the operator. -/
theorem primaryHigh_translation_from_symbol {n s D : ℕ}
    (c : ℂ) (u : I → ℂ) (T : Module.End ℂ (Fin n→ℂ))
    (mom : (Fin s → Fin (s*D+1)) → ℂ)
    (hmom : ∀ π a, mom (indexPerm π a)=mom a)
    (F : Module.End ℂ (Fin n→ℂ) → Module.End ℂ (symmetricSubspace ℂ n s))
    (lam : ℂ) (hlam : lam≠0)
    (hshift : ∀ z : ℂ, F (T-z•1)=F T)
    (hIdT : F T=lam•primaryHigh J c u T mom hmom)
    (hIdShift : ∀ z : ℂ, F (T-z•1)=
      lam•primaryHigh J c (fun i=>u i-z) (T-z•1) mom hmom) :
    ∀ z : ℂ, primaryHigh J c (fun i=>u i-z) (T-z•1) mom hmom =
      primaryHigh J c u T mom hmom := by
  intro z
  have h : lam•primaryHigh J c (fun i=>u i-z) (T-z•1) mom hmom =
      lam•primaryHigh J c u T mom hmom := by
    rw [←hIdShift z, hshift z, hIdT]
  have he := congrArg (fun A : Module.End ℂ (symmetricSubspace ℂ n s) =>
    lam⁻¹ • A) h
  simpa [smul_smul,inv_mul_cancel₀ hlam] using he

end AVCheck.ActualHighSeries

