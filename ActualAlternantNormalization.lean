import AVCheck.ActualBinomialSeries
import AVCheck.ActualSlotLocalization
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace AVCheck.ActualAlternantNormalization
noncomputable section
open scoped BigOperators Matrix
open Polynomial AVCheck.ActualAlternant AVCheck.ActualSlotLocalization
open AVCheck.ActualBinomialSeries AVCheck.ActualBlockDunkl AVCheck.ActualBlockNormalization

/-- Coefficients vanish if their scalar polynomial evaluates to zero
after an arbitrary complex-linear readout. -/
theorem coeff_zero_of_eval_readout {p : ℕ} (F : Polynomial (Poly p ℂ))
    (l : Poly p ℂ →ₗ[ℂ] ℂ)
    (hz : ∀ z : ℂ, l (F.eval (MvPolynomial.C z))=0) :
    ∀ n, l (F.coeff n)=0 := by
  let G : ℂ[X] := ∑ i ∈ Finset.range (F.natDegree+1), C (l (F.coeff i))*X^i
  have he (z : ℂ) : G.eval z=l (F.eval (MvPolynomial.C z)) := by
    rw [Polynomial.eval_eq_sum_range (p:=F),map_sum]
    simp only [G,Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← map_pow, mul_comm (F.coeff i),← MvPolynomial.smul_eq_C_mul,map_smul,smul_eq_mul,mul_comm]
  have hG : G=0 := Polynomial.funext (fun z => by rw [he,hz,eval_zero])
  intro n
  by_cases hn : n ≤ F.natDegree
  · have h := congrArg (fun P : ℂ[X] => P.coeff n) hG
    simp only [G,Polynomial.finset_sum_coeff,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_zero] at h
    rw [Finset.sum_eq_single n] at h
    · simpa using h
    · intro b hb hbn
      simp [Ne.symm hbn]
    · intro hmem
      exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),map_zero]

def slotReadout {p : ℕ} (T : Matrix (Fin p) (Fin p) ℂ) (v : TensorCoord ℂ p p)
    (w : Fin p→Fin p) : Poly p ℂ →ₗ[ℂ] ℂ where
  toFun f := (slotEval (fun _ => T) f *ᵥ v) w
  map_add' a b := by rw [map_add,Matrix.add_mulVec]; rfl
  map_smul' c a := by rw [map_smul,Matrix.smul_mulVec_assoc]; rfl

theorem slotEval_linear_factor {p : ℕ} (T : Matrix (Fin p) (Fin p) ℂ)
    (i : Fin p) (z : ℂ) :
    slotEval (fun _ => T) (1-MvPolynomial.C z*MvPolynomial.X i) =
      slotLift i (1-z•T) := by
  simp only [map_sub,map_one,map_mul,slotEval_X]
  have h : slotEval (fun _ => T) (MvPolynomial.C z) =
      algebraMap ℂ (TensorMat (m:=p) (n:=p)) z :=
    AlgHom.commutes _ z
  rw [h,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
  change _ = slotLiftHom (n:=p) i (1-z•T)
  rw [map_sub,map_one,map_smul]
  rfl

def detDiff (p : ℕ) (u : ℂ) : Polynomial (Poly p ℂ) :=
  (∏ i : Fin p, (1-C (MvPolynomial.X i)*X)) - (1-C (MvPolynomial.C u)*X)^p

theorem detDiff_eval_annihilates {p : ℕ} (T : Matrix (Fin p) (Fin p) ℂ)
    (u : ℂ) (diag : ∀ i,T i i=u) (upper : ∀ i j,j < i → T i j = 0) (z : ℂ) :
    slotEval (fun _ => T) ((detDiff p u).eval (MvPolynomial.C z)) *ᵥ alternant p=0 := by
  unfold detDiff
  change slotEval (fun _=>T) ((Polynomial.evalRingHom (MvPolynomial.C z)) _) *ᵥ _=_
  simp only [map_sub,map_prod,map_pow,map_one, map_mul,Polynomial.coe_evalRingHom,Polynomial.eval_C,Polynomial.eval_X,
    Matrix.sub_mulVec]
  have h : slotEval (fun _=>T) (∏ i : Fin p, (1-MvPolynomial.X i * MvPolynomial.C z)) *ᵥ
      alternant p=(1-z*u)^p • (alternant p : TensorCoord ℂ p p) := by
    rw [Fin.prod_univ_def,map_list_prod,List.map_map]
    simp only [Function.comp_def,mul_comm (MvPolynomial.X _) _, slotEval_linear_factor,slotLift]
    exact characteristic_slotProduct_line T u z diag upper
  have hs : slotEval (fun _=>T) (1-MvPolynomial.C u*MvPolynomial.C z) =
      algebraMap ℂ (TensorMat (m:=p) (n:=p)) (1-u*z) := by
    rw [← map_mul,← map_one (MvPolynomial.C : ℂ →+* Poly p ℂ),← map_sub]
    exact AlgHom.commutes _ _
  rw [h,← map_mul,← map_one (slotEval (fun _ : Fin p => T)),← map_sub,hs,← map_pow,Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mulVec_assoc,Matrix.one_mulVec,mul_comm u z,sub_self]

theorem detDiff_coeff_annihilator {p : ℕ} (T : Matrix (Fin p) (Fin p) ℂ)
    (u : ℂ) (diag : ∀ i,T i i=u) (upper : ∀ i j,j < i → T i j = 0) (n : ℕ) :
    (detDiff p u).coeff n ∈ actualAnnihilator (fun _=>T) (alternant p) := by
  apply (mem_actualAnnihilator _ _ _).mpr
  funext w
  have h := coeff_zero_of_eval_readout (detDiff p u) (slotReadout T (alternant p) w)
    (fun z=>congrFun (detDiff_eval_annihilates T u diag upper z) w) n
  exact h

theorem ordinaryProduct_quotient {p : ℕ} (T : Matrix (Fin p) (Fin p) ℂ)
    (u : ℂ) (diag : ∀ i,T i i=u) (upper : ∀ i j,j < i → T i j = 0) :
    let I := actualAnnihilator (fun _=>T) (alternant p)
    let f := Ideal.Quotient.mkₐ ℂ I
    ordinaryProduct (fun i=>f (MvPolynomial.X i))=
      (1-PowerSeries.C (Poly p ℂ ⧸ I) (f (MvPolynomial.C u))*PowerSeries.X)^p := by
  dsimp
  let I := actualAnnihilator (fun _=>T) (alternant p)
  let f := Ideal.Quotient.mkₐ ℂ I
  have h : (detDiff p u).map f.toRingHom = 0 := by
    ext n
    rw [Polynomial.coeff_map,Polynomial.coeff_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (detDiff_coeff_annihilator T u diag upper n)
  unfold detDiff at h
  rw [Polynomial.map_sub,sub_eq_zero] at h
  simp only [Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_mul,
    Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow] at h
  have hh := congrArg (Polynomial.coeToPowerSeries.ringHom : Polynomial (Poly p ℂ ⧸ I) →+* PowerSeries (Poly p ℂ ⧸ I)) h
  simp only [map_prod,map_sub,map_one,map_mul,map_pow,Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_C,Polynomial.coe_X] at hh
  change ordinaryProduct (fun i=>f (MvPolynomial.X i))=
    (1-PowerSeries.C (Poly p ℂ ⧸ I) (f (MvPolynomial.C u))*PowerSeries.X)^p
  exact hh

/-- Exact q-th-power specialization on the actual block alternant:
the generator and its qth-power representative differ by an element
of the vector's annihilator ideal. -/
theorem blockPolynomial_action_eq_pow {p : ℕ} (T : Matrix (Fin p) (Fin p) ℂ)
    (u : ℂ) (diag : ∀ i,T i i=u) (upper : ∀ i j,j < i → T i j = 0)
    (q : ℕ) (hp : 0<p) (c : ℂ) (hc : (p:ℂ)*c=q) (i : Fin p) :
    slotEval (fun _=>T) (blockPolynomial q c i) *ᵥ alternant p =
      slotEval (fun _=>T) ((MvPolynomial.X i-MvPolynomial.C u)^q) *ᵥ alternant p := by
  let I := actualAnnihilator (fun _=>T) (alternant p)
  let f := Ideal.Quotient.mkₐ ℂ I
  have h := blockPolynomial_map_normalized f q hp c hc (f (MvPolynomial.C u))
    (ordinaryProduct_quotient T u diag upper) i
  rw [← map_sub,← map_pow,← sub_eq_zero,← map_sub] at h
  have hm : blockPolynomial q c i-(MvPolynomial.X i-MvPolynomial.C u)^q ∈ I :=
    Ideal.Quotient.eq_zero_iff_mem.mp h
  have hz := (mem_actualAnnihilator _ _ _).mp hm
  rw [map_sub,Matrix.sub_mulVec,sub_eq_zero] at hz
  exact hz


theorem blockPolynomial_action_zero {p : ℕ} (T : Matrix (Fin p) (Fin p) ℂ)
    (u : ℂ) (diag : ∀ i,T i i=u) (upper : ∀ i j,j < i → T i j = 0)
    (q : ℕ) (hp : 0<p) (c : ℂ) (hc : (p:ℂ)*c=q)
    (hN : (T-u•(1 : Matrix (Fin p) (Fin p) ℂ))^q=0) (i : Fin p) :
    slotEval (fun _=>T) (blockPolynomial q c i) *ᵥ alternant p=0 := by
  rw [blockPolynomial_action_eq_pow T u diag upper q hp c hc, map_pow, map_sub, slotEval_X]
  have hC : slotEval (fun _ : Fin p=>T) (MvPolynomial.C u) =
      (slotLiftHom (n:=p) i) (u•(1 : Matrix (Fin p) (Fin p) ℂ)) := by
    rw [map_smul,map_one,← Algebra.algebraMap_eq_smul_one]
    exact AlgHom.commutes _ _
  rw [hC]
  change ((slotLiftHom (n:=p) i) T-(slotLiftHom (n:=p) i) (u•1))^q *ᵥ _=_
  rw [← map_sub,← map_pow,hN,map_zero,Matrix.zero_mulVec]

theorem actual_block_ideal_annihilates {p : ℕ} (T : Matrix (Fin p) (Fin p) ℂ)
    (u : ℂ) (diag : ∀ i,T i i=u) (upper : ∀ i j,j < i → T i j = 0)
    (q : ℕ) (hp : 0<p) (c : ℂ) (hc : (p:ℂ)*c=q)
    (hN : (T-u•(1 : Matrix (Fin p) (Fin p) ℂ))^q=0) :
    Ideal.span (Set.range (blockPolynomial (p:=p) q c)) ≤
      actualAnnihilator (fun _=>T) (alternant p) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact (mem_actualAnnihilator _ _ _).mpr (blockPolynomial_action_zero T u diag upper q hp c hc hN i)

end
end AVCheck.ActualAlternantNormalization
