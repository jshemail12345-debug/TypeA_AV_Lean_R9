import AVCheck.ActualSlotLocalization
import AVCheck.ActualRestriction
import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace AVCheck.ActualAlternantCovariant
open scoped BigOperators Matrix
open AVCheck.ActualAlternant AVCheck.ActualSlotLocalization
noncomputable section
variable {m n : ℕ}

def tensorUniform (g : Mat (n:=n)) : TensorMat (m:=m) (n:=n) :=
  tensorMatrix (fun _ => g)

theorem tensorUniform_mul (g gi : Mat (n:=n)) :
    tensorUniform (m:=m) g * tensorUniform gi = tensorUniform (g*gi) := by
  exact tensorMatrix_mul _ _

theorem tensorUniform_one : tensorUniform (m:=m) (1:Mat (n:=n))=1 :=
  tensorMatrix_one m n

theorem slotOperator_conj (g gi A : Mat (n:=n)) (h : g*gi=1) (a : Fin m) :
    slotOperator (fun _ => g*A*gi) a =
      tensorUniform (m:=m) g * slotOperator (fun _=>A) a * tensorUniform gi := by
  unfold tensorUniform slotOperator
  rw [tensorMatrix_mul,tensorMatrix_mul]
  apply congrArg tensorMatrix
  funext b
  by_cases e : b=a
  · subst b; simp [slotFamily]
  · simp [slotFamily,e,h]

/-- The actual polynomial operator is equivariant under simultaneous
conjugation in all slots. This uses the algebra hom and the real
conjugation identity, not an abstract equivariance assumption. -/
theorem slotEval_conj (g gi A : Mat (n:=n))
    (hg : g*gi=1) (hi : gi*g=1) (P : MvPolynomial (Fin m) ℂ) :
    slotEval (fun _=>g*A*gi) P =
      tensorUniform (m:=m) g * slotEval (fun _=>A) P * tensorUniform gi := by
  have Hg : tensorUniform (m:=m) g * tensorUniform gi = 1 := by
    rw [tensorUniform_mul,hg,tensorUniform_one]
  have Hi : tensorUniform (m:=m) gi * tensorUniform g = 1 := by
    rw [tensorUniform_mul,hi,tensorUniform_one]
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [show (MvPolynomial.C c : MvPolynomial (Fin m) ℂ) = algebraMap ℂ _ c from rfl,AlgHom.commutes,AlgHom.commutes]
    rw [←(Algebra.commutes c (tensorUniform (m:=m) g)), mul_assoc,Hg,mul_one]
  | add f g hf hgp =>
    simp only [map_add,hf,hgp,mul_add,add_mul]
  | mul_X f i hf =>
    rw [map_mul,map_mul,hf,slotEval_X,slotEval_X,slotOperator_conj g gi A hg i]
    calc
      _ = tensorUniform g * slotEval (fun _=>A) f *
          (tensorUniform gi * tensorUniform g) * slotOperator (fun _=>A) i *
          tensorUniform gi := by noncomm_ring
      _ = _ := by rw [Hi,mul_one,mul_assoc (tensorUniform g)]

/-- For a diagonal matrix, each slot acts diagonally on the literal
tensor coordinate, with eigenvalue the corresponding diagonal entry. -/
theorem slotOperator_diagonal (d : Fin n→ℂ) (a : Fin m) :
    slotOperator (fun _=>Matrix.diagonal d) a =
    Matrix.diagonal (fun w => d (w a)) := by
  ext v w
  change slotLift a (Matrix.diagonal d) v w = _
  rw [slotLift_entry]
  by_cases e : v=w
  · subst w; simp
  · rw [Matrix.diagonal_apply_ne _ e]
    by_cases ha : v a=w a
    · have H : ∃ b : Fin m, v b≠w b := by
        by_contra! H
        exact e (funext H)
      obtain ⟨b,hb⟩:=H
      have hba : b≠a := by rintro rfl; exact hb ha
      have B : ∏ b ∈ Finset.univ.erase a, (1:Mat (n:=n)) (v b) (w b)=0 := by
        apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hba,Finset.mem_univ _⟩)
        exact Matrix.one_apply_ne hb
      rw [B,mul_zero]
    · rw [Matrix.diagonal_apply_ne _ ha,zero_mul]

theorem slotEval_diagonal (d : Fin n→ℂ) (P : MvPolynomial (Fin m) ℂ) :
    slotEval (fun _=>Matrix.diagonal d) P =
    Matrix.diagonal (fun w => P.eval (fun a=>d (w a))) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [show (MvPolynomial.C c : MvPolynomial (Fin m) ℂ) = algebraMap ℂ _ c from rfl, AlgHom.commutes]
    ext v w
    by_cases h : v=w
    · subst w
      simp [Algebra.algebraMap_eq_smul_one]
    · simp [h,Algebra.algebraMap_eq_smul_one,Matrix.one_apply_ne h,Matrix.diagonal_apply_ne _ h]
  | add f g hf hg =>
    rw [map_add,hf,hg]
    ext v w
    by_cases h : v=w
    · subst w; simp
    · simp [Matrix.diagonal_apply_ne _ h]
  | mul_X f a hf =>
    rw [map_mul,hf,slotEval_X,slotOperator_diagonal,Matrix.diagonal_mul_diagonal]
    congr 1
    funext w
    simp

/-- This is the actual P[X]Ω in the manuscript. -/
def alternantCovariant (A : Mat (n:=n)) (P : MvPolynomial (Fin n) ℂ) : TensorCoord ℂ n n :=
  slotEval (fun _=>A) P *ᵥ alternant n

theorem alternantCovariant_diagonal (d : Fin n→ℂ) (P : MvPolynomial (Fin n) ℂ)
    (w : Fin n→Fin n) :
    alternantCovariant (Matrix.diagonal d) P w =
    P.eval (fun a=>d (w a)) * alternant n w := by
  rw [alternantCovariant,slotEval_diagonal]
  unfold Matrix.mulVec dotProduct
  rw [Finset.sum_eq_single w]
  · simp
  · intro b hb ne; simp [Matrix.diagonal_apply_ne _ (Ne.symm ne)]
  · simp

/-- Equivariance with determinant twist on the actual alternating
tensor, expressed using g and its actual inverse gi. -/
theorem alternantCovariant_conj (g gi A : Mat (n:=n)) (hg : g*gi=1) (hi : gi*g=1)
    (P : MvPolynomial (Fin n) ℂ) :
    alternantCovariant (g*A*gi) P =
      gi.det • (tensorUniform (m:=n) g *ᵥ alternantCovariant A P) := by
  unfold alternantCovariant
  rw [slotEval_conj _ _ _ hg hi]
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec]
  have H : tensorUniform (m:=n) gi *ᵥ (alternant n : TensorCoord ℂ n n) =
      gi.det • (alternant n : TensorCoord ℂ n n) := tensorAct_alternant_line gi
  rw [H]
  simp [Matrix.mulVec_smul]

section Polynomiality
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Coefficient maps commute with construction of the tensor
operator in a single slot. -/
theorem map_slotOperator (f : R→+* S)
    (X : Fin m→Matrix (Fin n) (Fin n) R) (a : Fin m) :
    f.mapMatrix (slotOperator X a)=slotOperator (fun b=>f.mapMatrix (X b)) a := by
  ext v w
  change f (∏ b : Fin m,(slotFamily a (X a) b) (v b) (w b)) =
    ∏ b : Fin m,(slotFamily a (f.mapMatrix (X a)) b) (v b) (w b)
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro b hb
  by_cases h : b=a
  · subst b; simp [slotFamily,RingHom.mapMatrix_apply]
  · simp [slotFamily,h,RingHom.mapMatrix_apply,Matrix.one_apply]

theorem map_slotEval (f : R→+* S)
    (X : Fin m→Matrix (Fin n) (Fin n) R) (P : MvPolynomial (Fin m) R) :
    f.mapMatrix (slotEval X P) = slotEval (fun b=>f.mapMatrix (X b)) (MvPolynomial.map f P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.map_C,show (MvPolynomial.C c : MvPolynomial (Fin m) R)=algebraMap R _ c from rfl,
      show (MvPolynomial.C (f c) : MvPolynomial (Fin m) S)=algebraMap S _ (f c) from rfl,
      AlgHom.commutes,AlgHom.commutes]
    ext i j
    by_cases h : i=j <;> simp [RingHom.mapMatrix_apply,Matrix.algebraMap_matrix_apply,h]
  | add p q hp hq => simp [map_add,hp,hq]
  | mul_X p i hp =>
    simp [map_mul,hp,slotEval_X]
    rw [show (slotOperator X i).map f = slotOperator (fun b => (X b).map f) i from map_slotOperator f X i]

theorem map_alternant (f : R→+* S) (w : Fin n→Fin n) :
    f (alternant n w) = alternant n w := by
  classical
  unfold alternant signScalar
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  by_cases h : w=(s : Fin n→Fin n) <;> simp [h]

end Polynomiality

open AVCheck.ActualRestriction

/-- Actual matrix-coordinate polynomial giving every tensor coordinate
of P[X]Ω. No implicit polynomiality assumption remains. -/
def alternantPolynomial (P : MvPolynomial (Fin n) ℂ) (w : Fin n→Fin n) :
    MvPolynomial (Fin n × Fin n) ℂ :=
  (slotEval (fun _=>Matrix.mvPolynomialX (Fin n) (Fin n) ℂ)
    (MvPolynomial.map (MvPolynomial.C : ℂ→+* MvPolynomial (Fin n × Fin n) ℂ) P) *ᵥ
    alternant n) w

theorem eval_alternantPolynomial (A : Mat (n:=n)) (P : MvPolynomial (Fin n) ℂ)
    (w : Fin n→Fin n) :
    MvPolynomial.eval (matrixCoords n A) (alternantPolynomial P w) =
      alternantCovariant A P w := by
  let f := MvPolynomial.eval (matrixCoords n A)
  change f (alternantPolynomial P w)=_
  unfold alternantPolynomial
  rw [RingHom.map_mulVec]
  change (f.mapMatrix (slotEval _ _) *ᵥ (f ∘ alternant n)) w=_
  rw [map_slotEval]
  have H : f.mapMatrix (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ)=A :=
    Matrix.mvPolynomialX_mapMatrix_eval A
  simp only [H, MvPolynomial.map_map]
  have C : f.comp (MvPolynomial.C : ℂ→+* MvPolynomial (Fin n × Fin n) ℂ)=RingHom.id ℂ := by
    ext c; simp [f]
  rw [C,MvPolynomial.map_id]
  have E : f ∘ (alternant n : TensorCoord (MvPolynomial (Fin n × Fin n) ℂ) n n) =
      alternant n := by funext w; exact map_alternant f w
  rw [E]
  rfl

/-- Recover the complete coordinate polynomial from its twisted
equivariant values on regular diagonals. Coupled with the actual
alternantPolynomial above this proves (alt) once the diagonal
coefficient identities from the horizontal representation are given. -/
theorem alternant_covariant_identification (hn : 0<n)
    (P : MvPolynomial (Fin n) ℂ)
    (F : (Fin n→Fin n)→MvPolynomial (Fin n × Fin n) ℂ)
    (equivariant : ∀ g gi A : Mat (n:=n),g*gi=1→gi*g=1→
      (fun w => MvPolynomial.eval (matrixCoords n (g*A*gi)) (F w)) =
      gi.det • (tensorUniform (m:=n) g *ᵥ fun w => MvPolynomial.eval (matrixCoords n A) (F w)))
    (diagonal : ∀ d : Fin n→ℂ, Function.Injective d → ∀ w,
      MvPolynomial.eval (matrixCoords n (Matrix.diagonal d)) (F w) =
        P.eval (fun a=>d (w a)) * alternant n w) :
    F=alternantPolynomial P := by
  funext w
  apply sub_eq_zero.mp
  apply polynomial_zero_of_principal_open _ (regularPolynomial n) (regularPolynomial_ne_zero n)
  intro x hx
  let A := coordsMatrix n x
  have hx' : matrixCoords n A = x := matrixCoords_coordsMatrix n x
  have hdet : (Polynomial.aeval A A.charpoly.derivative).det≠0 := by
    have H := eval_regularPolynomial n A
    rw [hx'] at H
    exact H ▸ hx
  obtain ⟨d,g,gi,hd,hg,hgi,hA⟩ := diagonalize_regular n hn A hdet
  have D : (fun w => MvPolynomial.eval (matrixCoords n (Matrix.diagonal d)) (F w)) =
      alternantCovariant (Matrix.diagonal d) P := by
    funext w
    rw [diagonal d hd, alternantCovariant_diagonal]
  have E : (fun w => MvPolynomial.eval (matrixCoords n A) (F w)) =
      alternantCovariant A P := by
    rw [hA,equivariant g gi _ hg hgi,D,alternantCovariant_conj g gi _ hg hgi]
  have En := congrFun E w
  rw [←eval_alternantPolynomial, hx'] at En
  rw [map_sub,En,sub_self]

end
end AVCheck.ActualAlternantCovariant
