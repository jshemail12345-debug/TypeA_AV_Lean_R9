import Mathlib.Algebra.Group.Hom.End
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

open scoped BigOperators
namespace AVCheck.Jordan

section Abstract
variable {R : Type*} [Ring R]

def leftEnd (A : R) : AddMonoid.End R := AddMonoidHom.mulLeft A
def negRightEnd (A : R) : AddMonoid.End R := - (AddMonoidHom.mulRight A : AddMonoid.End R)
def adEnd (A : R) : AddMonoid.End R := leftEnd A + negRightEnd A

theorem adEnd_apply (A B : R) : adEnd A B = A*B-B*A := by rw [sub_eq_add_neg]; rfl

theorem mulLeft_mulRight_commute (A : R) :
    Commute (leftEnd A) (negRightEnd A) := by
  apply AddMonoidHom.ext
  intro B
  change A * -(B*A) = -(A*B*A)
  rw [mul_neg,mul_assoc]

theorem left_pow_apply (A B : R) (i : ℕ) :
    ((leftEnd A)^i) B = A^i*B := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ']
    change A * ((leftEnd A)^i) B = _
    rw [ih,pow_succ',mul_assoc]

theorem neg_right_pow_apply (A B : R) (i : ℕ) :
    ((negRightEnd A)^i) B = B*(-A)^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ']
    change -((((negRightEnd A)^i) B)*A) = _
    rw [ih,pow_succ,mul_assoc,mul_neg,mul_neg]

theorem ad_power_formula (A B : R) (k : ℕ) :
    (adEnd A ^ k) B =
      ∑ i ∈ Finset.range (k+1), k.choose i • (A^i * B * (-A)^(k-i)) := by
  rw [adEnd, (mulLeft_mulRight_commute A).add_pow']
  change (AddMonoidHom.eval B) (∑ m ∈ Finset.antidiagonal k,
    k.choose m.1 • (leftEnd A ^ m.1 * negRightEnd A ^ m.2)) = _
  rw [map_sum]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      (AddMonoidHom.eval B) (k.choose i • (leftEnd A ^ i * negRightEnd A ^ j)))]
  apply Finset.sum_congr rfl
  intro i hi
  change ((k.choose i • (leftEnd A ^ i * negRightEnd A ^ (k-i))) : AddMonoid.End R) B = _
  rw [AddMonoidHom.nsmul_apply]
  change k.choose i • (((leftEnd A)^i) (((negRightEnd A)^(k-i)) B)) = _
  rw [neg_right_pow_apply,left_pow_apply,mul_assoc]

theorem nilpotent_powers (A : R) (t k : ℕ) (h : A^t=0) (ht : t≤k) :
    A^k=0 := by
  rw [←Nat.add_sub_of_le ht,pow_add,h,zero_mul]

/-- The adjoint action on all endomorphisms vanishes by degree 2t−1.
This is the upper bound used for the admissible-level translation. -/
theorem ad_upper_bound (A : R) (t : ℕ) (ht : 0<t) (h : A^t=0) (B : R) :
    (adEnd A ^ (2*t-1)) B=0 := by
  rw [ad_power_formula]
  apply Finset.sum_eq_zero
  intro i hi
  have hi' : i≤2*t-1 := by have := Finset.mem_range.mp hi; omega
  by_cases H : t≤i
  · rw [nilpotent_powers A t i h H,zero_mul,zero_mul,nsmul_zero]
  · have H' : t≤2*t-1-i := by omega
    have hn : (-A)^t=0 := by rw [neg_pow,h,mul_zero]
    rw [nilpotent_powers (-A) t _ hn H',mul_zero,nsmul_zero]

/-- At degree 2t−2, only the middle term can survive. -/
theorem ad_top_formula (A : R) (u : ℕ) (h : A^(u+1)=0) (B : R) :
    (adEnd A ^ (2*u)) B=(2*u).choose u • (A^u * B * (-A)^u) := by
  rw [ad_power_formula]
  rw [Finset.sum_eq_single u]
  · rw [show 2*u-u=u by omega]
  · intro i hi ne
    by_cases H : u+1≤i
    · rw [nilpotent_powers A (u+1) i h H,zero_mul,zero_mul,nsmul_zero]
    · have H' : u+1≤2*u-i := by omega
      have hn : (-A)^(u+1)=0 := by rw [neg_pow,h,mul_zero]
      rw [nilpotent_powers (-A) (u+1) _ hn H',mul_zero,nsmul_zero]
  · intro H
    exfalso
    exact H (Finset.mem_range.mpr (by omega))
end Abstract

section Matrix
variable {n : ℕ}
def shift (a : ℕ) : Matrix (Fin n) (Fin n) ℂ := fun i j =>
    if j.val=i.val+a then 1 else 0

def jordan : Matrix (Fin n) (Fin n) ℂ := shift 1

theorem shift_zero : shift (n:=n) 0=1 := by
  ext i j
  simp only [shift,Nat.add_zero, Matrix.one_apply]
  by_cases e : i=j
  · subst j; simp
  · have h : j.val≠i.val := fun h=>e (Fin.ext h.symm)
    simp [e,h]

theorem shift_mul (a b : ℕ) : shift (n:=n) a * shift b = shift (a+b) := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k : Fin n, (if k.val=i.val+a then (1:ℂ) else 0) *
      (if j.val=k.val+b then (1:ℂ) else 0))=_
  by_cases H : i.val+a<n
  · let k : Fin n := ⟨i.val+a,H⟩
    rw [Finset.sum_eq_single k]
    · simp [k,shift,Nat.add_assoc]
    · intro l hl ne
      have N : l.val≠i.val+a := fun e=>ne (Fin.ext e)
      simp [N]
    · simp
  · have E : j.val≠i.val+(a+b) := by omega
    rw [show shift (n:=n) (a+b) i j=0 by simp [shift,E]]
    apply Finset.sum_eq_zero
    intro k hk
    have N : k.val≠i.val+a := by omega
    simp [N]

theorem jordan_pow (a : ℕ) : (jordan (n:=n))^a=shift a := by
  induction a with
  | zero => rw [pow_zero,shift_zero]
  | succ a ih => rw [pow_succ,ih,jordan,shift_mul]

theorem jordan_nilpotent : (jordan (n:=n))^n=0 := by
  rw [jordan_pow]
  ext i j
  have N : j.val≠i.val+n := by omega
  simp [shift,N]

theorem jordan_top_entry (hn : 0<n) :
    ((jordan (n:=n))^(n-1)) ⟨0,hn⟩ ⟨n-1,by omega⟩=1 := by
  rw [jordan_pow]; simp [shift]

/-- Explicit opposite matrix unit, a traceless test vector for t≥2. -/
def oppositeUnit (hn : 0<n) : Matrix (Fin n) (Fin n) ℂ := fun i j =>
  if i.val=n-1 ∧ j.val=0 then 1 else 0

theorem oppositeUnit_trace_zero (hn : 2≤n) :
    Matrix.trace (oppositeUnit (n:=n) (by omega))=0 := by
  unfold Matrix.trace
  apply Finset.sum_eq_zero
  intro i hi
  have N : ¬(i.val=n-1 ∧ i.val=0) := by omega
  simp [oppositeUnit,N]

theorem top_sandwich_entry (hn : 0<n) :
    ((jordan (n:=n))^(n-1)*oppositeUnit hn*(jordan (n:=n))^(n-1))
      ⟨0,hn⟩ ⟨n-1,by omega⟩=1 := by
  rw [jordan_pow]
  rw [Matrix.mul_apply]
  let k : Fin n := ⟨0,hn⟩
  rw [Finset.sum_eq_single k]
  · have E : (shift (n:=n) (n-1)*oppositeUnit hn) ⟨0,hn⟩ k=1 := by
      rw [Matrix.mul_apply]
      let l : Fin n := ⟨n-1,by omega⟩
      rw [Finset.sum_eq_single l]
      · simp [shift,oppositeUnit,k,l]
      · intro i hi ne
        have N : i.val≠n-1 := fun h=>ne (Fin.ext h)
        simp [shift,N]
      · simp
    rw [E]
    simp [shift,k]
  · intro i hi ne
    have N : (n-1)≠i.val+(n-1) := by
      have E : i.val≠0:=fun h=>ne (Fin.ext h)
      omega
    simp [shift,N]
  · simp

/-- Sharpness at degree 2t-2 on the actual trace-zero matrix space. -/
theorem jordan_ad_top_nonzero (hn : 2≤n) :
    (adEnd (jordan (n:=n)) ^ (2*(n-1))) (oppositeUnit (by omega)) ≠ 0 := by
  intro E
  have J : (jordan (n:=n))^((n-1)+1)=0 := by
    rw [show n-1+1=n by omega]; exact jordan_nilpotent
  rw [ad_top_formula _ _ J] at E
  have negA : -jordan (n:=n) = (-1:ℂ) • jordan := by
    ext i j
    simp [Matrix.smul_apply]
  rw [negA,smul_pow,mul_smul_comm] at E
  have T := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ=>M ⟨0,by omega⟩ ⟨n-1,by omega⟩) E
  change (((2*(n-1)).choose (n-1) •
    (((-1:ℂ)^(n-1)) • ((jordan (n:=n))^(n-1)*oppositeUnit (by omega)*(jordan (n:=n))^(n-1)))) : Matrix (Fin n) (Fin n) ℂ) ⟨0,by omega⟩ ⟨n-1,by omega⟩ = 0 at T
  rw [Matrix.smul_apply,Matrix.smul_apply,top_sandwich_entry] at T
  have C : (2*(n-1)).choose (n-1) ≠ 0 :=
    Nat.ne_of_gt (Nat.choose_pos (by omega))
  have c : (((2*(n-1)).choose (n-1) : ℕ) : ℂ)≠0 := Nat.cast_ne_zero.mpr C
  have d : (-1:ℂ)^(n-1)≠0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  simp only [nsmul_eq_mul,smul_eq_mul,mul_one,Matrix.zero_apply] at T
  exact (mul_ne_zero c d) T

theorem ad_trace_zero (A B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (adEnd A B)=0 := by
  rw [adEnd_apply,Matrix.trace_sub,Matrix.trace_mul_comm,sub_self]

end Matrix
end AVCheck.Jordan
