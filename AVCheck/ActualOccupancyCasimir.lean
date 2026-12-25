import AVCheck.ActualSymmetricWeights
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! An elementary contraction model of the top zero-weight space.
Its dimension is obtained from an actual surjective contraction,
and the Casimir eigenvalue criterion follows from the concrete
occupancy formula, without postulating the spectrum. -/

namespace AVCheck.ActualOccupancyCasimir
noncomputable section
open scoped BigOperators
open AVCheck.ActualSymmetricWeights
variable {n s : ℕ}

def raiseOcc (a : Occ n s) (i : Fin n) : Occ n (s+1) :=
  ⟨fun j=>a.val j+if j=i then 1 else 0,by
    rw [Finset.sum_add_distrib,a.property]
    simp⟩

theorem raiseOcc_apply (a : Occ n s) (i j : Fin n) :
    (raiseOcc a i).val j = a.val j+if j=i then 1 else 0 := rfl

theorem raiseOcc_injective (i : Fin n) : Function.Injective (fun a : Occ n s=>raiseOcc a i) := by
  intro a b h
  apply Subtype.ext
  funext j
  have he := congrArg (fun x : Occ n (s+1)=>x.val j) h
  simp only [raiseOcc_apply] at he
  omega

def lowerOcc (a : Occ n (s+1)) (i : Fin n) (hi : 0<a.val i) : Occ n s :=
  ⟨fun j=>a.val j-(if j=i then 1 else 0),by
    have h : (∑ j, (a.val j-(if j=i then 1 else 0))) + (∑ j:Fin n, (if j=i then 1 else 0)) =
        ∑ j,a.val j := by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases e : j=i
      · subst j
        simp [Nat.sub_add_cancel (by omega : 1≤a.val i)]
      · simp [e]
    have hiSum : (∑ j : Fin n, (if j=i then (1:ℕ) else 0))=1 := by simp
    rw [hiSum,a.property] at h
    exact Nat.add_right_cancel h⟩

theorem lowerOcc_apply (a : Occ n (s+1)) (i j : Fin n) (hi : 0<a.val i) :
    (lowerOcc a i hi).val j=a.val j-(if j=i then 1 else 0) := rfl

theorem raise_lower (a : Occ n (s+1)) (i : Fin n) (hi : 0<a.val i) :
    raiseOcc (lowerOcc a i hi) i=a := by
  apply Subtype.ext
  funext j
  simp only [raiseOcc_apply,lowerOcc_apply]
  by_cases h : j=i
  · subst j; simp [Nat.sub_add_cancel (by omega : 1≤a.val i)]
  · simp [h]

theorem lower_raise (a : Occ n s) (i : Fin n) :
    lowerOcc (raiseOcc a i) i (by simp [raiseOcc_apply])=a := by
  apply Subtype.ext
  funext j
  simp only [lowerOcc_apply,raiseOcc_apply]
  omega

def contraction : (Occ n (s+1)→ℂ) →ₗ[ℂ] (Occ n s→ℂ) where
  toFun f a := ∑ i, ((a.val i:ℂ)+1)*f (raiseOcc a i)
  map_add' f g := by funext a; simp [mul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    funext a
    simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro i hi
    ring

/-- Transpose of contraction in the actual finite occupancy bases. -/
def expansion : (Occ n s→ℂ) →ₗ[ℂ] (Occ n (s+1)→ℂ) := by
  classical
  exact {
    toFun g a := ∑ b : Occ n s, ∑ i, if raiseOcc b i=a then ((b.val i:ℂ)+1)*g b else 0
    map_add' f g := by
      funext a
      simp only [Pi.add_apply]
      simp_rw [mul_add]
      simp only [ite_add_zero, ← Finset.sum_add_distrib]
    map_smul' c f := by
      funext a
      simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro i hi
      split_ifs <;> ring }

theorem expansion_apply (g : Occ n s→ℂ) (a : Occ n (s+1)) :
    expansion g a = ∑ i, if hi : 0<a.val i then (a.val i:ℂ)*g (lowerOcc a i hi) else 0 := by
  classical
  change (∑ b : Occ n s, ∑ i, if raiseOcc b i=a then ((b.val i:ℂ)+1)*g b else 0)=_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  split_ifs with h
  · rw [Finset.sum_eq_single (lowerOcc a i h)]
    · simp [raise_lower,lowerOcc_apply,Nat.cast_sub (show 1≤a.val i by omega)]
    · intro b hb hne
      have hneq : raiseOcc b i≠a := by
        intro he
        apply hne
        apply raiseOcc_injective i
        change raiseOcc b i=raiseOcc (lowerOcc a i h) i
        rw [he,raise_lower]
      simp [hneq]
    · simp
  · apply Finset.sum_eq_zero
    intro b hb
    have hneq : raiseOcc b i≠a := by
      intro he
      have hh := congrArg (fun x : Occ n (s+1)=>x.val i) he
      simp [raiseOcc_apply] at hh
      omega
    simp [hneq]

/-- The actual transpose is injective. Choose a nonzero coefficient
with maximal zeroth occupation and evaluate at its raising there;
all other possible terms have larger zeroth occupation. -/
theorem expansion_injective (i0 : Fin n) :
    Function.Injective (expansion (n:=n) (s:=s)) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro g hg
  by_contra hne
  have hn : ∃ a, g a≠0 := by
    by_contra! h
    apply hne
    exact funext h
  let S := (Finset.univ : Finset (Occ n s)).filter (fun a=>g a≠0)
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image S (fun a=>a.val i0)
    (by obtain ⟨a,ha⟩:=hn; exact ⟨a,by simp [S,ha]⟩)
  have ha0 : g a≠0 := (Finset.mem_filter.mp ha).2
  have h0 := congrFun (LinearMap.mem_ker.mp hg) (raiseOcc a i0)
  rw [expansion_apply] at h0
  rw [Finset.sum_eq_single i0] at h0
  · have hi : 0<(raiseOcc a i0).val i0 := by simp [raiseOcc_apply]
    rw [dif_pos hi,lower_raise] at h0
    change _ = 0 at h0
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr hi.ne') ha0) h0
  · intro i hi hne'
    split_ifs with hip
    · have hval : (lowerOcc (raiseOcc a i0) i hip).val i0=a.val i0+1 := by
        rw [lowerOcc_apply,raiseOcc_apply]
        simp [Ne.symm hne']
      have hz : g (lowerOcc (raiseOcc a i0) i hip)=0 := by
        by_contra h
        have hm := hmax (lowerOcc (raiseOcc a i0) i hip) (by simp [S,h])
        omega
      rw [hz,mul_zero]
    · rfl
  · simp

/-- Contraction and expansion are transposes with respect to the
literal finite-coordinate evaluation functionals. -/
theorem contraction_eval_unit (f : Occ n (s+1)→ℂ) (b : Occ n s) :
    contraction f b = ∑ a, f a * expansion (occUnit b) a := by
  classical
  simp only [contraction,LinearMap.coe_mk,AddHom.coe_mk,expansion]
  have h (a : Occ n (s+1)) :
      (∑ b' : Occ n s, ∑ i, if raiseOcc b' i=a then ((b'.val i:ℂ)+1)*occUnit b b' else 0) =
        ∑ i, if raiseOcc b i=a then ((b.val i:ℂ)+1) else 0 := by
    rw [Finset.sum_eq_single b]
    · simp [occUnit]
    · intro b' hb' hne
      simp [occUnit,hne]
    · simp
  simp_rw [h,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single (raiseOcc b i)]
  · simp
    ring
  · intro a ha hne
    simp [Ne.symm hne]
  · simp

def coordFunctional {ι : Type*} [Fintype ι] (v : ι→ℂ) : Module.Dual ℂ (ι→ℂ) where
  toFun f := ∑ i,v i*f i
  map_add' f g := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro i hi
    ring

theorem coordFunctional_occUnit (v : Occ n s→ℂ) (a : Occ n s) :
    coordFunctional v (occUnit a)=v a := by
  classical
  change (∑ b,v b*occUnit a b)=v a
  rw [Finset.sum_eq_single a]
  · simp [occUnit]
  · intro b hb hne
    simp [occUnit,hne]
  · simp

/-- Exact surjectivity of contraction, obtained from the injective
transpose via the field-linear dual map theorem. -/
theorem contraction_surjective (i0 : Fin n) :
    Function.Surjective (contraction (n:=n) (s:=s)) := by
  intro g
  obtain ⟨l,hl⟩ := LinearMap.dualMap_surjective_of_injective (expansion_injective (s:=s) i0)
    (coordFunctional g)
  let f (a : Occ n (s+1)) := l (occUnit a)
  refine ⟨f,?_⟩
  funext b
  rw [contraction_eval_unit]
  have he := LinearMap.congr_fun hl (occUnit b)
  change l (expansion (occUnit b))=coordFunctional g (occUnit b) at he
  rw [coordFunctional_occUnit] at he
  rw [← he]
  conv_rhs => rw [←occUnit_expansion (expansion (occUnit b))]
  rw [map_sum]
  simp only [map_smul,smul_eq_mul,f]
  apply Finset.sum_congr rfl
  intro a ha
  ring

theorem contraction_ker_finrank (i0 : Fin n) :
    Module.finrank ℂ (LinearMap.ker (contraction (n:=n) (s:=s)))=
      (n+s-1+1).choose (s+1)-(n+s-1).choose s := by
  have h := LinearMap.finrank_range_add_finrank_ker (contraction (n:=n) (s:=s))
  rw [LinearMap.range_eq_top.mpr (contraction_surjective i0),finrank_top,
      Module.finrank_pi,Module.finrank_pi,occ_card,occ_card] at h
  have he : n+s-1+1=n+(s+1)-1 := by have := i0.isLt; omega
  rw [he]
  omega

theorem contraction_ker_finrank_top (i0 : Fin n) :
    Module.finrank ℂ (LinearMap.ker (contraction (n:=n) (s:=s)))=
      (n+s-1).choose (s+1) := by
  rw [contraction_ker_finrank i0]
  rw [Nat.choose_succ_succ']
  omega


section Casimir

def moveOcc (a : Occ n (s+1)) (i j : Fin n) : Occ n (s+1) :=
  if h : 0<a.val i then raiseOcc (lowerOcc a i h) j else a

theorem moveOcc_self (a : Occ n (s+1)) (i : Fin n) : moveOcc a i i=a := by
  unfold moveOcc
  split_ifs with h
  · exact raise_lower a i h
  · rfl

/-- The exact one-direction term from the root double commutator. -/
def moveTerm (f : Occ n (s+1)→ℂ) (a : Occ n (s+1)) (i j : Fin n) : ℂ :=
  (a.val i:ℂ)*((a.val j:ℂ)+1)*(f a-f (moveOcc a i j))

def occupancyCasimir (f : Occ n (s+1)→ℂ) (a : Occ n (s+1)) : ℂ :=
  ∑ i,∑ j,moveTerm f a i j

def rootPairValue (f : Occ n (s+1)→ℂ) (a : Occ n (s+1)) (i j : Fin n) : ℂ :=
  moveTerm f a i j+moveTerm f a j i

theorem rootPairValue_self (f : Occ n (s+1)→ℂ) (a : Occ n (s+1)) (i : Fin n) :
    rootPairValue f a i i=0 := by simp [rootPairValue,moveTerm,moveOcc_self]

theorem rootPairValue_sum (f : Occ n (s+1)→ℂ) (a : Occ n (s+1)) :
    ∑ i,∑ j,rootPairValue f a i j = 2*occupancyCasimir f a := by
  simp only [rootPairValue,Finset.sum_add_distrib,occupancyCasimir]
  rw [Finset.sum_comm (f:=fun i j=>moveTerm f a j i)]
  ring

theorem occ_cast_sum (a : Occ n (s+1)) : (∑ i,(a.val i:ℂ))=(s+1:ℕ) := by
  rw [←Nat.cast_sum,a.property]

theorem moveTerm_row (f : Occ n (s+1)→ℂ) (a : Occ n (s+1)) (i : Fin n) :
    (∑ j,moveTerm f a i j)=
      (a.val i:ℂ)*((n:ℂ)+s)*f a -
       (if hi : 0<a.val i then (a.val i:ℂ)*contraction f (lowerOcc a i hi) else 0) := by
  by_cases hi : 0<a.val i
  · rw [dif_pos hi]
    let b := lowerOcc a i hi
    have h (j : Fin n) :
        (a.val i:ℂ)*((a.val j:ℂ)+1)*f (moveOcc a i j) =
          (a.val i:ℂ)*((b.val j:ℂ)+1)*f (raiseOcc b j) +
            (if j=i then (a.val i:ℂ)*f a else 0) := by
      rw [moveOcc,dif_pos hi]
      by_cases he : j=i
      · subst j
        simp only [b,lowerOcc_apply,if_pos rfl,if_true,Nat.cast_sub (show 1≤a.val i by omega),
          Nat.cast_one,sub_add_cancel,raise_lower]
        ring
      · simp [b,lowerOcc_apply,he]
    have hs : (∑ j : Fin n, (a.val i:ℂ)*((a.val j:ℂ)+1)*f (moveOcc a i j)) =
        (a.val i:ℂ)*contraction f b+(a.val i:ℂ)*f a := by
      simp_rw [h]
      rw [Finset.sum_add_distrib]
      simp_rw [mul_assoc]
      rw [←Finset.mul_sum]
      change (a.val i:ℂ)*contraction f b+_ = _
      simp
    unfold moveTerm
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,hs]
    have ht : (∑ j : Fin n, (a.val i:ℂ)*((a.val j:ℂ)+1)*f a) =
        (a.val i:ℂ)*((s:ℂ)+1+n)*f a := by
      rw [←Finset.sum_mul,←Finset.mul_sum,Finset.sum_add_distrib,occ_cast_sum]
      simp
    rw [ht]
    ring
  · have he : a.val i=0 := Nat.eq_zero_of_not_pos hi
    rw [dif_neg hi]
    simp [moveTerm,he]

/-- Exact occupancy-Casimir factorization. The only top-Degree
eigenspace is the kernel of the actual contraction, not an assumed
projection to an abstract representation. -/
theorem occupancyCasimir_factorization (f : Occ n (s+1)→ℂ) (a : Occ n (s+1)) :
    occupancyCasimir f a = ((s:ℂ)+1)*((n:ℂ)+s)*f a-expansion (contraction f) a := by
  unfold occupancyCasimir
  simp_rw [moveTerm_row]
  rw [Finset.sum_sub_distrib,expansion_apply,←Finset.sum_mul,←Finset.sum_mul,occ_cast_sum]
  push_cast
  rfl

theorem occupancyCasimir_top_iff (i0 : Fin n) (f : Occ n (s+1)→ℂ) :
    (∀ a,occupancyCasimir f a=((s:ℂ)+1)*((n:ℂ)+s)*f a) ↔
      contraction f=0 := by
  constructor
  · intro h
    apply expansion_injective i0
    funext a
    have he := h a
    rw [occupancyCasimir_factorization] at he
    change _ = _ at he
    have hz : expansion (contraction f) a=0 := by linear_combination -he
    rw [hz,map_zero,Pi.zero_apply]
  · intro h a
    rw [occupancyCasimir_factorization,h,map_zero,Pi.zero_apply,sub_zero]

/-- The actual Euler equation at the top degree singles out this
kernel, using the concrete occupancy double-commutator formula. -/
theorem top_from_euler (i0 : Fin n) (c : ℂ) (hc : c≠0)
    (f : Occ n (s+1)→ℂ)
    (h : ∀ a, (c/2)*(∑ i,∑ j, rootPairValue f a i j) =
      c*(((s:ℂ)+1)*((n:ℂ)+s))*f a) :
    contraction f=0 := by
  apply (occupancyCasimir_top_iff i0 f).mp
  intro a
  have he := h a
  rw [rootPairValue_sum] at he
  apply mul_left_cancel₀ hc
  linear_combination he

end Casimir

end
end AVCheck.ActualOccupancyCasimir
