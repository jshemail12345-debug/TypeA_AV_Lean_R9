import AVCheck.ActualSymmetric
import AVCheck.ActualPrimaryLocus
import AVCheck.Certificate
import Mathlib.Algebra.GeomSum
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! Primary-block verification of the high symbol. The common-power
    annihilation condition is derived from the actual primary
    decomposition and small-symbol ranks. -/

namespace AVCheck.ActualHighPrimary

open scoped BigOperators
open Finset AVCheck.High AVCheck.ActualSymmetric
open AVCheck.CommonLocus AVCheck.ActualPrimaryLocus

section Intertwining
variable {K W Z : Type*} [Field K] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]

/-- A Horner coefficient in the reciprocal characteristic series
    respects every actual intertwining linear map. -/
theorem B_intertwines (H : ℕ → K) (T : Module.End K W) (S : Module.End K Z)
    (L : W →ₗ[K] Z) (h : ∀ w, L (T w) = S (L w)) (D : ℕ) (w : W) :
    L (B H T D w) = B H S D (L w) := by
  induction D with
  | zero => simp [B_zero]
  | succ D ih =>
    simp only [B_succ, LinearMap.add_apply, Module.End.mul_apply,
      LinearMap.smul_apply, Module.End.one_apply, map_add, map_smul, h, ih]

theorem pow_intertwines (T : Module.End K W) (S : Module.End K Z)
    (L : W →ₗ[K] Z) (h : ∀ w, L (T w) = S (L w)) (j : ℕ) (w : W) :
    L ((T^j) w) = (S^j) (L w) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,h,ih]

end Intertwining

section PrimaryProjection
variable {K W I : Type*} [Field K] [AddCommGroup W] [Module K W] [DecidableEq I]
  {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

/-- Projection to a genuine direct factor of the ambient module. -/
def primaryProj (e : W ≃ₗ[K] ((i:I) → V i)) (i : I) : W →ₗ[K] V i :=
  (LinearMap.proj i).comp e.toLinearMap

@[simp] theorem primaryProj_apply (e : W ≃ₗ[K] ((i:I) → V i)) (i : I) (w : W) :
    primaryProj e i w = e w i := rfl

theorem primaryProj_surjective (e : W ≃ₗ[K] ((i:I) → V i)) (i : I) :
    Function.Surjective (primaryProj e i) := by
  intro v
  refine ⟨e.symm (Function.update 0 i v),?_⟩
  simp

/-- Vanishing of the actual global B_D is equivalent to its vanishing
    on all primary blocks. -/
theorem primary_B_zero_iff
    (e : W ≃ₗ[K] ((i:I) → V i)) (T : Module.End K W) (S : ∀ i, Module.End K (V i))
    (h : ∀ i w, e (T w) i = S i (e w i))
    (H : ℕ → K) (D : ℕ) :
    B H T D = 0 ↔ ∀ i, B H (S i) D = 0 := by
  constructor
  · intro hB i
    apply LinearMap.ext
    intro y
    obtain ⟨w,rfl⟩ := primaryProj_surjective e i y
    rw [← B_intertwines H T (S i) (primaryProj e i) (h i), hB]
    simp
  · intro hB
    apply LinearMap.ext
    intro w
    apply e.injective
    funext i
    change primaryProj e i (B H T D w) = primaryProj e i (0 : W)
    rw [B_intertwines H T (S i) (primaryProj e i) (h i), hB i]
    simp

/-- The common-power annihilation condition on the ambient actual
    operator follows from its pointwise block counterparts. -/
theorem primary_pow_B_zero
    (e : W ≃ₗ[K] ((i:I) → V i)) (T : Module.End K W) (S : ∀ i, Module.End K (V i))
    (h : ∀ i w, e (T w) i = S i (e w i)) (H : ℕ → K) (D k : ℕ)
    (hk : ∀ i, (S i)^k * B H (S i) D = 0) :
    T^k * B H T D = 0 := by
  apply LinearMap.ext
  intro w
  apply e.injective
  funext i
  change primaryProj e i ((T^k * B H T D) w) = primaryProj e i (0 : W)
  rw [Module.End.mul_apply, pow_intertwines T (S i) (primaryProj e i) (h i),
    B_intertwines H T (S i) (primaryProj e i) (h i), ←Module.End.mul_apply, hk i]
  simp

end PrimaryProjection

section Roots
variable {K : Type*} [Field K]
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The characteristic roots contributing to H_X after translating the
    unique residual eigenspace b to zero. Every nonzero block contributes
    exactly q*a_i consecutive copies of its eigenvalue. -/
noncomputable def blockRoots (u : I → K) (a : I → ℕ) (q : ℕ) (b : I) : List K :=
  ((Finset.univ : Finset I).erase b).toList.flatMap fun i => List.replicate (q*a i) (u i)

theorem flatMap_root_length (u : I → K) (a : I → ℕ) (q : ℕ) (l : List I) :
    (l.flatMap fun i => List.replicate (q*a i) (u i)).length =
      (l.map (fun i => q*a i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih]

/-- The exact degree L of the scalar polynomial H_X. -/
theorem blockRoots_length (u : I → K) (a : I → ℕ) (q m : ℕ) (b : I)
    (ha : (∑ i, a i)=m) :
    (blockRoots u a q b).length = q*(m-a b) := by
  rw [blockRoots, flatMap_root_length, Finset.sum_map_toList, ←Finset.mul_sum]
  have he := Finset.sum_erase_add (s:=Finset.univ) a (Finset.mem_univ b)
  rw [ha] at he
  congr 1
  omega

theorem flatMap_root_segment (u : I → K) (a : I → ℕ) (q : ℕ) (l : List I)
    (i : I) (hi : i ∈ l) :
    ∃ pre post,
      (l.flatMap fun j => List.replicate (q*a j) (u j)) =
        pre++List.replicate (q*a i) (u i)++post := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rcases List.mem_cons.mp hi with e | h
    · subst j
      exact ⟨[], l.flatMap (fun k => List.replicate (q*a k) (u k)), by simp⟩
    · obtain ⟨pre,post,he⟩ := ih h
      exact ⟨List.replicate (q*a j) (u j) ++ pre,post, by simp [he,List.append_assoc]⟩

theorem blockRoots_segment (u : I → K) (a : I → ℕ) (q : ℕ) (b i : I)
    (hi : i ≠ b) :
    ∃ pre post, blockRoots u a q b = pre++List.replicate (q*a i) (u i)++post := by
  apply flatMap_root_segment
  exact Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ i⟩)

/-- The translated nonzero-characteristic roots really are nonzero. -/
theorem blockRoots_ne_zero (u : I → K) (a : I → ℕ) (q : ℕ) (b : I)
    (hu : Function.Injective u) (hub : u b=0) :
    ∀ x ∈ blockRoots u a q b, x ≠ 0 := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := List.mem_flatMap.mp hx
  have hib : i ≠ b := (Finset.mem_erase.mp (Finset.mem_toList.mp hi)).1
  have hxu := List.eq_of_mem_replicate hx
  intro hz
  apply hib
  apply hu
  rw [←hxu,hz,hub]

theorem blockRoots_length_le (u : I → K) (a : I → ℕ) (q m : ℕ) (b : I)
    (ha : (∑ i, a i)=m) :
    (blockRoots u a q b).length ≤ (m+1)*q := by
  rw [blockRoots_length u a q m b ha, Nat.mul_comm q (m-a b)]
  exact Nat.mul_le_mul_right q (by omega)

end Roots

section BlockCriteria
variable {K : Type*} [Field K]
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {W : Type*} [AddCommGroup W] [Module K W]
variable {M : I → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]

/-- On a translated primary block the operator has form N+uI. -/
def shiftedBlock (N : ∀ i, Module.End K (M i)) (u : I → K) (i : I) :
    Module.End K (M i) :=
  N i + u i • 1

theorem shiftedBlock_sub_scalar
    (N : ∀ i, Module.End K (M i)) (u : I → K) (i : I) :
    shiftedBlock N u i - u i • 1 = N i := by
  simp [shiftedBlock]

theorem shiftedBlock_zero
    (N : ∀ i, Module.End K (M i)) (u : I → K) (b : I) (hb : u b = 0) :
    shiftedBlock N u b = N b := by
  simp [shiftedBlock,hb]

/-- On every non-residual block the q*a_i power condition kills
    B_D in the actual block endomorphism ring. -/
theorem B_other_block_zero
    (N : ∀ i, Module.End K (M i)) (u : I → K) (a : I → ℕ)
    (q m : ℕ) (b i : I) (hi : i ≠ b)
    (ha : ∑ j, a j = m)
    (hkill : (N i)^(q*a i) = 0) :
    B (rootCoeff (blockRoots u a q b)) (shiftedBlock N u i) ((m+1)*q) = 0 := by
  have hD := blockRoots_length_le u a q m b ha
  obtain ⟨pre,post,he⟩ := blockRoots_segment u a q b i hi
  rw [he] at hD ⊢
  apply B_root_power_block_zero _ _ _ _ _ _ hD
  rw [shiftedBlock_sub_scalar]
  exact hkill

/-- On the residual block all characteristic factors are invertible
    except exactly the required nilpotent power. -/
theorem B_residual_block_zero_iff
    (N : ∀ i, Module.End K (M i)) (u : I → K) (a : I → ℕ)
    (q m : ℕ) (b : I)
    (hu : Function.Injective u) (hub : u b = 0)
    (ha : ∑ i, a i = m) (hnil : IsNilpotent (N b)) :
    B (rootCoeff (blockRoots u a q b)) (shiftedBlock N u b) ((m+1)*q) = 0 ↔
      (N b)^(q*(a b+1)) = 0 := by
  rw [shiftedBlock_zero N u b hub]
  exact residual_block_exponent (N b) hnil (blockRoots u a q b)
    (blockRoots_ne_zero u a q b hu hub) q m (a b) (by
      rw [←ha]
      exact Finset.single_le_sum (fun i _ => Nat.zero_le (a i)) (Finset.mem_univ b))
    (blockRoots_length u a q m b ha)

/-- The previously explicit hkill premise is now derived from the
    genuine primary decomposition: the nonzero eigenvalue factors
    kill B_D on every non-residual primary block, and the sole
    remaining block is nilpotent. -/
theorem primary_BD_nilpotent_image
    (e : W ≃ₗ[K] ((i:I) → M i)) (T : Module.End K W)
    (N : ∀ i, Module.End K (M i)) (u : I → K) (a : I → ℕ)
    (q m : ℕ) (b : I) (hub : u b = 0)
    (ha : ∑ i, a i = m)
    (hT : ∀ i w, e (T w) i = shiftedBlock N u i (e w i))
    (hnil : IsNilpotent (N b))
    (hOther : ∀ i ≠ b, (N i)^(q*a i) = 0) :
    ∃ k, T^k * B (rootCoeff (blockRoots u a q b)) T ((m+1)*q) = 0 := by
  obtain ⟨k,hk⟩ := hnil
  refine ⟨k,primary_pow_B_zero e T (shiftedBlock N u) hT _ _ k ?_⟩
  intro i
  by_cases hi : i = b
  · subst i
    rw [shiftedBlock_zero N u b hub,hk,zero_mul]
  · rw [B_other_block_zero N u a q m b i hi ha (hOther i hi),mul_zero]

/-- All actual primary factors together: the sole possible nonzero
    component of B_D is the one at the translated residual eigenvalue. -/
theorem primary_BD_zero_iff
    (e : W ≃ₗ[K] ((i:I) → M i)) (T : Module.End K W)
    (N : ∀ i, Module.End K (M i)) (u : I → K) (a : I → ℕ)
    (q m : ℕ) (b : I) (hu : Function.Injective u) (hub : u b = 0)
    (ha : ∑ i, a i = m)
    (hT : ∀ i w, e (T w) i = shiftedBlock N u i (e w i))
    (hnil : IsNilpotent (N b))
    (hOther : ∀ i ≠ b, (N i)^(q*a i) = 0) :
    B (rootCoeff (blockRoots u a q b)) T ((m+1)*q) = 0 ↔
      (N b)^(q*(a b+1)) = 0 := by
  rw [primary_B_zero_iff e T (shiftedBlock N u) hT]
  constructor
  · intro h
    exact (B_residual_block_zero_iff N u a q m b hu hub ha hnil).mp (h b)
  · intro h i
    by_cases hi : i = b
    · subst i
      exact (B_residual_block_zero_iff N u a q m b hu hub ha hnil).mpr h
    · exact B_other_block_zero N u a q m b i hi ha (hOther i hi)

/-- Actual symmetric-power zero criterion under concentrated residual
    multiplicity. The global common-power annihilation premise is no
    longer an independent assumption. -/
theorem primary_symmetricHigh_zero_iff {n s : ℕ} (hs : 0 < s)
    (e : AVCheck.ActualSymmetric.V K n ≃ₗ[K] ((i:I) → M i))
    (T : Module.End K (AVCheck.ActualSymmetric.V K n))
    (N : ∀ i, Module.End K (M i)) (u : I → K) (a : I → ℕ)
    (q m : ℕ) (b : I) (hu : Function.Injective u) (hub : u b = 0)
    (ha : ∑ i, a i = m)
    (hT : ∀ i w, e (T w) i = shiftedBlock N u i (e w i))
    (hnil : IsNilpotent (N b))
    (hOther : ∀ i ≠ b, (N i)^(q*a i) = 0)
    (mom : (Fin s → Fin (s*((m+1)*q)+1)) → K)
    (hmom : ∀ π a, mom (indexPerm π a) = mom a)
    (hnorm : mom (constantIndex s ((m+1)*q) hs) = 1) :
    symmetricHigh (B (rootCoeff (blockRoots u a q b)) T) mom hmom = 0 ↔
      (N b)^(q*(a b+1)) = 0 := by
  have hL := blockRoots_length_le u a q m b ha
  rw [symmetricHigh_zero_iff hs T _ mom hmom
    (fun j => B_recurrence _ _ _ j (fun k hk =>
      rootCoeff_support (blockRoots u a q b) k (by omega)))
    (B_commute _ _ _)
    (primary_BD_nilpotent_image e T N u a q m b hub ha hT hnil hOther) hnorm]
  exact primary_BD_zero_iff e T N u a q m b hu hub ha hT hnil hOther

/-- Subtract the residual eigenvalue from the actual ambient operator:
    the same decomposition identifies the shifted primary blocks,
    rather than assuming a new decomposition. -/
theorem shifted_primary_intertwining
    (e : W ≃ₗ[K] ((i:I) → M i)) (T : Module.End K W)
    (N : ∀ i, Module.End K (M i)) (u : I → K) (b : I)
    (hT : ∀ i w, e (T w) i = shiftedBlock N u i (e w i)) :
    ∀ i w, e ((T-u b•1) w) i =
      shiftedBlock N (fun j => u j-u b) i (e w i) := by
  intro i w
  simp only [LinearMap.sub_apply, map_sub, LinearMap.smul_apply, Module.End.one_apply,
    map_smul, Pi.sub_apply, Pi.smul_apply, hT, shiftedBlock, LinearMap.add_apply, sub_smul]
  rw [add_sub_assoc]

theorem translated_eigenvalues_injective (u : I → K) (b : I)
    (hu : Function.Injective u) : Function.Injective (fun i => u i-u b) := by
  intro i j he
  exact hu (sub_left_injective he)

end BlockCriteria

section PrimaryRankSpecialization
variable {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ}
variable {M : I → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
  [∀ i,FiniteDimensional ℂ (M i)]

/-- Nilpotence of every primary endomorphism follows from its actual
    Jordan basis. The integer length bound is the sum of its chain lengths. -/
theorem jordanPrimary_nilpotent (J : PrimaryData I p)
    (N : ∀ i,Module.End ℂ (M i))
    (B : JordanIdentifications J M N) (i : I) :
    IsNilpotent (N i) := by
  refine ⟨(J.rows i).sum, (actual_power_zero_iff J M N B i _).mpr ?_⟩
  exact AVCheck.Geometry.rankAt_zero_of_rows_le _ _ (fun x hx => List.le_sum_of_mem hx)

/-- From the actual small-symbol rank condition and residual
    concentration, every off-residual block has N^(q*a)=0. -/
theorem actualSmall_other_power_zero (J : PrimaryData I p)
    (N : ∀ i,Module.End ℂ (M i)) (m r q : ℕ)
    (hsmall : ActualSmall J M N m q)
    (total : ∑ i, (J.rows i).sum = m*p+r)
    (b : I) (hb : J.d b = r) (i : I) (hi : i ≠ b) :
    (N i)^(q*J.a i) = 0 := by
  have hd := other_residual_zero J r (residual_sum J m r total hsmall.1) b hb i hi
  have hR := hsmall.2 i
  rw [hd] at hR
  exact (range_finrank_zero_iff _).mp (Nat.eq_zero_of_le_zero hR)

/-- In the concentrated case, the actual symmetric-power symbol on the
    shifted matrix has exactly the manuscript's high nilpotent-rank test.
    Off-primary powers and the remaining nilpotent image bound are proved
    from small-symbol ranks and the actual Jordan identifications. -/
theorem actual_primary_shifted_high_zero_iff {n s : ℕ} (hs : 0 < s)
    (J : PrimaryData I p)
    (N : ∀ i,Module.End ℂ (M i)) (BJ : JordanIdentifications J M N)
    (e : AVCheck.ActualSymmetric.V ℂ n ≃ₗ[ℂ] ((i:I) → M i))
    (T : Module.End ℂ (AVCheck.ActualSymmetric.V ℂ n))
    (u : I → ℂ) (hu : Function.Injective u)
    (m r q : ℕ) (hr : 2 ≤ r)
    (hT : ∀ i w, e (T w) i = shiftedBlock N u i (e w i))
    (total : ∑ i, (J.rows i).sum = m*p+r)
    (hsmall : ActualSmall J M N m q)
    (b : I) (hb : J.d b = r)
    (mom : (Fin s → Fin (s*((m+1)*q)+1)) → ℂ)
    (hmom : ∀ π a, mom (indexPerm π a) = mom a)
    (hnorm : mom (constantIndex s ((m+1)*q) hs) = 1) :
    symmetricHigh (B (rootCoeff (blockRoots (fun i => u i-u b) J.a q b))
        (T-u b•1)) mom hmom = 0 ↔ ActualHigh J M N r q := by
  rw [primary_symmetricHigh_zero_iff hs e _ N (fun i => u i-u b) J.a q m b
    (translated_eigenvalues_injective u b hu) (sub_self _) hsmall.1
    (shifted_primary_intertwining e T N u b hT)
    (jordanPrimary_nilpotent J N BJ b)
    (fun i hi => actualSmall_other_power_zero J N m r q hsmall total b hb i hi)
    mom hmom hnorm]
  constructor
  · intro h
    exact Or.inr ⟨b,hb,h⟩
  · rintro (hr' | ⟨i,hi,hpow⟩)
    · omega
    by_cases h : i=b
    · subst i; exact hpow
    have hz := other_residual_zero J r (residual_sum J m r total hsmall.1) b hb i h
    omega

end PrimaryRankSpecialization

section CollisionConcentration
open Polynomial
variable {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E]

/-- Grouped diagonal polynomial readouts along the affine paths to the
    two-eigenvalue collisions. The equation is the cleared radial
    equation on each path; the endpoint is the exact finite ψ-polynomial
    of the manuscript (computed in ActualSymmetric). These are concrete
    identities on finite polynomial coordinates, not a concentration
    or high-symbol zero premise. -/
structure CollisionReadouts (p q m r : ℕ) (u : I → ℂ) (a d : I → ℕ)
    (mom : (Fin (p-r+1) → Fin ((p-r+1)*((m+1)*q)+1)) → ℂ) where
  path : I → E → Polynomial ℂ
  matrix : I → E → E → Polynomial ℂ
  selected : I → E
  radial_eq : ∀ i j,
    collisionDenominator u (fun k => if k=i then 1 else 0)*(path i j).derivative =
      ∑ l, matrix i j l*path i l
  endpoint : ∀ i,
    (path i (selected i)).eval 1 =
      (psiPoly (p-r+1) ((m+1)*q) mom).eval
        (((p*a i+d i:ℕ):ℂ)*((q:ℂ)/(p:ℂ))-1)

/-- The exact arithmetic and algebraic consequence of the grouped
    radial collision identities and the Morris formula: the residual
    multiplicity is concentrated at one eigenvalue. -/
theorem concentration_from_collisionReadouts
    (p q m r : ℕ) (hp : 0<p) (hq : 0<q) (hc : p.Coprime q)
    (hr : 0<r) (hrp : r<p)
    (u : I → ℂ) (hu : Function.Injective u)
    (a d : I → ℕ) (ha : ∑ i, a i = m) (hd : ∑ i, d i = r)
    (hsize : ∀ i, 0<p*a i+d i)
    (mom : (Fin (p-r+1) → Fin ((p-r+1)*((m+1)*q)+1)) → ℂ)
    (C : CollisionReadouts (E:=E) p q m r u a d mom)
    (hstart : ∀ i j, (C.path i j).eval 0 = 0)
    (hMorris : ∀ A : ℕ, (m+1)*q ≤ A →
      (psiPoly (p-r+1) ((m+1)*q) mom).eval (A : ℂ) =
      (-1 : ℂ)^((p-r+1)*((m+1)*q)) * ∏ j ∈ Finset.range (p-r+1),
        risingF (1+(A:ℂ)-((m+1)*q:ℕ)+(j:ℂ)*(q:ℂ)/(p:ℂ)) ((m+1)*q) /
          risingF (1+(j:ℂ)*(q:ℂ)/(p:ℂ)) ((m+1)*q)) :
    ∃ b, d b=r ∧ ∀ i≠b,d i=0 := by
  have hal (i : I) : a i ≤ m := by
    rw [←ha]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)
  have hdl (i : I) : d i ≤ r := by
    rw [←hd]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)
  have hmax (i : I) : p*a i+d i ≤ m*p+r := by
    have h := Nat.mul_le_mul_left p (hal i)
    rw [Nat.mul_comm p m] at h
    have h' := hdl i
    omega
  apply residual_concentrated p q m r hp hq hc hr hrp a d ha hd hsize
  intro i
  have hz := collision_zero_transport u (fun k => if k=i then 1 else 0) hu
    (C.matrix i) (C.path i) (C.radial_eq i) (hstart i) (C.selected i)
  rw [C.endpoint i] at hz
  by_contra hn
  have hres := (phiProduct_ne_zero_iff p q m r (p*a i+d i)
    hp hq hc hr hrp (hsize i) (hmax i)).mp hn
  exact ((psi_two_eigenvalues_ne_zero_iff p q m r (p*a i+d i)
    hp hq hc hr hrp (hsize i) (hmax i) mom hMorris).mpr hres) hz

end CollisionConcentration

section FullHighSymbol
variable {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E] {p : ℕ}
variable {M : I → Type*} [∀ i,AddCommGroup (M i)] [∀ i,Module ℂ (M i)]
  [∀ i,FiniteDimensional ℂ (M i)]

/-- The full high-symbol test, restricted to the small-symbol zero
    locus exactly as in the paper. Here H supplies the coefficients of
    det(1-zX)^c (characteristic-root evaluation is the explicit
    hCoeff identity) and the finite circular moment functional supplies
    mom. Scalar-translation invariance and the grouped radial readout
    are stated separately from the high criterion itself.

    Neither residual concentration nor the ambient hkill condition
    nor a standalone highRead equivalence is an assumption. -/
theorem full_primary_high_zero_iff {n : ℕ}
    (J : PrimaryData I p) (N : ∀ i,Module.End ℂ (M i))
    (BJ : JordanIdentifications J M N)
    (e : AVCheck.ActualSymmetric.V ℂ n ≃ₗ[ℂ] ((i:I) → M i))
    (T : Module.End ℂ (AVCheck.ActualSymmetric.V ℂ n))
    (u : I → ℂ) (hu : Function.Injective u)
    (m r q : ℕ) (hp : 0<p) (hq : 0<q) (hc : p.Coprime q)
    (hr : 2≤r) (hrp : r<p)
    (hT : ∀ i w, e (T w) i = shiftedBlock N u i (e w i))
    (total : ∑ i, (J.rows i).sum = m*p+r)
    (hsize : ∀ i, 0<(J.rows i).sum)
    (hsmall : ActualSmall J M N m q)
    (H : Module.End ℂ (AVCheck.ActualSymmetric.V ℂ n) → ℕ → ℂ)
    (mom : (Fin (p-r+1) → Fin ((p-r+1)*((m+1)*q)+1)) → ℂ)
    (hmom : ∀ π a, mom (indexPerm π a) = mom a)
    (hnorm : mom (constantIndex (p-r+1) ((m+1)*q) (by omega : 0<p-r+1)) = 1)
    (hCoeff : ∀ b, J.d b=r →
      H (T-u b•1) = rootCoeff (blockRoots (fun i => u i-u b) J.a q b))
    (hTranslate : ∀ z : ℂ,
      symmetricHigh (B (H (T-z•1)) (T-z•1)) mom hmom =
        symmetricHigh (B (H T) T) mom hmom)
    (C : CollisionReadouts (E:=E) p q m r u J.a J.d mom)
    (hstart : symmetricHigh (B (H T) T) mom hmom = 0 →
      ∀ i j, (C.path i j).eval 0 = 0)
    (hMorris : ∀ A : ℕ, (m+1)*q ≤ A →
      (psiPoly (p-r+1) ((m+1)*q) mom).eval (A : ℂ) =
      (-1 : ℂ)^((p-r+1)*((m+1)*q)) * ∏ j ∈ Finset.range (p-r+1),
        risingF (1+(A:ℂ)-((m+1)*q:ℕ)+(j:ℂ)*(q:ℂ)/(p:ℂ)) ((m+1)*q) /
          risingF (1+(j:ℂ)*(q:ℂ)/(p:ℂ)) ((m+1)*q)) :
    symmetricHigh (B (H T) T) mom hmom = 0 ↔ ActualHigh J M N r q := by
  have htest (b : I) (hb : J.d b=r) :
      symmetricHigh (B (H T) T) mom hmom = 0 ↔ ActualHigh J M N r q := by
    rw [←hTranslate (u b),hCoeff b hb]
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

end FullHighSymbol

section NormalizedRationalPower
variable {K A : Type*} [Field K] [CharZero K]
  [CommRing A] [NoZeroDivisors A]

/-- A normalized p-th root is unique in any integral domain equipped
    with a characteristic-zero constant-term readout. In particular,
    this applies to actual formal power series. -/
theorem normalized_root_unique (ct : A →+* K) (p : ℕ) (hp : 0<p)
    (F G : A) (hF : ct F=1) (hG : ct G=1) (hpow : F^p=G^p) : F=G := by
  have hsum : (∑ i ∈ Finset.range p, F^i*G^(p-1-i)) ≠ 0 := by
    intro hz
    have hh := congrArg ct hz
    simp only [map_sum,map_mul,map_pow,hF,hG,one_pow,mul_one,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul,mul_one,map_zero] at hh
    exact (Nat.ne_of_gt hp) (by exact_mod_cast hh)
  have he := geom_sum₂_mul F G p
  rw [hpow,sub_self] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hsum)

end NormalizedRationalPower

section RootUniquenessWithZeroDivisors
variable {R : Type*} [CommRing R]

/-- Multiplication by a formal series with invertible constant term is
    injective at zero, even over a coefficient ring with zero divisors.
    The proof is a direct coefficient induction; it does not assume the
    coefficients form a field. -/
theorem formalSeries_eq_zero_of_unit_const_mul_zero
    (S A : PowerSeries R) (hS : IsUnit (PowerSeries.constantCoeff R S))
    (h : S*A=0) : A=0 := by
  apply PowerSeries.ext
  intro n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hc := congrArg (PowerSeries.coeff R n) h
    change PowerSeries.coeff R n (S*A) = PowerSeries.coeff R n 0 at hc
    rw [PowerSeries.coeff_mul,map_zero,Finset.sum_eq_single (0,n)] at hc
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hc
      exact (hS.mul_right_eq_zero).mp hc
    · intro x hx hne
      have hsum := Finset.mem_antidiagonal.mp hx
      have hxlt : x.2<n := by
        by_contra hn
        apply hne
        exact Prod.ext (by omega) (by omega)
      rw [ih _ hxlt,mul_zero]
    · intro hn
      exact False.elim (hn (Finset.mem_antidiagonal.mpr (by omega)))

/-- Normalized formal p-th root uniqueness for any commutative
    coefficient ring in which the scalar p is a unit, including
    quotient rings with zero divisors. -/
theorem normalized_formal_root_unique_ring
    (F G : PowerSeries R) (p : ℕ) (hp : IsUnit (p:R))
    (hF : PowerSeries.constantCoeff R F=1)
    (hG : PowerSeries.constantCoeff R G=1)
    (hpow : F^p=G^p) : F=G := by
  let S : PowerSeries R := ∑ i ∈ Finset.range p, F^i*G^(p-1-i)
  have hS : IsUnit (PowerSeries.constantCoeff R S) := by
    have e : PowerSeries.constantCoeff R S = (p:R) := by
      simp only [S,map_sum,map_mul,map_pow,hF,hG,one_pow,mul_one,
        Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    rw [e]
    exact hp
  have he : S*(F-G)=0 := by
    unfold S
    rw [geom_sum₂_mul,hpow,sub_self]
  exact sub_eq_zero.mp (formalSeries_eq_zero_of_unit_const_mul_zero S (F-G) hS he)

/-- In a commutative algebra over a characteristic-zero field the
    nonzero natural scalar p is automatically a unit, so the preceding
    root-uniqueness lemma applies to arbitrary quotient algebras. -/
theorem normalized_formal_root_unique_alg {K : Type*} [Field K] [CharZero K]
    [Algebra K R] (F G : PowerSeries R) (p : ℕ) (hp : 0<p)
    (hF : PowerSeries.constantCoeff R F=1)
    (hG : PowerSeries.constantCoeff R G=1)
    (hpow : F^p=G^p) : F=G := by
  apply normalized_formal_root_unique_ring F G p _ hF hG hpow
  have hu : IsUnit (p:K) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hp.ne')
  simpa using hu.map (algebraMap K R)

end RootUniquenessWithZeroDivisors

section CharacteristicFactors
open Polynomial
variable {K : Type*} [Field K]
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem rootPolynomial_append (l l' : List K) :
    rootPolynomial (l++l') = rootPolynomial l * rootPolynomial l' := by
  simp [rootPolynomial,List.map_append,List.prod_append]

theorem rootPolynomial_replicate (c : K) (k : ℕ) :
    rootPolynomial (List.replicate k c) = (1-Polynomial.C c*Polynomial.X)^k := by
  simp [rootPolynomial,List.prod_replicate]

theorem rootPolynomial_flatMap (u : I → K) (a : I → ℕ) (q : ℕ) (l : List I) :
    rootPolynomial (l.flatMap fun i => List.replicate (q*a i) (u i)) =
      (l.map fun i => (1-Polynomial.C (u i)*Polynomial.X)^(q*a i)).prod := by
  induction l with
  | nil => simp [rootPolynomial]
  | cons i l ih =>
    simp only [List.flatMap_cons,List.map_cons,List.prod_cons]
    rw [rootPolynomial_append,rootPolynomial_replicate,ih]

theorem rootPolynomial_blockRoots (u : I → K) (a : I → ℕ) (q : ℕ) (b : I) :
    rootPolynomial (blockRoots u a q b) =
      ∏ i ∈ (Finset.univ : Finset I).erase b,
        (1-Polynomial.C (u i)*Polynomial.X)^(q*a i) := by
  rw [blockRoots,rootPolynomial_flatMap,Finset.prod_map_toList]

/-- Exact determinant factor product over the primary eigenvalues.
    This is det(1-zX) in a Jordan basis. -/
noncomputable def primaryDetFactor (u : I → K) (n : I → ℕ) : Polynomial K :=
  ∏ i : I, (1-Polynomial.C (u i)*Polynomial.X)^(n i)

theorem primaryDetFactor_concentrated (u : I → K) (a d : I → ℕ)
    (p : ℕ) (b : I) (hub : u b=0) (hd : ∀ i≠b,d i=0) :
    primaryDetFactor u (fun i => p*a i+d i) =
      ∏ i ∈ (Finset.univ : Finset I).erase b,
        (1-Polynomial.C (u i)*Polynomial.X)^(p*a i) := by
  unfold primaryDetFactor
  rw [←Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ b)]
  simp only [hub,Polynomial.C_0,zero_mul,sub_zero,one_pow,mul_one]
  apply Finset.prod_congr rfl
  intro i hi
  rw [hd i (Finset.mem_erase.mp hi).1,add_zero]

/-- The p-th power of the candidate H is exactly the q-th power of the
    characteristic determinant after residual concentration. -/
theorem rootPolynomial_power_relation (u : I → K) (a d : I → ℕ)
    (p q : ℕ) (b : I) (hub : u b=0) (hd : ∀ i≠b,d i=0) :
    rootPolynomial (blockRoots u a q b)^p =
      (primaryDetFactor u (fun i => p*a i+d i))^q := by
  rw [rootPolynomial_blockRoots,primaryDetFactor_concentrated u a d p b hub hd,
    ←Finset.prod_pow,←Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i hi
  rw [←pow_mul,←pow_mul]
  congr 1
  ring

theorem rootCoeff_zero_index (roots : List K) :
    rootCoeff roots 0 = 1 := by
  induction roots with
  | nil => rfl
  | cons u us ih => exact ih

theorem rootPolynomial_constant_one (roots : List K) :
    (rootPolynomial roots).coeff 0 = 1 := by
  rw [←rootCoeff_eq_coeff,rootCoeff_zero_index]

section Series
variable [CharZero K]

/-- A formal rational power has defining identities H(0)=1 and
    H^p=P^q. Once P is the exact primary characteristic determinant,
    its coefficients are forced to be the concrete root coefficients
    above, without an assumption H = rootCoeff. -/
theorem normalized_series_coeff_from_primaryFactors
    (u : I → K) (a d : I → ℕ) (p q : ℕ) (hp : 0<p)
    (b : I) (hub : u b=0) (hd : ∀ i≠b,d i=0)
    (H : ℕ → K)
    (h0 : H 0 = 1)
    (hpow : (PowerSeries.mk H)^p =
      (primaryDetFactor u (fun i => p*a i+d i) : PowerSeries K)^q) :
    H = rootCoeff (blockRoots u a q b) := by
  let Q := rootPolynomial (blockRoots u a q b)
  have hQ0 : PowerSeries.constantCoeff K (Q : PowerSeries K) = 1 := by
    rw [Polynomial.constantCoeff_coe]
    exact rootPolynomial_constant_one _
  have hH0 : PowerSeries.constantCoeff K (PowerSeries.mk H) = 1 := by
    rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_mk,h0]
  have hQpow : (Q : PowerSeries K)^p =
      (primaryDetFactor u (fun i => p*a i+d i) : PowerSeries K)^q := by
    rw [←Polynomial.coe_pow,←Polynomial.coe_pow]
    exact congrArg (fun f : Polynomial K => (f : PowerSeries K))
      (rootPolynomial_power_relation u a d p q b hub hd)
  have he := normalized_root_unique (PowerSeries.constantCoeff K) p hp
    (PowerSeries.mk H) (Q : PowerSeries K) hH0 hQ0 (hpow.trans hQpow.symm)
  funext j
  have hj := congrArg (PowerSeries.coeff K j) he
  rw [PowerSeries.coeff_mk,Polynomial.coeff_coe] at hj
  exact hj.trans (rootCoeff_eq_coeff _ _).symm

end Series

end CharacteristicFactors

section DeterminantByHeight
variable {R J : Type*} [CommRing R] [Fintype J] [DecidableEq J]

/-- Determinant of a block-upper-triangular sparse matrix, proved from
    its actual permutation expansion. No global ordering of the Jordan
    chains is needed: an off-diagonal nonzero entry strictly lowers
    its row height. A permutation preserving the total height must
    therefore be the identity. -/
theorem det_eq_diag_of_height (A : Matrix J J R) (height : J → ℕ)
    (hzero : ∀ i j, i≠j → height j ≤ height i → A i j = 0) :
    A.det = ∏ i, A i i := by
  classical
  rw [Matrix.det_apply']
  refine (Finset.sum_eq_single 1 ?_ ?_).trans ?_
  · intro σ _ hσ
    have hne : ∃ x, σ x ≠ x := by
      by_contra hh
      apply hσ
      ext x
      by_contra H
      exact hh ⟨x,H⟩
    obtain ⟨x,hx⟩ := hne
    have hex : ∃ i, σ i ≠ i ∧ height i ≤ height (σ i) := by
      by_contra hh
      have hle (i : J) : height (σ i) ≤ height i := by
        by_cases e : σ i=i
        · simp [e]
        · exact (lt_of_not_ge (fun he => hh ⟨i,e,he⟩)).le
      have hlt : height (σ x) < height x :=
        lt_of_not_ge (fun he => hh ⟨x,hx,he⟩)
      have hsum : (∑ i, height (σ i)) < (∑ i, height i) :=
        Finset.sum_lt_sum (fun i _ => hle i) ⟨x,Finset.mem_univ x,hlt⟩
      rw [Equiv.sum_comp σ height] at hsum
      exact (lt_irrefl _) hsum
    obtain ⟨i,hi,hih⟩ := hex
    have H : (∏ j : J, A (σ j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (hzero _ _ hi hih)
    rw [H,mul_zero]
  · simp
  · simp

end DeterminantByHeight

section ActualJordanDeterminant
open Polynomial AVCheck.ActualJordanRank AVCheck.Geometry
variable {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ}
variable (J : PrimaryData I p)

/-- The literal joint primary Jordan basis index, one coordinate for
    each member of each Jordan chain of each generalized eigenspace. -/
abbrev JointIndex := Σ i : I, AVCheck.ActualJordanRank.Index (J.rows i).get

def jointHeight (i : JointIndex J) : ℕ := i.2.2.val

def jointJordanMatrix (u : I → ℂ) : Matrix (JointIndex J) (JointIndex J) ℂ :=
  Matrix.blockDiagonal' (fun i => blockJordan (J.rows i).get + u i • 1)

theorem jointJordan_diag (u : I → ℂ) (i : JointIndex J) :
    jointJordanMatrix J u i i = u i.1 := by
  rcases i with ⟨i,k,j⟩
  simp [jointJordanMatrix,blockJordan,AVCheck.Jordan.jordan,AVCheck.Jordan.shift,
    Matrix.blockDiagonal'_apply_eq,Matrix.one_apply]

theorem jointJordan_height_zero (u : I → ℂ) (i j : JointIndex J)
    (hne : i≠j) (hle : jointHeight J j ≤ jointHeight J i) :
    jointJordanMatrix J u i j = 0 := by
  rcases i with ⟨i,k,x⟩
  rcases j with ⟨j,l,y⟩
  by_cases h : i=j
  · subst j
    rw [jointJordanMatrix,Matrix.blockDiagonal'_apply_eq]
    have hne' : (⟨k,x⟩ : Index (J.rows i).get) ≠ ⟨l,y⟩ := by
      intro H
      apply hne
      exact congrArg (Sigma.mk i) H
    simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,if_neg hne',
      smul_zero,add_zero]
    by_cases hkl : k=l
    · subst l
      change y.val ≤ x.val at hle
      have hh : ¬ y.val=x.val+1 := by omega
      simp [blockJordan,Matrix.blockDiagonal'_apply_eq,AVCheck.Jordan.jordan,
        AVCheck.Jordan.shift,hh]
    · exact Matrix.blockDiagonal'_apply_ne _ _ _ hkl
  · exact Matrix.blockDiagonal'_apply_ne _ _ _ h

theorem jointIndex_card_inner (i : I) :
    Fintype.card (AVCheck.ActualJordanRank.Index (J.rows i).get) = (J.rows i).sum := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  conv_rhs => rw [←List.ofFn_get (J.rows i),List.sum_ofFn]

/-- Reverse characteristic polynomial of the literal Jordan matrix:
    det(1-zT) is the product of all primary eigenvalue factors
    with their actual Jordan-chain cardinalities. -/
theorem jointJordan_reverseCharpoly (u : I → ℂ) :
    (jointJordanMatrix J u).charpolyRev =
      primaryDetFactor u (fun i => (J.rows i).sum) := by
  unfold Matrix.charpolyRev
  let A : Matrix (JointIndex J) (JointIndex J) (Polynomial ℂ) :=
    1 - (X : Polynomial ℂ) • (jointJordanMatrix J u).map Polynomial.C
  change A.det = _
  have hz (i j : JointIndex J) (hne : i≠j)
      (hle : jointHeight J j≤jointHeight J i) : A i j=0 := by
    simp [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,hne,
      jointJordan_height_zero J u i j hne hle]
  rw [det_eq_diag_of_height A (jointHeight J) hz]
  have hdiag (i : JointIndex J) : A i i = 1 - Polynomial.C (u i.1) * Polynomial.X := by
    simp only [A,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,if_pos rfl,if_true,Matrix.map_apply,jointJordan_diag,smul_eq_mul]
    ring
  simp_rw [hdiag]
  rw [Fintype.prod_sigma]
  unfold primaryDetFactor
  apply Finset.prod_congr rfl
  intro i _
  simp [jointIndex_card_inner]

theorem jointJordan_mulVec (u : I → ℂ) (v : JointIndex J → ℂ)
    (i : I) (x : Index (J.rows i).get) :
    (jointJordanMatrix J u).mulVec v ⟨i,x⟩ =
      (blockJordan (J.rows i).get + u i•1).mulVec (fun j => v ⟨i,j⟩) x := by
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro j hj
    simp only [jointJordanMatrix,Matrix.blockDiagonal'_apply_eq]
  · intro k hk hne
    apply Finset.sum_eq_zero
    intro j hj
    simp only [jointJordanMatrix,Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hne),zero_mul]
  · simp

section CombinedBasis
variable {W : Type*} [AddCommGroup W] [Module ℂ W]
variable {M : I → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
variable (N : ∀ i, Module.End ℂ (M i)) (BJ : JordanIdentifications J M N)

/-- Combine the genuine primary decomposition and Jordan bases to one
    actual ambient linear equivalence. -/
noncomputable def combinedPrimaryCoords (e : W ≃ₗ[ℂ] ((i:I) → M i)) :
    W ≃ₗ[ℂ] (JointIndex J → ℂ) where
  toFun w x := (BJ.basis x.1).symm (e w x.1) x.2
  invFun v := e.symm (fun i => BJ.basis i (fun j => v ⟨i,j⟩))
  left_inv w := by
    apply e.injective
    funext i
    simp
  right_inv v := by
    funext x
    simp
  map_add' v w := by
    funext x
    simp
  map_smul' c w := by
    funext x
    simp

@[simp] theorem combinedPrimaryCoords_apply (e : W ≃ₗ[ℂ] ((i:I) → M i))
    (w : W) (x : JointIndex J) :
    combinedPrimaryCoords J N BJ e w x = (BJ.basis x.1).symm (e w x.1) x.2 := rfl

@[simp] theorem combinedPrimaryCoords_symm_apply
    (e : W ≃ₗ[ℂ] ((i:I) → M i)) (v : JointIndex J → ℂ) :
    (combinedPrimaryCoords J N BJ e).symm v =
      e.symm (fun i => BJ.basis i (fun j => v ⟨i,j⟩)) := rfl

/-- In that actual basis the ambient operator is the literal joint
    Jordan matrix, with no determinant-factor source theorem assumed. -/
theorem combinedPrimaryCoords_conj
    (e : W ≃ₗ[ℂ] ((i:I) → M i)) (T : Module.End ℂ W) (u : I → ℂ)
    (hT : ∀ i w, e (T w) i = shiftedBlock N u i (e w i)) :
    (combinedPrimaryCoords J N BJ e).conj T = (jointJordanMatrix J u).mulVecLin := by
  apply LinearMap.ext
  intro v
  funext x
  rcases x with ⟨i,j⟩
  rw [LinearEquiv.conj_apply_apply,combinedPrimaryCoords_apply,hT,
    combinedPrimaryCoords_symm_apply,e.apply_symm_apply]
  rw [shiftedBlock,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,
    map_add,map_smul,LinearEquiv.symm_apply_apply,BJ.matrix_eq]
  let z : Index (J.rows i).get → ℂ := fun k => v ⟨i,k⟩
  change ((BJ.basis i).symm ((BJ.basis i)
       ((blockJordan (J.rows i).get).mulVecLin ((BJ.basis i).symm ((BJ.basis i) z)))) +
      u i • z) j = (jointJordanMatrix J u).mulVec v ⟨i,j⟩
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,
    jointJordan_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec_assoc,Matrix.one_mulVec]
  rfl

end CombinedBasis

/-- The reverse characteristic polynomial of the actual linear operator,
    i.e. det(I-zT), independent of the standard matrix basis. -/
noncomputable def operatorDetPoly {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (T : Module.End ℂ W) : Polynomial ℂ :=
  T.charpoly.reverse

theorem operatorDetPoly_eq_matrix {n : ℕ} (T : Module.End ℂ (Fin n → ℂ)) :
    operatorDetPoly T = (LinearMap.toMatrix' T).charpolyRev := by
  rw [operatorDetPoly, ←LinearMap.charpoly_toMatrix T (Pi.basisFun ℂ (Fin n)),
    LinearMap.toMatrix_eq_toMatrix',Matrix.reverse_charpoly]

/-- Actual det(I-zT) factorization on the genuine primary decomposition,
    with each nilpotent Jordan component represented in its chain basis. -/
theorem actual_primary_det_factor {n : ℕ}
    {M : I → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    (N : ∀ i,Module.End ℂ (M i)) (BJ : JordanIdentifications J M N)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] ((i:I) → M i))
    (T : Module.End ℂ (Fin n→ℂ)) (u : I → ℂ)
    (hT : ∀ i w, e (T w) i = shiftedBlock N u i (e w i)) :
    operatorDetPoly T = primaryDetFactor u (fun i => (J.rows i).sum) := by
  rw [operatorDetPoly, ←LinearEquiv.charpoly_conj (combinedPrimaryCoords J N BJ e) T,
    combinedPrimaryCoords_conj J N BJ e T u hT,
    ←LinearMap.charpoly_toMatrix _ (Pi.basisFun ℂ (JointIndex J)),
    LinearMap.toMatrix_eq_toMatrix', ←Matrix.toLin'_apply',LinearMap.toMatrix'_toLin',
    Matrix.reverse_charpoly, jointJordan_reverseCharpoly]

/-- The concrete H coefficients in the concentrated case are derived
    from the normalized rational-power identity for the actual
    determinant. No characteristic-root coefficient equality is assumed. -/
theorem actual_shifted_H_coeff {n : ℕ}
    {M : I → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    (N : ∀ i,Module.End ℂ (M i)) (BJ : JordanIdentifications J M N)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] ((i:I) → M i))
    (T : Module.End ℂ (Fin n→ℂ)) (u : I → ℂ)
    (hT : ∀ i w, e (T w) i = shiftedBlock N u i (e w i))
    (q : ℕ) (hp : 0<p) (b : I)
    (hd : ∀ i≠b, J.d i=0)
    (H : ℕ → ℂ) (h0 : H 0=1)
    (hpow : (PowerSeries.mk H)^p =
      (operatorDetPoly (T-u b•1) : PowerSeries ℂ)^q) :
    H = rootCoeff (blockRoots (fun i => u i-u b) J.a q b) := by
  rw [actual_primary_det_factor J N BJ e _ _
    (shifted_primary_intertwining e T N u b hT)] at hpow
  apply normalized_series_coeff_from_primaryFactors (fun i => u i-u b) J.a J.d
    p q hp b (sub_self _) hd H h0
  simpa [J.size,Nat.mul_comm] using hpow

end ActualJordanDeterminant

section ConditionedCertificate
open AVCheck.Certificate AVCheck.Symbols

/-- Logically correct common-locus assembly: the manuscript's
high-symbol theorem is required only on the actual small-symbol zero
locus, not on an arbitrary ambient matrix. -/
theorem nonAdmissible_actual_primary_conditioned
    {ι M : Type*} [AddCommGroup M] [Module ℂ M] {p : ℕ}
    (action : ℕ → ι → M →ₗ[ℂ] M)
    (π : M →ₗ[ℂ] MvPolynomial ι ℂ) (S T : Set M)
    (hfirst : ∀ i v, π (action 0 i v) = MvPolynomial.X i * π v)
    (hlower : ∀ j i v, π (action (j+1) i v)=0)
    (U : (ι→ℂ)→Type*) [∀ x,Fintype (U x)] [∀ x,DecidableEq (U x)]
    (data : ∀ x,PrimaryData (U x) p)
    (V : ∀ x,U x→Type*) [∀ x u,AddCommGroup (V x u)] [∀ x u,Module ℂ (V x u)]
    [∀ x u,FiniteDimensional ℂ (V x u)]
    (N : ∀ x u,Module.End ℂ (V x u))
    (BJ : ∀ x,JordanIdentifications (data x) (V x) (N x))
    (m r q : ℕ) (hq : 0<q)
    (total : ∀ x,(∑ u,((data x).rows u).sum)=m*p+r)
    (decompClosure : Set (ι→ℂ))
    (smallRead : ∀ x,x∈seedZero π S ↔ ActualSmall (data x) (V x) (N x) m q)
    (highRead : ∀ x,ActualSmall (data x) (V x) (N x) m q →
      (x∈seedZero π T ↔ ActualHigh (data x) (V x) (N x) r q))
    (closureRead : ∀ x,x∈decompClosure ↔ ClosureConditions (data x) m r q) :
    zeroLocus (projectedIdeal action π (S∪T) hfirst)=decompClosure := by
  rw [projected_zeroLocus action π _ hfirst hlower, seedZero_union]
  ext x
  constructor
  · rintro ⟨hs,hh⟩
    have hsmall := (smallRead x).mp hs
    have hhigh := (highRead x hsmall).mp hh
    exact (closureRead x).mpr ((actual_conditions_iff (data x) (V x) (N x)
      (BJ x) m r q hq (total x)).mp ⟨hsmall,hhigh⟩)
  · intro hx
    obtain ⟨hsmall,hhigh⟩ := (actual_conditions_iff (data x) (V x) (N x)
      (BJ x) m r q hq (total x)).mpr ((closureRead x).mp hx)
    exact ⟨(smallRead x).mpr hsmall,(highRead x hsmall).mpr hhigh⟩

end ConditionedCertificate

end AVCheck.ActualHighPrimary


