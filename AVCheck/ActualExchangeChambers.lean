import AVCheck.ActualContourTransport
import AVCheck.ActualRadial
import AVCheck.Uniqueness
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Data.Finset.Sort

/-!
# Ordered chambers of the adjacent exchange

A point on the deformed long arc is either on the outward pass, on the
return pass (whose physical order is reversed), or on the final part of
B. The disappearing connector and semicircle are handled by the
existing analytic estimates. This file enumerates the remaining
chambers by the actual split and order-preserving shuffles, proves an
a.e. partition of their product-coordinate domains into full ordered
simplices, and computes the two distinguished chamber coefficients.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace AVCheck.ActualExchangeChambers
open AVCheck.ActualContourTransport
set_option maxHeartbeats 1000000

/-- A split of the a ordered points: j are on the two A passes,
and u of those are outward. The remaining a-j points are on B. -/
abbrev LongSplit (a : ℕ) := Σ j : Fin (a+1), Fin (j.val+1)

def outwardCount {a : ℕ} (s : LongSplit a) : ℕ := s.2.val
def returnCount {a : ℕ} (s : LongSplit a) : ℕ := s.1.val-s.2.val
def tailCount {a : ℕ} (s : LongSplit a) : ℕ := a-s.1.val

theorem longSplit_total {a : ℕ} (s : LongSplit a) :
    outwardCount s + returnCount s + tailCount s = a := by
  have h1 := s.1.isLt
  have h2 := s.2.isLt
  unfold outwardCount returnCount tailCount
  omega

theorem longSplit_target {a : ℕ} (s : LongSplit a) (d : ℕ) :
    (d+outwardCount s+returnCount s,tailCount s) = (d+s.1.val,a-s.1.val) := by
  have h2 := s.2.isLt
  unfold outwardCount returnCount tailCount
  congr 1
  omega

/-- Every triple of counts has exactly one split. -/
theorem longSplit_of_counts {a u v b : ℕ} (h : u+v+b=a) :
    ∃! s : LongSplit a, outwardCount s=u ∧ returnCount s=v ∧ tailCount s=b := by
  let s : LongSplit a := ⟨⟨u+v, by omega⟩,⟨u, by change u < u+v+1; omega⟩⟩
  refine ⟨s,?_,?_⟩
  · simp [s,outwardCount,returnCount,tailCount]
    omega
  · intro z hz
    have hz1 := z.1.isLt
    have hz2 := z.2.isLt
    have E : z.1.val=u+v := by
      have hq := hz.1
      have hr := hz.2.1
      unfold outwardCount at hq
      unfold returnCount at hr
      omega
    have E2 : z.2.val=u := hz.1
    rcases z with ⟨⟨j,hj⟩,⟨k,hk⟩⟩
    dsimp at E E2
    subst j
    subst k
    rfl

/-- Reversal changes the return pass from traversal order to increasing
physical coordinates; no comparable-variable ordering is lost. -/
theorem reverse_return_iff {k : ℕ} (t : Fin k → ℝ) :
    StrictAnti t ↔ StrictMono (t ∘ Fin.rev) := by
  constructor
  · intro h i j hij
    exact h (Fin.rev_lt_rev.mpr hij)
  · intro h i j hij
    have H := h (Fin.rev_lt_rev.mpr hij : j.rev < i.rev)
    simpa [Function.comp_def] using H

/-- The physical ordering of A variables consists of three ordered groups:
the d original A points, u outward points, and j-u return points after
reversing the traversal order. -/
def group (d j : ℕ) (u : Fin (j+1)) (i : Fin (d+j)) : Fin 3 :=
  if i.val<d then 0 else if i.val<d+u.val then 1 else 2

def groupOrdered (d j : ℕ) (u : Fin (j+1)) (t : Fin (d+j) → ℝ) : Prop :=
  ∀ i k, i<k → group d j u i=group d j u k → t i<t k

/-- A shuffle maps increasing physical positions on the target A simplex
to their original labels. Its inverse respects each already ordered group. -/
def IsShuffle {d j : ℕ} (u : Fin (j+1)) (σ : Equiv.Perm (Fin (d+j))) : Prop :=
  ∀ i k, i<k → group d j u i=group d j u k → σ.symm i<σ.symm k

abbrev Shuffle (d j : ℕ) (u : Fin (j+1)) :=
  {σ : Equiv.Perm (Fin (d+j)) // IsShuffle u σ}

instance {d j : ℕ} (u : Fin (j+1)) : DecidablePred (IsShuffle (d:=d) u) :=
  fun σ => Classical.propDecidable _

def idShuffle (d j : ℕ) (u : Fin (j+1)) : Shuffle d j u :=
  ⟨Equiv.refl _, by intro i k h _; simpa using h⟩

/-- Any increasing permutation of a finite linearly ordered set is
identity. -/
theorem strictMono_perm_eq_refl {n : ℕ} (σ : Equiv.Perm (Fin n))
    (h : StrictMono σ) : σ=Equiv.refl _ := by
  let E : Fin n ≃o Fin n := h.orderIsoOfSurjective σ σ.surjective
  have H : E = OrderIso.refl (Fin n) := Subsingleton.elim _ _
  apply Equiv.ext
  intro i
  exact congrArg (fun e : Fin n ≃o Fin n => e i) H

/-- Distinct coordinates admit exactly one increasing relabelling. -/
theorem unique_sorted_perm {n : ℕ} (t : Fin n → ℝ) (ht : Function.Injective t) :
    ∃! σ : Equiv.Perm (Fin n), StrictMono (t ∘ σ) := by
  let S : Finset ℝ := Finset.univ.image t
  have hc : S.card=n := by simp [S,Finset.card_image_of_injective _ ht]
  let E : Fin n ≃ S := Equiv.ofBijective
    (fun i => ⟨t i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
    (by
      constructor
      · intro i k h
        exact ht (congrArg Subtype.val h)
      · intro r
        obtain ⟨i,_,hi⟩ := Finset.mem_image.mp r.property
        exact ⟨i,Subtype.ext hi⟩)
  let O := S.orderIsoOfFin hc
  let σ : Equiv.Perm (Fin n) := O.toEquiv.trans E.symm
  have he (i : Fin n) : t (σ i) = (O i).val := by
    exact congrArg Subtype.val (E.apply_symm_apply (O i))
  have hs : StrictMono (t ∘ σ) := by
    intro i k h
    change t (σ i)<t (σ k)
    rw [he,he]
    exact O.strictMono h
  refine ⟨σ,hs,?_⟩
  intro τ hτ
  let ρ := τ.trans σ.symm
  have hρ : StrictMono ρ := by
    intro i k h
    apply hs.lt_iff_lt.mp
    simpa [ρ,Function.comp_def] using hτ h
  have H := strictMono_perm_eq_refl ρ hρ
  apply Equiv.ext
  intro i
  apply σ.symm.injective
  have h0 := Equiv.congr_fun H i
  simpa [ρ] using h0

theorem sorted_perm_shuffle {d j : ℕ} {u : Fin (j+1)}
    (t : Fin (d+j) → ℝ) (ht : groupOrdered d j u t)
    {σ : Equiv.Perm (Fin (d+j))} (hs : StrictMono (t ∘ σ)) :
    IsShuffle u σ := by
  intro i k hik hg
  have h := ht i k hik hg
  apply hs.lt_iff_lt.mp
  simpa [Function.comp_def] using h

theorem shuffle_sorted_groupOrdered {d j : ℕ} {u : Fin (j+1)}
    (σ : Shuffle d j u) (t : Fin (d+j) → ℝ)
    (hs : StrictMono (t ∘ σ.val)) : groupOrdered d j u t := by
  intro i k hik hg
  have h := hs (σ.property i k hik hg)
  simpa [Function.comp_def] using h

/-- Full product chart: the first component collects A points, the second
contains the a-j B variables, in their original increasing order. -/
abbrev Chart (d j b : ℕ) := Fin (d+j) ⊕ Fin b → ℝ

def rawRegion (d j b : ℕ) (u : Fin (j+1)) : Set (Chart d j b) :=
  {t | groupOrdered d j u (t ∘ Sum.inl) ∧ StrictMono (t ∘ Sum.inr)}

def targetRegion (d j b : ℕ) : Set (Chart d j b) :=
  {t | StrictMono (t ∘ Sum.inl) ∧ StrictMono (t ∘ Sum.inr)}

def shuffleEquiv {d j b : ℕ} {u : Fin (j+1)}
    (σ : Shuffle d j u) : Equiv.Perm (Fin (d+j) ⊕ Fin b) :=
  Equiv.sumCongr σ.val (Equiv.refl _)

def shuffleChamber {d j b : ℕ} {u : Fin (j+1)}
    (σ : Shuffle d j u) : Set (Chart d j b) :=
  {t | StrictMono (fun i => t (Sum.inl (σ.val i))) ∧ StrictMono (t ∘ Sum.inr)}

theorem chamber_subset_region {d j b : ℕ} {u : Fin (j+1)}
    (σ : Shuffle d j u) : shuffleChamber (b:=b) σ ⊆ rawRegion d j b u := by
  intro t ht
  exact ⟨shuffle_sorted_groupOrdered σ _ ht.1,ht.2⟩

/-- A finite, disjoint chamber partition at every distinct A-coordinate
point, with the B simplex unchanged. -/
theorem unique_chamber_of_distinct {d j b : ℕ} {u : Fin (j+1)}
    (t : Chart d j b) (ht : t∈rawRegion d j b u)
    (hinj : Function.Injective (t ∘ Sum.inl)) :
    ∃! σ : Shuffle d j u, t ∈ shuffleChamber (b:=b) σ := by
  obtain ⟨σ,hσ,huniq⟩ := unique_sorted_perm _ hinj
  let ch : Shuffle d j u := ⟨σ,sorted_perm_shuffle _ ht.1 hσ⟩
  refine ⟨ch,⟨hσ,ht.2⟩,?_⟩
  intro τ hτ
  apply Subtype.ext
  exact huniq _ hτ.1

theorem shuffleChamber_disjoint {d j b : ℕ} {u : Fin (j+1)} :
    Pairwise (Function.onFun Disjoint (shuffleChamber (d:=d) (j:=j) (b:=b) (u:=u))) := by
  intro σ τ hne
  apply Set.disjoint_left.mpr
  intro t hσ hτ
  have hinj : Function.Injective (t ∘ Sum.inl) := by
    intro i k h
    apply σ.val.symm.injective
    apply hσ.1.injective
    simpa using h
  obtain ⟨γ,_,huniq⟩ := unique_chamber_of_distinct t (chamber_subset_region σ hσ) hinj
  exact hne ((huniq σ hσ).trans (huniq τ hτ).symm)


section MeasurePartition

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The literal product of the open unit interval's length measures. -/
def chartMeasure (I : Type*) [Fintype I] : Measure (I → ℝ) :=
  Measure.pi (fun _ => volume.restrict (Ioo (0:ℝ) 1))

theorem chartMeasure_le_volume : chartMeasure I ≤ volume := by
  rw [chartMeasure,volume_pi]
  rw [← Measure.restrict_pi_pi (fun _ : I => volume) (fun _ => Ioo (0:ℝ) 1)]
  exact Measure.restrict_le_self

/-- Pair-collision sets lie in proper linear hyperplanes, hence have
zero Lebesgue measure on the parameter chart. -/
theorem collision_null {i k : I} (h : i≠k) :
    chartMeasure I {t : I → ℝ | t i=t k}=0 := by
  let L : (I → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R:=ℝ) (φ:=fun _ : I => ℝ) i - LinearMap.proj (R:=ℝ) (φ:=fun _ : I => ℝ) k
  have H : LinearMap.ker L ≠ ⊤ := by
    intro hh
    let x : I → ℝ := fun s => if s=i then 1 else 0
    have hx : x∈LinearMap.ker L := by rw [hh]; exact Submodule.mem_top
    have Hx := LinearMap.mem_ker.mp hx
    simp [L,x,h.symm] at Hx
  have hz := Measure.addHaar_submodule (volume : Measure (I → ℝ)) _ H
  have E : {t : I → ℝ | t i=t k} = (LinearMap.ker L : Set (I → ℝ)) := by
    ext t
    simp [L,LinearMap.mem_ker,sub_eq_zero]
  apply le_antisymm _ (zero_le _)
  rw [E]
  exact (chartMeasure_le_volume (I:=I) _).trans (le_of_eq hz)

theorem ae_distinct_coordinates : ∀ᵐ t ∂chartMeasure I, Function.Injective t := by
  have H (i k : I) : ∀ᵐ t ∂chartMeasure I, i≠k → t i≠t k := by
    by_cases h : i=k
    · exact ae_of_all _ (fun _ hh => (hh h).elim)
    · have hh := measure_zero_iff_ae_nmem.mp (collision_null h)
      exact hh.mono (fun t ht _ => ht)
  filter_upwards [Filter.eventually_all.mpr (fun i : I =>
    Filter.eventually_all.mpr (H i))] with t ht i k hik
  by_contra h
  exact ht i k h hik

theorem measurable_strictOrder {J : Type*} [Fintype J] [Preorder J]
    (f : J → I) : MeasurableSet {t : I → ℝ | StrictMono (t ∘ f)} := by
  classical
  have E : {t : I → ℝ | StrictMono (t ∘ f)} =
      ⋂ i, ⋂ k, ⋂ (_ : i<k), {t : I → ℝ | t (f i)<t (f k)} := by
    ext t
    simp [StrictMono,Function.comp_def]
  rw [E]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun k =>
    MeasurableSet.iInter (fun _ => measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _))))

theorem measurable_groupOrder {d j b : ℕ} (u : Fin (j+1)) :
    MeasurableSet {t : Chart d j b | groupOrdered d j u (t ∘ Sum.inl)} := by
  classical
  have E : {t : Chart d j b | groupOrdered d j u (t ∘ Sum.inl)} =
      ⋂ i, ⋂ k, ⋂ (_ : i<k), ⋂ (_ : group d j u i=group d j u k),
        {t : Chart d j b | t (Sum.inl i)<t (Sum.inl k)} := by
    ext t
    simp [groupOrdered,Function.comp_def]
  rw [E]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun k =>
    MeasurableSet.iInter (fun _ => MeasurableSet.iInter (fun _ =>
      measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)))))

theorem measurable_rawRegion (d j b : ℕ) (u : Fin (j+1)) :
    MeasurableSet (rawRegion d j b u) :=
  (measurable_groupOrder u).inter (measurable_strictOrder Sum.inr)

theorem measurable_targetRegion (d j b : ℕ) :
    MeasurableSet (targetRegion d j b) :=
  (measurable_strictOrder Sum.inl).inter (measurable_strictOrder Sum.inr)

theorem measurable_shuffleChamber {d j b : ℕ} {u : Fin (j+1)}
    (σ : Shuffle d j u) : MeasurableSet (shuffleChamber (b:=b) σ) :=
  (measurable_strictOrder (fun i => Sum.inl (σ.val i))).inter (measurable_strictOrder Sum.inr)

/-- The order chambers cover the original domain modulo the collision
hyperplanes. No further analytic chamber partition assumption. -/
theorem ae_chamber_partition (d j b : ℕ) (u : Fin (j+1)) :
    rawRegion d j b u =ᶠ[ae (chartMeasure (Fin (d+j) ⊕ Fin b))]
      ⋃ σ : Shuffle d j u, shuffleChamber (b:=b) σ := by
  filter_upwards [ae_distinct_coordinates (I:=Fin (d+j) ⊕ Fin b)] with t ht
  apply propext
  constructor
  · intro h
    obtain ⟨σ,hσ,_⟩ := unique_chamber_of_distinct t h (ht.comp Sum.inl_injective)
    exact Set.mem_iUnion.mpr ⟨σ,hσ⟩
  · intro h
    obtain ⟨σ,hσ⟩ := Set.mem_iUnion.mp h
    exact chamber_subset_region σ hσ

/-- Integral over the raw chart is the actual finite sum of integrals
over its shuffles, with all a.e. collisions discarded. -/
theorem integral_chamber_partition {d j b : ℕ} (u : Fin (j+1))
    (f : Chart d j b → ℂ)
    (hf : IntegrableOn f (rawRegion d j b u) (chartMeasure (Fin (d+j) ⊕ Fin b))) :
    (∫ t in rawRegion d j b u, f t ∂chartMeasure (Fin (d+j) ⊕ Fin b)) =
    ∑ σ : Shuffle d j u, ∫ t in shuffleChamber (b:=b) σ,
      f t ∂chartMeasure (Fin (d+j) ⊕ Fin b) := by
  rw [setIntegral_congr_set (ae_chamber_partition d j b u)]
  apply integral_fintype_iUnion measurable_shuffleChamber shuffleChamber_disjoint
  intro σ
  exact hf.mono_set (chamber_subset_region σ)

/-- The forward sorting map has no Jacobian factor: it is an actual
permutation of identical length-measure factors. -/
def sortMap {d j b : ℕ} {u : Fin (j+1)} (σ : Shuffle d j u) :
    Chart d j b ≃ᵐ Chart d j b :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) (shuffleEquiv (b:=b) σ).symm

theorem sortMap_apply {d j b : ℕ} {u : Fin (j+1)} (σ : Shuffle d j u)
    (t : Chart d j b) (i : Fin (d+j) ⊕ Fin b) :
    sortMap σ t i = t (shuffleEquiv σ i) := by
  simpa [sortMap] using MeasurableEquiv.piCongrLeft_apply_apply
    (shuffleEquiv (b:=b) σ).symm (β:=fun _ => ℝ) t (shuffleEquiv σ i)

theorem sortMap_preserves {d j b : ℕ} {u : Fin (j+1)} (σ : Shuffle d j u) :
    MeasurePreserving (sortMap (b:=b) σ)
      (chartMeasure (Fin (d+j) ⊕ Fin b)) (chartMeasure (Fin (d+j) ⊕ Fin b)) :=
  measurePreserving_piCongrLeft (fun _ : Fin (d+j) ⊕ Fin b =>
    volume.restrict (Ioo (0:ℝ) 1)) (shuffleEquiv (b:=b) σ).symm

theorem sortMap_preimage_target {d j b : ℕ} {u : Fin (j+1)} (σ : Shuffle d j u) :
    sortMap (b:=b) σ ⁻¹' targetRegion d j b = shuffleChamber σ := by
  ext t
  simp only [Set.mem_preimage,targetRegion,shuffleChamber,Set.mem_setOf_eq,
    StrictMono,Function.comp_def,sortMap_apply,shuffleEquiv,Equiv.sumCongr_apply]
  rfl

theorem integral_chamber_relabel {d j b : ℕ} {u : Fin (j+1)} (σ : Shuffle d j u)
    (f : Chart d j b → ℂ) :
    (∫ t in shuffleChamber (b:=b) σ, f (sortMap σ t)
      ∂chartMeasure (Fin (d+j) ⊕ Fin b)) =
    ∫ t in targetRegion d j b, f t ∂chartMeasure (Fin (d+j) ⊕ Fin b) := by
  have H := (sortMap_preserves (b:=b) σ).restrict_preimage (measurable_targetRegion d j b)
  rw [sortMap_preimage_target] at H
  exact H.integral_comp' f

/-- A chamber's phase can be pulled out of the literal target simplex
integral. The assumption is only the local kernel's pointwise branch
comparison, not the expected exchange coefficient. -/
theorem integral_chamber_phase {d j b : ℕ} {u : Fin (j+1)} (σ : Shuffle d j u)
    (F K : Chart d j b → ℂ) (phase : ℂ)
    (h : ∀ᵐ t ∂(chartMeasure (Fin (d+j) ⊕ Fin b)).restrict (shuffleChamber (b:=b) σ),
      F t = phase * K (sortMap σ t)) :
    (∫ t in shuffleChamber (b:=b) σ, F t ∂chartMeasure (Fin (d+j) ⊕ Fin b)) =
    phase * ∫ t in targetRegion d j b, K t ∂chartMeasure (Fin (d+j) ⊕ Fin b) := by
  calc
    _ = ∫ t in shuffleChamber (b:=b) σ, phase * K (sortMap σ t)
        ∂chartMeasure (Fin (d+j) ⊕ Fin b) := integral_congr_ae h
    _ = _ := by rw [integral_const_mul,integral_chamber_relabel]

end MeasurePartition


section Coefficients

/-- For fixed j all relevant chambers are precisely the finite family of
all possible outward counts and all compatible shuffles. -/
abbrev ChamberIndex (d j : ℕ) := Σ u : Fin (j+1), Shuffle d j u

def orientation {d j : ℕ} (ch : ChamberIndex d j) : ℂ :=
  (-1)^(j-ch.1.val)

theorem orientation_ne_zero {d j : ℕ} (ch : ChamberIndex d j) :
    orientation ch ≠ 0 := by simp [orientation]

def exchangeCoefficient {d j : ℕ} (phase : ChamberIndex d j → ℂ) : ℂ :=
  ∑ ch, orientation ch * phase ch

/-- At j=0, the only group is the original A group, and the increasing
permutation is the identity. -/
theorem shuffle_zero_unique (d : ℕ) (u : Fin (0+1)) (σ : Shuffle d 0 u) :
    σ=idShuffle d 0 u := by
  apply Subtype.ext
  have hs : StrictMono (σ.val.symm) := by
    intro i k hi
    apply σ.property i k hi
    have h1 := i.isLt
    have h2 := k.isLt
    simp [group,show i.val<d by omega,show k.val<d by omega]
  have H := strictMono_perm_eq_refl σ.val.symm hs
  simpa using congrArg Equiv.symm H

theorem shuffle_singleton_unique (u : Fin (1+1)) (σ : Shuffle 0 1 u) :
    σ = idShuffle 0 1 u := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  exact Fin.eq_zero _ |>.trans (Fin.eq_zero _).symm

/-- A generic construction of the identity-chamber shuffle for each
outward count. -/
def identityChamber (d j : ℕ) (u : Fin (j+1)) : ChamberIndex d j :=
  ⟨u,idShuffle d j u⟩

def zeroChamber (d : ℕ) : ChamberIndex d 0 := identityChamber d 0 0

theorem zeroChamber_unique (d : ℕ) (ch : ChamberIndex d 0) :
    ch=zeroChamber d := by
  rcases ch with ⟨u,σ⟩
  have hu : u=0 := Fin.eq_zero u
  subst u
  rw [shuffle_zero_unique d 0 σ]
  rfl

theorem zero_chamber_count (d : ℕ) : Fintype.card (ChamberIndex d 0)=1 :=
  Fintype.card_eq_one_iff.mpr ⟨zeroChamber d,zeroChamber_unique d⟩

def returnChamber : ChamberIndex 0 1 := identityChamber 0 1 0
def outwardChamber : ChamberIndex 0 1 := identityChamber 0 1 1

/-- At d=0,j=1, the one A-point leaves no shuffle choice. Exactly
two chambers correspond to the two possible passes. -/
def oneChamberEquiv : ChamberIndex 0 1 ≃ Fin 2 where
  toFun := Sigma.fst
  invFun := identityChamber 0 1
  left_inv := by
    rintro ⟨u,σ⟩
    simp only [identityChamber]
    rw [shuffle_singleton_unique u σ]
  right_inv := fun _ => rfl

theorem one_chamber_count : Fintype.card (ChamberIndex 0 1)=2 := by
  simpa using Fintype.card_congr oneChamberEquiv

theorem exchangeCoefficient_zero {d : ℕ} (phase : ChamberIndex d 0 → ℂ) :
    exchangeCoefficient phase = phase (zeroChamber d) := by
  classical
  letI : Unique (ChamberIndex d 0) :=
    ⟨⟨zeroChamber d⟩,zeroChamber_unique d⟩
  rw [exchangeCoefficient,Fintype.sum_unique]
  change orientation (zeroChamber d) * phase (zeroChamber d) = _
  simp [orientation]

theorem exchangeCoefficient_zero_ne_zero {d : ℕ} (phase : ChamberIndex d 0 → ℂ)
    (h : phase (zeroChamber d) ≠ 0) : exchangeCoefficient phase ≠ 0 := by
  rwa [exchangeCoefficient_zero]

theorem exchangeCoefficient_one (phase : ChamberIndex 0 1 → ℂ) :
    exchangeCoefficient phase = phase outwardChamber - phase returnChamber := by
  rw [exchangeCoefficient]
  calc
    _ = ∑ u : Fin 2, orientation (identityChamber 0 1 u) *
      phase (identityChamber 0 1 u) := by
      apply Fintype.sum_equiv oneChamberEquiv
      intro ch
      rw [← oneChamberEquiv.left_inv ch]
      rfl
    _ = _ := by
      rw [Fin.sum_univ_two]
      simp [orientation,identityChamber,outwardChamber,returnChamber]
      ring

/-- The finite enumeration supplies the actual sum; local branch phases
are not replaced by a postulated coefficient formula. -/
theorem partial_exchange_integral {d j b : ℕ}
    (F : Fin (j+1) → Chart d j b → ℂ) (K : Chart d j b → ℂ)
    (phase : ChamberIndex d j → ℂ)
    (hint : ∀ u, IntegrableOn (F u) (rawRegion d j b u) (chartMeasure (Fin (d+j) ⊕ Fin b)))
    (hphase : ∀ u (σ : Shuffle d j u),
      ∀ᵐ t ∂(chartMeasure (Fin (d+j) ⊕ Fin b)).restrict (shuffleChamber (b:=b) σ),
      F u t = (orientation ⟨u,σ⟩ * phase ⟨u,σ⟩) * K (sortMap σ t)) :
    (∑ u, ∫ t in rawRegion d j b u, F u t ∂chartMeasure (Fin (d+j) ⊕ Fin b)) =
    exchangeCoefficient phase *
      (∫ t in targetRegion d j b, K t ∂chartMeasure (Fin (d+j) ⊕ Fin b)) := by
  classical
  simp_rw [integral_chamber_partition _ _ (hint _),integral_chamber_phase _ _ _ _ (hphase _ _)]
  rw [exchangeCoefficient,Finset.sum_mul,Fintype.sum_sigma]

/-- Actual two-chamber phase comparison using the computed point-loop
of R3. The return contribution gains exactly the loop multiplier and
one reversed differential, whereas the outward pass has no such sign. -/
theorem exchangeCoefficient_one_winding_limit
    {J : Type*} [Fintype J] [DecidableEq J]
    (t x : ℝ) (ht : 0<t) (htx : t<x)
    (eps : ℕ → ℝ) (he : ∀ n,0<eps n)
    (hlim : Tendsto eps atTop (𝓝 0))
    (powers : J → ℝ) (w : J → ℂ) (k : J) (hk : w k=(x:ℂ))
    (hoff : ∀ l, l≠k → LoopParams.OffRealSegment t x (w l))
    (L : ∀ n l, (sequenceParams t x ht htx eps he n).LoopLog (w l))
    (ph : ℕ → ChamberIndex 0 1 → ℂ) (eta : ℂ)
    (hout : Tendsto (fun n => ph n outwardChamber) atTop (𝓝 eta))
    (heta : eta≠0)
    (hret : ∀ n, ph n returnChamber = ph n outwardChamber *
       ∏ l, Complex.exp ((powers l : ℂ)*(L n l).longIncrement))
    (hc : ∀ m : ℤ,powers k≠(m:ℝ)) :
    Tendsto (fun n => exchangeCoefficient (ph n))
      atTop (𝓝 (eta*(1-Complex.exp ((powers k:ℂ)*(2*Real.pi*Complex.I))))) ∧
    eta*(1-Complex.exp ((powers k:ℂ)*(2*Real.pi*Complex.I))) ≠ 0 := by
  simp_rw [exchangeCoefficient_one,hret]
  exact direct_exchange_two_chamber_cancellation t x ht htx eps he hlim
    powers w k hk hoff L (fun n => ph n outwardChamber) eta hout heta hc

end Coefficients


section Branches

/-- Open product cube intersected with a shuffle chamber, so no
collision or endpoint singularity occurs. -/
def chamberInterior {d j b : ℕ} {u : Fin (j+1)} (σ : Shuffle d j u) :
    Set (Chart d j b) :=
  {t | (∀ i, t i∈Ioo (0:ℝ) 1) ∧ t∈shuffleChamber (b:=b) σ}

theorem chamberInterior_convex {d j b : ℕ} {u : Fin (j+1)} (σ : Shuffle d j u) :
    Convex ℝ (chamberInterior (b:=b) σ) := by
  intro x hx y hy s r hs hr hsr
  refine ⟨?_,?_,?_⟩
  · intro i
    have h1 := hx.1 i
    have h2 := hy.1 i
    change s*x i+r*y i∈Ioo (0:ℝ) 1
    constructor
    · exact strict_positive_combo hs hr hsr h1.1 h2.1
    · have H := strict_positive_combo hs hr hsr
        (sub_pos.mpr h1.2) (sub_pos.mpr h2.2)
      nlinarith
  · intro i k hk
    change s*x (Sum.inl (σ.val i))+r*y (Sum.inl (σ.val i)) <
      s*x (Sum.inl (σ.val k))+r*y (Sum.inl (σ.val k))
    have H := strict_positive_combo hs hr hsr
      (sub_pos.mpr (hx.2.1 hk)) (sub_pos.mpr (hy.2.1 hk))
    nlinarith
  · intro i k hk
    change s*x (Sum.inr i)+r*y (Sum.inr i)<s*x (Sum.inr k)+r*y (Sum.inr k)
    have H := strict_positive_combo hs hr hsr
      (sub_pos.mpr (hx.2.2 hk)) (sub_pos.mpr (hy.2.2 hk))
    simp only [Function.comp_def] at H
    nlinarith

def orderedPoint {n : ℕ} (i : Fin n) : ℝ := ((i.val:ℝ)+1)/((n:ℝ)+1)

theorem orderedPoint_mem {n : ℕ} (i : Fin n) : orderedPoint i ∈ Ioo (0:ℝ) 1 := by
  have h : (i.val:ℝ)<(n:ℝ) := by exact_mod_cast i.isLt
  unfold orderedPoint
  have H : 0<(n:ℝ)+1 := by positivity
  constructor
  · positivity
  · apply (div_lt_iff₀ H).mpr
    linarith

theorem orderedPoint_strict {n : ℕ} : StrictMono (@orderedPoint n) := by
  intro i k h
  have H : (i.val:ℝ)<(k.val:ℝ) := by exact_mod_cast h
  unfold orderedPoint
  exact (div_lt_div_iff_of_pos_right (by positivity : 0<(n:ℝ)+1)).mpr (by linarith)

def chamberPoint {d j b : ℕ} {u : Fin (j+1)} (σ : Shuffle d j u) :
    Chart d j b :=
  Sum.elim (fun i => orderedPoint (σ.val.symm i)) orderedPoint

theorem chamberPoint_mem {d j b : ℕ} {u : Fin (j+1)} (σ : Shuffle d j u) :
    chamberPoint (b:=b) σ ∈ chamberInterior σ := by
  refine ⟨?_,?_,?_⟩
  · intro i
    cases i <;> exact orderedPoint_mem _
  · intro i k hik
    simpa [chamberPoint] using orderedPoint_strict hik
  · intro i k hik
    exact orderedPoint_strict hik

theorem ae_chamberInterior {d j b : ℕ} {u : Fin (j+1)} (σ : Shuffle d j u) :
    ∀ᵐ t ∂(chartMeasure (Fin (d+j) ⊕ Fin b)).restrict (shuffleChamber (b:=b) σ),
      t∈chamberInterior σ := by
  let S : Set (Chart d j b) := Set.univ.pi (fun _ => Ioo (0:ℝ) 1)
  have HS : MeasurableSet S := MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
  have H : ∀ᵐ t ∂chartMeasure (Fin (d+j) ⊕ Fin b), t∈S := by
    rw [chartMeasure,← Measure.restrict_pi_pi (fun _ : Fin (d+j) ⊕ Fin b => volume)]
    exact ae_restrict_mem HS
  filter_upwards [ae_restrict_of_ae H,ae_restrict_mem (measurable_shuffleChamber (b:=b) σ)]
    with t ht hσ
  exact ⟨fun i => ht i (Set.mem_univ _),hσ⟩

variable {J : Type*} [Fintype J]

/-- Product of the puncture and pair factors with real exponents. -/
def branchWeight (powers : J → ℝ) (logs : J → ℂ) : ℂ :=
  ∏ l, Complex.exp ((powers l:ℂ)*logs l)

def branchPhase (powers : J → ℝ) (L M : J → ℂ) : ℂ :=
  branchWeight powers (fun l => L l-M l)

theorem branchWeight_eq_phase_mul (powers : J → ℝ) (L M : J → ℂ) :
    branchWeight powers L = branchPhase powers L M * branchWeight powers M := by
  unfold branchPhase branchWeight
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro l _
  rw [← Complex.exp_add]
  congr 1
  ring

theorem branchPhase_ne_zero (powers : J → ℝ) (L M : J → ℂ) :
    branchPhase powers L M ≠ 0 := by
  classical
  exact Finset.prod_ne_zero_iff.mpr (fun l _ => Complex.exp_ne_zero _)

/-- Pair arguments may pick up a sign after relabelling, exactly a πi
shift of the logarithm; puncture factors require no such shift. -/
def signShift (f : Bool) : ℂ := if f then Real.pi*Complex.I else 0

theorem exp_signShift (f : Bool) :
    Complex.exp (signShift f) = if f then -1 else 1 := by
  cases f <;> simp [signShift,Complex.exp_pi_mul_I]

theorem signed_log_phase_unit (γ : ℝ) (flip : Bool) {L M : ℂ}
    (h : Complex.exp L = (if flip then -1 else 1)*Complex.exp M) :
    ‖Complex.exp ((γ:ℂ)*(L-M))‖=1 := by
  have H : L.re=M.re := by
    apply Real.exp_injective
    have hn := congrArg norm h
    rw [norm_mul] at hn
    cases flip <;> simpa [Complex.norm_exp] using hn
  rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.sub_re,H,sub_self,mul_zero,Real.exp_zero]

/-- The relative phase is independent of the point in a connected
chamber, even under pair-difference orientation reversals. -/
theorem branchPhase_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {S : Set E} (hS : Convex ℝ S) (powers : J → ℝ) (flip : J → Bool)
    (L M : J → E → ℂ)
    (hL : ∀ l, ContinuousOn (L l) S) (hM : ∀ l, ContinuousOn (M l) S)
    (he : ∀ l t, t∈S → Complex.exp (L l t) =
      (if flip l then -1 else 1)*Complex.exp (M l t))
    {x y : E} (hx : x∈S) (hy : y∈S) :
    branchPhase powers (fun l => L l x) (fun l => M l x) =
    branchPhase powers (fun l => L l y) (fun l => M l y) := by
  unfold branchPhase branchWeight
  apply Finset.prod_congr rfl
  intro l _
  have H := log_branch_difference_convex hS (L l) (fun t => M l t+signShift (flip l))
    (hL l) ((hM l).add continuousOn_const)
    (fun t ht => by rw [Complex.exp_add,exp_signShift,mul_comm]; exact he l t ht)
    hx hy
  congr 2
  linear_combination H

theorem branchPhase_norm (powers : J → ℝ) (flip : J → Bool) (L M : J → ℂ)
    (h : ∀ l, Complex.exp (L l)=(if flip l then -1 else 1)*Complex.exp (M l)) :
    ‖branchPhase powers L M‖=1 := by
  rw [branchPhase,branchWeight,norm_prod]
  simp_rw [signed_log_phase_unit _ _ (h _)]
  simp

/-- All chamber phases are genuine products of branch increments at
one explicit interior sample; no dependence on the row's rational
kernel is present. -/
def samplePhase {d j b : ℕ} (powers : J → ℝ) (ch : ChamberIndex d j)
    (L M : J → Chart d j b → ℂ) : ℂ :=
  branchPhase powers (fun l => L l (chamberPoint ch.2))
      (fun l => M l (chamberPoint ch.2))

theorem samplePhase_ne_zero {d j b : ℕ} (powers : J → ℝ) (ch : ChamberIndex d j)
    (L M : J → Chart d j b → ℂ) : samplePhase powers ch L M ≠ 0 :=
  branchPhase_ne_zero _ _ _

theorem branchPhase_eq_sample {d j b : ℕ} (ch : ChamberIndex d j)
    (powers : J → ℝ) (flip : J → Bool)
    (L M : J → Chart d j b → ℂ)
    (hL : ∀ l, ContinuousOn (L l) (chamberInterior (b:=b) ch.2))
    (hM : ∀ l, ContinuousOn (M l) (chamberInterior (b:=b) ch.2))
    (he : ∀ l t, t∈chamberInterior (b:=b) ch.2 → Complex.exp (L l t) =
      (if flip l then -1 else 1)*Complex.exp (M l t))
    {t : Chart d j b} (ht : t∈chamberInterior (b:=b) ch.2) :
    branchPhase powers (fun l => L l t) (fun l => M l t)=samplePhase powers ch L M :=
  branchPhase_const (chamberInterior_convex ch.2) powers flip L M hL hM he
    ht (chamberPoint_mem ch.2)

/-- In particular the unique j=0 chamber has a nonzero coefficient
computed from the actual branch logs. -/
theorem samplePhase_exchange_zero_ne_zero {d b : ℕ} (powers : J → ℝ)
    (L M : ChamberIndex d 0 → J → Chart d 0 b → ℂ) :
    exchangeCoefficient (fun ch => samplePhase powers ch (L ch) (M ch)) ≠ 0 :=
  exchangeCoefficient_zero_ne_zero _ (samplePhase_ne_zero _ _ _ _)

end Branches


section ActualKernel

open TypeAAV.ActualRadial

/-- The return group has the exact j-u variables, via the explicit
translation of its consecutive interval of labels. -/
theorem group_return_iff {d j : ℕ} (u : Fin (j+1)) (i : Fin (d+j)) :
    group d j u i = 2 ↔ d+u.val ≤ i.val := by
  unfold group
  split_ifs with h1 h2
  · norm_num
    omega
  · norm_num
    omega
  · simp
    omega

def returnGroupEquiv (d j : ℕ) (u : Fin (j+1)) :
    Fin (j-u.val) ≃ {i : Fin (d+j) // group d j u i=2} where
  toFun k := ⟨⟨d+u.val+k.val,by
    have hu := u.isLt
    have hk := k.isLt
    omega⟩,(group_return_iff u _).mpr (by simp)⟩
  invFun i := ⟨i.val.val-(d+u.val),by
    have hi := i.val.isLt
    have h := (group_return_iff u i.val).mp i.property
    omega⟩
  left_inv k := by apply Fin.ext; simp
  right_inv i := by
    apply Subtype.ext
    apply Fin.ext
    have H := (group_return_iff u i.val).mp i.property
    change d+u.val+(i.val.val-(d+u.val))=i.val.val
    omega

theorem return_count_card {d j : ℕ} (u : Fin (j+1)) :
    (Finset.univ.filter (fun i : Fin (d+j) => group d j u i=2)).card = j-u.val := by
  have H := Fintype.card_congr (returnGroupEquiv d j u)
  rw [Fintype.card_fin,Fintype.card_subtype] at H
  exact H.symm

/-- Tangent of the limiting straight A/B segments, in physical
increasing coordinates. Only the return pass has the opposite
orientation. -/
def targetTangent {d j b : ℕ} (A B : ℂ) : Fin (d+j) ⊕ Fin b → ℂ :=
  Sum.elim (fun _ => A) (fun _ => B)

def rawTangent {d j b : ℕ} (A B : ℂ) (u : Fin (j+1)) :
    Fin (d+j) ⊕ Fin b → ℂ :=
  Sum.elim (fun i => (if group d j u i=2 then -1 else 1)*A) (fun _ => B)

theorem rawTangent_product {d j b : ℕ} (A B : ℂ) (ch : ChamberIndex d j) :
    (∏ i, rawTangent (d:=d) (b:=b) A B ch.1 i) =
    orientation ch * ∏ i, targetTangent (d:=d) (j:=j) (b:=b) A B i := by
  classical
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp only [rawTangent,targetTangent,Sum.elim_inl,Sum.elim_inr,Finset.prod_mul_distrib]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const_one, mul_one, Finset.prod_const, return_count_card]
  unfold orientation
  ring

/-- The actual symmetrised rational row Rβ is unchanged by a variable
permutation, independently of the particular row label list. -/
theorem averagedKernel_y_perm {A I : Type*} [Fintype A] [DecidableEq A] [DecidableEq I]
    (x : I → ℂ) (y : A → ℂ) (l : A → I) (τ : Equiv.Perm A) :
    kernelAverage x (y ∘ τ) l=kernelAverage x y l := by
  unfold kernelAverage kernelSum
  congr 1
  let E : Equiv.Perm A ≃ Equiv.Perm A :=
    { toFun := fun σ => τ.symm.trans σ
      invFun := fun σ => τ.trans σ
      left_inv := by intro σ; apply Equiv.ext; simp
      right_inv := by intro σ; apply Equiv.ext; simp }
  apply Fintype.sum_equiv E
  intro σ
  unfold permKernel kernel
  apply Fintype.prod_equiv τ
  intro i
  simp [E,Function.comp_def]

/-- Actual limiting physical coordinates on the unchanged rays. -/
def physicalPoints {d j b : ℕ} (A B : ℂ) (t : Chart d j b) :
    Fin (d+j) ⊕ Fin b → ℂ :=
  Sum.elim (fun i => A*t (Sum.inl i)) (fun i => B*t (Sum.inr i))

theorem physicalPoints_relabel {d j b : ℕ} {u : Fin (j+1)} (σ : Shuffle d j u)
    (A B : ℂ) (t : Chart d j b) :
    physicalPoints A B (sortMap σ t) = physicalPoints A B t ∘ shuffleEquiv σ := by
  funext i
  cases i <;> simp [physicalPoints,Function.comp_def,sortMap_apply,shuffleEquiv]

variable {J I : Type*} [Fintype J] [DecidableEq I]

/-- Exact local kernel factorization on a chamber, with actual signed
Jacobian, symmetrized rational rows and branch logs. The only analytic
branch assumptions are the continuous log sheets and their signed
exponentiation relation. -/
theorem local_kernel_phase {d j b : ℕ} (ch : ChamberIndex d j)
    (powers : J → ℝ) (flip : J → Bool) (A B : ℂ)
    (x : I → ℂ) (l : Fin (d+j) ⊕ Fin b → I)
    (L M : J → Chart d j b → ℂ)
    (hL : ∀ k, ContinuousOn (L k) (chamberInterior (b:=b) ch.2))
    (hM : ∀ k, ContinuousOn (M k) (chamberInterior (b:=b) ch.2))
    (he : ∀ k t, t∈chamberInterior (b:=b) ch.2 → Complex.exp (L k t) =
      (if flip k then -1 else 1)*Complex.exp (M k t))
    (t : Chart d j b) (ht : t∈chamberInterior (b:=b) ch.2) :
    branchWeight powers (fun k => L k t) *
      kernelAverage x (physicalPoints A B t) l *
      (∏ i, rawTangent (d:=d) (b:=b) A B ch.1 i) =
    (orientation ch * samplePhase powers ch L M) *
      (branchWeight powers (fun k => M k t) *
        kernelAverage x (physicalPoints A B (sortMap ch.2 t)) l *
        (∏ i, targetTangent (d:=d) (j:=j) (b:=b) A B i)) := by
  rw [rawTangent_product A B ch,branchWeight_eq_phase_mul powers (fun k => L k t) (fun k => M k t),
    branchPhase_eq_sample ch powers flip L M hL hM he ht,
    physicalPoints_relabel,averagedKernel_y_perm]
  ring

/-- The phase ratio for the two point-loop paths comes directly from
their continuous logarithm increments, term by term. -/
theorem branchPhase_return_ratio (powers : J → ℝ) (Lout Lret M Δ : J → ℂ)
    (h : ∀ l,Lret l=Lout l+Δ l) :
    branchPhase powers Lret M=branchPhase powers Lout M*branchWeight powers Δ := by
  unfold branchPhase branchWeight
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro l _
  dsimp
  rw [h,← Complex.exp_add]
  congr 1
  ring

end ActualKernel

section Dominated

/-- The paper's actual product majorant on the split coordinate chart. -/
theorem chart_endpoint_majorant {I : Type*} [Fintype I] (gamma : I → ℝ)
    (hg : ∀ i,0<gamma i) :
    Integrable (fun t : I → ℝ => ∏ i, (t i*(1-t i))^min 0 (gamma i-1))
      (chartMeasure I) := by
  let mu : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)
  haveI : IsFiniteMeasure mu := ⟨by simp [mu]⟩
  exact AVCheck.ActualPeriods.integrable_product_explicit mu _
    (fun i => AVCheck.ActualPeriods.gamma_endpoint_majorant_integrable (gamma i) (hg i))

/-- Actual finite chamberwise dominated convergence, with the product
endpoint bound and the local signed branch limits. Relabelling each
chamber yields the common target simplex, not a new integral. -/
theorem partial_exchange_limit {d j b : ℕ}
    (F : ℕ → Fin (j+1) → Chart d j b → ℂ) (K : Chart d j b → ℂ)
    (phase : ChamberIndex d j → ℂ)
    (gamma : Fin (d+j) ⊕ Fin b → ℝ) (hg : ∀ i,0<gamma i) (C : ℝ)
    (hint : ∀ n u, IntegrableOn (F n u) (rawRegion d j b u)
      (chartMeasure (Fin (d+j) ⊕ Fin b)))
    (hbound : ∀ n u (σ : Shuffle d j u),
      ∀ᵐ t ∂(chartMeasure (Fin (d+j) ⊕ Fin b)).restrict (shuffleChamber (b:=b) σ),
      ‖F n u t‖ ≤ C*∏ i, (t i*(1-t i))^min 0 (gamma i-1))
    (hlim : ∀ u (σ : Shuffle d j u),
      ∀ᵐ t ∂(chartMeasure (Fin (d+j) ⊕ Fin b)).restrict (shuffleChamber (b:=b) σ),
      Tendsto (fun n => F n u t) atTop (𝓝
        ((orientation ⟨u,σ⟩*phase ⟨u,σ⟩)*K (sortMap σ t)))) :
    Tendsto
      (fun n => ∑ u, ∫ t in rawRegion d j b u, F n u t
        ∂chartMeasure (Fin (d+j) ⊕ Fin b))
      atTop (𝓝 (exchangeCoefficient phase *
        ∫ t in targetRegion d j b, K t ∂chartMeasure (Fin (d+j) ⊕ Fin b))) := by
  have H (u : Fin (j+1)) (σ : Shuffle d j u) :
      Tendsto (fun n => ∫ t in shuffleChamber (b:=b) σ, F n u t
        ∂chartMeasure (Fin (d+j) ⊕ Fin b)) atTop
      (𝓝 ((orientation ⟨u,σ⟩*phase ⟨u,σ⟩) *
        ∫ t in targetRegion d j b, K t ∂chartMeasure (Fin (d+j) ⊕ Fin b))) := by
    have E := tendsto_integral_of_dominated_convergence
      (μ:=(chartMeasure (Fin (d+j) ⊕ Fin b)).restrict (shuffleChamber (b:=b) σ))
      (f:=fun t => (orientation ⟨u,σ⟩*phase ⟨u,σ⟩)*K (sortMap σ t))
      (fun t => C*∏ i, (t i*(1-t i))^min 0 (gamma i-1))
      (fun n => ((hint n u).mono_set (chamber_subset_region σ)).aestronglyMeasurable)
      (((chart_endpoint_majorant gamma hg).mono_measure Measure.restrict_le_self).const_mul C)
      (fun n => hbound n u σ) (hlim u σ)
    rwa [integral_const_mul,integral_chamber_relabel] at E
  have G := tendsto_finset_sum Finset.univ (fun u _ =>
    tendsto_finset_sum Finset.univ (fun σ _ => H u σ))
  simp_rw [← integral_chamber_partition _ _ (hint _ _)] at G
  rw [← Fintype.sum_sigma',← Finset.sum_mul,← exchangeCoefficient] at G
  exact G

end Dominated


section SplitGeometry

/-- The actual number of traversal coordinates before a cut. -/
def prefixCount {a : ℕ} (t : Fin a → ℝ) (c : ℝ) : ℕ :=
  (Finset.univ.filter (fun i => t i<c)).card

theorem prefixCount_le {a : ℕ} (t : Fin a → ℝ) (c : ℝ) :
    prefixCount t c ≤ a := by
  unfold prefixCount
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem prefixCount_mono {a : ℕ} (t : Fin a → ℝ) {c c' : ℝ} (h : c≤c') :
    prefixCount t c ≤ prefixCount t c' := by
  apply Finset.card_mono
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.trans_le h⟩

/-- A monotone traversal list crosses each cut at one exact prefix.
This proves the segment enumeration for actual points rather than
asserting independent occupancy counts. -/
theorem prefixCount_iff {a : ℕ} (t : Fin a → ℝ) (ht : StrictMono t)
    (c : ℝ) (i : Fin a) : t i<c ↔ i.val<prefixCount t c := by
  constructor
  · intro hi
    have H : Finset.Iic i ⊆ Finset.univ.filter (fun k => t k<c) := by
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (ht.monotone (Finset.mem_Iic.mp hk)).trans_lt hi⟩
    have E := Finset.card_mono H
    rw [Fin.card_Iic] at E
    exact E
  · intro hi
    by_contra hn
    have H : Finset.univ.filter (fun k => t k<c) ⊆ Finset.Iio i := by
      intro k hk
      exact Finset.mem_Iio.mpr (ht.lt_iff_lt.mp
        ((Finset.mem_filter.mp hk).2.trans_le (le_of_not_gt hn)))
    have E := Finset.card_mono H
    rw [Fin.card_Iio] at E
    exact (Nat.not_lt.mpr E) hi

/-- The three surviving portions of the long arc are cut by two ordered
parameter thresholds, after removing zero-length limiting portions. -/
def splitOfCuts {a : ℕ} (t : Fin a → ℝ) (c1 c2 : ℝ) (h : c1≤c2) : LongSplit a :=
  ⟨⟨prefixCount t c2,Nat.lt_succ_of_le (prefixCount_le t c2)⟩,
    ⟨prefixCount t c1,Nat.lt_succ_of_le (prefixCount_mono t h)⟩⟩

def longPass {a : ℕ} (s : LongSplit a) (i : Fin a) : Fin 3 :=
  if i.val<outwardCount s then 0 else if i.val<s.1.val then 1 else 2

theorem longPass_ofCuts {a : ℕ} (t : Fin a → ℝ) (ht : StrictMono t)
    (c1 c2 : ℝ) (h : c1≤c2) (i : Fin a) :
    longPass (splitOfCuts t c1 c2 h) i =
    (if t i<c1 then 0 else if t i<c2 then 1 else 2) := by
  unfold longPass splitOfCuts outwardCount
  simp only [← prefixCount_iff _ ht]
 
/-- Index map from the original A and long-arc traversal variables to
the split physical chart (original A, outward, reversed return, B).
The return block is actually reversed, not merely relabelled with a sign. -/
def splitIndexTo {a d j : ℕ} (hj : j≤a) (u : Fin (j+1)) :
    Fin d ⊕ Fin a → Fin (d+j) ⊕ Fin (a-j)
  | Sum.inl i => Sum.inl ⟨i.val,by have h := i.isLt; omega⟩
  | Sum.inr i =>
    if h1 : i.val<u.val then Sum.inl ⟨d+i.val,by have h := u.isLt; omega⟩
    else if h2 : i.val<j then
      Sum.inl ⟨d+u.val+(j-1-i.val),by have h := u.isLt; omega⟩
    else Sum.inr ⟨i.val-j,by have h := i.isLt; omega⟩

def splitIndexFrom {a d j : ℕ} (hj : j≤a) (u : Fin (j+1)) :
    Fin (d+j) ⊕ Fin (a-j) → Fin d ⊕ Fin a
  | Sum.inl i =>
    if h0 : i.val<d then Sum.inl ⟨i.val,h0⟩
    else if h1 : i.val<d+u.val then
      Sum.inr ⟨i.val-d,by have h := u.isLt; omega⟩
    else Sum.inr ⟨j-1-(i.val-(d+u.val)),by have h := i.isLt; omega⟩
  | Sum.inr i => Sum.inr ⟨j+i.val,by have h := i.isLt; omega⟩

theorem splitIndex_left_inv {a d j : ℕ} (hj : j≤a) (u : Fin (j+1)) :
    Function.LeftInverse (splitIndexFrom (d:=d) hj u) (splitIndexTo hj u) := by
  intro z
  cases z with
  | inl i =>
    simp [splitIndexTo,splitIndexFrom,i.isLt]
  | inr i =>
    by_cases h1 : i.val<u.val
    · have h0 : ¬d+i.val<d := by omega
      have h2 : d+i.val<d+u.val := by omega
      simp [splitIndexTo,splitIndexFrom,h1,h0,h2]
    · by_cases h2 : i.val<j
      · have h0 : ¬d+u.val+(j-1-i.val)<d := by omega
        have h3 : ¬d+u.val+(j-1-i.val)<d+u.val := by omega
        simp only [splitIndexTo, dif_neg h1,dif_pos h2,splitIndexFrom,dif_neg h0,dif_neg h3,
          Sum.inr.injEq]
        apply Fin.ext
        simp
        omega
      · simp only [splitIndexTo,dif_neg h1,dif_neg h2,splitIndexFrom,Sum.inr.injEq]
        apply Fin.ext
        simp
        omega

theorem splitIndex_right_inv {a d j : ℕ} (hj : j≤a) (u : Fin (j+1)) :
    Function.RightInverse (splitIndexFrom (d:=d) hj u) (splitIndexTo hj u) := by
  intro z
  cases z with
  | inl i =>
    by_cases h0 : i.val<d
    · simp [splitIndexFrom,splitIndexTo,h0]
    · by_cases h1 : i.val<d+u.val
      · have h2 : i.val-d<u.val := by omega
        simp only [splitIndexFrom,dif_neg h0,dif_pos h1,splitIndexTo,dif_pos h2,
          Sum.inl.injEq]
        apply Fin.ext
        simp
        omega
      · have hi := i.isLt
        have hu := u.isLt
        have h2 : ¬j-1-(i.val-(d+u.val))<u.val := by omega
        have h3 : j-1-(i.val-(d+u.val))<j := by omega
        simp only [splitIndexFrom,dif_neg h0,dif_neg h1,splitIndexTo,dif_neg h2,dif_pos h3,
          Sum.inl.injEq]
        apply Fin.ext
        simp
        omega
  | inr i =>
    have hu := u.isLt
    have h1 : ¬j+i.val<u.val := by omega
    have h2 : ¬j+i.val<j := by omega
    simp [splitIndexFrom,splitIndexTo,h1,h2]

def splitIndexEquiv {a d j : ℕ} (hj : j≤a) (u : Fin (j+1)) :
    Fin d ⊕ Fin a ≃ Fin (d+j) ⊕ Fin (a-j) :=
  ⟨splitIndexTo hj u,splitIndexFrom hj u,splitIndex_left_inv hj u,splitIndex_right_inv hj u⟩

/-- The product-coordinate change that literally performs the split and
the return reversal preserves the parameter product measure. -/
theorem splitCoordinates_measurePreserving {a d j : ℕ} (hj : j≤a) (u : Fin (j+1)) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (splitIndexEquiv (d:=d) hj u))
      (chartMeasure (Fin d ⊕ Fin a)) (chartMeasure (Fin (d+j) ⊕ Fin (a-j))) :=
  measurePreserving_piCongrLeft
    (fun _ : Fin (d+j) ⊕ Fin (a-j) => volume.restrict (Ioo (0:ℝ) 1))
    (splitIndexEquiv (d:=d) hj u)



theorem group_original_iff {d j : ℕ} (u : Fin (j+1)) (i : Fin (d+j)) :
    group d j u i=0 ↔ i.val<d := by
  unfold group
  split_ifs <;> simp_all

theorem group_outward_iff {d j : ℕ} (u : Fin (j+1)) (i : Fin (d+j)) :
    group d j u i=1 ↔ d ≤ i.val ∧ i.val<d+u.val := by
  unfold group
  split_ifs <;> simp_all <;> omega

/-- Source ordering in the literal original labels: the points on A,
the outward pass and the tail advance in physical position; the return
pass decreases in physical position as traversal labels increase. -/
def sourceOrdered {a d j : ℕ} (u : Fin (j+1)) (t : Fin d ⊕ Fin a → ℝ) : Prop :=
  StrictMono (t ∘ Sum.inl) ∧
  (∀ i k : Fin a, i<k → k.val<u.val → t (Sum.inr i)<t (Sum.inr k)) ∧
  (∀ i k : Fin a, i<k → u.val ≤ i.val → k.val<j → t (Sum.inr k)<t (Sum.inr i)) ∧
  (∀ i k : Fin a, i<k → j ≤ i.val → t (Sum.inr i)<t (Sum.inr k))

def splitCoordinates {a d j : ℕ} (hj : j≤a) (u : Fin (j+1)) :
    (Fin d ⊕ Fin a → ℝ) ≃ᵐ Chart d j (a-j) :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) (splitIndexEquiv hj u)

theorem splitCoordinates_apply {a d j : ℕ} (hj : j≤a) (u : Fin (j+1))
    (t : Fin d ⊕ Fin a → ℝ) (i : Fin (d+j) ⊕ Fin (a-j)) :
    splitCoordinates hj u t i=t (splitIndexFrom hj u i) := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply (splitIndexEquiv (d:=d) hj u)
    (β:=fun _ => ℝ) t ((splitIndexEquiv (d:=d) hj u).symm i)
  rw [Equiv.apply_symm_apply] at h
  exact h

theorem splitCoordinates_apply_to {a d j : ℕ} (hj : j≤a) (u : Fin (j+1))
    (t : Fin d ⊕ Fin a → ℝ) (i : Fin d ⊕ Fin a) :
    splitCoordinates hj u t (splitIndexTo hj u i)=t i :=
  MeasurableEquiv.piCongrLeft_apply_apply (splitIndexEquiv (d:=d) hj u)
    (β:=fun _ => ℝ) t i

/-- The actual coordinate split transforms ordered traversal data into
the raw product of four physically ordered groups exactly. -/
theorem sourceOrdered_iff_rawRegion {a d j : ℕ} (hj : j≤a) (u : Fin (j+1))
    (t : Fin d ⊕ Fin a → ℝ) :
    sourceOrdered u t ↔ splitCoordinates hj u t ∈ rawRegion d j (a-j) u := by
  constructor
  · intro H
    refine ⟨?_,?_⟩
    · intro i k hik hgrp
      change splitCoordinates hj u t (Sum.inl i)<splitCoordinates hj u t (Sum.inl k)
      rw [splitCoordinates_apply,splitCoordinates_apply]
      by_cases hi0 : i.val<d
      · have hk0 := (group_original_iff u k).mp (hgrp.symm.trans ((group_original_iff u i).mpr hi0))
        simp only [splitIndexFrom,dif_pos hi0,dif_pos hk0]
        apply H.1
        exact hik
      · by_cases hi1 : i.val<d+u.val
        · have hk := (group_outward_iff u k).mp
            (hgrp.symm.trans ((group_outward_iff u i).mpr ⟨le_of_not_gt hi0,hi1⟩))
          simp only [splitIndexFrom,dif_neg hi0,dif_pos hi1,dif_neg (not_lt.mpr hk.1),dif_pos hk.2]
          apply H.2.1
          · change i.val-d < k.val-d
            have h : i.val<k.val := hik
            omega
          · change k.val-d<u.val
            omega
        · have hk := (group_return_iff u k).mp (hgrp.symm.trans
            ((group_return_iff u i).mpr (le_of_not_gt hi1)))
          have hk0 : ¬k.val<d := by omega
          simp only [splitIndexFrom,dif_neg hi0,dif_neg hi1,dif_neg hk0,dif_neg (not_lt.mpr hk)]
          apply H.2.2.1
          · change j-1-(k.val-(d+u.val)) < j-1-(i.val-(d+u.val))
            have h : i.val<k.val := hik
            have hi := i.isLt
            have hk' := k.isLt
            omega
          · change u.val ≤ j-1-(k.val-(d+u.val))
            have hk' := k.isLt
            omega
          · change j-1-(i.val-(d+u.val))<j
            have hi := i.isLt
            omega
    · intro i k hik
      change splitCoordinates hj u t (Sum.inr i)<splitCoordinates hj u t (Sum.inr k)
      rw [splitCoordinates_apply,splitCoordinates_apply]
      simp only [splitIndexFrom]
      apply H.2.2.2
      · change j+i.val<j+k.val
        exact Nat.add_lt_add_left hik _
      · simp
  · intro H
    refine ⟨?_,?_,?_,?_⟩
    · intro i k hik
      have E := H.1 (⟨i.val,by have h := i.isLt; omega⟩ : Fin (d+j))
        (⟨k.val,by have h := k.isLt; omega⟩ : Fin (d+j)) (by exact hik)
        (by simp [group,i.isLt,k.isLt])
      change splitCoordinates hj u t (splitIndexTo hj u (Sum.inl i)) <
        splitCoordinates hj u t (splitIndexTo hj u (Sum.inl k)) at E
      simpa [splitCoordinates_apply_to,Function.comp_def] using E
    · intro i k hik hk
      have hi : i.val<u.val := lt_trans hik hk
      let ii : Fin (d+j) := ⟨d+i.val,by have h := u.isLt; omega⟩
      let kk : Fin (d+j) := ⟨d+k.val,by have h := u.isLt; omega⟩
      have E := H.1 ii kk (by change d+i.val<d+k.val; exact Nat.add_lt_add_left hik _)
        (by rw [(group_outward_iff u ii).mpr (by simp [ii,hi]),
          (group_outward_iff u kk).mpr (by simp [kk,hk])])
      have E1 : splitIndexTo (d:=d) hj u (Sum.inr i)=Sum.inl ii := by simp [splitIndexTo,hi,ii]
      have E2 : splitIndexTo (d:=d) hj u (Sum.inr k)=Sum.inl kk := by simp [splitIndexTo,hk,kk]
      change splitCoordinates hj u t (Sum.inl ii)<splitCoordinates hj u t (Sum.inl kk) at E
      rwa [← E1,← E2,splitCoordinates_apply_to,splitCoordinates_apply_to] at E
    · intro i k hik hi hk
      have hi' : i.val<j := lt_trans hik hk
      have hk' : u.val ≤ k.val := hi.trans (le_of_lt hik)
      let ii : Fin (d+j) := ⟨d+u.val+(j-1-i.val),by omega⟩
      let kk : Fin (d+j) := ⟨d+u.val+(j-1-k.val),by omega⟩
      have E := H.1 kk ii (by
        change d+u.val+(j-1-k.val)<d+u.val+(j-1-i.val)
        have h : i.val<k.val := hik
        omega)
        (by rw [(group_return_iff u kk).mpr (by simp [kk]),
          (group_return_iff u ii).mpr (by simp [ii])])
      have E1 : splitIndexTo (d:=d) hj u (Sum.inr i)=Sum.inl ii := by
        simp [splitIndexTo,not_lt.mpr hi,hi',ii]
      have E2 : splitIndexTo (d:=d) hj u (Sum.inr k)=Sum.inl kk := by
        simp [splitIndexTo,not_lt.mpr hk',hk,kk]
      change splitCoordinates hj u t (Sum.inl kk)<splitCoordinates hj u t (Sum.inl ii) at E
      rwa [← E1,← E2,splitCoordinates_apply_to,splitCoordinates_apply_to] at E
    · intro i k hik hi
      have hk : j ≤ k.val := hi.trans (le_of_lt hik)
      have h : u.val ≤ j := Nat.lt_succ_iff.mp u.isLt
      let ii : Fin (a-j) := ⟨i.val-j,by have h := i.isLt; omega⟩
      let kk : Fin (a-j) := ⟨k.val-j,by have h := k.isLt; omega⟩
      have Htail : StrictMono ((splitCoordinates hj u t) ∘ Sum.inr) := H.2
      have E := Htail (a:=ii) (b:=kk) (by
        change i.val-j<k.val-j
        have h' : i.val<k.val := hik
        omega)
      have E1 : splitIndexTo (d:=d) hj u (Sum.inr i)=Sum.inr ii := by
        simp [splitIndexTo,not_lt.mpr (h.trans hi),not_lt.mpr hi,ii]
      have E2 : splitIndexTo (d:=d) hj u (Sum.inr k)=Sum.inr kk := by
        simp [splitIndexTo,not_lt.mpr (h.trans hk),not_lt.mpr hk,kk]
      change splitCoordinates hj u t (Sum.inr ii)<splitCoordinates hj u t (Sum.inr kk) at E
      rwa [← E1,← E2,splitCoordinates_apply_to,splitCoordinates_apply_to] at E

end SplitGeometry


section MainExchange

open AVCheck.Uniqueness

/-- One phase family for every adjacent pair and every value of j,
retaining all exterior composition entries. -/
abbrev PhaseFamily :=
  ∀ (pre post : List ℕ) (a d j : ℕ), ChamberIndex d j → ℂ

/-- Actual adjacent coefficient data: the finite chamber sum, zero
outside the target occupancies. -/
def exchangeFromPhases (ph : PhaseFamily) : Exchange (K:=ℂ) :=
  fun pre post h a b => if b < h-a then 0 else
    exchangeCoefficient (ph pre post a (h-a) (b-(h-a)))

theorem exchangeFromPhases_supported (ph : PhaseFamily) (pre post : List ℕ)
    (h a b : ℕ) (hba : b<h-a) : exchangeFromPhases ph pre post h a b=0 := by
  simp [exchangeFromPhases,hba]

theorem exchangeFromPhases_j (ph : PhaseFamily) (pre post : List ℕ)
    (h a j : ℕ) :
    exchangeFromPhases ph pre post h a (h-a+j) =
    exchangeCoefficient (ph pre post a (h-a) j) := by
  unfold exchangeFromPhases
  rw [if_neg (by omega),show h-a+j-(h-a)=j by omega]

/-- The actual bounded sum over all target columns, exactly equivalent
to the direct exchange's j-list. -/
theorem exchangeFromPhases_column (ph : PhaseFamily) (pre post : List ℕ)
    (h a : ℕ) (ha : a≤h) (v : ℕ → ℂ) :
    (∑ b ∈ Finset.range (h+1), exchangeFromPhases ph pre post h a b*v b) =
    ∑ j : Fin (a+1), exchangeCoefficient (ph pre post a (h-a) j.val)*v (h-a+j.val) := by
  classical
  have hr : h+1=h-a+(a+1) := by omega
  rw [hr,Finset.sum_range_add]
  have hz : (∑ b ∈ Finset.range (h-a), exchangeFromPhases ph pre post h a b*v b)=0 := by
    apply Finset.sum_eq_zero
    intro b hb
    rw [exchangeFromPhases_supported _ _ _ _ _ _ (Finset.mem_range.mp hb),zero_mul]
  rw [hz,zero_add,Fin.sum_univ_eq_sum_range (fun j : ℕ => exchangeCoefficient (ph pre post a (h-a) j)*v (h-a+j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [exchangeFromPhases_j]

/-- The algebraic source requirements of the appendix's invariant
subspace theorem now follow from the actual chamber coefficients and
the local branch ratio alone. -/
theorem exchangeFromPhases_data (ph : PhaseFamily) (c : ℝ)
    (hc : ∀ n : ℤ,c≠(n:ℝ))
    (hzero : ∀ pre post a d, ph pre post a d 0 (zeroChamber d)≠0)
    (hout : ∀ pre post h, 2≤h → ph pre post h 0 1 outwardChamber≠0)
    (hreturn : ∀ pre post h, 2≤h → ph pre post h 0 1 returnChamber =
      ph pre post h 0 1 outwardChamber * Complex.exp ((c:ℂ)*(2*Real.pi*Complex.I))) :
    ExchangeData (exchangeFromPhases ph) := by
  constructor
  · intro pre post h a b _ _ h
    exact exchangeFromPhases_supported ph pre post _ a b h
  · intro pre post h a ha
    have H := exchangeFromPhases_j ph pre post h a 0
    simp only [add_zero] at H
    rw [H,exchangeCoefficient_zero]
    exact hzero pre post a (h-a)
  · intro pre post h hh
    rw [exchangeFromPhases,show h-h=0 by omega]
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero,exchangeCoefficient_one]
    rw [hreturn pre post h hh,← mul_one_sub]
    apply mul_ne_zero (hout pre post h hh)
    intro he
    have hphase : Complex.exp ((c:ℂ)*(2*Real.pi*Complex.I))=1 := (sub_eq_zero.mp he).symm
    obtain ⟨m,hm⟩ := Complex.exp_eq_one_iff.mp hphase
    have hn : (2*(Real.pi:ℂ)*Complex.I)≠0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    have H : (c:ℂ)=(m:ℂ) := mul_right_cancel₀ hn hm
    exact hc m (by exact_mod_cast H)

/-- Phase family built from the actual logarithms at explicit chamber
samples. Its j=0 coefficient is nonzero by construction as exponentials,
while the high coefficient uses the computed point-loop comparison. -/
def phaseFamilyFromSheets {J : Type*} [Fintype J] (powers : J → ℝ)
    (L M : ∀ (pre post : List ℕ) (a d j : ℕ), ChamberIndex d j →
      J → Chart d j (a-j) → ℂ) : PhaseFamily :=
  fun pre post a d j ch =>
    samplePhase powers ch (L pre post a d j ch) (M pre post a d j ch)

theorem exchangeFromSheets_data {J : Type*} [Fintype J] (powers : J → ℝ)
    (L M : ∀ (pre post : List ℕ) (a d j : ℕ), ChamberIndex d j →
      J → Chart d j (a-j) → ℂ)
    (c : ℝ) (hc : ∀ n : ℤ,c≠(n:ℝ))
    (hret : ∀ pre post h, 2≤h →
      phaseFamilyFromSheets powers L M pre post h 0 1 returnChamber =
      phaseFamilyFromSheets powers L M pre post h 0 1 outwardChamber *
        Complex.exp ((c:ℂ)*(2*Real.pi*Complex.I))) :
    ExchangeData (exchangeFromPhases (phaseFamilyFromSheets powers L M)) :=
  exchangeFromPhases_data _ c hc
    (fun pre post a d => samplePhase_ne_zero _ _ _ _)
    (fun pre post h hh => samplePhase_ne_zero _ _ _ _) hret

/-- Equality of the two limiting phases follows from their actual
continuous-log point-loop increments. In particular, no high
coefficient nonzero assumption enters this comparison. -/
theorem limiting_phase_ratio_of_loop
    {J : Type*} [Fintype J] [DecidableEq J]
    (t x : ℝ) (ht : 0<t) (htx : t<x)
    (eps : ℕ → ℝ) (he : ∀ n,0<eps n)
    (hlim : Tendsto eps atTop (𝓝 0))
    (powers : J → ℝ) (w : J → ℂ) (k : J) (hk : w k=(x:ℂ))
    (hoff : ∀ l,l≠k → LoopParams.OffRealSegment t x (w l))
    (LL : ∀ n l,(sequenceParams t x ht htx eps he n).LoopLog (w l))
    (Lout Lret M : ℕ → J → ℂ)
    (hinc : ∀ n l, Lret n l=Lout n l+(LL n l).longIncrement)
    (etaOut etaReturn : ℂ)
    (ho : Tendsto (fun n => branchPhase powers (Lout n) (M n)) atTop (𝓝 etaOut))
    (hr : Tendsto (fun n => branchPhase powers (Lret n) (M n)) atTop (𝓝 etaReturn)) :
    etaReturn=etaOut*Complex.exp ((powers k:ℂ)*(2*Real.pi*Complex.I)) := by
  have H := ho.mul (direct_exchange_branch_multiplier_limit t x ht htx eps he hlim
    powers w k hk hoff LL)
  have E (n : ℕ) := branchPhase_return_ratio powers (Lout n) (Lret n) (M n)
    (fun l => (LL n l).longIncrement) (hinc n)
  simp_rw [E,branchWeight] at hr
  exact tendsto_nhds_unique hr H

theorem exact_full_exchange_limit {a d : ℕ} (pre post : List ℕ) (ph : PhaseFamily)
    (partials : Fin (a+1) → ℕ → ℂ) (target : Fin (a+1) → ℂ)
    (hlim : ∀ j, Tendsto (partials j) atTop
      (𝓝 (exchangeCoefficient (ph pre post a d j.val)*target j))) :
    Tendsto (fun n => ∑ j, partials j n) atTop
      (𝓝 (∑ j : Fin (a+1), exchangeFromPhases ph pre post (a+d) a (d+j.val)*target j)) := by
  have H := tendsto_finset_sum Finset.univ (fun j _ => hlim j)
  convert H using 2
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  have E := exchangeFromPhases_j ph pre post (a+d) a j.val
  rw [show a+d-a=d by omega] at E
  exact E

end MainExchange


section Exterior

/- The two adjacent chart factors may be accompanied by all unchanged
exterior arcs/variables. Their parameter region and length measure
are left untouched. -/
variable {E : Type*} [MeasurableSpace E] (ν : Measure E) [SFinite ν]

theorem ae_exterior_partition {d j b : ℕ} (u : Fin (j+1)) (S : Set E) :
    rawRegion d j b u ×ˢ S =ᶠ[ae ((chartMeasure (Fin (d+j) ⊕ Fin b)).prod ν)]
      ⋃ σ : Shuffle d j u, shuffleChamber (b:=b) σ ×ˢ S := by
  have H := Measure.set_prod_ae_eq (ae_chamber_partition d j b u) (Filter.EventuallyEq.rfl : S=ᶠ[ae ν] S)
  convert H using 1
  ext x
  change x ∈ (⋃ σ : Shuffle d j u, shuffleChamber (b:=b) σ ×ˢ S) ↔
    x ∈ ((⋃ σ : Shuffle d j u, shuffleChamber (b:=b) σ) ×ˢ S)
  simp only [Set.mem_prod,Set.mem_iUnion]
  exact ⟨fun ⟨σ,hσ,hs⟩ => ⟨⟨σ,hσ⟩,hs⟩, fun ⟨⟨σ,hσ⟩,hs⟩ => ⟨σ,hσ,hs⟩⟩

theorem integral_exterior_partition {d j b : ℕ} (u : Fin (j+1)) (S : Set E)
    (hS : MeasurableSet S) (F : Chart d j b × E → ℂ)
    (hint : IntegrableOn F (rawRegion d j b u ×ˢ S)
      ((chartMeasure (Fin (d+j) ⊕ Fin b)).prod ν)) :
    (∫ t in rawRegion d j b u ×ˢ S, F t ∂((chartMeasure (Fin (d+j) ⊕ Fin b)).prod ν)) =
    ∑ σ : Shuffle d j u, ∫ t in shuffleChamber (b:=b) σ ×ˢ S, F t
      ∂((chartMeasure (Fin (d+j) ⊕ Fin b)).prod ν) := by
  rw [setIntegral_congr_set (ae_exterior_partition ν u S)]
  apply integral_fintype_iUnion
  · intro σ
    exact (measurable_shuffleChamber σ).prod hS
  · intro σ τ hne
    exact Set.disjoint_prod.mpr (Or.inl (shuffleChamber_disjoint hne))
  · intro σ
    exact hint.mono_set (Set.prod_mono (chamber_subset_region σ) Subset.rfl)

def sortMapExt {d j b : ℕ} {u : Fin (j+1)} (σ : Shuffle d j u) :
    Chart d j b × E ≃ᵐ Chart d j b × E :=
  (sortMap σ).prodCongr (MeasurableEquiv.refl E)

theorem sortMapExt_preserves {d j b : ℕ} {u : Fin (j+1)} (σ : Shuffle d j u) :
    MeasurePreserving (sortMapExt (E:=E) (b:=b) σ)
      ((chartMeasure (Fin (d+j) ⊕ Fin b)).prod ν)
      ((chartMeasure (Fin (d+j) ⊕ Fin b)).prod ν) := by
  letI : IsFiniteMeasure (chartMeasure (Fin (d+j) ⊕ Fin b)) := by
    unfold chartMeasure
    infer_instance
  exact (sortMap_preserves (b:=b) σ).prod (MeasurePreserving.id ν)

theorem sortMapExt_preimage_target {d j b : ℕ} {u : Fin (j+1)}
    (σ : Shuffle d j u) (S : Set E) :
    sortMapExt (b:=b) σ ⁻¹' (targetRegion d j b ×ˢ S) = shuffleChamber σ ×ˢ S := by
  ext x
  change (sortMap σ x.1∈targetRegion d j b ∧ x.2∈S) ↔
    (x.1∈shuffleChamber σ ∧ x.2∈S)
  rw [← sortMap_preimage_target]
  rfl

theorem integral_exterior_relabel {d j b : ℕ} {u : Fin (j+1)} (σ : Shuffle d j u)
    (S : Set E) (hS : MeasurableSet S) (F : Chart d j b × E → ℂ) :
    (∫ t in shuffleChamber (b:=b) σ ×ˢ S, F (sortMapExt σ t)
      ∂((chartMeasure (Fin (d+j) ⊕ Fin b)).prod ν)) =
    ∫ t in targetRegion d j b ×ˢ S, F t ∂((chartMeasure (Fin (d+j) ⊕ Fin b)).prod ν) := by
  have H := (sortMapExt_preserves (b:=b) ν σ).restrict_preimage
    ((measurable_targetRegion d j b).prod hS)
  rw [sortMapExt_preimage_target] at H
  exact H.integral_comp' F

/-- Actual adjacent shuffle works simultaneously with all other
integration variables and the complete rational row. -/
theorem averagedKernel_full_relabel {d j b : ℕ} {u : Fin (j+1)} (σ : Shuffle d j u)
    {T I : Type*} [Fintype T] [DecidableEq T] [DecidableEq I]
    (x : I → ℂ) (A B : ℂ) (t : Chart d j b) (outside : T → ℂ)
    (l : (Fin (d+j) ⊕ Fin b) ⊕ T → I) :
    TypeAAV.ActualRadial.kernelAverage x (Sum.elim (physicalPoints A B (sortMap σ t)) outside) l =
    TypeAAV.ActualRadial.kernelAverage x (Sum.elim (physicalPoints A B t) outside) l := by
  have E : Sum.elim (physicalPoints A B (sortMap σ t)) outside =
      Sum.elim (physicalPoints A B t) outside ∘
        Equiv.sumCongr (shuffleEquiv σ) (Equiv.refl T) := by
    funext i
    cases i <;> simp [physicalPoints_relabel,Function.comp_def]
  rw [E,averagedKernel_y_perm]

/-- The complete product-region coefficient identity has the same scalar
for each row. Exterior points are not frozen in the integrals, only
preserved by the relabelling. -/
theorem partial_exchange_integral_exterior {d j b : ℕ} (S : Set E) (hS : MeasurableSet S)
    (F : Fin (j+1) → Chart d j b × E → ℂ) (K : Chart d j b × E → ℂ)
    (ph : ChamberIndex d j → ℂ)
    (hint : ∀ u, IntegrableOn (F u) (rawRegion d j b u ×ˢ S)
      ((chartMeasure (Fin (d+j) ⊕ Fin b)).prod ν))
    (hp : ∀ u (σ : Shuffle d j u),
      ∀ᵐ t ∂((chartMeasure (Fin (d+j) ⊕ Fin b)).prod ν).restrict
        (shuffleChamber (b:=b) σ ×ˢ S),
      F u t = (orientation ⟨u,σ⟩*ph ⟨u,σ⟩)*K (sortMapExt σ t)) :
    (∑ u, ∫ t in rawRegion d j b u ×ˢ S, F u t
      ∂((chartMeasure (Fin (d+j) ⊕ Fin b)).prod ν)) =
    exchangeCoefficient ph *
      (∫ t in targetRegion d j b ×ˢ S, K t ∂((chartMeasure (Fin (d+j) ⊕ Fin b)).prod ν)) := by
  classical
  have H (u : Fin (j+1)) (σ : Shuffle d j u) :
      (∫ t in shuffleChamber (b:=b) σ ×ˢ S, F u t
        ∂((chartMeasure (Fin (d+j) ⊕ Fin b)).prod ν)) =
      (orientation ⟨u,σ⟩*ph ⟨u,σ⟩) *
        (∫ t in targetRegion d j b ×ˢ S, K t ∂((chartMeasure (Fin (d+j) ⊕ Fin b)).prod ν)) := by
    rw [integral_congr_ae (hp u σ),integral_const_mul,integral_exterior_relabel ν σ S hS K]
  simp_rw [integral_exterior_partition ν _ S hS _ (hint _), H]
  rw [exchangeCoefficient,Finset.sum_mul,Fintype.sum_sigma]

end Exterior


section FivePieces

/-- The actual long arc has five pieces. Its four cut indices are
monotone along the ordered traversal variables. -/
abbrev FiveSplit (a : ℕ) := {cuts : Fin 4 → Fin (a+1) // Monotone cuts}

instance (a : ℕ) : DecidablePred (fun cut : Fin 4 → Fin (a+1) => Monotone cut) :=
  fun _ => Classical.propDecidable _

def FiveSplit.alive {a : ℕ} (s : FiveSplit a) : Prop :=
  s.1 1=s.1 0 ∧ s.1 3=s.1 2

/-- The zero-ledger semicircle and connector survivor condition says
their respective counts are zero. -/
theorem FiveSplit.alive_iff {a : ℕ} (s : FiveSplit a) :
    s.alive ↔ (s.1 1).val-(s.1 0).val=0 ∧ (s.1 3).val-(s.1 2).val=0 := by
  have h1 : (s.1 0).val≤(s.1 1).val := s.property (by decide)
  have h2 : (s.1 2).val≤(s.1 3).val := s.property (by decide)
  unfold FiveSplit.alive
  constructor
  · rintro ⟨h,h'⟩
    rw [h,h',Nat.sub_self,Nat.sub_self]
    exact ⟨rfl,rfl⟩
  · rintro ⟨h,h'⟩
    exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩

/-- All four cut counts come from the actual ordered variables and
their four real parameter thresholds. -/
def fiveSplitOfCuts {a : ℕ} (t : Fin a → ℝ) (c : Fin 4 → ℝ) (hc : Monotone c) :
    FiveSplit a :=
  ⟨fun r => ⟨prefixCount t (c r),Nat.lt_succ_of_le (prefixCount_le t (c r))⟩,
    fun i k hik => prefixCount_mono t (hc hik)⟩

theorem fiveSplitOfCuts_iff {a : ℕ} (t : Fin a → ℝ) (ht : StrictMono t)
    (c : Fin 4 → ℝ) (hc : Monotone c) (r : Fin 4) (i : Fin a) :
    t i<c r ↔ i.val<((fiveSplitOfCuts t c hc).val r).val :=
  prefixCount_iff t ht (c r) i

/-- Enumeration of surviving five-piece splits: both disappearing
pieces have zero points, leaving exactly the previously defined
outward/return/B triple. -/
def aliveFiveSplitEquiv (a : ℕ) :
    {s : FiveSplit a // s.alive} ≃ LongSplit a where
  toFun s := ⟨s.val.val 2,⟨(s.val.val 0).val,by
    have H : s.val.val 0 ≤ s.val.val 2 := s.val.property (by decide)
    exact Nat.lt_succ_of_le H⟩⟩
  invFun s :=
    let F : Fin 4 → Fin (a+1) := fun i => if i.val<2 then
      ⟨s.2.val,by have h1 := s.1.isLt; have h2 := s.2.isLt; omega⟩ else s.1
    ⟨⟨F,by
      intro i k hk
      have H : i.val≤k.val := hk
      unfold F
      split_ifs with hi hk
      · exact le_rfl
      · change s.2.val ≤ s.1.val
        have H := s.2.isLt
        omega
      · exfalso
        omega
      · exact le_rfl⟩,by
      change F 1=F 0 ∧ F 3=F 2
      have h0 : (0:Fin 4).val<2 := by decide
      have h1 : (1:Fin 4).val<2 := by decide
      have h2 : ¬(2:Fin 4).val<2 := by decide
      have h3 : ¬(3:Fin 4).val<2 := by decide
      simp [F,h0,h1,h2,h3]⟩
  left_inv := by
    intro s
    apply Subtype.ext
    apply Subtype.ext
    funext i
    have hs := s.property
    fin_cases i
    · rfl
    · exact hs.1.symm
    · rfl
    · exact hs.2.symm
  right_inv := by
    rintro ⟨⟨j,hj⟩,⟨u,hu⟩⟩
    rfl

/-- A finite sum of disappearing piece terms has zero limit; this
does not require choosing one dominant disappearing term. -/
theorem vanishing_pieces_sum {a : ℕ}
    (I : Finset (FiveSplit a)) (F : FiveSplit a → ℕ → ℂ)
    (h : ∀ s∈I, Tendsto (F s) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ s∈I,F s n) atTop (𝓝 0) := by
  simpa using tendsto_finset_sum I h

end FivePieces

/-- The actual exchange formula for a transported period row: fixed
endpoint invariance identifies the transported period with the limit,
the disappearing sectors contribute zero, and the surviving finite
chamber sums produce precisely [d+j,a-j]. This is the full scalar
column expansion needed for the period matrix. -/
theorem transported_period_column_from_chambers {a d : ℕ}
    (pre post : List ℕ) (ph : PhaseFamily) (source : ℂ)
    (parts : Fin (a+1) → ℕ → ℂ) (v : ℕ → ℂ) (disappearing : ℕ → ℂ)
    (hvan : Tendsto disappearing atTop (𝓝 0))
    (hconst : ∀ n, source=disappearing n+∑ j, parts j n)
    (hlim : ∀ j, Tendsto (parts j) atTop
      (𝓝 (exchangeCoefficient (ph pre post a d j.val)*v (d+j.val)))) :
    source=∑ b∈Finset.range (a+d+1), exchangeFromPhases ph pre post (a+d) a b*v b := by
  have H := hvan.add (exact_full_exchange_limit pre post ph parts (fun j => v (d+j.val)) hlim)
  have E := tendsto_nhds_unique_of_eventuallyEq
    (tendsto_const_nhds (x:=source) (f:=(atTop : Filter ℕ))) H
    (Filter.Eventually.of_forall hconst)
  simp only [zero_add] at E
  rw [E]
  rw [exchangeFromPhases_column ph pre post (a+d) a (by omega) v]
  rw [show a+d-a=d by omega]
  apply Finset.sum_congr rfl
  intro j _
  have H0 := exchangeFromPhases_j ph pre post (a+d) a j.val
  rw [show a+d-a=d by omega] at H0
  rw [H0]

end AVCheck.ActualExchangeChambers
