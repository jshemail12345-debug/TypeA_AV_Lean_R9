import AVCheck.ActualStraightMotion

/-! Canonical initial and final straight pieces of the actual adjacent
exchange, with literal root labels and matching growing-star endpoints. -/
namespace AVCheck.ActualStraightJoins
noncomputable section
open Set Complex
open AVCheck.ActualStraightMotion AVCheck.ActualCanonicalBase AVCheck.ActualCanonicalInduction
open AVCheck.ActualPeriodIndependence AVCheck.ActualPeriodBasisBridge AVCheck.ActualPeriodDilation AVCheck.ActualMovingContour
open AVCheck.ActualMovingCells AVCheck.ActualHighExchangePath AVCheck.ActualContourTransport
set_option maxHeartbeats 2000000
variable {L : ℕ}

def baseLength (r : Fin L→ℝ) (i : Fin L) := r i / ‖ray (baseSlope i) 1‖

theorem baseLength_pos (r : Fin L→ℝ) (hr : r∈positiveRadii L) (i : Fin L) :
    0<baseLength r i := div_pos (hr i) (norm_pos_iff.mpr (ray_nonzero (by norm_num)))

def canonicalStatic (r : Fin L→ℝ) (hr : r∈positiveRadii L) : StraightStage L :=
  lengthMotion baseSlope (baseLength r) (baseLength r) (baseSlope_strictMono L).injective
    (baseLength_pos r hr) (baseLength_pos r hr)

@[simp] theorem canonicalStatic_start (r : Fin L→ℝ) (hr : r∈positiveRadii L) :
    (canonicalStatic r hr).start=rayEndpoints baseDirection r := by
  funext i; exact (baseEndpoint_as_ray r i).symm

def canonicalAlign (r : Fin L→ℝ) (hr : r∈positiveRadii L) (i : Fin L) : StraightStage L :=
  scalarMotion (canonicalStatic r hr) (star (baseDirection i))
    (scalar_segment_nonzero _ (by simpa [Complex.star_def] using baseDirection_real_pos i))

@[simp] theorem canonicalAlign_start (r : Fin L→ℝ) (hr : r∈positiveRadii L) (i : Fin L) :
    (canonicalAlign r hr i).start=rayEndpoints baseDirection r := canonicalStatic_start r hr

def alignedSlope (i k : Fin L) := relativeSlope (baseSlope i) (baseSlope k)

theorem alignedSlope_strictMono (i : Fin L) : StrictMono (alignedSlope i) :=
  relativeBaseSlope_strictMono i

@[simp] theorem canonicalAlign_finish (r : Fin L→ℝ) (hr : r∈positiveRadii L) (i : Fin L) :
    (canonicalAlign r hr i).finish=fun k=>ray (alignedSlope i k) (alignedLength r i k) := by
  funext k
  change star (baseDirection i)*(canonicalStatic r hr).start k=_
  rw [canonicalStatic_start]
  exact baseEndpoint_aligned r i k

def canonicalShorten (r : Fin L→ℝ) (hr : r∈positiveRadii L) (i : Fin L)
    (δ : ℝ) (hd : 0<δ) : StraightStage L :=
  lengthMotion (alignedSlope i) (alignedLength r i) (fun _=>δ)
    (alignedSlope_strictMono i).injective (alignedLength_pos r hr i) (fun _=>hd)

@[simp] theorem canonicalShorten_start (r : Fin L→ℝ) (hr : r∈positiveRadii L) (i : Fin L)
    (δ : ℝ) (hd : 0<δ) :
    (canonicalShorten r hr i δ hd).start=(canonicalAlign r hr i).finish :=
  (canonicalAlign_finish r hr i).symm

def nextSlope (i j : Fin L) (eps : ℝ) := @exchangedSlope (Fin L) (fun a b => LinearOrder.toDecidableEq a b) (alignedSlope i) i j eps

theorem nextSlope_strictMono (i j : Fin L) (hij : i<j) (hadj : ∀ k, ¬(i<k ∧ k<j))
    (eps : ℝ) (he : 0<eps) (hgap : eps<lowerGap L) :
    StrictMono (nextSlope i j eps) := by
  have hz : alignedSlope i i=0 := relativeSlope_zero _
  have hp : 0<alignedSlope i j := hz ▸ alignedSlope_strictMono i hij
  have hs : ∀ k < i, alignedSlope i k < -eps :=
    fun k hk=>(earlier_relativeSlope_lt_neg_gap i k hk).trans (neg_lt_neg hgap)
  have H := exchangedSlope_order (alignedSlope i) i j hij hadj (alignedSlope_strictMono i) hz hp eps he hs
  exact H

def canonicalSlopeMotion (i j : Fin L) (hij : i<j) (hadj : ∀ k, ¬(i<k ∧ k<j))
    (eps : ℝ) (he : 0<eps) (hgap : eps<lowerGap L) (δ : ℝ) (hd : 0<δ) : StraightStage L :=
  slopeMotion (alignedSlope i) (nextSlope i j eps) δ (alignedSlope_strictMono i)
    (nextSlope_strictMono i j hij hadj eps he hgap) hd

def nextLength (r : Fin L→ℝ) (i j : Fin L) (δ : ℝ) (k : Fin L) :=
  if k=i then δ else if k=j then alignedLength r i i else alignedLength r i k

theorem nextLength_pos (r : Fin L→ℝ) (hr : r∈positiveRadii L) (i j : Fin L)
    (δ : ℝ) (hd : 0<δ) (k : Fin L) : 0<nextLength r i j δ k := by
  unfold nextLength; split_ifs <;> first | exact hd | exact alignedLength_pos r hr i _

def canonicalExtendOthers (r : Fin L→ℝ) (hr : r∈positiveRadii L) (i j : Fin L)
    (hij : i<j) (hadj : ∀ k, ¬(i<k ∧ k<j))
    (eps : ℝ) (he : 0<eps) (hgap : eps<lowerGap L) (δ : ℝ) (hd : 0<δ) : StraightStage L :=
  lengthMotion (nextSlope i j eps) (fun _=>δ) (nextLength r i j δ)
    (nextSlope_strictMono i j hij hadj eps he hgap).injective (fun _=>hd)
    (nextLength_pos r hr i j δ hd)

theorem canonical_prefix_joins (r : Fin L→ℝ) (hr : r∈positiveRadii L) (i j : Fin L)
    (hij : i<j) (hadj : ∀ k, ¬(i<k ∧ k<j))
    (eps : ℝ) (he : 0<eps) (hgap : eps<lowerGap L) (δ : ℝ) (hd : 0<δ) :
    PositionsJoin [(canonicalAlign r hr i).concrete,(canonicalShorten r hr i δ hd).concrete,
      (canonicalSlopeMotion i j hij hadj eps he hgap δ hd).concrete,
      (canonicalExtendOthers r hr i j hij hadj eps he hgap δ hd).concrete]
      (puncturePoint (rayEndpoints baseDirection r))
      (puncturePoint (fun k=>ray (nextSlope i j eps k) (nextLength r i j δ k))) := by
  simp only [PositionsJoin,StraightStage.concrete_start,StraightStage.concrete_finish,
    canonicalAlign_start,canonicalShorten_start,true_and]
  exact ⟨rfl,rfl,rfl⟩

abbrev External (i j : Fin L) := {k : Fin L // k≠i ∧ k≠j}

def stageArcLabel (i j : Fin L) (k : Fin L) : ArcLabel (External i j) :=
  if hi : k=i then none else if hj : k=j then some none else some (some ⟨k,hi,hj⟩)

def stagePunctureLabel (i j : Fin L) : Fin (L+1)→ExchangeParams.StagePuncture (External i j) :=
  Fin.cases (Sum.inl false) (fun k=>if hi:k=i then Sum.inl true else if hj:k=j then Sum.inr none
    else Sum.inr (some ⟨k,hi,hj⟩))

def stagePunctureInv (i j : Fin L) : ExchangeParams.StagePuncture (External i j)→Fin (L+1)
  | Sum.inl false => 0
  | Sum.inl true => i.succ
  | Sum.inr none => j.succ
  | Sum.inr (some k) => k.val.succ

def stagePunctureEquiv (i j : Fin L) (hij : i≠j) :
    Fin (L+1) ≃ ExchangeParams.StagePuncture (External i j) where
  toFun := stagePunctureLabel i j
  invFun := stagePunctureInv i j
  left_inv k := by
    refine Fin.cases ?_ (fun k=>?_) k
    · rfl
    · simp only [stagePunctureLabel,Fin.cases_succ]
      split_ifs with hi hj
      · simp [stagePunctureInv,hi]
      · simp [stagePunctureInv,hj]
      · rfl
  right_inv q := by
    rcases q with (b|o)
    · cases b <;> simp [stagePunctureInv,stagePunctureLabel]
    · cases o with
      | none => simp [stagePunctureInv,stagePunctureLabel,hij.symm]
      | some k => simp [stagePunctureInv,stagePunctureLabel,k.property.1,k.property.2]

/-- The angular-slot label of the first ray becomes the moving arc;
the second becomes the retained horizontal arc. The actual origin
and every external ray keep their original labels. -/
theorem prefix_growth_join (r : Fin L→ℝ) (hr : r∈positiveRadii L) (i j : Fin L)
    (hij : i<j) (hadj : ∀ k, ¬(i<k ∧ k<j)) (eps : ℝ) (he : 0<eps)
    (hx : eps<alignedLength r i i) (hR : eps<alignedLength r i j)
    (hb : eps<relativeSlope (baseSlope i) (baseSlope j)) (hgap : eps<lowerGap L)
    (δ : ℝ) (hd : 0<δ) (hdx : δ<alignedLength r i i)
    (hτ : δ/alignedLength r i i∈Ioc (0:ℝ) 1) :
    let S:=adjacentGrowthStage r hr i j hij hadj eps he hx hR hb hgap .low (δ/alignedLength r i i) hτ
    (canonicalExtendOthers r hr i j hij hadj eps he hgap δ hd).concrete.position 1 =
      S.puncture ∘ stagePunctureEquiv i j hij.ne := by
  intro S
  rw [show (1:ℝ)=(canonicalExtendOthers r hr i j hij hadj eps he hgap δ hd).concrete.duration from rfl,
    StraightStage.concrete_finish]
  funext k
  refine Fin.cases ?_ (fun k=>?_) k
  · rfl
  · change ray (nextSlope i j eps k) (nextLength r i j δ k)=S.puncture (stagePunctureLabel i j k.succ)
    by_cases hi:k=i
    · subst k
      have H := (adjacentExchangeParams r i j eps he hx hR hb).grow_low_short_start δ 1
      change (adjacentExchangeParams r i j eps he hx hR hb).piece .low (δ/alignedLength r i i * 1)=_ at H
      rw [mul_one,mul_one] at H
      simp [nextSlope,exchangedSlope,nextLength,stagePunctureLabel,ExchangeParams.GrowthStage.puncture,
        ExchangeParams.GrowthStage.tip,S,adjacentGrowthStage]
      exact H.symm
    · by_cases hj:k=j
      · subst k
        simp [nextSlope,exchangedSlope,nextLength,stagePunctureLabel,hi,ExchangeParams.GrowthStage.puncture,
          S,adjacentGrowthStage,adjacentExchangeParams]
      · simp [nextSlope,exchangedSlope,nextLength,stagePunctureLabel,hi,hj,ExchangeParams.GrowthStage.puncture,
          S,adjacentGrowthStage,alignedSlope]

/-- At the terminal exchange star the ordered slots i,j carry the
swapped endpoints. The last scalar motion undoes the alignment
exactly, without changing the transported sheets. -/
def canonicalInverseRotate (r : Fin L→ℝ) (hr : r∈positiveRadii L) (i j : Fin L) :
    StraightStage L :=
  let π := Equiv.swap i j
  let m := fun k=>alignedSlope i (π k)
  let d := fun k=>alignedLength r i (π k)
  scalarMotion (lengthMotion m d d ((alignedSlope_strictMono i).injective.comp π.injective)
      (fun k=>alignedLength_pos r hr i (π k)) (fun k=>alignedLength_pos r hr i (π k)))
    (baseDirection i) (scalar_segment_nonzero _ (baseDirection_real_pos i))

theorem canonicalInverseRotate_start (r : Fin L→ℝ) (hr : r∈positiveRadii L) (i j : Fin L) :
    (canonicalInverseRotate r hr i j).start =
      fun k=>ray (alignedSlope i (Equiv.swap i j k)) (alignedLength r i (Equiv.swap i j k)) := rfl

theorem canonicalInverseRotate_finish (r : Fin L→ℝ) (hr : r∈positiveRadii L) (i j : Fin L) :
    (canonicalInverseRotate r hr i j).finish=rayEndpoints baseDirection r ∘ Equiv.swap i j := by
  funext k
  change baseDirection i*ray (alignedSlope i (Equiv.swap i j k)) (alignedLength r i (Equiv.swap i j k))=_
  unfold alignedSlope
  rw [←baseEndpoint_aligned]
  have H : baseDirection i*star (baseDirection i) = 1 := by
    rw [Complex.star_def,Complex.mul_conj]
    simp [Complex.normSq_eq_norm_sq,baseDirection_norm]
  rw [←mul_assoc,H,one_mul]
  rfl


open ExchangeParams.GrowthStage AVCheck.ActualMovingCells.GrowthStage

theorem growth_terminal_inverse_join (r : Fin L→ℝ) (hr : r∈positiveRadii L) (i j : Fin L)
    (hij : i<j) (hadj : ∀ k, ¬(i<k ∧ k<j)) (eps : ℝ) (he : 0<eps)
    (hx : eps<alignedLength r i i) (hR : eps<alignedLength r i j)
    (hb : eps<relativeSlope (baseSlope i) (baseSlope j)) (hgap : eps<lowerGap L) :
    let S:=adjacentGrowthStage r hr i j hij hadj eps he hx hR hb hgap .tail 1 (by norm_num)
    S.puncture ∘ stagePunctureEquiv i j hij.ne=(canonicalInverseRotate r hr i j).concrete.position 0 := by
  intro S
  rw [StraightStage.concrete_start,canonicalInverseRotate_start]
  funext k
  refine Fin.cases ?_ (fun k=>?_) k
  · rfl
  · change S.puncture (stagePunctureLabel i j k.succ) =
      ray (alignedSlope i (Equiv.swap i j k)) (alignedLength r i (Equiv.swap i j k))
    by_cases hi:k=i
    · subst k
      simp [stagePunctureLabel,ExchangeParams.GrowthStage.puncture,ExchangeParams.GrowthStage.tip,
        S,adjacentGrowthStage,adjacentExchangeParams,ExchangeParams.piece,alignedSlope]
    · by_cases hj:k=j
      · subst k
        simp [stagePunctureLabel,hi,ExchangeParams.GrowthStage.puncture,
          S,adjacentGrowthStage,adjacentExchangeParams,alignedSlope,relativeSlope_zero]
      · simp [stagePunctureLabel,hi,hj,ExchangeParams.GrowthStage.puncture,
          S,adjacentGrowthStage,alignedSlope,Equiv.swap_apply_of_ne_of_ne hi hj]

/-- The initial growth stage has precisely one piece on every ray. -/
theorem prefix_growth_one_piece (r : Fin L→ℝ) (hr : r∈positiveRadii L) (i j : Fin L)
    (hij : i<j) (hadj : ∀ k, ¬(i<k ∧ k<j)) (eps : ℝ) (he : 0<eps)
    (hx : eps<alignedLength r i i) (hR : eps<alignedLength r i j)
    (hb : eps<relativeSlope (baseSlope i) (baseSlope j)) (hgap : eps<lowerGap L)
    (δ : ℝ) (hτ : δ/alignedLength r i i∈Ioc (0:ℝ) 1) (k : Fin L) :
    let S:=adjacentGrowthStage r hr i j hij hadj eps he hx hR hb hgap .low (δ/alignedLength r i i) hτ
    arcPieces S (stageArcLabel i j k)=1 := by
  intro S
  by_cases hi:k=i
  · simp [stageArcLabel,hi,arcPieces,S,adjacentGrowthStage,ExchangeParams.pieceNumber]
  · by_cases hj:k=j
    · subst k
      simp [stageArcLabel,hij.ne',arcPieces]
    · simp [stageArcLabel,hi,hj,arcPieces]

theorem stageArcLabel_injective (i j : Fin L) (hij : i≠j) : Function.Injective (stageArcLabel i j) := by
  intro k l h
  by_cases hk:k=i
  · subst k
    by_cases hl:l=i
    · exact hl.symm
    · by_cases hj:l=j
      · subst l; simp [stageArcLabel,hij.symm] at h
      · simp [stageArcLabel,hl,hj] at h
  · by_cases hk':k=j
    · subst k
      by_cases hl:l=i
      · simp [stageArcLabel,hk,hl] at h
      · by_cases hl':l=j
        · exact hl'.symm
        · simp [stageArcLabel,hk,hl,hl'] at h
    · by_cases hl:l=i
      · simp [stageArcLabel,hk,hk',hl] at h
      · by_cases hl':l=j
        · simp [stageArcLabel,hk,hk',hl,hl'] at h
        · simpa [stageArcLabel,hk,hk',hl,hl',Subtype.ext_iff] using h

theorem prefix_growth_curve_join (r : Fin L→ℝ) (hr : r∈positiveRadii L) (i j : Fin L)
    (hij : i<j) (hadj : ∀ k, ¬(i<k ∧ k<j)) (eps : ℝ) (he : 0<eps)
    (hx : eps<alignedLength r i i) (hR : eps<alignedLength r i j)
    (hb : eps<relativeSlope (baseSlope i) (baseSlope j)) (hgap : eps<lowerGap L)
    (δ : ℝ) (hτ : δ/alignedLength r i i∈Ioc (0:ℝ) 1) (k : Fin L)
    (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
    let S:=adjacentGrowthStage r hr i j hij hadj eps he hx hR hb hgap .low (δ/alignedLength r i i) hτ
    arcPath S (stageArcLabel i j k) u =
      (u:ℂ)*ray (nextSlope i j eps k) (nextLength r i j δ k) := by
  intro S
  have hzero : 0<arcPieces S (stageArcLabel i j k) := arcPieces_pos S _
  rw [arcPath_on_closed_cell S _ hzero (by simpa using hu)]
  simp only [Nat.cast_zero,sub_zero,scalar_ray]
  by_cases hi:k=i
  · subst k
    have H := (adjacentExchangeParams r i j eps he hx hR hb).grow_low_short_start δ u
    simpa [stageArcLabel,slotAt,pieceAt,slotPath,path,scale,S,adjacentGrowthStage,
      nextSlope,exchangedSlope,nextLength,ExchangeParams.grow] using H
  · by_cases hj:k=j
    · subst k
      simp [stageArcLabel,slotAt,slotPath,straightSlope,straightLength,S,adjacentGrowthStage,
        adjacentExchangeParams,nextSlope,exchangedSlope,nextLength,hi]
    · simp [stageArcLabel,slotAt,slotPath,straightSlope,straightLength,S,adjacentGrowthStage,
        alignedSlope,nextSlope,exchangedSlope,nextLength,hi,hj]

end
end AVCheck.ActualStraightJoins
