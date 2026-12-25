import AVCheck.ActualEpsilonEndpoint

namespace AVCheck.ActualCanonicalEpsilonFamily
noncomputable section
open Set
open AVCheck.ActualCanonicalBase AVCheck.ActualEpsilonMotion
open AVCheck.ActualCanonicalExchangeInitial
open AVCheck.ActualPeriodBasis AVCheck.ActualPeriodIndependence
set_option maxHeartbeats 500000

/-- A single genuine epsilon family rooted at the actual canonical
period configuration. Choose the positive lower margin uniformly
over the fixed exterior rays; no separate choice for each epsilon
or each column is made. -/
def canonicalEpsilonFamily {L : ℕ} (r : Fin L→ℝ) (hr : r∈positiveRadii L)
    (i j : Fin L) (hij : i < j) (hadj : ∀ k,¬(i < k ∧ k < j)) :
    EpsilonFamily {k : Fin L // k ≠ i ∧ k ≠ j} := by
  let X := alignedLength r i i
  let R := alignedLength r i j
  let b := relativeSlope (baseSlope i) (baseSlope j)
  let d := min (min X R) (min b (lowerGap L))
  have hb : 0<b := by
    have H : relativeSlope (baseSlope i) (baseSlope i) < relativeSlope (baseSlope i) (baseSlope j) :=
      relativeBaseSlope_strictMono i hij
    rw [relativeSlope_zero] at H
    exact H
  have hx : 0<X := alignedLength_pos r hr i i
  have hR : 0<R := alignedLength_pos r hr i j
  have hd : 0<d := lt_min (lt_min hx hR) (lt_min hb (lowerGap_pos L))
  refine {
    x := X, R := R, b := b, δ := d, δpos := hd,
    δx := (min_le_left _ _).trans (min_le_left _ _),
    δR := (min_le_left _ _).trans (min_le_right _ _),
    δb := (min_le_right _ _).trans (min_le_left _ _),
    slope := fun k=>relativeSlope (baseSlope i) (baseSlope k.val),
    length := fun k=>alignedLength r i k.val,
    length_pos := fun k=>alignedLength_pos r hr i k.val,
    external := ?_, slope_inj := fun a b h=>Subtype.ext ((relativeBaseSlope_strictMono i).injective h) }
  intro k
  have hD : d≤lowerGap L := (min_le_right _ _).trans (min_le_right _ _)
  by_cases hk : k.val < i
  · left
    exact (earlier_relativeSlope_lt_neg_gap i k.val hk).le.trans (neg_le_neg hD)
  · right
    have hik : i < k.val := lt_of_le_of_ne (le_of_not_gt hk) (Ne.symm k.property.1)
    have hjk : j < k.val := by
      rcases lt_trichotomy k.val j with H|H|H
      · exact (hadj k.val ⟨hik,H⟩).elim
      · exact (k.property.2 H).elim
      · exact H
    exact relativeBaseSlope_strictMono i hjk

end
end AVCheck.ActualCanonicalEpsilonFamily
