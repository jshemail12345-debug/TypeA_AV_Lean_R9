import AVCheck.ActualExchangePhaseLimit

/-!
# Noncollision of all actual limiting exchange factors

On a surviving joint shuffle chamber, the limiting points lie on the
two exchanged target rays and the actual exterior rays. Their radial
parameters are strictly interior. The target-ray slopes distinguish
different ray labels, and the shuffle/exterior order distinguishes
coordinates on the same ray. Thus every literal limiting puncture and
pair factor is nonzero, without a separate geometric premise.
-/
namespace AVCheck.ActualExchangeLimitNonzero
noncomputable section
open Set Filter Complex
open scoped Topology BigOperators
open AVCheck.ActualExchangeGlobalLimit AVCheck.ActualExchangePhaseLimit
open AVCheck.ActualExchangeChambers AVCheck.ActualExchangeLimit
open AVCheck.ActualMovingContour AVCheck.ActualMovingContour.ExchangeParams
open AVCheck.ActualMovingCells AVCheck.ActualMovingCells.GrowthStage
open AVCheck.ActualMovingContour.ExchangeParams.GrowthStage
open AVCheck.ActualEpsilonMotion AVCheck.ActualEpsilonMotion.EpsilonFamily
open AVCheck.ActualEpsilonFlux AVCheck.ActualMovingHorizontal AVCheck.ActualContourTransport
open AVCheck.ActualPeriods
open TypeAAV.ActualRadial
set_option maxHeartbeats 1000000

section RayGeometry
variable {E : Type*} [DecidableEq E] (F : EpsilonFamily E)

/-- The target labels use the same arc label convention as the moving
star: none is the final B ray and some none is the retained A ray. -/
def targetRaySlope : ArcLabel E→ℝ
  | none => F.b
  | some none => 0
  | some (some q) => F.slope q

def targetRayLength : ArcLabel E→ℝ
  | none => F.R
  | some none => F.x
  | some (some q) => F.length q

theorem family_x_pos : 0<F.x := F.δpos.trans_le F.δx
theorem family_R_pos : 0<F.R := F.δpos.trans_le F.δR
theorem family_b_pos : 0<F.b := F.δpos.trans_le F.δb

theorem targetRayLength_pos (a : ArcLabel E) : 0<targetRayLength F a := by
  rcases a with _|(_|q)
  · exact family_R_pos F
  · exact family_x_pos F
  · exact F.length_pos q

theorem exterior_slope_ne_zero (q : E) : F.slope q≠0 := by
  rcases F.external q with h|h
  · linarith [F.δpos]
  · linarith [family_b_pos F]

theorem exterior_slope_ne_b (q : E) : F.slope q≠F.b := by
  rcases F.external q with h|h
  · linarith [F.δpos,family_b_pos F]
  · exact h.ne'

/-- Distinct target rays genuinely have different real-coordinate
slopes, including the two exchanged rays. -/
theorem targetRaySlope_injective : Function.Injective (targetRaySlope F) := by
  rintro (_|(_|q)) (_|(_|r)) h
  · rfl
  · exact ((family_b_pos F).ne' h).elim
  · exact ((exterior_slope_ne_b F r) h.symm).elim
  · exact ((family_b_pos F).ne' h.symm).elim
  · rfl
  · exact ((exterior_slope_ne_zero F r) h.symm).elim
  · exact ((exterior_slope_ne_b F q) h).elim
  · exact ((exterior_slope_ne_zero F q) h).elim
  · have H : q=r := F.slope_inj h
    subst r
    rfl

/-- An interior parameter on any target ray avoids every nonzero
terminal puncture, even when that puncture lies on the same ray. -/
theorem interior_target_ray_avoids_endpoint (a b : ArcLabel E) {u : ℝ}
    (hu : u∈Ioo (0:ℝ) 1) :
    ray (targetRaySlope F a) (targetRayLength F a*u) ≠
      ray (targetRaySlope F b) (targetRayLength F b) := by
  by_cases h : a=b
  · subst b
    intro he
    have H := ray_injective _ he
    have hn := mul_lt_mul_of_pos_left hu.2 (targetRayLength_pos F a)
    linarith
  · exact distinct_ray_disjoint ((targetRaySlope_injective F).ne h)
      (mul_pos (targetRayLength_pos F a) hu.1)

end RayGeometry

section JointGeometry
variable {E : Type*} [Fintype E] [DecidableEq E]
variable {d j b e : ℕ} (F : EpsilonFamily E) (arc : Fin e→E)

/-- The actual adjacent A/B and exterior slots determine the target
ray label of each joint coordinate. -/
def jointTargetRayLabel : JointIndex d j b e→ArcLabel E
  | Sum.inl (Sum.inl _) => some none
  | Sum.inl (Sum.inr _) => none
  | Sum.inr i => some (some (arc i))

theorem jointTargetPoints_as_ray (t : JointChart d j b e) (i : JointIndex d j b e) :
    jointTargetPoints F.x F.R F.b (F.slope∘arc) (F.length∘arc) t i =
      ray (targetRaySlope F (jointTargetRayLabel arc i))
        (targetRayLength F (jointTargetRayLabel arc i)*joinParams d j b e t i) := by
  rcases i with (i|i)|i
  · simp [jointTargetPoints,physicalPoints,jointTargetRayLabel,targetRaySlope,targetRayLength,
      joinParams_inl,ray]
  · simp [jointTargetPoints,physicalPoints,jointTargetRayLabel,targetRaySlope,targetRayLength,
      joinParams_inl,ray]
    ring
  · rfl

variable {u : Fin (j+1)} (σ : Shuffle d j u)

theorem jointInterior_parameter_mem (t : JointChart d j b e) (ht : t∈jointInterior σ arc)
    (i : JointIndex d j b e) :
    joinParams d j b e t i∈Ioo (0:ℝ) 1 := by
  cases i with
  | inl i => exact ht.1.1 i
  | inr i => exact ht.2.1 i

/-- Every joint limiting point avoids all actual punctures, including
the common origin. This is the geometric input for dominated convergence
on the full exterior product chamber. -/
theorem jointTargetPoints_ne_puncture (t : JointChart d j b e) (ht : t∈jointInterior σ arc)
    (i : JointIndex d j b e) (q : StagePuncture E) :
    jointTargetPoints F.x F.R F.b (F.slope∘arc) (F.length∘arc) t i ≠ F.xPoint q := by
  rw [jointTargetPoints_as_ray F arc]
  let A := jointTargetRayLabel arc i
  have hu := jointInterior_parameter_mem arc σ t ht i
  rcases q with (q|q)
  · cases q
    · exact ray_nonzero (mul_pos (targetRayLength_pos F A) hu.1)
    · exact interior_target_ray_avoids_endpoint F A none hu
  · cases q with
    | none => exact interior_target_ray_avoids_endpoint F A (some none) hu
    | some q => exact interior_target_ray_avoids_endpoint F A (some (some q)) hu

/-- Strict shuffle order on the adjacent A points, strict simplex
order on B, and strict exterior order within each actual ray imply
that equal ray label and equal parameter force equal joint slots. -/
theorem joint_same_ray_parameter_injective (t : JointChart d j b e)
    (ht : t∈jointInterior σ arc) {i k : JointIndex d j b e}
    (ha : jointTargetRayLabel arc i=jointTargetRayLabel arc k)
    (hu : joinParams d j b e t i=joinParams d j b e t k) : i=k := by
  have HA : Function.Injective (fun i : Fin (d+j) => t.1 (Sum.inl i)) := by
    intro i k h
    apply σ.val.symm.injective
    apply ht.1.2.1.injective
    simpa only [Equiv.apply_symm_apply] using h
  have HB : Function.Injective (fun i : Fin b=>t.1 (Sum.inr i)) := ht.1.2.2.injective
  rcases i with (i|i)|i <;> rcases k with (k|k)|k
  · have he : i=k := HA hu
    subst k; rfl
  · simp [jointTargetRayLabel] at ha
  · simp [jointTargetRayLabel] at ha
  · simp [jointTargetRayLabel] at ha
  · have he : i=k := HB hu
    subst k; rfl
  · simp [jointTargetRayLabel] at ha
  · simp [jointTargetRayLabel] at ha
  · simp [jointTargetRayLabel] at ha
  · have he : arc i=arc k := by simpa [jointTargetRayLabel] using ha
    have hv : t.2 i=t.2 k := hu
    rcases lt_trichotomy i k with hik|hik|hik
    · exact (ne_of_lt (ht.2.2 i k ⟨hik,he⟩) hv).elim
    · subst k; rfl
    · exact (ne_of_lt (ht.2.2 k i ⟨hik,he.symm⟩) hv.symm).elim

/-- All limiting physical points on one joint surviving shuffle chamber
are mutually distinct; this includes the outward/return A coordinates,
which are sorted together by the actual shuffle. -/
theorem jointTargetPoints_injective (t : JointChart d j b e) (ht : t∈jointInterior σ arc) :
    Function.Injective (jointTargetPoints F.x F.R F.b (F.slope∘arc) (F.length∘arc) t) := by
  intro i k h
  rw [jointTargetPoints_as_ray F arc,jointTargetPoints_as_ray F arc] at h
  by_cases HA : jointTargetRayLabel arc i=jointTargetRayLabel arc k
  · apply joint_same_ray_parameter_injective arc σ t ht HA
    rw [HA] at h
    exact mul_left_cancel₀ (targetRayLength_pos F (jointTargetRayLabel arc k)).ne'
      (ray_injective _ h)
  · exfalso
    exact distinct_ray_disjoint ((targetRaySlope_injective F).ne HA)
      (mul_pos (targetRayLength_pos F (jointTargetRayLabel arc i))
        (jointInterior_parameter_mem arc σ t ht i).1) h

end JointGeometry

section ActualFactors
variable {E : Type*} [Fintype E] [DecidableEq E]
variable {n d j b e : ℕ}
variable (F : EpsilonFamily E) (a : Fin n→ArcLabel E)
variable (k : cellOf F.reference a) (ξ : Fin n≃JointIndex d j b e)
variable (u : Fin (j+1)) (arc : Fin e→E)

/-- All factors of the actual limiting joint cell are nonzero on the
whole open chamber. This removes the independent hnz condition from
transported logarithm limits. -/
theorem jointEpsFactor_zero_nonzero
    (hc : cellOrderCompatibility (slotOf F.reference a k) ξ u arc)
    (σ : Shuffle d j u) (eps : ℕ→ℝ) (he : ∀ m,eps m∈F.interval)
    (hlim : Tendsto eps atTop (𝓝 0))
    (t : JointChart d j b e) (ht : t∈jointInterior σ arc)
    (f : PeriodFactors (I:=StagePuncture E) (cellPairs ξ (orderedPairs n))) :
    jointEpsFactor F a k ξ u (0,t) f≠0 := by
  cases f with
  | inl p =>
    change jointEpsPoint F a k ξ u (0,t) p.1-F.xPoint p.2≠0
    rw [jointEpsPoint_zero F a k ξ u arc hc eps he hlim]
    exact sub_ne_zero.mpr (jointTargetPoints_ne_puncture F arc σ t ht p.1 p.2)
  | inr p =>
    change jointEpsPoint F a k ξ u (0,t) p.val.1-jointEpsPoint F a k ξ u (0,t) p.val.2≠0
    rw [jointEpsPoint_zero F a k ξ u arc hc eps he hlim,jointEpsPoint_zero F a k ξ u arc hc eps he hlim]
    apply sub_ne_zero.mpr
    apply (jointTargetPoints_injective F arc σ t ht).ne
    intro H
    have Hp := (cellPairs_mem ξ (orderedPairs n) p.val.1 p.val.2).mp p.property
    rw [H] at Hp
    simpa [orderedPairs] using Hp

/-- A literal surviving joint cell has actual continuous limiting
logarithm sheets on its complete open product chamber. The nonzero
factor condition follows from the target geometry, not an input. -/
theorem actual_jointTransportedLogLimits
    (L : (ℝ×(Fin n→ℝ))→Fin n→StagePuncture E→ℂ)
    (LP : (ℝ×(Fin n→ℝ))→(Fin n×Fin n)→ℂ)
    (src : EpsilonLogSource F a L LP)
    (hk : admissibleCell (arcOrder a) k)
    (hc : cellOrderCompatibility (slotOf F.reference a k) ξ u arc)
    (σ : Shuffle d j u) (eps : ℕ→ℝ) (he : ∀ m,eps m∈F.interval)
    (hlim : Tendsto eps atTop (𝓝 0)) :
    ∃ S : JointChart d j b e→PeriodFactors (I:=StagePuncture E) (cellPairs ξ (orderedPairs n))→ℂ,
      (∀ f,ContinuousOn (fun t=>S t f) (jointInterior σ arc)) ∧
      ∀ t∈jointInterior σ arc, ∀ f,
        Complex.exp (S t f)=jointEpsFactor F a k ξ u (0,t) f ∧
        Tendsto (fun m=>jointEpsLogs F a k ξ u L LP (eps m,t) f) atTop (𝓝 (S t f)) := by
  exact jointTransportedLogLimits F a k ξ u arc L LP src hk hc σ eps he hlim
    (jointEpsFactor_zero_nonzero F a k ξ u arc hc σ eps he hlim)

end ActualFactors

end
end AVCheck.ActualExchangeLimitNonzero
