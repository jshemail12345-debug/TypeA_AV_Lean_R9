import AVCheck.ActualMovingHorizontal
import AVCheck.ActualBoundaryAssembly
import AVCheck.ActualEpsilonMotion

namespace AVCheck.ActualFixedPunctureTransport
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
open AVCheck.ActualMovingHorizontal AVCheck.ActualHorizontalTransport
open AVCheck.ActualPeriods AVCheck.ActualContourTransport AVCheck.ActualMovingCells
open AVCheck.ActualBoundaryAssembly
set_option maxHeartbeats 1000000

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Exact local derivative for fixed punctures: no radial term is
present. In particular no inverse distance estimate for two
punctures is needed for this deformation. -/
theorem MovingCell.sumPulled_fixed_hasDerivAt {n : ℕ} (C : MovingCell n I)
    (c : ℝ) (l : Fin n→I) (tau : ℝ) (t : Fin n→ℝ) (h : C.Regular tau t)
    (hfix : ∀ j,C.xVel tau j=0) :
    HasDerivAt (fun s=>C.sumPulled c l s t) (∑ a,C.sumFluxD c l a tau t) tau := by
  unfold MovingCell.sumPulled MovingCell.sumFluxD
  rw [Finset.sum_comm]
  apply HasDerivAt.sum
  intro π _
  have H := C.pulled_hasDerivAt c (l ∘ π) tau t h
  simpa [hfix] using H

/-- Actual fixed-puncture moving cell, after differentiation under
the integral sign and fibre FTC. The derivative is its signed
face flux, without any remaining radial operator. -/
theorem MovingCell.integratedFixedCell_hasDerivAt {n : ℕ}
    (C : MovingCell (n+1) I)
    (ord : Fin (n+1)→Fin (n+1)→Prop) [∀ i j,Decidable (ord i j)]
    (hi : ∀ a,¬ord a a)
    (c B V : ℝ) (hc : 2<c) (hB : 1≤B) (hV : 0≤V)
    (l : Fin (n+1)→I) (tau eps : ℝ) (heps : 0<eps)
    (hfix : ∀ s∈Metric.ball tau eps,∀ j,C.xVel s j=0)
    (hreg : ∀ s∈Metric.ball tau eps,∀ t∈unitChamber ord,C.Regular s t)
    (hb : ∀ s∈Metric.ball tau eps,∀ t∈unitChamber ord,C.AtBounds B V s t)
    (hFcont : ∀ s∈Metric.ball tau eps,ContinuousOn (C.sumPulled c l s) (unitChamber ord))
    (hDcont : ∀ a,ContinuousOn (C.sumFluxD c l a tau) (unitChamber ord))
    (P : Fin (n+1) → (Fin (n+1)→ℝ)→ℂ)
    (hP : ∀ a t,t∈unitChamber ord → P a t=C.sumFlux c l a tau t)
    (hPcont : ∀ a (v : Fin n→ℝ),otherValid ord a (a.insertNth (α:=fun _=>ℝ) (0:ℝ) v) →
      ContinuousOn (fun u=>P a (a.insertNth (α:=fun _=>ℝ) u v))
        (Icc (lowerEndpoint ord a (a.insertNth (α:=fun _=>ℝ) (0:ℝ) v))
          (upperEndpoint ord a (a.insertNth (α:=fun _=>ℝ) (0:ℝ) v)))) :
    HasDerivAt (fun s=>∫ t in unitChamber ord,C.sumPulled c l s t ∂(cubeMeasure (n+1)))
      (∑ a,cellBoundaryContribution ord a (P a)) tau := by
  classical
  let mu := (cubeMeasure (n+1)).restrict (unitChamber ord)
  let F := fun s t=>C.sumPulled c l s t
  let D := fun a s t=>C.sumFluxD c l a s t
  let M := (Fintype.card (Equiv.Perm (Fin (n+1))):ℝ)*pulledBound (n+1) I c B V
  let N := fun a => (Fintype.card (Equiv.Perm (Fin (n+1))):ℝ)*fluxDBound (n+1) I c B V a
  have hτ := Metric.mem_ball_self heps (x:=tau)
  have hch := unitChamber_measurable ord
  haveI : IsFiniteMeasure (cubeMeasure (n+1)) := by unfold cubeMeasure; infer_instance
  haveI : IsFiniteMeasure mu := by dsimp [mu]; infer_instance
  have hFb : ∀ s∈Metric.ball tau eps,∀ t∈unitChamber ord,‖F s t‖≤M :=
    fun s hs t ht=>C.sumPulled_norm_bound c B V hc hB hV l s t (hreg s hs t ht) (hb s hs t ht)
  have hDb : ∀ s∈Metric.ball tau eps,∀ a t,t∈unitChamber ord → ‖D a s t‖≤N a :=
    fun s hs a t ht=>C.sumFluxD_norm_bound c B V hc hB hV l a s t (hreg s hs t ht) (hb s hs t ht)
  have hFi : Integrable (F tau) mu := by
    apply (integrable_const (μ:=mu) M).mono' ((hFcont tau hτ).aestronglyMeasurable hch)
    filter_upwards [ae_restrict_mem (μ:=cubeMeasure (n+1)) hch] with t ht
    exact hFb tau hτ t ht
  have hDi : ∀ a, Integrable (D a tau) mu := by
    intro a
    apply (integrable_const (μ:=mu) (N a)).mono' ((hDcont a).aestronglyMeasurable hch)
    filter_upwards [ae_restrict_mem (μ:=cubeMeasure (n+1)) hch] with t ht
    exact hDb tau hτ a t ht
  have hsum : Integrable (fun t=>∑ a,D a tau t) mu := integrable_finset_sum _ (fun a _=>hDi a)
  have hmeas : ∀ᶠ s in 𝓝 tau,AEStronglyMeasurable (F s) mu := by
    filter_upwards [Metric.ball_mem_nhds _ heps] with s hs
    exact (hFcont s hs).aestronglyMeasurable hch
  have hdiff : ∀ᵐ t ∂mu,∀ s∈Metric.ball tau eps,HasDerivAt (fun u=>F u t) (∑ a,D a s t) s := by
    filter_upwards [ae_restrict_mem (μ:=cubeMeasure (n+1)) hch] with t ht
    intro s hs
    exact MovingCell.sumPulled_fixed_hasDerivAt C c l s t (hreg s hs t ht) (hfix s hs)
  have hbd : ∀ᵐ t ∂mu,∀ s∈Metric.ball tau eps,‖∑ a,D a s t‖≤∑ a,N a := by
    filter_upwards [ae_restrict_mem (μ:=cubeMeasure (n+1)) hch] with t ht
    intro s hs
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a _=>hDb s hs a t ht))
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=mu)
    (F:=F) (F':=fun s t=>∑ a,D a s t) heps hmeas hFi hsum.aestronglyMeasurable hbd
    (integrable_const (∑ a,N a)) hdiff).2
  have htrace : ∀ a, (∫ t,D a tau t ∂mu)=cellBoundaryContribution ord a (P a) := by
    intro a
    apply C.sumFluxD_integral_eq_trace ord a (hi a) c l tau (P a) (hreg tau hτ) (hP a) (hDi a)
    intro v hv
    let s := a.insertNth (α:=fun _=>ℝ) (0:ℝ) v
    let lo := lowerEndpoint ord a s
    let hi' := upperEndpoint ord a s
    have hmem (u : ℝ) (hu : u∈Ioo lo hi') : a.insertNth (α:=fun _=>ℝ) u v∈unitChamber ord := by
      have hh := (chamber_fiber_iff ord a s (hi a) u).mpr ⟨hv,hu⟩
      simpa only [s,←AVCheck.ActualHorizontalTransport.insertNth_update] using hh
    refine ⟨hPcont a v hv,?_⟩
    have hline : Continuous (fun u : ℝ=>a.insertNth (α:=fun _=>ℝ) u v) := by
      have he : (fun u : ℝ=>a.insertNth (α:=fun _=>ℝ) u v) =
          (fun u=>Function.update s a u) := funext (fun u=>AVCheck.ActualHorizontalTransport.insertNth_update _ _ _)
      rw [he]
      exact (continuous_const : Continuous (fun _ : ℝ=>s)).update a continuous_id
    have hcont : ContinuousOn (fun u=>D a tau (a.insertNth (α:=fun _=>ℝ) u v)) (Ioo lo hi') :=
      (hDcont a).comp' hline.continuousOn (fun u hu=>hmem u hu)
    haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo lo hi')) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    apply (integrable_const (μ:=(volume : Measure ℝ).restrict (Ioo lo hi')) (N a)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u hu
    exact hDb tau hτ a _ (hmem u hu)
  rw [integral_finset_sum _ (fun a _=>hDi a)] at hd
  simp_rw [htrace] at hd
  exact hd

end
end AVCheck.ActualFixedPunctureTransport
