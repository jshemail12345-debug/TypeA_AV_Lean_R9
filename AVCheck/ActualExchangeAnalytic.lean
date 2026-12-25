import AVCheck.ActualExchangeGlobalLimit
import AVCheck.ActualExchangePhase
import AVCheck.ActualCanonicalExchangeInitial

/-! The geometric exchange computation may be made at real c>2,
where every pulled-back one-pole product is bounded. Its exact
coefficients are entire functions of c (one fixed logarithm
difference per chamber); the actual period identity then extends
to Re c>0 at the prescribed nonintegral parameter, with no need
to dominate all singular powers uniformly as epsilon tends to 0. -/
namespace AVCheck.ActualExchangeAnalytic
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Complex
open scoped BigOperators Topology
open AVCheck.ActualExchangeChambers
open AVCheck.ActualExchangeLimit
open AVCheck.ActualHorizontalTransport
open AVCheck.ActualTransportODE
open AVCheck.ActualCanonicalEndpoint AVCheck.ActualCanonicalExchangeInitial
open AVCheck.ActualCanonicalBasis AVCheck.ActualCanonicalAnalytic
open AVCheck.ActualHighIdentification AVCheck.ActualHighExchangePath
open AVCheck.ActualSymmetricWeights AVCheck.Uniqueness

/-- The sheet change, before exponentiation. It records the very
same geometric log differences for every deformation parameter c. -/
abbrev PhaseExponentFamily :=
  ∀ (pre post : List ℕ) (a d j : ℕ), ChamberIndex d j → ℂ

def phaseAt (P : PhaseExponentFamily) (c : ℂ) : PhaseFamily :=
  fun pre post a d j ch=>Complex.exp (c*P pre post a d j ch)

theorem phaseAt_ne_zero (P : PhaseExponentFamily) (c : ℂ) (pre post : List ℕ)
    (a d j : ℕ) (ch : ChamberIndex d j) : phaseAt P c pre post a d j ch≠0 :=
  Complex.exp_ne_zero _

theorem phaseAt_analytic (P : PhaseExponentFamily) (pre post : List ℕ)
    (a d j : ℕ) (ch : ChamberIndex d j) :
    AnalyticOnNhd ℂ (fun c=>phaseAt P c pre post a d j ch) univ := by
  intro c hc
  have hd : Differentiable ℂ (fun c=>phaseAt P c pre post a d j ch) := by unfold phaseAt; fun_prop
  exact hd.analyticAt c

theorem coefficientAt_analytic (P : PhaseExponentFamily) (pre post : List ℕ)
    (a d j : ℕ) :
    AnalyticOnNhd ℂ (fun c=>exchangeCoefficient (phaseAt P c pre post a d j)) univ := by
  intro c hc
  unfold exchangeCoefficient
  exact Finset.analyticAt_sum _ (fun ch _=>analyticAt_const.mul
    (phaseAt_analytic P pre post a d j ch c hc))

theorem exchangeAt_analytic (P : PhaseExponentFamily) (pre post : List ℕ)
    (h a b : ℕ) :
    AnalyticOnNhd ℂ (fun c=>exchangeFromPhases (phaseAt P c) pre post h a b) univ := by
  by_cases H : b<h-a
  · simp only [exchangeFromPhases,H,if_true]
    exact fun _ _=>analyticAt_const
  · simp only [exchangeFromPhases,H,if_false]
    exact coefficientAt_analytic P pre post a (h-a) (b-(h-a))

/-- A phase of actual finite factor logs is exactly an exponential
of c times the weighted sum of the geometric log differences. -/
def phaseExponent {J : Type*} [Fintype J] (w : J→ℝ) (L M : J→ℂ) : ℂ :=
  ∑ j,(w j:ℂ)*(L j-M j)

theorem branchPhase_eq_phaseExponent {J : Type*} [Fintype J] (w : J→ℝ) (L M : J→ℂ) (c : ℝ) :
    branchPhase (fun j=>c*w j) L M=Complex.exp ((c:ℂ)*phaseExponent w L M) := by
  unfold branchPhase branchWeight phaseExponent
  rw [←Complex.exp_sum]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  push_cast
  ring

/-- Winding identities proved at large real coupling also hold
at every positive complex coupling, since the two true chamber
phases are entire. -/
theorem phase_ratio_continue (P : PhaseExponentFamily) (pre post : List ℕ) (h : ℕ)
    (hre : ∀ t : ℝ, 2<t →
      phaseAt P (t:ℂ) pre post h 0 1 returnChamber =
      phaseAt P (t:ℂ) pre post h 0 1 outwardChamber *
        Complex.exp ((t:ℂ)*(2*Real.pi*Complex.I)))
    (c : ℂ) (hc : c∈rightHalfPlane) :
    phaseAt P c pre post h 0 1 returnChamber =
      phaseAt P c pre post h 0 1 outwardChamber * Complex.exp (c*(2*Real.pi*Complex.I)) := by
  let f := fun c=>phaseAt P c pre post h 0 1 returnChamber
  let g := fun c=>phaseAt P c pre post h 0 1 outwardChamber*Complex.exp (c*(2*Real.pi*Complex.I))
  have hf : AnalyticOnNhd ℂ f rightHalfPlane :=
    (phaseAt_analytic P pre post h 0 1 returnChamber).mono (subset_univ _)
  have hg : AnalyticOnNhd ℂ g rightHalfPlane := by
    intro c hc'
    have hd : Differentiable ℂ (fun c : ℂ=>Complex.exp (c*(2*Real.pi*Complex.I))) := by fun_prop
    exact (phaseAt_analytic P pre post h 0 1 outwardChamber c (mem_univ _)).mul (hd.analyticAt c)
  exact horizontal_transport_analytic_continuation hf hg hre hc

/-- On premises supplied by the real-c geometric comparison, the
exchange support and nonzero key coefficients hold at exactly the
paper's prescribed positive noninteger c. -/
theorem exchangeAt_data (P : PhaseExponentFamily) (c : ℝ) (hc : 0<c)
    (hnonint : ∀ z : ℤ,c≠(z:ℝ))
    (hre : ∀ pre post h,2≤h → ∀ t : ℝ,2<t →
      phaseAt P (t:ℂ) pre post h 0 1 returnChamber =
      phaseAt P (t:ℂ) pre post h 0 1 outwardChamber *
        Complex.exp ((t:ℂ)*(2*Real.pi*Complex.I))) :
    ExchangeData (exchangeFromPhases (phaseAt P (c:ℂ))) :=
  exchangeFromPhases_data _ c hnonint
    (fun pre post a d=>phaseAt_ne_zero P _ pre post a d 0 _)
    (fun pre post h _=>phaseAt_ne_zero P _ pre post h 0 1 _)
    (fun pre post h hh=>phase_ratio_continue P pre post h (hre pre post h hh) (c:ℂ)
      (by simpa [rightHalfPlane] using hc))

/-- Analytic continuation of a full column exchange identity. The
true endpoint and all target rows are holomorphic; the coefficients
are the actual finite exponential chamber sums. No determinant at
the comparison values of c is needed. -/
theorem endpoint_column_continue (P : PhaseExponentFamily)
    (pre post : List ℕ) (h a : ℕ)
    (source : ℂ→ℂ) (target : ℕ→ℂ→ℂ)
    (hsource : AnalyticOnNhd ℂ source rightHalfPlane)
    (htarget : ∀ b,AnalyticOnNhd ℂ (target b) rightHalfPlane)
    (hreal : ∀ t : ℝ,2<t → source (t:ℂ) =
      ∑ b∈Finset.range (h+1),exchangeFromPhases (phaseAt P (t:ℂ)) pre post h a b*target b (t:ℂ))
    (c : ℂ) (hc : c∈rightHalfPlane) :
    source c =
      ∑ b∈Finset.range (h+1),exchangeFromPhases (phaseAt P c) pre post h a b*target b c := by
  let g := fun c => ∑ b∈Finset.range (h+1),exchangeFromPhases (phaseAt P c) pre post h a b*target b c
  have hg : AnalyticOnNhd ℂ g rightHalfPlane := by
    intro c hc'
    exact Finset.analyticAt_sum _ (fun b _=>
      (exchangeAt_analytic P pre post h a b c (mem_univ _)).mul (htarget b c hc'))
  exact horizontal_transport_analytic_continuation hsource hg hreal hc

/-- The finite uniqueness argument reads only valid exterior data.
Fill the unused coefficients by a genuine exponential convention,
so no geometric phase calculation is needed on impossible columns. -/
def validPhaseExponents (L s : ℕ) (P : PhaseExponentFamily) : PhaseExponentFamily := by
  classical
  exact fun pre post a d j ch =>
    if Valid L s (pair pre post a d) then P pre post a d j ch
    else if ch.1.val=0 then (2*Real.pi:ℂ)*Complex.I else 0

theorem validPhaseExponents_eq (L s : ℕ) (P : PhaseExponentFamily)
    (pre post : List ℕ) (a d j : ℕ) (h : Valid L s (pair pre post a d)) :
    validPhaseExponents L s P pre post a d j=P pre post a d j := by
  funext ch
  simp [validPhaseExponents,h]

theorem validExchangeAt_eq (L s : ℕ) (P : PhaseExponentFamily) (c : ℂ)
    (pre post : List ℕ) (h a b : ℕ) (hv : Valid L s (pair pre post a (h-a))) :
    exchangeFromPhases (phaseAt (validPhaseExponents L s P) c) pre post h a b =
      exchangeFromPhases (phaseAt P c) pre post h a b := by
  unfold exchangeFromPhases
  split
  · rfl
  · congr 1
    funext ch
    unfold phaseAt
    rw [validPhaseExponents_eq L s P pre post a (h-a) _ hv]

theorem validExchangeAt_data (L s : ℕ) (P : PhaseExponentFamily) (c : ℝ) (hc : 0<c)
    (hnonint : ∀ z : ℤ,c≠(z:ℝ))
    (hre : ∀ pre post h,2≤h → Valid L s (pair pre post h 0) → ∀ t : ℝ,2<t →
      phaseAt P (t:ℂ) pre post h 0 1 returnChamber =
      phaseAt P (t:ℂ) pre post h 0 1 outwardChamber *
        Complex.exp ((t:ℂ)*(2*Real.pi*Complex.I))) :
    ExchangeData (exchangeFromPhases (phaseAt (validPhaseExponents L s P) (c:ℂ))) := by
  apply exchangeAt_data _ c hc hnonint
  intro pre post h hh t ht
  by_cases hv : Valid L s (pair pre post h 0)
  · simpa [phaseAt,validPhaseExponents,hv] using hre pre post h hh hv t ht
  · simp [phaseAt,validPhaseExponents,hv,returnChamber,outwardChamber,identityChamber]

/-- Per-generator exponent data can be merged by the actual prefix
length. The direct exchange coefficients for one adjacent generator
never read an exponent from a different prefix length. -/
def mergeGeneratorExponents (P : ℕ→PhaseExponentFamily) : PhaseExponentFamily :=
  fun pre=>P pre.length pre

theorem mergeGeneratorExponents_at (P : ℕ→PhaseExponentFamily) (i : ℕ)
    (pre post : List ℕ) (hpre : pre.length=i) :
    ∀ a d j,mergeGeneratorExponents P pre post a d j=P i pre post a d j := by
  intro a d j
  simp [mergeGeneratorExponents,hpre]


end
end AVCheck.ActualExchangeAnalytic
