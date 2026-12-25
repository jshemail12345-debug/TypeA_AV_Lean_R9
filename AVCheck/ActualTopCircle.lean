import AVCheck.ActualTopSymbol
import AVCheck.ActualHighCircleBridge

namespace AVCheck.ActualTopCircle
noncomputable section
open AVCheck.ActualTopSymbol AVCheck.ActualHighCircleBridge AVCheck.ActualHighCollision
open AVCheck.ActualSymmetricWeights AVCheck.ActualOccupancyCasimir
variable {n s D : ℕ}

/-- The genuine normalized circular-moment construction belongs to
the concrete top zero-weight space. All internal integral/series and
radial identities have been discharged by the actual circle proofs. -/
theorem actualCircle_in_top (p q : ℕ) (hp : 0<p) (hq : 0<q)
    (hD : (D:ℝ)=((q:ℝ)/(p:ℝ))*((n:ℝ)+s)) (i0 : Fin n) (x : Fin n→ℂ) :
    diagonalHighZeroWeight p q x (actualCircleMom (s:=s+1) (D:=D) ((q:ℝ)/(p:ℝ)))
      (actualCircleMom_perm ((q:ℝ)/(p:ℝ))) ∈ actualTopWeight n s := by
  have hD' : (D:ℂ)=((q:ℂ)/(p:ℂ))*((n:ℂ)+s) := by
    have h := congrArg Complex.ofReal hD
    simpa only [Complex.ofReal_natCast,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_add] using h
  apply diagonalHighZeroWeight_in_top p q hp hq hD' i0
  have hc : 0<((q:ℝ)/(p:ℝ)) := by positivity
  have he : (D:ℝ)=((q:ℝ)/(p:ℝ))*((n:ℝ)+((s+1:ℕ):ℝ)-1) := by
    rw [hD]
    push_cast
    ring
  have h := actualCircleMom_radial_row ((q:ℝ)/(p:ℝ)) hc he (by omega)
    (actualRowExpansion_proved _ n)
  simpa only [Complex.ofReal_div,Complex.ofReal_natCast] using h

end
end AVCheck.ActualTopCircle
