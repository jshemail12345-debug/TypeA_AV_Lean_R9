import AVCheck.ActualPeriodSourceReduction

/-! The manuscript's full rational-level DS criterion, obtained from
the exact nonadmissible proof, the known admissible orbit test, and
literal partition arithmetic. Only the external DS membership
theorem is represented by its explicit iff input. -/
namespace AVCheck.ActualAllLevelDS
noncomputable section
open Set
open scoped BigOperators
open AVCheck.ActualPeriodSourceReduction AVCheck.ActualFinalAssembly
open AVCheck.ActualMatrixCertificate AVCheck.ActualGroupedGeometry AVCheck.ActualSeparatedClass
open AVCheck.Geometry AVCheck.Levels AVCheck.Certificate
set_option maxHeartbeats 500000

variable {n : ℕ}

theorem partitionJordanOn_trace_zero (rows : List ℕ) (ht : rows.sum=n) :
    Matrix.trace (partitionJordanOn rows n ht (0:ℂ))=0 := by
  unfold partitionJordanOn
  rw [trace_reindex_equiv,Matrix.trace_blockDiagonal']
  simp [jordanBlock_trace]

theorem nilpotentOrbit_trace_zero (rows : List ℕ) (ht : rows.sum=n)
    (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A∈matrixOrbit (partitionJordanOn rows n ht (0:ℂ))) :
    A∈traceZeroMatrices := by
  obtain ⟨g,hg,H⟩ := hA
  obtain ⟨U,rfl⟩ := hg
  have J := conjMatrix_of_intertwining U A _ H
  change Matrix.trace A=0
  rw [←conjMatrix_trace U A,J,partitionJordanOn_trace_zero]

theorem nilpotentOrbit_isNilpotent (rows : List ℕ) (ht : rows.sum=n)
    (hn : 0<n) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A∈matrixOrbit (partitionJordanOn rows n ht (0:ℂ))) :
    IsNilpotent A := by
  refine ⟨n,(jordanOrbit_power_ad_iff rows ht A hA n hn).1.mpr ?_⟩
  intro i
  rw [←ht]
  exact List.le_sum_of_mem (List.get_mem rows i)

theorem rankAt_zero_iff_block_sizes (rows : List ℕ) (q : ℕ) :
    rankAt rows q=0 ↔ ∀ i : Fin rows.length, rows.get i≤q := by
  constructor
  · intro h i
    exact rows_le_of_rankAt_zero rows q h _ (List.get_mem rows i)
  · intro h
    apply rankAt_zero_of_rows_le
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
    exact h i

/-- The numerator-one branch has the full nilpotent cone as its
nilpotent intersection, exactly the principal partition row bounds. -/
theorem numeratorOne_dominance (rows : List ℕ) (ht : rows.sum=n)
    (q : ℕ) (hq : 0<q) :
    ∀ j,rowPrefix rows j≤rowPrefix (mergedOrbitRows 1 (n%1) q (n/1)) j := by
  intro j
  by_cases hj : 0<j
  · rw [mergedOrbitRows_prefix _ _ _ _ _ hq,row_formula_numerator_one n q j hq hj]
    exact ht ▸ prefix_le_total rows j
  · have E : j=0 := by omega
    simp [E,rowPrefix]

/-- The admissible nilpotent power and adjoint test reads exactly
the same row formula, without replacing it by an independent orbit
membership assumption. -/
theorem admissible_dominance (rows : List ℕ) (hs : descending rows) (ht : rows.sum=n)
    (p q : ℕ) (hp : 0<p) (hpn : n≤p) (hq : 0<q) :
    (∀ i : Fin rows.length,rows.get i≤q) ↔
      ∀ j,rowPrefix rows j≤rowPrefix (mergedOrbitRows p (n%p) q (n/p)) j := by
  rw [←rankAt_zero_iff_block_sizes,admissible_rank_iff rows n q hs ht]
  simp_rw [mergedOrbitRows_prefix _ _ _ _ _ hq,row_formula_admissible n p q _ hpn hp]

/-- For every positive rational shifted level the single row
inequality controls every nilpotent orbit. -/
theorem rational_ds_nonzero_iff (H : PeriodExistence)
    (source : NilpotentDominanceSource ℂ) (n : ℕ) (hn : 2≤n)
    (AV : ℂ→Set (Matrix (Fin n) (Fin n) ℂ)) (known : KnownActualLevelSource n AV)
    (nonadm : ∀ z p q,2≤p→p<n→NormalizedShift z p q→NonAdmissibleSymbolInput n p q (AV z))
    (z : ℂ) (p q : ℕ) (hp : 0<p) (hshift : NormalizedShift z p q)
    (rows : List ℕ) (hs : descending rows) (ht : rows.sum=n)
    (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A∈matrixOrbit (partitionJordanOn rows n ht (0:ℂ)))
    (DSnonzero : Prop) (arakawa : DSnonzero ↔ A∈AV z) :
    DSnonzero ↔ ∀ j,rowPrefix rows j≤rowPrefix (mergedOrbitRows p (n%p) q (n/p)) j := by
  have hq := hshift.1
  by_cases hp1 : p=1
  · subst p
    rw [arakawa,known.numeratorOne z q hshift]
    exact ⟨fun _=>numeratorOne_dominance rows ht q hq,
      fun _=>nilpotentOrbit_trace_zero rows ht A hA⟩
  · by_cases hpn : n≤p
    · rw [arakawa,known.admissible z p q hpn hshift,←admissible_dominance rows hs ht p q hp hpn hq]
      have Hnil := nilpotentOrbit_isNilpotent rows ht (by omega) A hA
      have Hpow := (jordanOrbit_power_ad_iff rows ht A hA q hq).2
      exact ⟨fun h=>Hpow.mp h.2,fun h=>⟨Hnil,Hpow.mpr h⟩⟩
    · have h2 : 2≤p := by omega
      have hlt : p<n := by omega
      exact normalized_ds_nonzero_iff source n p q h2 hlt hq hshift.2.1 (AV z)
        (NonAdmissibleSymbolInput.toSource H n p q h2 hlt hq hshift.2.1 (AV z)
          (nonadm z p q h2 hlt hshift)) rows hs ht A hA DSnonzero arakawa

/-- In all positive rational branches, not just nonadmissible
levels, principal DS reduction is nonzero iff min(p,n)≤q. -/
theorem rational_principal_ds_iff (H : PeriodExistence)
    (source : NilpotentDominanceSource ℂ) (n : ℕ) (hn : 2≤n)
    (AV : ℂ→Set (Matrix (Fin n) (Fin n) ℂ)) (known : KnownActualLevelSource n AV)
    (nonadm : ∀ z p q,2≤p→p<n→NormalizedShift z p q→NonAdmissibleSymbolInput n p q (AV z))
    (z : ℂ) (p q : ℕ) (hp : 0<p) (hshift : NormalizedShift z p q)
    (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A∈matrixOrbit (partitionJordanOn [n] n (by simp) (0:ℂ)))
    (DSnonzero : Prop) (arakawa : DSnonzero ↔ A∈AV z) :
    DSnonzero ↔ min p n≤q := by
  rw [rational_ds_nonzero_iff H source n hn AV known nonadm z p q hp hshift [n]
    (by simp [descending]) (by simp) A hA DSnonzero arakawa]
  simp_rw [mergedOrbitRows_prefix _ _ _ _ _ hshift.1]
  exact principal_dominance_iff n p q (n/p) (n%p) hp
    (Nat.mod_lt n hp) (by rw [Nat.mul_comm,Nat.div_add_mod])

end
end AVCheck.ActualAllLevelDS
