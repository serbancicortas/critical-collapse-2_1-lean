module

public import CriticalCollapse.Proofs.GarfEight.LapseDerivatives
public import CriticalCollapse.Proofs.Rij276.LapseIdentity

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull GarfExact Rij276

/-- R63B-4 K3a (RR-63B-STEPS §5.2). The clean incoming log-lapse
estimate and crude comparison give the physical incoming derivative
used in the twice-incoming radius transport. -/
theorem r63b4_incomingPhysicalLapse {S : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {c Λ A B δ : ℝ}
    (hs : IsDoubleNullSolution 2 Λ S Ω r φ) (hS : S ⊆ D0) (hc : c^2 ≤ 1)
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) {p : ℝ × ℝ} (hp : p ∈ S) (hu : |p.1| ≤ 1)
    (hΩ : Ω p ≤ A*(|p.1|/|p.2|)^(c^2))
    (hErr : |partialU S (logLapseError Ω c) p| ≤ B*|p.1|^δ) :
    |partialU S (fun q => Real.log (Ω q)) p| ≤ (1+B)/|p.1| ∧
    |partialU S Ω p| ≤ A*(1+B)*(|p.1|/|p.2|)^(c^2)/|p.1| := by
  have hp0 := hS hp
  have hU : 0 < |p.1| := abs_pos.mpr (hp0.1.trans_lt hp0.2).ne
  let ℓ := fun q => Real.log (Ω q)
  let g := fun q => Real.log (lapse c q)
  have hG := garfExact_solution c 2 le_rfl
  have hGlog : ContDiffOn ℝ 2 g D0 :=
    hG.2.2.1.log (fun q hq => (hG.2.2.2.2.2.1 q hq).ne')
  have hRef : |partialU S g p| ≤ 1/|p.1| := by
    rw [Model2.partialU_subset hS hs.2.1 hp
      (hGlog.differentiableOn (by norm_num) _ hp0)]
    have h := GarfEight.garfEight_lapseU c hp0
    rw [Real.rpow_neg_one] at h
    simpa only [one_mul,one_div] using
      h.trans (mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr hU.le))
  have hΩpos := hs.2.2.2.2.2.1 p hp
  have hΩd := hs.2.2.1.differentiableOn (by norm_num) p hp
  have hErrId : partialU S (logLapseError Ω c) p = partialU S ℓ p-partialU S g p :=
    partialU_sub (hs.2.1 p hp) (hΩd.log hΩpos.ne')
      ((hGlog.mono hS).differentiableOn (by norm_num) p hp)
  have hSum : partialU S ℓ p =
      partialU S (logLapseError Ω c) p+partialU S g p := by
    linarith only [hErrId]
  have hh : |p.1|^δ ≤ |p.1|⁻¹ :=
    (Real.rpow_le_one hU.le hu hδ).trans ((one_le_inv₀ hU).2 hu)
  have hLog : |partialU S ℓ p| ≤ (1+B)/|p.1| := by
    rw [hSum]
    calc
      _ ≤ |partialU S (logLapseError Ω c) p|+|partialU S g p| := abs_add_le _ _
      _ ≤ B*|p.1|⁻¹+1/|p.1| :=
        add_le_add (hErr.trans (mul_le_mul_of_nonneg_left hh hB)) hRef
      _ = _ := by ring
  refine ⟨hLog,?_⟩
  have hPhysical : partialU S Ω p = Ω p*partialU S ℓ p := by
    rw [GT03.partialU_log (hs.2.1 p hp) hΩd hΩpos.ne',← mul_assoc,
      mul_inv_cancel₀ hΩpos.ne',one_mul]
  rw [hPhysical,abs_mul,abs_of_pos hΩpos]
  exact (mul_le_mul hΩ hLog (abs_nonneg _) (hΩpos.le.trans hΩ)).trans_eq (by ring)

end CriticalCollapse.Prio7
