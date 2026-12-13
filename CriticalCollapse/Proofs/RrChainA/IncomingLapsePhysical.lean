module

public import CriticalCollapse.Proofs.Rij276.LapseIdentity
public import CriticalCollapse.Proofs.GarfEight.LapseDerivatives

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact Rij276

/-- R63B-4 K2b feeding K3a (RR-63B-STEPS L209–212): the clean incoming
logarithmic error controls the physical derivative at the crude scale. -/
theorem r63b4_crudeFirstIncomingLapse {G : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    {c Λ A B : ℝ} (hs : IsDoubleNullSolution 2 Λ G Ω r φ) (hG : G ⊆ D0)
    (hc : c^2 ≤ 1) (hB : 0 ≤ B) {p : ℝ × ℝ} (hp : p ∈ G) (hu : |p.1| ≤ 1)
    (hΩ : Ω p ≤ A*(|p.1|/|p.2|)^(c^2))
    (hE : |partialU G (logLapseError Ω c) p| ≤ B*|p.1|^((1-c^2)*(3+2*c^2)/2)) :
    |partialU G (fun q => Real.log (Ω q)) p| ≤ (1+B)/|p.1| ∧
    |partialU G Ω p| ≤ A*(1+B)*(|p.1|/|p.2|)^(c^2)/|p.1| := by
  have hp0 := hG hp
  have hu0 : 0 < |p.1| := abs_pos.mpr (hp0.1.trans_lt hp0.2).ne
  have hδ : 0 ≤ (1-c^2)*(3+2*c^2)/2 :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hc) (by positivity)) (by norm_num)
  have hW := Real.rpow_le_one hu0.le hu hδ
  have hUinv : 1 ≤ |p.1|⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hu0).2 ((one_mul _).trans_le hu)
  have hRef := garfExact_solution c 2 le_rfl
  have hRefLog : ContDiffOn ℝ 2 (fun q => Real.log (lapse c q)) D0 :=
    hRef.2.2.1.log (fun q hq => (hRef.2.2.2.2.2.1 q hq).ne')
  have hRefU : |partialU G (fun q => Real.log (lapse c q)) p| ≤ |p.1|⁻¹ := by
    rw [Model2.partialU_subset hG hs.2.1 hp (hRefLog.differentiableOn (by norm_num) p hp0)]
    have h := GarfEight.garfEight_lapseU c hp0
    rw [Real.rpow_neg_one] at h
    exact h.trans (mul_le_of_le_one_left (inv_nonneg.mpr hu0.le) hc)
  have hΩpos := hs.2.2.2.2.2.1 p hp
  have hΩD := hs.2.2.1.differentiableOn (by norm_num) p hp
  have hsub := partialU_sub (hs.2.1 p hp) (hΩD.log hΩpos.ne')
    ((hRefLog.mono hG).differentiableOn (by norm_num) p hp)
  change partialU G (logLapseError Ω c) p = _ at hsub
  have hsum : partialU G (fun q => Real.log (Ω q)) p =
      partialU G (logLapseError Ω c) p+partialU G (fun q => Real.log (lapse c q)) p := by
    linarith only [hsub]
  have hLog : |partialU G (fun q => Real.log (Ω q)) p| ≤ (1+B)/|p.1| := by
    rw [hsum]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ B*|p.1|⁻¹+|p.1|⁻¹ :=
        add_le_add (hE.trans (mul_le_mul_of_nonneg_left (hW.trans hUinv) hB)) hRefU
      _ = _ := by ring
  have hLogDerivative := GT03.partialU_log (hs.2.1 p hp) hΩD hΩpos.ne'
  have hDeriv : partialU G Ω p = Ω p*partialU G (fun q => Real.log (Ω q)) p := by
    rw [hLogDerivative,← mul_assoc,mul_inv_cancel₀ hΩpos.ne',one_mul]
  refine ⟨hLog,?_⟩
  rw [hDeriv,abs_mul,abs_of_pos hΩpos]
  exact (mul_le_mul hΩ hLog (abs_nonneg _) (hΩpos.le.trans hΩ)).trans_eq (by ring)

end CriticalCollapse.RrChainA
