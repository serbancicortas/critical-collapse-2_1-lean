module

public import CriticalCollapse.Proofs.Rij276.CrudeLapse

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set GarfExact DoubleNull Rij276

/-- R63B-4 K2c (arXiv v1 L.1205, RR-63B-STEPS L210):
the first lapse error with its anomaly bounded at the crude outgoing
scale implies both crude derivative estimates for the physical lapse.
All differentiation is within the actual domain. -/
theorem r63b4_crudeFirstOutgoingLapse {G : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    {c Λ A B H : ℝ} (hs : IsDoubleNullSolution 2 Λ G Ω r φ) (hG0 : G ⊆ D0)
    (hc : c^2 ≤ 1) (hB : 0 ≤ B) {p : ℝ × ℝ} (hp : p ∈ G) (hu : |p.1| ≤ 1) :
    let δ := (1-c^2)*(3+2*c^2)/2
    let X := |p.1|/|p.2|
    Ω p ≤ A*X^(c^2) →
    |partialV G (logLapseError Ω c) p| ≤ B*(|p.1|^δ*Real.sqrt X)+H/|p.2| →
    |partialV G (fun q => Real.log (Ω q)) p| ≤ (1+B+H)/|p.2| ∧
    |partialV G Ω p| ≤ A*(1+B+H)*X^(c^2)/|p.2| := by
  intro δ X hΩ hErr
  have hp0 := hG0 hp
  have hV : 0 < |p.2| := abs_pos.mpr hp0.2.ne
  have hV1 : |p.2| ≤ 1 := by
    have he : |p.2| ≤ |p.1| := by
      rw [abs_of_neg hp0.2,abs_of_neg (hp0.1.trans_lt hp0.2)]
      exact neg_le_neg hp0.1
    exact he.trans hu
  have hδ : 0 ≤ δ := by
    dsimp [δ]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hc) (by positivity)) (by norm_num)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hT : |p.1|^δ*Real.sqrt X ≤ |p.2|⁻¹ := by
    have he : (Real.sqrt X*|p.2|)^2 = |p.1| * |p.2| := by
      rw [mul_pow,Real.sq_sqrt hX]
      dsimp only [X]
      field_simp
    have hprod : |p.1| * |p.2| ≤ 1 := by
      simpa using mul_le_mul hu hV1 hV.le zero_le_one
    have hmul : Real.sqrt X*|p.2| ≤ 1 := by nlinarith only [he,hprod]
    have hroot : Real.sqrt X ≤ |p.2|⁻¹ := by
      simpa only [one_div] using (le_div_iff₀ hV).2 hmul
    exact (mul_le_mul (Real.rpow_le_one (abs_nonneg _) hu hδ) hroot (Real.sqrt_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hErr' : |partialV G (logLapseError Ω c) p| ≤ (B+H)/|p.2| := by
    have he := add_le_add (mul_le_mul_of_nonneg_left hT hB) (le_rfl (a := H/|p.2|))
    calc
      _ ≤ _ := hErr.trans he
      _ = _ := by simp only [div_eq_mul_inv,add_mul]
  have hGarf := garfExact_solution c 2 le_rfl
  have hGLog : ContDiffOn ℝ 2 (fun q => Real.log (lapse c q)) D0 :=
    hGarf.2.2.1.log (fun q hq => (hGarf.2.2.2.2.2.1 q hq).ne')
  have hcAbs : |c| ≤ 1 := by
    rw [← sq_le_sq₀ (abs_nonneg c) zero_le_one,sq_abs,one_pow]
    exact hc
  have hRef : |partialV G (fun q => Real.log (lapse c q)) p| ≤ 1/|p.2| := by
    rw [Model2.partialV_subset hG0 hs.2.1 hp (hGLog.differentiableOn (by norm_num) _ hp0)]
    have hb := (GarfEight.garfEight_sourceBounds c hcAbs hp0).2.2.2.2.2.2.1
    simpa only [Real.rpow_neg_one,one_div] using hb
  have hΩpos := hs.2.2.2.2.2.1 p hp
  have hΩD := hs.2.2.1.differentiableOn (by norm_num) p hp
  have hErrorIdentity := partialV_sub (hs.2.1 p hp) (hΩD.log hΩpos.ne')
    ((hGLog.mono hG0).differentiableOn (by norm_num) p hp)
  have hSum : partialV G (fun q => Real.log (Ω q)) p =
      partialV G (logLapseError Ω c) p+partialV G (fun q => Real.log (lapse c q)) p := by
    change partialV G (logLapseError Ω c) p = _ at hErrorIdentity
    linarith only [hErrorIdentity]
  have hLog : |partialV G (fun q => Real.log (Ω q)) p| ≤ (1+B+H)/|p.2| := by
    rw [hSum]
    calc
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hErr' hRef)
      _ = _ := by ring
  have hDerivative := GT03.partialV_log (hs.2.1 p hp) hΩD hΩpos.ne'
  have he : partialV G Ω p = Ω p*partialV G (fun q => Real.log (Ω q)) p := by
    rw [hDerivative,← mul_assoc,mul_inv_cancel₀ hΩpos.ne',one_mul]
  refine ⟨hLog,?_⟩
  rw [he,abs_mul,abs_of_pos hΩpos]
  refine (mul_le_mul hΩ hLog (abs_nonneg _) (hΩpos.le.trans hΩ)).trans_eq ?_
  ring

end CriticalCollapse.RrChainA
