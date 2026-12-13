module

public import CriticalCollapse.Proofs.Ria279.C3LapseSourceIdentityFive
public import CriticalCollapse.Proofs.Ria279.C3LapseBackgroundFive
public import CriticalCollapse.Proofs.Ria279.C3LapsePointwiseFive

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact Ria279 Rij276

/-- R63B-4 K6c (RR-63B-STEPS L228), the wave-order third lapse
forcing bound. The scalar difference jets and the crude physical
second lapse bound control the six products in the differentiated equation. -/
theorem r63b4_thirdLapseForcingPointwise {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    {Λ c A B C : ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hφ : ContDiffOn ℝ 3 φ D) (hD : D ⊆ D0)
    (hClose : D ⊆ closure (interior D)) (hc : 1/2 ≤ c^2) (hc₁ : |c| ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    {p : ℝ × ℝ} (hp : p ∈ D) (hr : 0 ≤ r p) (hrU : r p ≤ |p.1|) :
    let U := |p.1|
    let V := |p.2|
    let X := (U/V)^(c^2)
    let f := fun q => φ q-phi c q
    let S := (U*V)^(-(1:ℝ)/2)
    U^2*X ≤ 1 →
    |partialV D f p| ≤ A*r p^2*X*S →
    |partialU D (partialV D f) p| ≤ A*r p*X*S →
    |partialU D f p| ≤ A*r p*X*S*V →
    |partialV D (partialV D f) p| ≤ B*r p*X/V →
    |partialU D (partialV D (partialV D f)) p| ≤ B*X/V →
    |partialV D (partialV D (partialV D f)) p| ≤ C*X*U/V^2 →
    |partialV D (partialV D Ω) p| ≤ A*X/V^2 →
    |partialV D (partialV D (partialU D (partialV D (logLapseError Ω c)))) p| ≤
      (B*(1+A)+A+2*A*(1+B)+2*B+A*(1+C)+C+(|Λ|/2)*A)*X/V^2 := by
  intro U V X f S hsmall hfv hfuv hfu hfvv hfuvv hfvvv hΩ
  have hp0 := hD hp
  have hU : 0 < U := abs_pos.mpr (hp0.1.trans_lt hp0.2).ne
  have hV : 0 < V := abs_pos.mpr hp0.2.ne
  have hVU : V ≤ U := by
    dsimp only [U,V]
    rw [abs_of_neg hp0.2,abs_of_neg (hp0.1.trans_lt hp0.2)]
    exact neg_le_neg hp0.1
  have hX : 0 ≤ X := Real.rpow_nonneg (by positivity) _
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hSS : U*V*S^2 = 1 := by
    dsimp only [S]
    rw [← Real.rpow_two,← Real.rpow_mul (mul_nonneg hU.le hV.le)]
    norm_num
    rw [Real.rpow_neg_one]
    exact mul_inv_cancel₀ (mul_pos hU hV).ne'
  have hUS : 1 ≤ U*S := by
    have hh := mul_le_mul_of_nonneg_right hVU (show 0 ≤ U*S^2 by positivity)
    have hsquare : (1:ℝ)^2 ≤ (U*S)^2 := by nlinarith only [hh,hSS]
    exact (sq_le_sq₀ zero_le_one (mul_nonneg hU.le hS)).mp hsquare
  have hXS : X*U ≤ S := by
    have ht : X*U ≤ 1/U := (le_div_iff₀ hU).2 (by linarith only [hsmall])
    exact ht.trans ((div_le_iff₀ hU).2 (by linarith only [hUS]))
  have hSmallR := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hrU 2) hX).trans hsmall
  have hRXS := (mul_le_mul_of_nonneg_left hrU hX).trans hXS
  have hg : ContDiffOn ℝ 3 (phi c) D :=
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 3 (phi c) D0)).mono hD
  have hBg₁ : |partialV D (phi c) p| ≤ S := by
    rw [Model2.partialV_subset hD hs.2.1 hp
      ((garfExact_smooth c).2.differentiableOn (by norm_num) p hp0)]
    simpa only [S,U,V,abs_mul] using (GarfEight.garfEight_sourceBounds c hc₁ hp0).2.1
  have bw := c2phiMain_backgroundWeights (d := c^2) hV hVU hc
  have hBg₂ : |partialV D (partialV D (phi c)) p| ≤ S/V := by
    rw [ribLapse2_second_restrict hD hs.2.1 (garfExact_solution c 2 le_rfl).2.1
      ((garfExact_smooth c).2.of_le (by norm_num)) hp,← bw.2.2.2]
    exact (GarfEight.garfEight_sourceBounds c hc₁ hp0).2.2.2.1
  have hdiff₁ : partialV D f p = partialV D φ p-partialV D (phi c) p :=
    partialV_sub (hs.2.1 p hp) (hφ.differentiableOn (by norm_num) p hp)
      (hg.differentiableOn (by norm_num) p hp)
  have hdiff₂ : partialV D (partialV D f) p =
      partialV D (partialV D φ) p-partialV D (partialV D (phi c)) p :=
    ribLapse2_second_sub hs.2.1 (hφ.of_le (by norm_num)) (hg.of_le (by norm_num)) hp
  have hdiff₃ : partialV D (partialV D (partialV D f)) p =
      partialV D (partialV D (partialV D φ)) p-partialV D (partialV D (partialV D (phi c))) p :=
    ribC3lapse_third_sub hs.2.1 hφ hg hp
  have hBg := ribC3lapse_backgroundJets hs.2.1 hD hClose hc₁ hp
  have hSum {x y δ H P : ℝ} (he : δ = x-y) (hδ : |δ| ≤ H) (hy : |y| ≤ P) :
      |x| ≤ H+P := by
    simpa only [he,sub_add_cancel] using (abs_add_le δ y).trans (add_le_add hδ hy)
  have hFull₁ : |partialV D φ p| ≤ (1+A)*S := by
    have hδ : |partialV D f p| ≤ A*S := hfv.trans (by
      calc
        _ = (A*S)*(r p^2*X) := by ring
        _ ≤ A*S*1 := mul_le_mul_of_nonneg_left hSmallR (mul_nonneg hA hS)
        _ = _ := mul_one _)
    exact (hSum hdiff₁ hδ hBg₁).trans_eq (by ring)
  have hFull₂ : |partialV D (partialV D φ) p| ≤ (1+B)*S/V := by
    have hδ : |partialV D (partialV D f) p| ≤ B*S/V := hfvv.trans (by
      rw [mul_comm (B*r p) X,show X*(B*r p) = B*(X*r p) by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRXS hB) hV.le)
    exact (hSum hdiff₂ hδ hBg₂).trans_eq (by ring)
  have hFull₃ : |partialV D (partialV D (partialV D φ)) p| ≤ (1+C)*S/V^2 := by
    have hδ : |partialV D (partialV D (partialV D f)) p| ≤ C*S/V^2 := hfvvv.trans (by
      rw [mul_assoc C X]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hXS hC) (sq_nonneg V))
    exact (hSum hdiff₃ hδ hBg.2.2.2).trans_eq (by ring)
  exact ribC3lapse_pointwise hr hU hV hrU hX hS bw.1 hSS hA
    (by positivity) (by positivity) (by positivity) hB hB hC hA
    hfuvv hFull₁ hBg.2.2.1 hfv hfuv hFull₂ hBg.2.1 hfvv hfu hFull₃ hBg.1 hfvvv hΩ
    (ribC3lapse_waveSecond_source hs hD hφ hClose hp)

end CriticalCollapse.RrChainA
