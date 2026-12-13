module

public import CriticalCollapse.Proofs.Ria279.C3LapseB24SourceFive

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull GarfExact Ria279 Rij276

/-- R63B-4 K6c (RR-63B-STEPS §5.2). The twice-commuted lapse
wave source on a closed domain has its uniform bulk weight. The
physical second lapse derivative enters only with its crude bound. -/
theorem r63b4_thirdLapseBulk {D : Set (ℝ × ℝ)} {Λ c A B P : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hD : D ⊆ D0) (hcl : ∀ q ∈ D, q ∈ closure (interior D))
    {p : ℝ × ℝ} (hp : p ∈ D) (hc : 1/2 ≤ c^2) (hc₁ : c^2 ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hP : 0 ≤ P) (hR : 0 ≤ r p) (hRU : r p ≤ |p.1|) :
    let U := |p.1|
    let V := |p.2|
    let X := (U/V)^(c^2)
    let Z := U^(c^2-1/2)*V^(-c^2-1/2)
    let f := fun q => φ q-phi c q
    U^2*X ≤ 1 → (r p)^2*X ≤ 1 → r p*U*Z*V ≤ 1 →
    |partialU D f p| ≤ A*r p*Z*V →
    |partialV D f p| ≤ A*(r p)^2*Z →
    |partialU D (partialV D f) p| ≤ A*r p*Z →
    |partialV D (partialV D f) p| ≤ B*r p*X/V →
    |partialU D (partialV D (partialV D f)) p| ≤ B*X/V →
    |partialV D (partialV D (partialV D f)) p| ≤ B*X*U/V^2 →
    |partialV D (partialV D Ω) p| ≤ P*X/V^2 →
    |partialV D (partialV D (partialU D (partialV D (logLapseError Ω c)))) p| ≤
      (B*(1+A)+A+2*A*(1+B)+2*B+A*(1+B)+B+(|Λ|/2)*P)*U^(c^2)*V^(-c^2-2) := by
  intro U V X Z f hSmall hSmall₁ hSmall₂ hfU hfV hfUV hfVV hfUVV hfVVV hΩVV
  have hp₀ := hD hp
  have hU : 0 < U := abs_pos.mpr (hp₀.1.trans_lt hp₀.2).ne
  have hV : 0 < V := abs_pos.mpr hp₀.2.ne
  have hVU : V ≤ U := by
    dsimp only [U,V]
    rw [abs_of_neg hp₀.2,abs_of_neg (hp₀.1.trans_lt hp₀.2)]
    exact neg_le_neg hp₀.1
  let W := (U*V)^(-(1:ℝ)/2)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hZ : Z = X*W := c2phiL_scalar_weight hU hV
  have hSq : U*V*W^2 = 1 := by
    dsimp only [W]
    rw [← Real.rpow_two,← Real.rpow_mul (mul_nonneg hU.le hV.le)]
    norm_num
    rw [Real.rpow_neg_one]
    exact mul_inv_cancel₀ (mul_pos hU hV).ne'
  have hBG := c2phiMain_backgroundWeights (d := c^2) hV hVU hc
  have hUW : 1 ≤ U*W := by
    have hE : (U*W)^2 = U/V := by
      apply (eq_div_iff hV.ne').2
      linear_combination U*hSq
    nlinarith only [hE,(one_le_div hV).2 hVU,mul_nonneg hU.le hW]
  have hUX : X*U ≤ W := by
    have h₁ := (le_div_iff₀ hU).2 (show X*U*U ≤ 1 by nlinarith only [hSmall])
    exact h₁.trans ((div_le_iff₀ hU).2 (by simpa only [mul_comm] using hUW))
  have hRX := mul_le_mul_of_nonneg_left hRU hX
  have hScale : r p*X ≤ W := by linarith only [hRX,hUX]
  have hce : |c| ≤ 1 := by rwa [← sq_le_sq₀ (abs_nonneg c) zero_le_one,sq_abs,one_pow]
  have bg := ribC3lapse_backgroundJets hs.2.1 hD hcl hce hp
  have hRef := garfExact_solution c 2 le_rfl
  have hg2 : ContDiffOn ℝ 2 (phi c) D0 := (garfExact_smooth c).2.of_le (by norm_num)
  have hSubV : EqOn (partialV D (phi c)) (partialV D0 (phi c)) D := fun q hq =>
    Model2.partialV_subset hD hs.2.1 hq (hg2.differentiableOn (by norm_num) q (hD hq))
  have hSubVV : partialV D (partialV D (phi c)) p = partialV D0 (partialV D0 (phi c)) p := by
    rw [partialV_congr hSubV hp]
    exact Model2.partialV_subset hD hs.2.1 hp
      (differentiableWithinAt_partialV hg2 hRef.2.1 hp₀)
  have hGarf := GarfEight.garfEight_sourceBounds c hce hp₀
  have hgv : |partialV D (phi c) p| ≤ W := by
    rw [hSubV hp]
    simpa only [abs_mul] using hGarf.2.1
  have hgvv : |partialV D (partialV D (phi c)) p| ≤ W/V := by
    rw [hSubVV,← hBG.2.2.2]
    exact hGarf.2.2.2.1
  have hφ := hs.2.2.2.2.1
  have hg : ContDiffOn ℝ 3 (phi c) D := ((garfExact_smooth c).2.of_le (by norm_num)).mono hD
  have e₁ := partialV_sub (hs.2.1 p hp) (hφ.differentiableOn (by norm_num) p hp)
    (hg.differentiableOn (by norm_num) p hp)
  have e₂ := ribLapse2_second_sub hs.2.1 (hφ.of_le (by norm_num)) (hg.of_le (by norm_num)) hp
  have e₃ := ribC3lapse_third_sub hs.2.1 hφ hg hp
  change partialV D f p = _ at e₁
  change partialV D (partialV D f) p = _ at e₂
  change partialV D (partialV D (partialV D f)) p = _ at e₃
  have hfV' : |partialV D f p| ≤ A*(r p)^2*X*W := hfV.trans_eq (by rw [hZ]; ring)
  have hφV : |partialV D φ p| ≤ (1+A)*W := by
    have hφeq : partialV D φ p = partialV D f p+partialV D (phi c) p := by linarith only [e₁]
    rw [hφeq]
    have h := (abs_add_le _ _).trans (add_le_add hfV' hgv)
    nlinarith only [h,mul_le_mul_of_nonneg_right hSmall₁ (show 0 ≤ A*W by positivity)]
  have hφVV : |partialV D (partialV D φ) p| ≤ (1+B)*W/V := by
    have hEq : partialV D (partialV D φ) p =
        partialV D (partialV D f) p+partialV D (partialV D (phi c)) p := by linarith only [e₂]
    rw [hEq]
    calc
      _ ≤ B*r p*X/V+W/V := (abs_add_le _ _).trans (add_le_add hfVV hgvv)
      _ ≤ B*W/V+W/V := add_le_add
        (div_le_div_of_nonneg_right (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hScale hB) hV.le) le_rfl
      _ = _ := by ring
  have hφVVV : |partialV D (partialV D (partialV D φ)) p| ≤ (1+B)*W/V^2 := by
    have hEq : partialV D (partialV D (partialV D φ)) p =
        partialV D (partialV D (partialV D f)) p + partialV D (partialV D (partialV D (phi c))) p :=
      by linarith only [e₃]
    rw [hEq]
    calc
      _ ≤ B*X*U/V^2+W/V^2 := (abs_add_le _ _).trans (add_le_add hfVVV bg.2.2.2)
      _ ≤ B*W/V^2+W/V^2 := add_le_add
        (div_le_div_of_nonneg_right (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hUX hB) (sq_nonneg V)) le_rfl
      _ = _ := by ring
  have h := ribC3lapse_pointwise hR hU hV hRU hX hW hBG.1 hSq hA
    (by positivity : 0 ≤ 1+A) (by positivity : 0 ≤ 1+B) (by positivity : 0 ≤ 1+B)
    hB hB hB hP hfUVV hφV bg.2.2.1 hfV'
    (hfUV.trans_eq (by rw [hZ]; ring)) hφVV bg.2.1 hfVV
    (hfU.trans_eq (by rw [hZ]; ring)) hφVVV bg.1 hfVVV hΩVV
    (ribC3lapse_waveSecond_source (LocRi191.gtContU_solution_two hs) hD hφ hcl hp)
  refine h.trans_eq ?_
  rw [mul_div_assoc,ribC3lapse_weight hU hV,← mul_assoc]

end CriticalCollapse.Prio7
