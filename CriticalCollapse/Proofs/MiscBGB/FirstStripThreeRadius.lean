module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripRadiusSlice

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set Gt36 DoubleNull MeasureTheory intervalIntegral

/-- Graph node IIF-R, analytic assembly (II-F-CLOSE sections 3.2--3.4):
all three sharp radius estimates and the exact own-chart identity on a
closed negative-V slice. The constant is chosen before the fields,
epsilon and slice. The actual multiplier, slice derivatives,
integrability, relative-radius error and both mixed wave bounds are
proved inside the argument. This analytic theorem uses primitive source
rows; a complete graph export must supply them from the entire named
O2-BOOT, RR-63-C and IIF-BG conclusions. -/
theorem iifR_three_estimates_on_source_slices {n : ℕ} (hn : 1 ≤ n)
    {Lambda a beta theta A M L B H Z : ℝ}
    (ha0 : 0 ≤ a + 1) (ha1 : a ≤ 1) (hExponent : 2 ≤ a + 1 + beta)
    (ht : 0 < theta) (ht1 : theta ≤ 1)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hB : 0 ≤ B) (hH : 0 ≤ H) (hZ : 0 ≤ Z) :
    ∃ C > 0, ∀ (D : Set (ℝ × ℝ)) (O r phi Oe re phie : ℝ × ℝ → ℝ)
      (eps u w b : ℝ),
      IsDoubleNullSolution 2 Lambda D O r phi →
      IsDoubleNullSolution 2 Lambda D Oe re phie →
      D ⊆ closure (interior D) →
      0 ≤ eps → eps ≤ 1 → 0 < w → w ≤ b → b ≤ 1 →
      0 < |u| → |u| ≤ 1 →
      (∀ x ∈ Icc w b, (u, -x) ∈ D) →
      (∀ x ∈ Icc w b, eps * (1 + Real.log (1 / |u|) - Real.log x) ≤ L) →
      b ^ (2 * n) ≤ Z * |u| ^ (a + 2) → b ≤ Z * |u| ^ beta →
      1 - Real.log b ≤ H * (1 + Real.log (1 / |u|)) →
      |re (u, -b) - r (u, -b)| ≤ B * eps * |u| ^ (3 : ℝ) →
      |partialU D re (u, -b) - partialU D r (u, -b)| ≤ B * eps * |u| ^ (2 : ℝ) →
      (∀ x ∈ Icc w b,
        |u| / 3 ≤ r (u, -x) ∧ r (u, -x) ≤ |u| ∧
        0 < partialV D r (u, -x) ∧ 0 < partialV D re (u, -x) ∧
        partialV D r (u, -x) ≤ A * (|u| ^ (a + 2) + x ^ (2 * n - 1)) ∧
        O (u, -x) ≤ A * |u| ^ a ∧
        |Real.log (NCData.vEpsFactor n eps (-x) * partialV D re (u, -x)) -
          Real.log (partialV D r (u, -x))| ≤ M * eps * (1 + Real.log (1 / |u|)) ∧
        |Real.log (bondiGamma D Oe re (u, -x) / bondiGamma D O r (u, -x))| ≤
          M * eps * (1 + Real.log (1 / |u|))) →
      let p := (u, -w)
      let delta := fun q => re q - r q
      let g := bondiGamma D O r
      let ge := bondiGamma D Oe re
      let v := partialV D r p
      let ve := NCData.vEpsFactor n eps p.2 * partialV D re p
      |delta p| ≤ C * theta⁻¹ * eps * |u| ^ (a + 2 - theta) ∧
      |NCData.differenceU D re r p| = |partialU D delta p| ∧
      |NCData.differenceU D re r p| ≤ C * theta⁻¹ * eps * |u| ^ (2 - theta) ∧
      |NCData.differenceV D n eps (partialU D re) (partialU D r) p| ≤
        C * theta⁻¹ * eps * |u| ^ (a + 1 - theta) ∧
      NCData.differenceV D n eps (partialU D re) (partialU D r) p =
        (Lambda / 2) * g p * r p * v *
          ((1 + (ge p / g p - 1)) * (1 + delta p / r p) *
            Real.exp (Real.log ve - Real.log v) - 1) := by
  let R := M + 4 * (n : ℝ)
  let K := A * Real.exp (R * L) * R
  let Cr := B + K * (1 + Z) * (1 + H)
  let Br := 3 * Cr
  let Kw := |Lambda| / 2 * A * Real.exp (2 * R * L) * (2 * R + Br)
  let Cu := B + Kw * Z * (1 + H)
  let Co := |Lambda| / 2 * A * Real.exp (2 * M * L) * (2 * M + Br)
  let C := 1 + Cr + Cu + Co
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hCr : 0 ≤ Cr := by dsimp only [Cr]; positivity
  have hBr : 0 ≤ Br := by dsimp only [Br]; positivity
  have hKw : 0 ≤ Kw := by dsimp only [Kw]; positivity
  have hCu : 0 ≤ Cu := by dsimp only [Cu]; positivity
  have hCo : 0 ≤ Co := by dsimp only [Co]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hCrC : Cr ≤ C := by dsimp only [C]; linarith only [hCu, hCo]
  have hCuC : Cu ≤ C := by dsimp only [C]; linarith only [hCr, hCo]
  have hCoC : Co ≤ C := by dsimp only [C]; linarith only [hCr, hCu]
  refine ⟨C, hC, ?_⟩
  intro D O r phi Oe re phie eps u w b hs hse hi he he1 hw hwb hb hu hu1
    hDomain hScale hWidth hWidth2 hLog hData hDataU hRows p delta g ge v ve
  let ell := 1 + Real.log (1 / |u|)
  have hell : 1 ≤ ell := by
    have hh := Real.log_nonneg ((one_le_div hu).2 hu1)
    dsimp only [ell]
    linarith only [hh]
  have hell0 : 0 ≤ ell := by linarith only [hell]
  have hr1 : ContDiffOn ℝ 1 r D := hs.2.2.2.1.of_le (by norm_num)
  have hre1 : ContDiffOn ℝ 1 re D := hse.2.2.2.1.of_le (by norm_num)
  have hrad := iifR_radius_on_source_slice hn hs.2.1 hr1 hre1 he he1 hw hb hu hu1
    ha0 ha1 ht ht1 hA hM hB hH hZ hDomain hScale hWidth hLog hData
    (fun x hx => let hh := hRows x hx; ⟨hh.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2.2.1⟩)
  have hRge : M ≤ R := le_add_of_nonneg_right (by positivity)
  have hCommon (x : ℝ) (hx : x ∈ Icc w b) :
      |partialV D (partialU D re) (u, -x) - partialV D (partialU D r) (u, -x)| ≤
        Kw * eps * |u| ^ (a + 1) * (ell - Real.log x) := by
    have hx0 : 0 < x := hw.trans_le hx.1
    have hxlog : Real.log x ≤ 0 := Real.log_nonpos hx0.le (hx.2.trans hb)
    have hT : ell ≤ ell - Real.log x := by linarith only [hxlog]
    obtain ⟨hlow, hupper, hv, hve, hrv, hO, hOwn, hGamma⟩ := hRows x hx
    obtain ⟨hmu, hmulog⟩ := iifR_vEpsFactor_log hn he he1 (neg_neg_of_pos hx0)
      (by simpa only [abs_neg, abs_of_pos hx0] using hx.2.trans hb)
    simp only [abs_neg, abs_of_pos hx0] at hmulog
    have hChart : |Real.log (NCData.vEpsFactor n eps (-x))| ≤
        (4 * (n : ℝ)) * eps * (ell - Real.log x) :=
      hmulog.trans (mul_le_mul_of_nonneg_left (by linarith only [hell]) (by positivity))
    have hcommon := iifR_common_radial_log hve hmu hM he hT hOwn hChart
    have hGammaT : |Real.log (bondiGamma D Oe re (u, -x) / bondiGamma D O r (u, -x))| ≤
        R * eps * (ell - Real.log x) := by
      apply hGamma.trans
      change M * eps * ell ≤ R * eps * (ell - Real.log x)
      exact mul_le_mul (mul_le_mul_of_nonneg_right hRge he) hT hell0 (by positivity)
    have hRadius : |(re (u, -x) - r (u, -x)) / r (u, -x)| ≤
        Br * eps * (ell - Real.log x) :=
      (hrad x hx).2.2.1.trans (mul_le_mul_of_nonneg_left hT (by positivity))
    have hh := iifR_common_wave_log hs hse (hDomain x hx) (hi (hDomain x hx))
      ((by positivity : 0 < |u| / 3).trans_le hlow) hv hve hu hR hA
      (hScale x hx) hGammaT hcommon hRadius hupper hO
    change |partialV D (partialU D re) (u, -x) - partialV D (partialU D r) (u, -x)| ≤
      Kw * eps * (ell - Real.log x) * |u| ^ (a + 1) at hh
    convert hh using 1 <;> ring
  have hru : ContDiffOn ℝ 1 (partialU D r) D :=
    Calc.contDiffOn_partialU hs.2.1 (hs.2.2.2.1.of_le (by norm_num))
  have hreu : ContDiffOn ℝ 1 (partialU D re) D :=
    Calc.contDiffOn_partialU hse.2.1 (hse.2.2.2.1.of_le (by norm_num))
  have hreg := reflected_chart_slice_REG hwb hs.2.1 hDomain (hreu.sub hru)
  have hboundU : ∀ x ∈ Icc w b,
      |-partialV D (fun q => partialU D re q - partialU D r q) (u, -x)| ≤
        Kw * eps * |u| ^ (a + 1) * (1 + Real.log (1 / |u|) - Real.log x) := by
    intro x hx
    rw [abs_neg, partialV_sub (hs.2.1 _ (hDomain x hx))
      (hreu.differentiableOn one_ne_zero _ (hDomain x hx))
      (hru.differentiableOn one_ne_zero _ (hDomain x hx))]
    exact hCommon x hx
  have hU := iifR_uRadius_from_weighted_derivative hw hwb hb hu hu1 hExponent ht ht1 he
    hB hKw hH hZ hWidth2 hLog hreg.1 hreg.2.1 hreg.2.2 hDataU hboundU
  have hp : p ∈ D := hDomain w ⟨le_rfl, hwb⟩
  obtain ⟨hlow, hupper, hv, hve, hrv, hO, hOwn, hGamma⟩ := hRows w ⟨le_rfl, hwb⟩
  have hmu := (iifR_vEpsFactor_log hn he he1 (neg_neg_of_pos hw)
    (by simpa only [abs_neg, abs_of_pos hw] using hwb.trans hb)).1
  have hwlog := Real.log_nonpos hw.le (hwb.trans hb)
  have hscale0 : eps * ell ≤ L :=
    (mul_le_mul_of_nonneg_left (by linarith only [hwlog] : ell ≤ ell - Real.log w) he).trans
      (hScale w ⟨le_rfl, hwb⟩)
  have hOwnWave := iifR_own_wave_log hs hse hp (hi hp)
    ((by positivity : 0 < |u| / 3).trans_le hlow) hv hve hmu hu hM hA hscale0 hGamma hOwn
    (hrad w ⟨le_rfl, hwb⟩).2.2.1 hupper hO
  have hLogPower : ell ≤ theta⁻¹ * |u| ^ (-theta) := by
    have hh := Rrx294.rrP_one_add_log_le (one_div_pos.mpr hu) ht ht1
    simpa only [ell, one_div, Real.inv_rpow hu.le, Real.rpow_neg hu.le] using hh
  have hOwnPower : |NCData.differenceV D n eps (partialU D re) (partialU D r) p| ≤
      Co * theta⁻¹ * eps * |u| ^ (a + 1 - theta) := by
    change |NCData.vEpsFactor n eps (-w) * partialV D (partialU D re) (u, -w) -
      partialV D (partialU D r) (u, -w)| ≤ _
    calc
      _ ≤ Co * eps * ell * |u| ^ (a + 1) := hOwnWave.2
      _ ≤ Co * eps * (theta⁻¹ * |u| ^ (-theta)) * |u| ^ (a + 1) := by gcongr
      _ = _ := by
        have hpow : |u| ^ (-theta) * |u| ^ (a + 1) = |u| ^ (a + 1 - theta) := by
          rw [← Real.rpow_add hu]
          congr 1
          ring
        calc
          _ = Co * theta⁻¹ * eps * (|u| ^ (-theta) * |u| ^ (a + 1)) := by ring
          _ = _ := by rw [hpow]
  refine ⟨(hrad w ⟨le_rfl, hwb⟩).2.2.2.trans ?_, ?_, hU.trans ?_, hOwnPower.trans ?_, hOwnWave.1⟩
  · change Cr * theta⁻¹ * eps * |u| ^ (a + 2 - theta) ≤ _
    gcongr
  · unfold NCData.differenceU
    rw [partialU_sub (hs.2.1 p hp) (hre1.differentiableOn one_ne_zero p hp)
      (hr1.differentiableOn one_ne_zero p hp)]
  · change Cu * theta⁻¹ * eps * |u| ^ (2 - theta) ≤ _
    gcongr
  · gcongr

end CriticalCollapse.MiscBGB
