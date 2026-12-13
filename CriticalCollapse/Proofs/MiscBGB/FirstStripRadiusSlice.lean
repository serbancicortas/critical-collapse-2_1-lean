module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripLogRadius
public import CriticalCollapse.Proofs.MiscBGB.FirstStripCommonWave
public import CriticalCollapse.Proofs.MiscBGB.FirstStripMultiplier
public import CriticalCollapse.Proofs.MiscBGB.ReflectedSlice

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set Gt36 DoubleNull MeasureTheory intervalIntegral

/-- Graph node IIF-R, full radius integration on a source slice
(II-F-CLOSE section 3.2): the actual NCData chart multiplier, the
own-chart logarithmic radial row, S1 radial data and curve data imply
both the logarithmic and power-loss radius bounds. Frozen partials
supply slice calculus internally; no common-chart derivative bound,
relative-radius bound or integrability is assumed. This is an analytic
helper; its primitive rows still need full graph-predecessor adapters. -/
theorem iifR_radius_on_source_slice {n : ℕ} (hn : 1 ≤ n)
    {D : Set (ℝ × ℝ)} {r re : ℝ × ℝ → ℝ}
    {eps u w b a theta A M L B H Z : ℝ}
    (hD : UniqueDiffOn ℝ D)
    (hr : ContDiffOn ℝ 1 r D) (hre : ContDiffOn ℝ 1 re D)
    (he : 0 ≤ eps) (he1 : eps ≤ 1)
    (hw : 0 < w) (hb : b ≤ 1)
    (hu : 0 < |u|) (hu1 : |u| ≤ 1)
    (ha0 : 0 ≤ a + 1) (ha1 : a ≤ 1)
    (ht : 0 < theta) (ht1 : theta ≤ 1)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hB : 0 ≤ B) (hH : 0 ≤ H) (hZ : 0 ≤ Z)
    (hDomain : ∀ x ∈ Icc w b, (u, -x) ∈ D)
    (hScale : ∀ x ∈ Icc w b, eps * (1 + Real.log (1 / |u|) - Real.log x) ≤ L)
    (hWidth : b ^ (2 * n) ≤ Z * |u| ^ (a + 2))
    (hLog : 1 - Real.log b ≤ H * (1 + Real.log (1 / |u|)))
    (hData : |re (u, -b) - r (u, -b)| ≤ B * eps * |u| ^ (3 : ℝ))
    (hRows : ∀ x ∈ Icc w b,
      |u| / 3 ≤ r (u, -x) ∧
      0 < partialV D r (u, -x) ∧ 0 < partialV D re (u, -x) ∧
      partialV D r (u, -x) ≤ A * (|u| ^ (a + 2) + x ^ (2 * n - 1)) ∧
      |Real.log (NCData.vEpsFactor n eps (-x) * partialV D re (u, -x)) -
        Real.log (partialV D r (u, -x))| ≤ M * eps * (1 + Real.log (1 / |u|))) :
    let R := M + 4 * (n : ℝ)
    let K := A * Real.exp (R * L) * R
    let C := B + K * (1 + Z) * (1 + H)
    ∀ t ∈ Icc w b,
      |re (u, -t) - r (u, -t)| ≤ C * eps * (1 + Real.log (1 / |u|)) * |u| ^ (a + 2) ∧
      |(re (u, -t) - r (u, -t)) / r (u, -t)| ≤
        (3 * C) * eps * (1 + Real.log (1 / |u|)) * |u| ^ (a + 1) ∧
      |(re (u, -t) - r (u, -t)) / r (u, -t)| ≤
        (3 * C) * eps * (1 + Real.log (1 / |u|)) ∧
      |re (u, -t) - r (u, -t)| ≤ C * theta⁻¹ * eps * |u| ^ (a + 2 - theta) := by
  intro R K C
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let ell := 1 + Real.log (1 / |u|)
  have hell : 1 ≤ ell := by
    have hh := Real.log_nonneg ((one_le_div hu).2 hu1)
    dsimp only [ell]
    linarith only [hh]
  have hf : ContDiffOn ℝ 1 (fun p => re p - r p) D := hre.sub hr
  have hderiv (x : ℝ) (hx : x ∈ Icc w b) :
      partialV D (fun p => re p - r p) (u, -x) =
        partialV D re (u, -x) - partialV D r (u, -x) :=
    partialV_sub (hD _ (hDomain x hx))
      (hre.differentiableOn one_ne_zero _ (hDomain x hx))
      (hr.differentiableOn one_ne_zero _ (hDomain x hx))
  have hbound : ∀ x ∈ Icc w b,
      |-partialV D (fun p => re p - r p) (u, -x)| ≤
        K * eps * ((|u| ^ (a + 2) + x ^ (2 * n - 1)) * (ell - Real.log x)) := by
    intro x hx
    have hx0 : 0 < x := hw.trans_le hx.1
    have hx1 : x ≤ 1 := hx.2.trans hb
    have hxlog : Real.log x ≤ 0 := Real.log_nonpos hx0.le hx1
    have hT : ell ≤ ell - Real.log x := by linarith only [hxlog]
    have hT0 : 0 ≤ ell - Real.log x := by linarith only [hell, hxlog]
    obtain ⟨hlower, hv, hve, hrv, hOwn⟩ := hRows x hx
    obtain ⟨hmu, hmulog⟩ := iifR_vEpsFactor_log hn he he1 (neg_neg_of_pos hx0)
      (by simpa only [abs_neg, abs_of_pos hx0] using hx1)
    simp only [abs_neg, abs_of_pos hx0] at hmulog
    have hChart : |Real.log (NCData.vEpsFactor n eps (-x))| ≤
        (4 * (n : ℝ)) * eps * (ell - Real.log x) :=
      hmulog.trans (mul_le_mul_of_nonneg_left (by linarith only [hell]) (by positivity))
    have hcommon := iifR_common_radial_log hve hmu hM he hT hOwn hChart
    have hh := iifR_radial_difference_log hv hve hR he hT0 (hScale x hx) hcommon hrv
    rw [abs_neg, hderiv x hx]
    exact hh
  intro t htI
  have ht0 : 0 < t := hw.trans_le htI.1
  have hsub : Icc t b ⊆ Icc w b := fun x hx => ⟨htI.1.trans hx.1, hx.2⟩
  have hreg := reflected_chart_slice_REG htI.2 hD (fun x hx => hDomain x (hsub hx)) hf
  have hbound' := fun x hx => hbound x (hsub hx)
  have hlog := iifR_radius_log_from_weighted_derivative hn ht0 htI.2 hb hu hu1 ha1 he
    hB hK hZ hWidth hLog hreg.1 hreg.2.1 hreg.2.2 hData hbound'
  have hrel := iifR_relativeRadius_log_from_weighted_derivative hn ht0 htI.2 hb hu hu1 ha0 ha1 he
    hB hK hH hZ (hRows t htI).1 hWidth hLog hreg.1 hreg.2.1 hreg.2.2 hData hbound'
  have hpower := iifR_radius_from_weighted_derivative hn ht0 htI.2 hb hu hu1 ha1 ht ht1 he
    hB hK hH hZ hWidth hLog hreg.1 hreg.2.1 hreg.2.2 hData hbound'
  exact ⟨hlog, hrel.1, hrel.2, hpower⟩

end CriticalCollapse.MiscBGB
