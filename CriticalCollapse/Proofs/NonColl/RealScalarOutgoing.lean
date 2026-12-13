module

public import CriticalCollapse.Proofs.NonColl.RealScalarCurve
public import CriticalCollapse.Proofs.Phia285.SourceTraces

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory Phia285 Mixed204 RiiX2

/-- The real outgoing scalar integrating factor (source L.1457–1458). -/
private theorem realScalarExpFactor {c Λ : ℝ} (hq : 0 < c ^ 2) (hq1 : c ^ 2 < 1) (hΛ : Λ < 0) :
    ∃ C > 0, ∀ uIn : ℝ,
      ∀ p ∈ regionII c Λ uIn, ∃ e : ℝ, |e| ≤ C * |p.1| ^ (2 - alphaC c) ∧
        Real.exp (∫ u' in uCurve c Λ p.2..p.1, |Λ| / 4 * |u'| * gammaA c Λ (u', p.2)) =
          1 / (2 * dvRA c Λ p) * (1 + e) := by
  let q := c ^ 2
  have hβ : 0 < 2 - regionAlpha q := sub_pos.mpr (regionAlpha_lt_two hq hq1)
  refine ⟨1 / (q + 2) + 3 / (2 - regionAlpha q), by
    have : 0 < q + 2 := by linarith
    positivity, ?_⟩
  intro uIn p hp
  obtain ⟨u, v⟩ := p
  have hc0 : 0 < c ^ 2 := hq
  have hv : v < 0 := hp.2.2.2
  have hu : u ≤ curveU |Λ| (c ^ 2) v := ((CompRem183.mem_regionII_iff hΛ hc0 hv).1 hp).2
  obtain ⟨e, he, hexp⟩ := expFactor_slice hΛ hc0 hq1 hv hu
  refine ⟨e, ?_, ?_⟩
  · exact he
  · have hfun : (fun u' => |Λ| / 4 * |u'| * gammaA c Λ (u', v)) =
        fun u' => |Λ| / 4 * |u'| * Rii153.gammaA |Λ| (c ^ 2) (u', v) := by
      funext u'; rw [gammaA_eq_rii hΛ.ne hc0 hv]
    simp only [dvRA]
    rw [hfun, uCurve_eq_curveU hΛ.ne hc0 hv]
    exact hexp

/-- Graph node L94-AUDIT (L1294-CLOSE §2, source L.1459–1461):
the outgoing derivative of the frozen approximate scalar has its source
leading term for either sign of the real parameter. The constants follow
the fixed curve-data constant A and precede the caller's traces. -/
theorem l94Audit_realScalarOutgoing {c Λ : ℝ} (hq : 3 / 4 ≤ c ^ 2)
    (hq1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
    ∀ θC φC : ℝ → ℝ,
      ContDiffOn ℝ 1 θC (Ico (vCurve c Λ uIn) 0) →
      ContDiffOn ℝ 1 φC (Ico uIn 0) →
      ∀ rC vrC fC : ℝ → ℝ,
      (∀ q ∈ curveC c Λ uIn,
        θC q.2 = Real.sqrt (rC q.2) * fC q.2 / vrC q.2 ∧
        |fC q.2 - c / (|q.2| + Real.sqrt (q.1 * q.2))| ≤ A * |q.1| ^ (1 - alphaC c) ∧
        |rC q.2 - (q.2 - q.1) / 2| ≤ A * |q.1| ^ 3 ∧
        |vrC q.2 - 1 / 2| ≤ A * |q.1| ^ (2 - alphaC c)) →
      let R := regionII c Λ uIn
      ∀ p ∈ R, ∃ e : ℝ,
        |e| ≤ C * |p.1| ^ (2 - alphaC c) ∧
        partialV R (phiA c Λ θC φC) p = c / Real.sqrt (p.1 * p.2) * (1 + e) := by
  have hc : c ≠ 0 := by
    intro h0
    norm_num [h0] at hq
  have hq0 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  let β := 2 - alphaC c
  have hβ : 0 < β := by dsimp [β, alphaC]; nlinarith only [hq, hq1, mul_pos (sub_pos.mpr hq1) (show 0 < c ^ 2 + 2 by positivity)]
  let K := Riid288.curveK c Λ
  have hK : 0 < K := Riid288.curveK_pos c hΛ
  let R₀ := K + 2 * A
  let F := Real.sqrt K + A * Real.sqrt K / |c|
  let B := R₀ + F + R₀ * F
  let L := B + 4 * A + B * (4 * A)
  have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity
  have hF : 0 < F := by dsimp [F]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨E, hE, hfactor⟩ := realScalarExpFactor hq0 hq1 hΛ
  let C := L + E + L * E
  have hC : 0 < C := by dsimp [C]; positivity
  let U := min 1 ((1 / (4 * (R₀ + 1))) ^ (1 / β))
  have hU : 0 < U := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨U, hU, C, hC, ?_⟩
  intro uIn huIn θC φC hθ hφ rC vrC fC hdata R p hp
  have hder := (l94Audit_realScalarRegularity hc hq1 hΛ huIn.2 θC φC hθ hφ).2
  let s := uCurve c Λ p.2
  have hv : p.2 < 0 := hp.2.2.2
  have hs : s < 0 := by
    dsimp [s]
    rw [Mixed204.uCurve_eq_curveU hΛ.ne hq0 hv]
    exact RiiX2.curveU_neg (abs_pos.mpr hΛ.ne) hv
  have hus : p.1 ≤ s := by
    have hh := ((CompRem183.mem_regionII_iff hΛ hq0 hv).1 hp).2
    simpa [s, Mixed204.uCurve_eq_curveU hΛ.ne hq0 hv] using hh
  have hsU : |s| ≤ U := by rw [abs_of_neg hs]; linarith only [hp.1, huIn.1, hus]
  have hs1 : |s| ≤ 1 := hsU.trans (min_le_left _ _)
  have hspos : 0 < |s| := abs_pos.mpr hs.ne
  have hpU : |p.1| ≤ U := by rw [abs_of_neg hp.2.1]; linarith only [huIn.1, hp.1]
  have hp1 : |p.1| ≤ 1 := hpU.trans (min_le_left _ _)
  have hsw : |s| ^ β ≤ |p.1| ^ β := by
    exact Real.rpow_le_rpow (abs_nonneg _) (by rw [abs_of_neg hs, abs_of_neg hp.2.1]; linarith only [hus]) hβ.le
  have hw1 : |p.1| ^ β ≤ 1 := Real.rpow_le_one (abs_nonneg _) hp1 hβ.le
  have hswsmall : |s| ^ β ≤ 1 / (4 * (R₀ + 1)) := by
    calc
      |s| ^ β ≤ ((1 / (4 * (R₀ + 1))) ^ (1 / β)) ^ β :=
        Real.rpow_le_rpow (abs_nonneg _) (hsU.trans (min_le_right _ _)) hβ.le
      _ = _ := by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one]
  have hsmall : 2 * A * |s| ^ β ≤ 1 / 2 := by
    have hx := (le_div_iff₀ (by positivity : 0 < 4 * (R₀ + 1))).1 hswsmall
    have hw := Real.rpow_nonneg (abs_nonneg s) β
    dsimp [R₀] at hx
    nlinarith only [hx, hw, mul_nonneg hK.le hw]
  have hcurve : (s, p.2) ∈ curveC c Λ uIn := by
    apply Riid288.mem_curveC_iff_vCurve.2
    exact ⟨⟨hp.1.trans hus, hs⟩, (Riid288.vCurve_uCurve hq0 hΛ hv).symm⟩
  obtain ⟨hθtrace, hf, hr, hvr⟩ := hdata (s, p.2) hcurve
  have hY : |p.2| = K * |s| ^ (c ^ 2 + 2) := by
    have he := Riid288.vCurve_uCurve hq0 hΛ hv
    have he' : p.2 = -(K * |s| ^ (c ^ 2 + 2)) := by
      simpa [s, K, Riid288.vCurve_eq hq0] using he.symm
    rw [he', abs_neg, abs_of_nonneg (by positivity)]
  have hprod : s * p.2 = |s| * |p.2| := by rw [abs_of_neg hs, abs_of_neg hv]; ring
  have hrd : |rC p.2 - (|s| - |p.2|) / 2| ≤ A * |s| ^ 3 := by
    have heq : (|s| - |p.2|) / 2 = (p.2 - s) / 2 := by
      rw [abs_of_neg hs, abs_of_neg hv]
      ring
    rw [heq]
    exact hr
  have hrnorm := curve_radius_relative hspos hs1 hK hq hq1 hA.le hY hrd
  have hrnonneg : 0 ≤ rC p.2 := by
    have hlo := (abs_le.mp hrnorm).1
    have hx := (le_div_iff₀ (by positivity : 0 < 4 * (R₀ + 1))).1 hswsmall
    have hw := Real.rpow_nonneg (abs_nonneg s) β
    change -(R₀ * |s| ^ β) ≤ 2 * rC p.2 / |s| - 1 at hlo
    have hpos : 0 < 2 * rC p.2 / |s| := by nlinarith only [hlo, hx, hw]
    have hh := (lt_div_iff₀ hspos).1 hpos
    linarith only [hh]
  have hfn : |fC p.2 - c / (|p.2| + Real.sqrt (|s| * |p.2|))| ≤
      A * |s| ^ (1 - c ^ 2 * (c ^ 2 + 1)) := by simpa [alphaC, hprod] using hf
  have hvrn : |vrC p.2 - 1 / 2| ≤ A * |s| ^ (2 - c ^ 2 * (c ^ 2 + 1)) := by
    simpa [alphaC] using hvr
  obtain ⟨hvrpos, _, hlead⟩ := curve_normalization_errors hspos hs1 hK hq hq1 hc hA.le
    hrnonneg hY hsmall hfn hrd hvrn
  obtain ⟨e, he, hexp⟩ := hfactor uIn p hp
  have hD : partialV R (phiA c Λ θC φC) p =
      θC p.2 / (2 * Real.sqrt (-p.1 / 2)) * (1 + e) := by
    have hvra : dvRA c Λ p ≠ 0 := by
      have h0 : 0 ≤ 1 / 2 * (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) * (|Λ| / (c ^ 2 + 2)) *
          |p.2| ^ (-c ^ 2) * |p.1| ^ (c ^ 2 + 2) := by positivity
      unfold dvRA
      linarith only [h0]
    rw [hder p hp, thetaA, hexp]
    field_simp
  let b := Real.sqrt (2 * rC p.2 / |s|) *
    (fC p.2 * Real.sqrt (|s| * |p.2|) / c) * (2 * vrC p.2)⁻¹
  have hb : |b - 1| ≤ L * |p.1| ^ β := hlead.trans (mul_le_mul_of_nonneg_left hsw hL.le)
  have he' : |(1 + e) - 1| ≤ E * |p.1| ^ β := by simpa [β] using he
  have hbe := mul_relative_error hL.le hE.le (by positivity) hw1 hb he'
  refine ⟨b * (1 + e) - 1, hbe, ?_⟩
  rw [hD]
  have hident := trace_normalization_identity hspos (abs_pos.mpr hp.2.1.ne)
    (abs_pos.mpr hv.ne) hc hrnonneg hvrpos.ne' (f := fC p.2) (e := e)
  have hprodUV : p.1 * p.2 = |p.1| * |p.2| := by
    rw [abs_of_neg hp.2.1, abs_of_neg hv]
    ring
  rw [hθtrace]
  simpa [s, b, hprodUV, abs_of_neg hp.2.1] using hident

end CriticalCollapse.NonColl
