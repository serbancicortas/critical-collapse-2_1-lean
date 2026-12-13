module

public import CriticalCollapse.Proofs.Rii283.PreliminaryPointwise
public import CriticalCollapse.Proofs.Rii295.BootstrapInitial
public import CriticalCollapse.Proofs.Rii153.XiUniqueness

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Rii283

open Rii153 RiiX2 in
/-- L1294-CLOSE §3.1: choose the cutoff for the pointwise lapse model error. -/
private theorem approxGammaAEstimateReal {L q : ℝ} (hL : 0 < L)
    (hq : 0 < q) (hq1 : q < 1) :
    ∃ U > 0, ∃ C > 0, ∀ u v : ℝ, -U ≤ u → v < 0 → u ≤ curveU L q v →
      ∃ e : ℝ, |e| ≤ C * |u| ^ (2 - regionAlpha q) ∧
        Rii153.gammaA L q (u,v) =
          ((4 : ℝ) ^ (2 * q - 1 / 2) * |v| ^ q * |u| ^ (-(q)) +
            L / (4 * (q + 2)) * |u| ^ 2)⁻¹ * (1 + e) := by
  let β := 2 - regionAlpha q
  have hβ : 0 < β := sub_pos.mpr (regionAlpha_lt_two hq hq1)
  let U := β ^ (1 / β)
  let C := 2 / β + 3 / (q + 2)
  have hU : 0 < U := Real.rpow_pos_of_pos hβ _
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨U,hU,C,hC,fun u v hu0 hv hu => ?_⟩
  have hun : u < 0 := hu.trans_lt (curveU_neg (q := q) hL hv)
  have hX : 0 < |u| := abs_pos.mpr hun.ne
  have hXu : |u| ≤ U := by rw [abs_of_neg hun]; linarith
  have hUp : U ^ β = β := by
    dsimp [U]; rw [one_div,Real.rpow_inv_rpow hβ.le hβ.ne']
  have hsmall : |u| ^ β ≤ β := (Real.rpow_le_rpow hX.le hXu hβ.le).trans_eq hUp
  have hp := approxGammaAEstimate_pointwise hL hq hq1 hv hu hsmall
  let B := gammaLeadingDenom L q u v
  have hV : 0 < |v| := abs_pos.mpr hv.ne
  have hB : 0 < B := by dsimp [B,gammaLeadingDenom]; positivity
  refine ⟨Rii153.gammaA L q (u,v) * B - 1, ?_, ?_⟩
  · exact hp
  · have he : ((4 : ℝ) ^ (2 * q - 1 / 2) * |v| ^ q * |u| ^ (-(q)) +
        L / (4 * (q + 2)) * |u| ^ 2) = B := by
      dsimp [B,gammaLeadingDenom]
      rw [Real.rpow_neg (abs_nonneg u)]
      ring
    rw [he]
    field_simp
    ring


/-- Graph node L94-AUDIT (L1294-CLOSE §3.1, arXiv v1 L.1604–1606):
A3 and A4 yield the positive comparison bounds for the full real
parameter range. The constants are fixed before the initial cone and
the solution fields. -/
theorem l94Audit_realPreliminaryComparisons {c Λ : ℝ}
    (hc0 : 0 < c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ gl > 0, ∃ gh > 0, ∃ dl > 0, ∃ dh > 0,
      ∀ uIn ∈ Ico (-U) 0, ∀ D : Set (ℝ × ℝ), ∀ Ω2 r : ℝ × ℝ → ℝ,
      ∀ p ∈ regionII c Λ uIn,
      let α := alphaC c
      let W := (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ (2 : ℝ))⁻¹
      let T := 1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)
      let P := |p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2)
      let γ := Ω2 p / partialV D r p
      |γ - CriticalCollapse.gammaA c Λ p| ≤ |p.1| ^ ((2 - α) / 2) * W →
      |partialV D r p - CriticalCollapse.dvRA c Λ p| ≤ |p.1| ^ ((2 - α) / 2) * T →
      (gl * W ≤ γ ∧ γ ≤ gh * W) ∧
      (dl * T ≤ partialV D r p ∧ partialV D r p ≤ dh * T) ∧
      Ω2 p = γ * partialV D r p ∧
      gl * dl * P ≤ Ω2 p ∧ Ω2 p ≤ gh * dh * P := by
  obtain ⟨UG, hUG, CG, hCG, hG⟩ :=
    approxGammaAEstimateReal (abs_pos.mpr hΛ.ne) hc0 hc1
  let q := c ^ 2
  have hq : 0 < q := hc0
  have hq1 : q < 1 := hc1
  let β := 2 - q * (q + 1)
  have hβ : 0 < β := by dsimp [β]; nlinarith [mul_pos (by linarith : 0 < 1 - q) (by linarith : 0 < q + 2)]
  let a := (4 : ℝ) ^ (2 * q - 1 / 2)
  let b := |Λ| / (4 * (q + 2))
  let k := (1 / 2 : ℝ) * (4 : ℝ) ^ (-2 * q - 1 / 2) * (|Λ| / (q + 2))
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hk : 0 < k := by dsimp [k]; positivity
  let m := min a b
  let M := max a b
  let md := min (1 / 2 : ℝ) k
  let Md := max (1 / 2 : ℝ) k
  have hm : 0 < m := lt_min ha hb
  have hM : 0 < M := lt_max_of_lt_left ha
  have hmd : 0 < md := lt_min (by norm_num) hk
  have hMd : 0 < Md := lt_max_of_lt_left (by norm_num)
  let δ := min (1 / (4 * M)) (md / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  let Us := δ ^ (2 / β)
  let Ue := (1 / (2 * CG)) ^ (1 / β)
  have hUs : 0 < Us := Real.rpow_pos_of_pos hδ _
  have hUe : 0 < Ue := Real.rpow_pos_of_pos (by positivity) _
  let U := min UG (min Us Ue)
  refine ⟨U, lt_min hUG (lt_min hUs hUe), 1 / (4 * M), by positivity,
    3 / (2 * m) + δ, by positivity, md / 2, by positivity, Md + δ, by positivity, ?_⟩
  intro uIn huIn D Ω2 r p hp
  have hcq : c ^ 2 = q := rfl
  have hα : 2 - alphaC c = β := by simp [alphaC, hcq, β]
  have hX : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  have hY : 0 < |p.2| := abs_pos.mpr hp.2.2.2.ne
  have hXU : |p.1| ≤ U := by rw [abs_of_neg hp.2.1]; linarith [hp.1, huIn.1]
  have hs : |p.1| ^ (β / 2) ≤ δ := by
    have hcut : |p.1| ≤ Us := hXU.trans ((min_le_right UG (min Us Ue)).trans (min_le_left Us Ue))
    have he : Us ^ (β / 2) = δ := by
      dsimp [Us]
      rw [← Real.rpow_mul hδ.le, show 2 / β * (β / 2) = 1 by field_simp, Real.rpow_one]
    exact (Real.rpow_le_rpow hX.le hcut (by positivity)).trans_eq he
  have he : CG * |p.1| ^ β ≤ 1 / 2 := by
    have hcut : |p.1| ≤ Ue := hXU.trans ((min_le_right UG (min Us Ue)).trans (min_le_right Us Ue))
    have he : Ue ^ β = 1 / (2 * CG) := by
      dsimp [Ue]
      simpa only [one_div] using Real.rpow_inv_rpow (by positivity : (0 : ℝ) ≤ 1 / (2 * CG)) hβ.ne'
    have hh := mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow hX.le hcut hβ.le).trans_eq he) hCG.le
    have hid : CG * (1 / (2 * CG)) = 1 / 2 := by field_simp
    linarith
  have huG : -UG ≤ p.1 := by
    have := min_le_left UG (min Us Ue)
    linarith [hp.1, huIn.1]
  have hcurve : p.1 ≤ RiiX2.curveU |Λ| (c ^ 2) p.2 := by
    have hceq : vCurve c Λ p.1 = XiOde.paperCurve Λ c p.1 := by
      rw [Riid288.vCurve_eq hc0]
      simp only [XiOde.paperCurve, XiOde.sourceCurve, Riid288.curveK, zC, abs_of_neg hp.2.1]
      ring
    exact (Rii153.paperCurve_le_iff hΛ hp.2.1 hp.2.2.2).1
      (by rw [← hceq]; exact hp.2.2.1)
  obtain ⟨e, he0, hga⟩ := hG p.1 p.2 huG hp.2.2.2 hcurve
  have hehalf : |e| ≤ 1 / 2 := he0.trans (by simpa [RiiX2.regionAlpha, hcq, β] using he)
  rw [← Mixed204.gammaA_eq_rii hΛ.ne hc0 hp.2.2.2] at hga
  let S := |p.2| ^ q * |p.1| ^ (-q)
  let Z := |p.1| ^ (2 : ℝ)
  let W := (S + Z)⁻¹
  let T := 1 + |p.1| ^ (q + 2) * |p.2| ^ (-q)
  let P := |p.1| ^ q * |p.2| ^ (-q)
  let γ := Ω2 p / partialV D r p
  have hS : 0 < S := by dsimp [S]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hW : 0 < W := by dsimp [W]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hga' : CriticalCollapse.gammaA c Λ p = (a * S + b * Z)⁻¹ * (1 + e) := by
    simpa only [a, b, S, Z, hcq, mul_assoc, Real.rpow_two] using hga
  have hdmodel : CriticalCollapse.dvRA c Λ p = 1 / 2 + k * (|p.1| ^ (q + 2) * |p.2| ^ (-q)) := by
    simp only [CriticalCollapse.dvRA, hcq, k]
    ring
  dsimp only
  rw [hα, hcq]
  intro hA3 hA4
  change |γ - CriticalCollapse.gammaA c Λ p| ≤ |p.1| ^ (β / 2) * W at hA3
  change |partialV D r p - CriticalCollapse.dvRA c Λ p| ≤ |p.1| ^ (β / 2) * T at hA4
  have hh := preliminaryBoundsII_perturbation hS hZ
    (show 0 ≤ |p.1| ^ (q + 2) * |p.2| ^ (-q) by positivity) ha hb hk hehalf hga'
    (hs.trans (min_le_left _ _)) (hs.trans (min_le_right _ _)) hA3 (by rwa [hdmodel] at hA4)
  have hgl := hh.1.1
  have hdl := hh.2.1.1
  have hgh : γ ≤ (3 / (2 * m) + δ) * W := by
    have hmono := mul_le_mul_of_nonneg_right hs hW.le
    have hbound := hh.1.2
    change γ ≤ (3 / (2 * m) + |p.1| ^ (β / 2)) * W at hbound
    nlinarith only [hmono, hbound]
  have hdh : partialV D r p ≤ (Md + δ) * T := by
    have hmono := mul_le_mul_of_nonneg_right hs hT.le
    have hbound := hh.2.1.2
    change partialV D r p ≤ (Md + |p.1| ^ (β / 2)) * T at hbound
    nlinarith only [hmono, hbound]
  have hprod : W * T = P := preliminary_weight_product hX hY
  have hΩ : Ω2 p = γ * partialV D r p := hh.2.2.2
  have hΩbounds := preliminaryBoundsII_lapse_comparison hW hT
    (by positivity : 0 < 1 / (4 * M)) (by positivity : 0 < md / 2) hprod hΩ
    ⟨hgl, hgh⟩ ⟨hdl, hdh⟩
  exact ⟨⟨hgl, hgh⟩, ⟨hdl, hdh⟩, hΩ, hΩbounds⟩

end CriticalCollapse.NonColl
