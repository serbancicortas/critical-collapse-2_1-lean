module

public import CriticalCollapse.Proofs.Rii283.PreliminaryPointwise
public import CriticalCollapse.Proofs.Rii295.BootstrapInitial
public import CriticalCollapse.Proofs.Rii153.XiUniqueness

@[expose] public section

namespace CriticalCollapse.Rii283

open Set

/-- Graph node P:main-proposition-region-ii#preliminary-bounds-II
(arXiv v1 L.1604–1606), first three clauses: the A3–A4 bootstrap bounds imply uniform
positive two-sided comparisons for `γ`, `∂v r`, and `Ω²`. All four comparison constants
and the cutoff are chosen from `n,Λ` before the sign of `c`, domains, fields, or points. -/
theorem preliminaryBoundsII_comparisons (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ gl > 0, ∃ gh > 0, ∃ dl > 0, ∃ dh > 0,
      ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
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
  obtain ⟨UG, hUG, CG, hCG, hG⟩ := Rii153.approxGammaAEstimate n hn |Λ| (abs_pos.mpr hΛ.ne)
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := by dsimp [q]; exact div_pos (by linarith) (by linarith)
  have hq1 : q < 1 := by dsimp [q]; exact (div_lt_one (by linarith)).2 (by linarith)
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
  intro c hc uIn huIn D Ω2 r p hp
  have hcq : c ^ 2 = q := hc
  have hc0 : 0 < c ^ 2 := hcq ▸ hq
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
  obtain ⟨e, he0, hga⟩ := hG c hc p.1 p.2 huG hp.2.2.2 hcurve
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

end CriticalCollapse.Rii283
