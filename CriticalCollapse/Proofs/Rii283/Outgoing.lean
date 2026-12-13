module

public import CriticalCollapse.Proofs.Rii283.CurveFactors

@[expose] public section

namespace CriticalCollapse.Rii283

open Set

/-- Graph node P:main-proposition-region-ii#scalar-approx-on-curve-C
(arXiv v1 L.1498–1500), outgoing clause: curve data imply the quantitative relative
comparison, once the outgoing ODE defining the approximate field is evaluated on `𝒞`.
The constants precede the sign of `c`, all domains, all fields and all curve points. -/
theorem scalarApproxOnCurveC_outgoing (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ D E : Set (ℝ × ℝ), ∀ Ω2 r φ F : ℝ × ℝ → ℝ,
      HasCurveCData c Λ uIn D A Ω2 r φ →
      ∀ p ∈ curveC c Λ uIn, 0 ≤ r p →
      partialV E F p = (Real.sqrt (r p) * partialV D φ p / partialV D r p) *
        dvRA c Λ p / Real.sqrt (-p.1 / 2) →
      ∃ e : ℝ, |e| ≤ C * |p.1| ^ (2 - alphaC c) ∧
        partialV E F p = partialV D φ p * (1 + e) := by
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : 0 < q := by dsimp [q]; exact div_pos (by linarith) (by linarith)
  have hq1 : q < 1 := by dsimp [q]; exact (div_lt_one (by linarith)).2 (by linarith)
  have hqlo : 3 / 4 ≤ q := by dsimp [q]; rw [le_div_iff₀ (by positivity)]; linarith
  let β := 2 - q * (q + 1)
  have hβ : 0 < β := by dsimp [β]; nlinarith [mul_pos (by linarith : 0 < 1 - q) (by linarith : 0 < q + 2)]
  let K := (4 : ℝ) ^ (-2 - 1 / (2 * q)) * |Λ| ^ (1 / q)
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hK : 0 < K := by dsimp [K]; positivity
  let R := 2 * A + K
  let B := 4 * (A + 1 / (2 * (q + 2)))
  let C := R + B + R * B
  have hR : 0 < R := by dsimp [R]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  let U := min 1 ((1 / (4 * A)) ^ (1 / β))
  have hU : 0 < U := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨U, hU, C, hC, ?_⟩
  intro c hc uIn huIn D E Ω2 r φ F hdata p hp hr hF
  have hcsq : c ^ 2 = q := hc
  have hc0 : 0 < c ^ 2 := hcsq ▸ hq0
  have hα : 2 - alphaC c = β := by simp [alphaC, hcsq, β]
  obtain ⟨hu, hv⟩ := Riid288.mem_curveC_iff_vCurve.mp hp
  have hX : 0 < |p.1| := abs_pos.mpr hu.2.ne
  have hXU : |p.1| ≤ U := by rw [abs_of_neg hu.2]; linarith [huIn.1, hu.1]
  have hX1 : |p.1| ≤ 1 := hXU.trans (min_le_left _ _)
  have ht : 0 ≤ |p.1| ^ β := Real.rpow_nonneg hX.le _
  have ht1 : |p.1| ^ β ≤ 1 := Real.rpow_le_one hX.le hX1 hβ.le
  have hsmall : A * |p.1| ^ β ≤ 1 / 4 := by
    have hpw := Real.rpow_le_rpow hX.le (hXU.trans (min_le_right _ _)) hβ.le
    have he : ((1 / (4 * A)) ^ (1 / β)) ^ β = 1 / (4 * A) := by
      simpa only [one_div] using Real.rpow_inv_rpow (by positivity : (0 : ℝ) ≤ 1 / (4 * A)) hβ.ne'
    rw [he] at hpw
    have := mul_le_mul_of_nonneg_left hpw hA.le
    have hid : A * (1 / (4 * A)) = 1 / 4 := by field_simp
    linarith
  have hd := (hdata p hp).2.2.2.2.2.2.1
  have hd' : |partialV D r p - 1 / 2| ≤ A * |p.1| ^ β := by simpa [hα] using hd
  have hdlo : 1 / 4 ≤ partialV D r p := by
    have hh := (abs_le.mp hd').1
    linarith
  have hvabs : |p.2| = K * |p.1| ^ (q + 2) := by
    rw [hv, Riid288.vCurve_eq hc0, abs_neg, abs_of_nonneg (show 0 ≤ Riid288.curveK c Λ * |p.1| ^ (c ^ 2 + 2) by
      have := Riid288.curveK_pos c hΛ; positivity)]
    simp only [Riid288.curveK, zC, hcsq]
    rfl
  have hrad := (hdata p hp).2.2.2.2.1
  have hrad' : |r p - (p.2 + |p.1|) / 2| ≤ A * |p.1| ^ 3 := by
    simpa only [abs_of_neg hu.2, sub_eq_add_neg] using hrad
  have hrf := scalarApproxOnCurveC_radius_factor hX hX1 hβ.le
    (show β ≤ 2 by dsimp [β]; nlinarith)
    (show β ≤ q + 1 by dsimp [β]; nlinarith [sq_nonneg (q - 3 / 4)]) hK.le hA.le hvabs hrad'
  have ha : 0 < -p.1 / 2 := by linarith [hu.2]
  have hrf' : |r p - (-p.1 / 2)| ≤ R * |p.1| ^ β * (-p.1 / 2) := by
    simpa only [R, abs_of_neg hu.2] using hrf
  have hda : dvRA c Λ p = 1 / 2 + (1 / (2 * (q + 2))) * |p.1| ^ β := by
    have hpt : p = (p.1, vCurve c Λ p.1) := by ext <;> simp [hv]
    rw [hpt, Rii295.dvRA_on_curveC (by intro hz; simp [hz] at hc0) hΛ.ne hu.2]
    rw [hα, hcsq]
  have hbound := scalarApproxOnCurveC_factor_bound ha hr hR.le hA.le
    (show 0 ≤ 1 / (2 * (q + 2)) by positivity) ht ht1 hdlo hrf' hd' hda
  let e := (Real.sqrt (r p) / Real.sqrt (-p.1 / 2)) *
    (dvRA c Λ p / partialV D r p) - 1
  refine ⟨e, ?_, ?_⟩
  · simpa only [e, C, R, B, hα] using hbound
  · rw [hF]
    dsimp [e]
    ring

end CriticalCollapse.Rii283
