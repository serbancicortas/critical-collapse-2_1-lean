module

public import CriticalCollapse.Proofs.Rii283.CurveFactors

@[expose] public section

namespace CriticalCollapse.Rii283

open Set Filter Topology

/-- Graph node P:main-proposition-region-ii#scalar-approx-on-curve-C
(arXiv v1 L.1498–1500): the derivative of the matching curve, in the useful normalized form. -/
lemma vCurve_hasDerivAt {c Λ u : ℝ} (hc : c ≠ 0) (hu : u < 0) :
    HasDerivAt (vCurve c Λ)
      (Riid288.curveK c Λ * (c ^ 2 + 2) * |u| ^ (c ^ 2 + 1)) u := by
  have he : (vCurve c Λ) =ᶠ[nhds u] (XiOde.sourceCurve (Riid288.curveK c Λ) c) := by
    filter_upwards [IsOpen.mem_nhds isOpen_Iio hu] with t ht
    rw [Riid288.vCurve_eq (sq_pos_of_ne_zero hc)]
    simp [XiOde.sourceCurve, abs_of_neg ht]
  have hd := XiOde.sourceCurve_hasDerivAt (Riid288.curveK c Λ) c hu
  rw [show c ^ 2 + 2 - 1 = c ^ 2 + 1 by ring, ← abs_of_neg hu] at hd
  exact hd.congr_of_eventuallyEq he

/-- Graph node P:main-proposition-region-ii#scalar-approx-on-curve-C
(arXiv v1 L.1498–1500): multiplying the curve speed by `|u|` gives `(c²+2)|v_C(u)|`. -/
lemma vCurve_speed_normalized {c Λ u : ℝ} (hc : c ≠ 0) (hΛ : Λ < 0) (hu : u < 0) :
    (Riid288.curveK c Λ * (c ^ 2 + 2) * |u| ^ (c ^ 2 + 1)) * |u| =
      (c ^ 2 + 2) * |vCurve c Λ u| := by
  rw [Riid288.vCurve_eq (sq_pos_of_ne_zero hc), abs_neg, abs_of_nonneg (show 0 ≤ Riid288.curveK c Λ * |u| ^ (c ^ 2 + 2) by
    have := Riid288.curveK_pos c hΛ; positivity)]
  have hpow : |u| ^ (c ^ 2 + 1) * |u| = |u| ^ (c ^ 2 + 2) := by
    rw [← Real.rpow_add_one (abs_pos.mpr hu.ne).ne']
    congr 1
    ring
  calc
    _ = (c ^ 2 + 2) * Riid288.curveK c Λ * (|u| ^ (c ^ 2 + 1) * |u|) := by ring
    _ = _ := by rw [hpow]; ring

/-- Graph node P:main-proposition-region-ii#scalar-approx-on-curve-C
(arXiv v1 L.1498–1500): the data on `𝒞` control the curve-speed-weighted outgoing
scalar derivative by the incoming derivative. The smallness inputs are coordinate bounds
that a single parameter-only cutoff discharges. -/
theorem scalarApproxOnCurveC_derivative_control {c Λ uIn A : ℝ}
    (hΛ : Λ < 0) (hc1 : 3 / 4 ≤ c ^ 2) (hc2 : c ^ 2 < 1) (hA : 0 < A)
    (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ)
    (hdata : HasCurveCData c Λ uIn D A Ω2 r φ) {p : ℝ × ℝ}
    (hp : p ∈ curveC c Λ uIn) (hX1 : |p.1| ≤ 1)
    (hsmall : A * |p.1| ^ (2 - alphaC c) ≤ 1 / 8)
    (hcurve : (Riid288.curveK c Λ) ^ (1 / 2 : ℝ) *
      |p.1| ^ (2 - alphaC c) ≤ 1 / 2) :
    let k := Riid288.curveK c Λ * (c ^ 2 + 2) * |p.1| ^ (c ^ 2 + 1)
    |k * partialV D φ p| ≤
      (8 * (c ^ 2 + 2) * (1 + A * Riid288.curveK c Λ)) * |partialU D φ p| := by
  let X := |p.1|
  let Y := |p.2|
  let q := c ^ 2
  let K := Riid288.curveK c Λ
  let β := 2 - alphaC c
  let s := Real.sqrt (p.2 / p.1)
  let k := K * (q + 2) * X ^ (q + 1)
  have hc0 : 0 < c ^ 2 := by linarith
  have hcne : c ≠ 0 := by intro hz; simp [hz] at hc0
  obtain ⟨hu, hv⟩ := Riid288.mem_curveC_iff_vCurve.mp hp
  have hX : 0 < X := abs_pos.mpr hu.2.ne
  have hK : 0 < K := Riid288.curveK_pos c hΛ
  have hv0 : p.2 < 0 := by
    rw [hv, Riid288.vCurve_eq hc0]
    exact neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos hX _))
  have hY : 0 < Y := abs_pos.mpr hv0.ne
  have hYeq : Y = K * X ^ (q + 2) := by
    dsimp [Y, K, X, q]
    rw [hv, Riid288.vCurve_eq hc0, abs_neg, abs_of_nonneg (by positivity)]
  have hs := Riid288.curveC_sqrt_ratio hΛ hc1 hc2 hu.2 hv0 hYeq hX1
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 / 2 := hs.2.2.2.2.trans hcurve
  have hcabs0 : 1 / 2 ≤ |c| := by nlinarith [sq_abs c, abs_nonneg c]
  have hcabs1 : |c| ≤ 1 := by nlinarith [sq_abs c, abs_nonneg c]
  have hβ : 0 < β := (Riid288.curveC_exponents hc1 hc2).2.1
  have hη : 0 ≤ alphaC c / (2 * c ^ 2) := by unfold alphaC; positivity
  have hpu := (hdata p hp).2.1
  have hpu' : X * |partialU D φ p - (c / X) * (1 - s)| ≤ A * X ^ β := by
    have hm := mul_le_mul_of_nonneg_left hpu hX.le
    have he : X * X ^ (1 - alphaC c + alphaC c / (2 * c ^ 2)) =
        X ^ (β + alphaC c / (2 * c ^ 2)) := by
      calc
        _ = X ^ (1 : ℝ) * X ^ (1 - alphaC c + alphaC c / (2 * c ^ 2)) := by rw [Real.rpow_one]
        _ = _ := by
          rw [← Real.rpow_add hX]
          congr 1
          dsimp [β]
          ring
    have hpow : X ^ (β + alphaC c / (2 * c ^ 2)) ≤ X ^ β :=
      Real.rpow_le_rpow_of_exponent_ge hX hX1 (by linarith)
    have heq : -c / p.1 = c / X := by dsimp [X]; rw [abs_of_neg hu.2]; ring
    rw [heq] at hm
    change X * |partialU D φ p - c / X * (1 - s)| ≤
      X * (A * X ^ (1 - alphaC c + alphaC c / (2 * c ^ 2))) at hm
    calc
      _ ≤ A * (X * X ^ (1 - alphaC c + alphaC c / (2 * c ^ 2))) := by nlinarith [hm]
      _ = A * X ^ (β + alphaC c / (2 * c ^ 2)) := by rw [he]
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow hA.le
  have hlow : 1 / 8 ≤ X * |partialU D φ p| := by
    have he : X * |c / X * (1 - s)| = |c| * (1 - s) := by
      rw [abs_mul, abs_div, abs_of_pos hX, abs_of_nonneg (by linarith : 0 ≤ 1 - s)]
      field_simp
    have htri := abs_sub_abs_le_abs_sub (c / X * (1 - s)) (partialU D φ p)
    rw [abs_sub_comm] at htri
    have hm := mul_le_mul_of_nonneg_left htri hX.le
    rw [mul_sub, he] at hm
    have hmain : 1 / 4 ≤ |c| * (1 - s) := by nlinarith
    have herr : X * |partialU D φ p - c / X * (1 - s)| ≤ 1 / 8 := hpu'.trans hsmall
    linarith
  have hk0 : 0 ≤ k := by dsimp [k, q]; positivity
  have hkn : k * X = (q + 2) * Y := by
    simpa only [k, q, K, X, Y, hv] using vCurve_speed_normalized hcne hΛ hu.2
  have hpv := (hdata p hp).2.2.1
  have hden : 0 < Y + Real.sqrt (p.1 * p.2) := by positivity
  have hlead : X * |k * (c / (Y + Real.sqrt (p.1 * p.2)))| ≤ q + 2 := by
    rw [abs_mul, abs_of_nonneg hk0, abs_div, abs_of_pos hden]
    rw [show X * (k * (|c| / (Y + Real.sqrt (p.1 * p.2)))) =
        ((k * X) * |c|) / (Y + Real.sqrt (p.1 * p.2)) by ring, hkn]
    apply (div_le_iff₀ hden).2
    nlinarith [mul_nonneg (show 0 ≤ q + 2 by dsimp [q]; positivity) (Real.sqrt_nonneg (p.1 * p.2)),
      mul_le_mul_of_nonneg_left hcabs1 (show 0 ≤ (q + 2) * Y by positivity)]
  have herr : X * (k * (A * X ^ (1 - alphaC c))) ≤ A * K * (q + 2) := by
    have he : X * (k * (A * X ^ (1 - alphaC c))) =
        A * K * (q + 2) * X ^ (q + 3 - alphaC c) := by
      dsimp [k]
      rw [show X * (K * (q + 2) * X ^ (q + 1) * (A * X ^ (1 - alphaC c))) =
        A * K * (q + 2) * (X ^ (q + 1) * X ^ (1 - alphaC c) * X) by ring,
        ← Real.rpow_add hX, ← Real.rpow_add_one hX.ne']
      congr 2
      ring
    rw [he]
    have hpw : X ^ (q + 3 - alphaC c) ≤ 1 := Real.rpow_le_one hX.le hX1 (by
      have := (Riid288.curveC_exponents hc1 hc2).2.1
      dsimp [q]
      linarith)
    exact mul_le_of_le_one_right (by positivity) hpw
  have hupp : X * |k * partialV D φ p| ≤ (q + 2) * (1 + A * K) := by
    have htri := abs_add_le (partialV D φ p - c / (Y + Real.sqrt (p.1 * p.2)))
      (c / (Y + Real.sqrt (p.1 * p.2)))
    simp only [sub_add_cancel] at htri
    have hm := mul_le_mul_of_nonneg_left htri (mul_nonneg hX.le hk0)
    have he := mul_le_mul_of_nonneg_left hpv (mul_nonneg hX.le hk0)
    have heq : X * |k * (c / (Y + Real.sqrt (p.1 * p.2)))| =
        X * k * |c / (Y + Real.sqrt (p.1 * p.2))| := by rw [abs_mul, abs_of_nonneg hk0]; ring
    rw [heq] at hlead
    rw [abs_mul, abs_of_nonneg hk0]
    rw [← mul_assoc]
    nlinarith [hm, he, herr]
  change |k * partialV D φ p| ≤ (8 * (q + 2) * (1 + A * K)) * |partialU D φ p|
  apply le_of_mul_le_mul_left (a := X) _ hX
  have hm := mul_le_mul_of_nonneg_left hlow (show 0 ≤ 8 * (q + 2) * (1 + A * K) by positivity)
  nlinarith

end CriticalCollapse.Rii283
