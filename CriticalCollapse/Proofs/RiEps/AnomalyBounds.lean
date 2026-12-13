module

public import CriticalCollapse.Proofs.RiEps.AnomalyCalculus

/- Proof adapted from the office Eps290 development, read-only. -/
@[expose] public section
namespace CriticalCollapse.RiEps
open Set

/-- Graph node RIE-A3: quantitative control of
the three terms of the exact logarithmic jet formula. A is the source
quantity |u|²|u/v|^(c²), bounded by the curve constant M. -/
theorem logRadiusThird_bound {p x y z A V B M : ℝ}
    (hp : 1 / 4 ≤ p) (hA : 0 ≤ A) (hAM : A ≤ M) (hV : 0 < V) (hB : 0 ≤ B)
    (hx : |x| ≤ B * A / V) (hy : |y| ≤ B * A / V^2) (hz : |z| ≤ B * A / V^3) :
    |z * p⁻¹ - 3 * x * y * p⁻¹^2 + 2 * x^3 * p⁻¹^3| ≤
      (4 * B + 48 * B^2 * M + 128 * B^3 * M^2) * A / V^3 := by
  have hp0 : 0 < p := by linarith
  have hi : p⁻¹ ≤ 4 := by
    have h := (inv_le_inv₀ hp0 (by norm_num : (0:ℝ) < 1/4)).2 hp
    norm_num at h
    exact h
  have hi0 : 0 ≤ p⁻¹ := inv_nonneg.mpr hp0.le
  have hi2 : (p^2)⁻¹ ≤ (4:ℝ)^2 := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ hi0 hi 2
  have hi3 : (p^3)⁻¹ ≤ (4:ℝ)^3 := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ hi0 hi 3
  have hM : 0 ≤ M := hA.trans hAM
  have hA2 : A^2 ≤ M * A := by nlinarith
  have hA3 : A^3 ≤ M^2 * A := by
    have hh : A^2 ≤ M^2 := pow_le_pow_left₀ hA hAM 2
    nlinarith [mul_le_mul_of_nonneg_right hh hA]
  have h1 : |z * p⁻¹| ≤ 4 * B * A / V^3 := by
    rw [abs_mul, abs_inv, abs_of_pos hp0]
    calc
      _ ≤ (B * A / V^3) * 4 := mul_le_mul hz hi hi0 (by positivity)
      _ = _ := by ring
  have h2 : |3 * x * y * p⁻¹^2| ≤ 48 * B^2 * M * A / V^3 := by
    simp only [abs_mul, abs_pow, abs_inv, abs_of_pos hp0]
    norm_num
    calc
      _ ≤ 3 * (B * A / V) * (B * A / V^2) * (4:ℝ)^2 := by
        gcongr
      _ = 48 * B^2 * A^2 / V^3 := by field_simp; ring
      _ ≤ 48 * B^2 * (M * A) / V^3 := by gcongr
      _ = _ := by ring
  have h3 : |2 * x^3 * p⁻¹^3| ≤ 128 * B^3 * M^2 * A / V^3 := by
    simp only [abs_mul, abs_pow, abs_inv, abs_of_pos hp0]
    norm_num
    calc
      _ ≤ 2 * (B * A / V)^3 * (4:ℝ)^3 := by
        gcongr
      _ = 128 * B^3 * A^3 / V^3 := by field_simp; ring
      _ ≤ 128 * B^3 * (M^2 * A) / V^3 := by gcongr
      _ = _ := by ring
  calc
    _ ≤ |z * p⁻¹| + |3 * x * y * p⁻¹^2| + |2 * x^3 * p⁻¹^3| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ 4 * B * A / V^3 + 48 * B^2 * M * A / V^3 + 128 * B^3 * M^2 * A / V^3 :=
      add_le_add (add_le_add h1 h2) h3
    _ = _ := by ring

/-- Graph node RIE-A3: multiplying the sharp
third logarithmic radius bound by epsilon(2-epsilon) gives both the sharp
and crude epsilon-uniform anomaly bounds. -/
theorem rieA3_of_radiusJetBounds {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 4 r D)
    (hrv : ∀ q ∈ D, 0 < partialV D r q) {q : ℝ × ℝ} (hq : q ∈ D)
    {A V B M eps : ℝ} (hA : 0 ≤ A) (hAM : A ≤ M) (hV : 0 < V) (hB : 0 ≤ B)
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (hp : 1 / 4 ≤ partialV D r q)
    (h2 : |partialV D (partialV D r) q| ≤ B * A / V)
    (h3 : |partialV D (partialV D (partialV D r)) q| ≤ B * A / V^2)
    (h4 : |partialV D (partialV D (partialV D (partialV D r))) q| ≤ B * A / V^3) :
    eps * (2 - eps) * |partialV D (partialV D (partialV D (fun x => Real.log (partialV D r x)))) q| ≤
      2 * (4 * B + 48 * B^2 * M + 128 * B^3 * M^2) * eps * A / V^3 ∧
    eps * (2 - eps) * |partialV D (partialV D (partialV D (fun x => Real.log (partialV D r x)))) q| ≤
      2 * (4 * B + 48 * B^2 * M + 128 * B^3 * M^2) * M * eps / V^3 := by
  have hlog := logRadiusThird_bound hp hA hAM hV hB h2 h3 h4
  rw [← partialV_log_radiusDerivative_third hD hr hrv hq] at hlog
  have hM : 0 ≤ M := hA.trans hAM
  have hL : 0 ≤ 4 * B + 48 * B^2 * M + 128 * B^3 * M^2 := by positivity
  have hcoef : 0 ≤ eps * (2 - eps) := mul_nonneg he0 (by linarith)
  have hcoef2 : eps * (2 - eps) ≤ 2 * eps := by nlinarith
  have hsharp : eps * (2 - eps) *
      |partialV D (partialV D (partialV D (fun x => Real.log (partialV D r x)))) q| ≤
      2 * (4 * B + 48 * B^2 * M + 128 * B^3 * M^2) * eps * A / V^3 := by
    calc
      _ ≤ (2 * eps) * ((4 * B + 48 * B^2 * M + 128 * B^3 * M^2) * A / V^3) :=
        mul_le_mul hcoef2 hlog (abs_nonneg _) (by positivity)
      _ = _ := by ring
  refine ⟨hsharp, hsharp.trans ?_⟩
  calc
    _ ≤ 2 * (4 * B + 48 * B^2 * M + 128 * B^3 * M^2) * eps * M / V^3 := by gcongr
    _ = _ := by ring

end CriticalCollapse.RiEps
