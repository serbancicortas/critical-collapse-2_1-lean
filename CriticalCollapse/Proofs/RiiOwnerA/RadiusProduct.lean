module

public import CriticalCollapse.Proofs.RiiOwnerA.LogStability
public import CriticalCollapse.Proofs.Rii283.DifferenceRegularity
public import CriticalCollapse.Proofs.Rii295.BootstrapInitial
public import CriticalCollapse.Proofs.Phias301.FaCancellation

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set

/-- Graph node P:main-proposition-region-ii#improve-A4-dvr (arXiv v1 L.1675–1676):
positive lower bounds turn an absolute radius-derivative discrepancy into a
logarithmic discrepancy without imposing an additional smallness premise. -/
lemma abs_log_ratio_le {x y m : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    |Real.log (x / y)| ≤ m⁻¹ * |x - y| := by
  have hx0 := hm.trans_le hx
  have hy0 := hm.trans_le hy
  have Hx := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
  have Hy := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  have hinvy : y⁻¹ ≤ m⁻¹ := inv_anti₀ hm hy
  have hinvx : x⁻¹ ≤ m⁻¹ := inv_anti₀ hm hx
  have Hxy : x / y - 1 ≤ m⁻¹ * |x - y| := by
    calc
      _ = (x - y) * y⁻¹ := by field_simp [hy0.ne']
      _ ≤ |x - y| * y⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self _) (inv_nonneg.mpr hy0.le)
      _ ≤ |x - y| * m⁻¹ := mul_le_mul_of_nonneg_left hinvy (abs_nonneg _)
      _ = _ := by ring
  have Hyx : y / x - 1 ≤ m⁻¹ * |x - y| := by
    calc
      _ = (y - x) * x⁻¹ := by field_simp [hx0.ne']
      _ ≤ |y - x| * x⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self _) (inv_nonneg.mpr hx0.le)
      _ ≤ |y - x| * m⁻¹ := mul_le_mul_of_nonneg_left hinvx (abs_nonneg _)
      _ = _ := by rw [abs_sub_comm]; ring
  rw [show y / x = (x / y)⁻¹ by field_simp, Real.log_inv] at Hy
  simp only [inv_div] at Hy
  exact abs_le.mpr ⟨by linarith, Hx.trans Hxy⟩

/-- Graph node P:main-proposition-region-ii#improve-A4-dvr (arXiv v1 L.1675–1676):
the A3 relative lapse error and preliminary radius remainder give the exact
integrable power for the logarithmic outgoing-radius equation. -/
lemma radius_lapse_product_error {x q β Cr Cg G r γ g e : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hq : 0 ≤ q) (hβq : β ≤ q + 1)
    (hCr : 0 ≤ Cr) (hCg : 0 ≤ Cg) (_hG : 0 ≤ G) (hg : 0 ≤ g)
    (hgG : g ≤ G * x ^ (-2 : ℝ))
    (hr : |r - x / 2| ≤ Cr * x ^ (q + 2))
    (he : |e| ≤ Cg * x ^ β) (hγ : γ = g * (1 + e)) :
    |γ * r - g * (x / 2)| ≤
      G * (Cg * (1 / 2 + Cr) + Cr) * x ^ (β - 1) := by
  have hrpow : x ^ (q + 2) ≤ x := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith : 1 ≤ q + 2)
  have hrabs : |r| ≤ (1 / 2 + Cr) * x := by
    have htri : |r| ≤ |r - x / 2| + |x / 2| := by
      simpa only [sub_add_cancel] using abs_add_le (r - x / 2) (x / 2)
    rw [abs_div, abs_of_pos hx] at htri
    norm_num at htri
    nlinarith [mul_le_mul_of_nonneg_left hrpow hCr]
  have hpow2 : x ^ (q + 2) ≤ x ^ (β + 1) :=
    Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)
  have hdiff : |γ * r - g * (x / 2)| ≤
      g * (Cg * x ^ β * ((1 / 2 + Cr) * x) + Cr * x ^ (q + 2)) := by
    calc
      _ = |g * (e * r + (r - x / 2))| := by rw [hγ]; congr 1; ring
      _ = g * |e * r + (r - x / 2)| := by rw [abs_mul, abs_of_nonneg hg]
      _ ≤ g * (|e| * |r| + |r - x / 2|) := by
        rw [← abs_mul]; exact mul_le_mul_of_nonneg_left (abs_add_le ..) hg
      _ ≤ _ := by gcongr
  have hinner : Cg * x ^ β * ((1 / 2 + Cr) * x) + Cr * x ^ (q + 2) ≤
      (Cg * (1 / 2 + Cr) + Cr) * x ^ (β + 1) := by
    calc
      _ ≤ Cg * x ^ β * ((1 / 2 + Cr) * x) + Cr * x ^ (β + 1) := by gcongr
      _ = _ := by rw [Real.rpow_add hx, Real.rpow_one]; ring
  calc
    _ ≤ g * ((Cg * (1 / 2 + Cr) + Cr) * x ^ (β + 1)) :=
      hdiff.trans (mul_le_mul_of_nonneg_left hinner hg)
    _ ≤ (G * x ^ (-2 : ℝ)) * ((Cg * (1 / 2 + Cr) + Cr) * x ^ (β + 1)) := by
      gcongr
    _ = _ := by
      rw [show G * x ^ (-2 : ℝ) * ((Cg * (1 / 2 + Cr) + Cr) * x ^ (β + 1)) =
        G * (Cg * (1 / 2 + Cr) + Cr) * (x ^ (-2 : ℝ) * x ^ (β + 1)) by ring,
        ← Real.rpow_add hx]
      congr 2
      ring

/-- Graph node P:main-proposition-region-ii#improve-A4-dvr (arXiv v1 L.1675–1688):
the explicit approximate outgoing derivative satisfies the leading-denominator
logarithmic equation exactly, with the frozen within-domain derivative. -/
lemma approximate_outgoing_log_derivative {c Λ uIn : ℝ} (hc : c ≠ 0) (hΛ : Λ < 0)
    {p : ℝ × ℝ} (hp : p ∈ regionII c Λ uIn) :
    partialU (regionII c Λ uIn) (fun q => Real.log (dvRA c Λ q)) p =
      Λ / 2 *
        ((4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) +
          |Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2)⁻¹ * (-p.1 / 2) := by
  have H := Phias301.partialU_log_dvRA hc hΛ hp
  rw [abs_of_neg hΛ] at H ⊢
  simp only [div_eq_mul_inv] at H ⊢
  linarith only [H]

end CriticalCollapse.RiiOwnerA
