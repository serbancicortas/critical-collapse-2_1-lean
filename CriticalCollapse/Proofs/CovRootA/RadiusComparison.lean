module

public import CriticalCollapse.Proofs.CovRootA.InteriorRestriction

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.CovRootA

open Set Elem B0

/-- Graph node COV-RESTRICT-BG(e) (arXiv v1 L.1125-1126): the intermediate
radius comparison follows from the preliminary radius bound and the defining
Region I curve, with an explicit constant independent of the initial cone. -/
theorem radiusComparison {d K C u v ρ : ℝ} (hd : 0 ≤ d) (hK : 0 < K)
    (hu : u < 0) (hv : v ≤ -K * |u| ^ (d + 2))
    (hρ : 0 ≤ ρ) (hr : ρ ≤ C * |u|) :
    ρ ^ 2 * |u / v| ^ d ≤ (C ^ 2 * K ^ (-d)) * |u| ^ (2 - d * (d + 1)) := by
  have ha : 0 < |u| := abs_pos.mpr hu.ne
  have hb : 0 < K * |u| ^ (d + 2) := mul_pos hK (Real.rpow_pos_of_pos ha _)
  have hv0 : v < 0 := by linarith
  have hab : K * |u| ^ (d + 2) ≤ |v| := by rw [abs_of_neg hv0]; linarith
  have hdiv : |u / v| ≤ K⁻¹ * |u| ^ (-(d + 1)) := by
    rw [abs_div]
    calc
      |u| / |v| ≤ |u| / (K * |u| ^ (d + 2)) :=
        div_le_div_of_nonneg_left ha.le hb hab
      _ = K⁻¹ * (|u| / |u| ^ (d + 2)) := by ring
      _ = K⁻¹ * |u| ^ (1 - (d + 2)) := by
        rw [Real.rpow_sub ha, Real.rpow_one]
      _ = K⁻¹ * |u| ^ (-(d + 1)) := by congr 2; ring
  have hr2 : ρ ^ 2 ≤ (C * |u|) ^ 2 := pow_le_pow_left₀ hρ hr 2
  calc
    ρ ^ 2 * |u / v| ^ d ≤ (C * |u|) ^ 2 * (K⁻¹ * |u| ^ (-(d + 1))) ^ d :=
      mul_le_mul hr2 (Real.rpow_le_rpow (abs_nonneg _) hdiv hd)
        (Real.rpow_nonneg (abs_nonneg (u / v)) d) (sq_nonneg _)
    _ = (C ^ 2 * K ^ (-d)) * |u| ^ (2 - d * (d + 1)) := by
      rw [Real.mul_rpow (inv_nonneg.mpr hK.le) (Real.rpow_nonneg ha.le _),
        Real.inv_rpow hK.le, ← Real.rpow_neg hK.le, ← Real.rpow_mul ha.le]
      rw [mul_pow, ← Real.rpow_natCast |u| 2]
      calc
        C ^ 2 * |u| ^ (2 : ℝ) * (K ^ (-d) * |u| ^ (-(d + 1) * d)) =
            (C ^ 2 * K ^ (-d)) * (|u| ^ (2 : ℝ) * |u| ^ (-(d + 1) * d)) := by ring
        _ = (C ^ 2 * K ^ (-d)) * |u| ^ (2 - d * (d + 1)) := by
          rw [← Real.rpow_add ha]
          congr 2; ring

/-- Graph node COV-RESTRICT-BG(e) (arXiv v1 L.1125-1126):
the source Region I carrier gives the radius comparison at every point, with
constant C squared times K to the negative c squared, fixed before restriction. -/
theorem covRestrictBg_radiusComparison {n : ℕ} {Λ C uIn : ℝ} {r : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0)
    (hr : ∀ p ∈ B0.regionI n Λ uIn, 0 ≤ r p ∧ r p ≤ C * |p.1|) :
    ∀ u1 ∈ Ico uIn 0, ∀ p ∈ B0.regionI n Λ u1,
      r p ^ 2 * |p.1 / p.2| ^ (b0c n ^ 2) ≤
        (C ^ 2 * b0K n Λ ^ (-(b0c n ^ 2))) * |p.1| ^ (2 - b0alpha n) := by
  intro u1 hu1 p hp
  have hold : p ∈ B0.regionI n Λ uIn := ⟨hu1.1.trans hp.1, hp.2⟩
  have h := radiusComparison (sq_nonneg (b0c n)) (b0K_pos n hΛ)
    hp.2.1 hp.2.2.2 (hr p hold).1 (hr p hold).2
  simpa only [b0alpha] using h

end CriticalCollapse.CovRootA
