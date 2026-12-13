module

public import CriticalCollapse.Proofs.CextO2.Monotonicity

@[expose] public section

namespace CriticalCollapse.CextO2

open Set ZClass
open scoped ENNReal

/-- Graph node CTX-STRIP, far-edge conversion:
away from rho=0, weighted alpha Holder control and a supremum bound give
the full unweighted alpha Holder bound, with the source coefficients. -/
theorem awayHolder_pair_bound {ρ₀ α B W : ℝ} {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hρ₀ : 0 < ρ₀) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hB : 0 ≤ B) (hW : 0 ≤ W)
    (hρ : ∀ x ∈ S, ρ₀ ≤ x.1) (hval : ∀ x ∈ S, |f x| ≤ B)
    (hweighted : ∀ x ∈ S, ∀ y ∈ S, 0 < zDist x y → zDist x y ≤ x.1/2 →
      x.1^(1/2:ℝ)*|f x-f y| ≤ W*zDist x y^α) :
    ∀ x ∈ S, ∀ y ∈ S,
      |f x-f y| ≤ (ρ₀^(-(1/2:ℝ))*W+4*ρ₀^(-α)*B)*zDist x y^α := by
  intro x hx y hy
  by_cases hxy : x = y
  · rw [hxy,sub_self,abs_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (zDist_nonneg y y) α)
  have hz := zDist_pos hxy
  have hpos := Real.rpow_pos_of_pos hρ₀ (1/2:ℝ)
  have hWterm : 0 ≤ ρ₀^(-(1/2:ℝ))*W := by positivity
  have hBterm : 0 ≤ 4*ρ₀^(-α)*B := by positivity
  by_cases hclose : zDist x y ≤ x.1/2
  · have hh := hweighted x hx y hy hz hclose
    have hρpow := Real.rpow_le_rpow hρ₀.le (hρ x hx) (by norm_num : (0:ℝ) ≤ 1/2)
    have hm : ρ₀^(1/2:ℝ)*|f x-f y| ≤ W*zDist x y^α :=
      (mul_le_mul_of_nonneg_right hρpow (abs_nonneg _)).trans hh
    have hq : |f x-f y| ≤ ρ₀^(-(1/2:ℝ))*W*zDist x y^α := by
      have hdiv := (le_div_iff₀ hpos).mpr (by simpa [mul_comm] using hm)
      calc |f x-f y| ≤ W*zDist x y^α/ρ₀^(1/2:ℝ) := hdiv
        _ = _ := by rw [div_eq_mul_inv,← Real.rpow_neg hρ₀.le]; ring
    exact hq.trans (by nlinarith [mul_nonneg hBterm (Real.rpow_nonneg (zDist_nonneg x y) α)])
  · have hfar : ρ₀ ≤ 2*zDist x y := by linarith [hρ x hx,lt_of_not_ge hclose]
    have htwo : (2:ℝ)^α ≤ 2 := by
      calc (2:ℝ)^α ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
           _ = 2 := Real.rpow_one _
    have hpow : ρ₀^α ≤ 2*zDist x y^α := by
      calc ρ₀^α ≤ (2*zDist x y)^α := Real.rpow_le_rpow hρ₀.le hfar hα0
        _ = (2:ℝ)^α*zDist x y^α := Real.mul_rpow (by norm_num) (zDist_nonneg _ _)
        _ ≤ 2*zDist x y^α := mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg (zDist_nonneg _ _) _)
    have hcancel : ρ₀^(-α)*ρ₀^α = 1 := by rw [← Real.rpow_add hρ₀]; simp
    have hfactor := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hρ₀.le (-α))
    rw [hcancel] at hfactor
    have hbig : 2*B ≤ (4*ρ₀^(-α)*B)*zDist x y^α := by
      have hh := mul_le_mul_of_nonneg_left hfactor (show 0 ≤ 2*B by positivity)
      nlinarith
    calc |f x-f y| ≤ |f x|+|f y| := abs_sub _ _
      _ ≤ 2*B := by linarith [hval x hx,hval y hy]
      _ ≤ (4*ρ₀^(-α)*B)*zDist x y^α := hbig
      _ ≤ _ := by nlinarith [mul_nonneg hWterm (Real.rpow_nonneg (zDist_nonneg x y) α)]

/-- Graph node CTX-STRIP, far-edge conversion:
the exact unweighted alpha seminorm is controlled by the source Z and
supremum norms on every carrier at rho >= rho0 > 0. The inequality permits
infinite input seminorms and adds no regularity premise. -/
theorem holderSemi_le_zSemi_away {ρ₀ α : ℝ} {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hρ₀ : 0 < ρ₀) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hρ : ∀ x ∈ S, ρ₀ ≤ x.1) :
    holderSemi α S f ≤ ENNReal.ofReal (ρ₀^(-(1/2:ℝ)))*zSemi α S f+
      ENNReal.ofReal (4*ρ₀^(-α))*supNorm S f := by
  by_cases hZ : zSemi α S f = ⊤
  · rw [hZ,ENNReal.mul_top (by exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hρ₀ _)).ne')]
    simp
  by_cases hB : supNorm S f = ⊤
  · rw [hB,ENNReal.mul_top (by exact (ENNReal.ofReal_pos.mpr (by positivity)).ne')]
    simp
  have hweighted : weightedSemi α S f ≠ ⊤ := ne_top_of_le_ne_top hZ le_add_self
  have hWreal : (weightedSemi α S f).toReal ≤ (zSemi α S f).toReal :=
    ENNReal.toReal_mono hZ le_add_self
  have hh := holderSemi_le_ofReal (fun x hx y hy _ =>
    awayHolder_pair_bound hρ₀ hα0 hα1 ENNReal.toReal_nonneg ENNReal.toReal_nonneg hρ
      (fun _ hx => abs_le_supNorm hB hx)
      (fun _ hx _ hy hz hzρ => (weighted_le_weightedSemi hweighted hx hy hz hzρ).trans
        (mul_le_mul_of_nonneg_right hWreal (Real.rpow_nonneg (zDist_nonneg _ _) _))) x hx y hy)
  apply hh.trans
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal hZ,ENNReal.ofReal_toReal hB]

end CriticalCollapse.CextO2
