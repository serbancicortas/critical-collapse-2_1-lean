module

public import CriticalCollapse.Proofs.P51x289.Low
public import CriticalCollapse.Proofs.P51x289.Bootstrap
public import CriticalCollapse.Proofs.P5a288.Flux

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set

/-- Graph node P:main-proposition-exterior-region#difference-pointwise-du,
source L2267–2271: the full A4 difference energy controls the L1 norm of
every pure jet, including order k, with the exact V^(3/2) weight. -/
theorem difference_pure_integral_of_a4 {k : ℕ} {a ε T χ w η₄ : ℝ}
    {Φ : ℝ × ℝ → ℝ} (hε : 0 < ε)
    (hD : UniqueDiffOn ℝ (Icc a (-ε) ×ˢ Icc 0 T))
    (hΦ : ContDiffOn ℝ k Φ (Icc a (-ε) ×ˢ Icc 0 T))
    (hA4 : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
      P51x289.outgoingDifferenceEnergy (Icc a (-ε) ×ˢ Icc 0 T) Φ ε i u V ≤
        ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) :
    ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
      (∫ t in 0..V, |((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[i+1] Φ) (u,t)|) ≤
        ε^χ*V^(3/2:ℝ)*|u|^((i:ℝ)*w+η₄) := by
  intro u hu V hV i hi
  let D := Icc a (-ε) ×ˢ Icc 0 T
  let q := fun t => ((partialV D)^[i+1] Φ) (u,t)
  have hq : ContinuousOn q (Icc 0 V) :=
    (Calc.contDiffOn_iterate_partialV hD (i+1) 0
      (hΦ.of_le (by exact_mod_cast (show 0+(i+1) ≤ k by omega)))).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨hu,ht.1,ht.2.trans hV.2⟩)
  have hbulk : 0 ≤ ∫ s in u..(-ε), ∫ t in 0..V,
      |s|⁻¹*(((partialV D)^[i+1] Φ) (s,t))^2 := by
    apply intervalIntegral.integral_nonneg hu.2
    intro s hs
    exact intervalIntegral.integral_nonneg hV.1 (fun t ht => by positivity)
  have hflux : (∫ t in 0..V, (q t)^2) ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄) := by
    have hh := hA4 u hu V hV i hi
    unfold P51x289.outgoingDifferenceEnergy at hh
    linarith
  have hcs := P5a288.integral_sq_le_length_mul_integral_sq hV.1 hq.abs
  simp only [sq_abs] at hcs
  have hvpow : (V^(3/2:ℝ))^2 = V^3 := by
    rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hV.1]
    norm_num
  have he : ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄) =
      (ε^χ*|u|^((i:ℝ)*w+η₄))^2*V^2 := by
    rw [show 2*χ = χ*2 by ring,Real.rpow_mul hε.le,Real.rpow_two,
      show 2*(i:ℝ)*w+2*η₄ = ((i:ℝ)*w+η₄)*2 by ring,
      Real.rpow_mul (abs_nonneg u),Real.rpow_two]
    ring
  rw [he] at hflux
  have hh := hcs.trans (mul_le_mul_of_nonneg_left hflux hV.1)
  have hb : (∫ t in 0..V, |q t|)^2 ≤
      (ε^χ*V^(3/2:ℝ)*|u|^((i:ℝ)*w+η₄))^2 := by
    nlinarith [hvpow]
  have hn : 0 ≤ ε^χ*V^(3/2:ℝ)*|u|^((i:ℝ)*w+η₄) := mul_nonneg (mul_nonneg (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg hV.1 _)) (Real.rpow_nonneg (abs_nonneg u) _)
  nlinarith

end CriticalCollapse.ExtOwnerC
