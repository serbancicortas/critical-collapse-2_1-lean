module

public import CriticalCollapse.Proofs.Bt233.Smallness

@[expose] public section
namespace CriticalCollapse.P5a288

/-- Graph nodes P5IMP-A1/A2 (P51-P52-IMPROVE L38–40, L128,L147):
the exponent gap turns the improved estimate into the half bootstrap bound. -/
theorem increment_absorption {C x V A δ η z : ℝ}
    (hx : 0 < x) (hV : 0 ≤ V)
    (hsmall : C * x ^ (η-δ) ≤ 1/2)
    (hz : |z| ≤ C * V * x ^ (A+η)) :
    |z| ≤ (1/2 : ℝ) * V * x ^ (A+δ) := by
  have hp : x ^ (A+η) = x ^ (η-δ) * x ^ (A+δ) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  calc
    |z| ≤ C * V * x ^ (A+η) := hz
    _ = (C * x ^ (η-δ)) * (V * x ^ (A+δ)) := by rw [hp]; ring
    _ ≤ (1/2 : ℝ) * (V * x ^ (A+δ)) :=
      mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = _ := by ring

/-- Graph nodes P5IMP-A3/A4 (P51-P52-IMPROVE L38–40,L99,L110):
the improved cubic flux implies the half quadratic bootstrap estimate,
with the exact SM52 product and without dividing by V. -/
theorem energy_absorption {K x U V V₀ A d E : ℝ}
    (hK : 0 ≤ K) (hx : 0 < x) (hxU : x ≤ U) (hV : 0 ≤ V)
    (hVV : V ≤ V₀) (hd : 0 ≤ d)
    (hsmall : K * V₀ * U ^ d ≤ 1/2)
    (hE : E ≤ K * V^3 * x ^ (A+d)) :
    E ≤ (1/2 : ℝ) * V^2 * x ^ A := by
  have hp : x ^ (A+d) = x ^ d * x ^ A := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have hs : K * V * x ^ d ≤ 1/2 := by
    apply le_trans _ hsmall
    gcongr
    exact mul_nonneg hK (hV.trans hVV)
  calc
    E ≤ K * V^3 * x ^ (A+d) := hE
    _ = (K * V * x ^ d) * (V^2 * x ^ A) := by rw [hp]; ring
    _ ≤ (1/2 : ℝ) * (V^2 * x ^ A) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring

/-- Graph node P5IMP-A2 (P51-P52-IMPROVE L128): the lapse exponent
gap is w-delta_2, with precisely the index iw in A2. -/
theorem p5impA2_absorption {C x V w δ z : ℝ} {i : ℕ}
    (hx : 0 < x) (hV : 0 ≤ V)
    (hsmall : C * x ^ (w-δ) ≤ 1/2)
    (hz : |z| ≤ C * V * x ^ (((i:ℝ)+1)*w)) :
    |z| ≤ (1/2 : ℝ) * V * x ^ ((i:ℝ)*w+δ) := by
  apply increment_absorption hx hV hsmall
  convert hz using 1
  congr 2
  ring

/-- Graph node P5IMP-A1 (P51-P52-IMPROVE L147): the radius exponent
gap is delta_2-delta_1; all source indices share the same coefficient. -/
theorem p5impA1_absorption {M x V w δ₁ δ₂ z : ℝ} {i : ℕ}
    (hx : 0 < x) (hV : 0 ≤ V)
    (hsmall : M * x ^ (δ₂-δ₁) ≤ 1/2)
    (hz : |z| ≤ M * V * x ^ (((i:ℝ)+1)*w+1+δ₂)) :
    |z| ≤ (1/2 : ℝ) * V * x ^ (((i:ℝ)+1)*w+1+δ₁) :=
  increment_absorption hx hV hsmall hz

end CriticalCollapse.P5a288
