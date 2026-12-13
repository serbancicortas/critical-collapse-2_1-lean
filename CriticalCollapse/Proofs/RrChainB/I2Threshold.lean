module

public import CriticalCollapse.Proofs.RrChainB.DeltaTriangle

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set

/-- Graph node RR-63-DC2-I2 (P63-65-RERUNS section 0 and U-4;
RR-63D-C2 section 2.4): the standing loss theta=eta/(40n), 0<eta<=1,
leaves a strictly positive absorption power with the theta loss retained. -/
theorem rr63Dc2I2_sourceLossMargin {n : ℕ} {c theta : ℝ}
    (hn : 4 ≤ n) (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)))
    (ht : theta ∈ Ioc (0 : ℝ) (1/(40*(n : ℝ)))) :
    c^2+theta < 1 ∧ 0 < 2-(c^2+theta)*(c^2+theta+1) := by
  have ht0 : 0 < theta := ht.1
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hnR]
  have htn := (le_div_iff₀ (show 0 < 40*(n : ℝ) by positivity)).mp ht.2
  have hprod : c^2*(2*(n : ℝ)) = 2*(n : ℝ)-1 :=
    (eq_div_iff (show 2*(n : ℝ) ≠ 0 by positivity)).mp hc
  have hx : c^2+theta < 1 := by
    apply (mul_lt_mul_iff_right₀ (show 0 < 2*(n : ℝ) by positivity)).mp
    nlinarith only [htn,hprod]
  refine ⟨hx,?_⟩
  nlinarith only [mul_pos (sub_pos.mpr hx) (show 0 < c^2+theta+2 by positivity)]

/-- Graph node RR-63-DC2-I2 (RR-63D-C2 section 2.4, threshold):
any positive cone cutoff has the graph's precise absorption-threshold
form, with C2 fixed before the cone and exponent retained exactly. -/
theorem rr63Dc2I2_thresholdOfCutoff {U a : ℝ} (hU : 0 < U) (ha : 0 < a) :
    ∃ C2 > 0, ∀ u : ℝ, |u|^a ≤ 1/(2*C2) ↔ |u| ≤ U := by
  let C2 := 1/(2*U^a)
  have hPow : 0 < U^a := Real.rpow_pos_of_pos hU a
  refine ⟨C2,by dsimp [C2]; positivity,?_⟩
  intro u
  have heq : 1/(2*C2) = U^a := by dsimp [C2]; field_simp
  rw [heq]
  exact Real.rpow_le_rpow_iff (abs_nonneg _) hU.le ha

end CriticalCollapse.RrChainB
