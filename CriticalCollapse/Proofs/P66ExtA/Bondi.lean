module

public import CriticalCollapse.Proofs.P66ExtA.Taylor
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set
open scoped ContDiff

/-- Graph node P:exterior-region-epsilon-proposition#bondi-c3-exterior
( C3, third n-phi row): the corrected radial transport
identity upgrades n-phi from C2 to C3 on the actual radial interval.
The scalar radial derivative p and gammabar need only be C2. This avoids
an extra C4 scalar hypothesis, including at the interval endpoints. -/
theorem bondiN_contDiffOn_three {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    {N g p : ℝ → ℝ}
    (hN : ContDiffOn ℝ 2 N S) (hg : ContDiffOn ℝ 2 g S)
    (hp : ContDiffOn ℝ 2 p S) (hρ : ∀ ρ ∈ S, ρ ≠ 0)
    (hTransport : ∀ ρ ∈ S,
      derivWithin N S ρ = (g ρ * p ρ / 2 - N ρ) / (2 * ρ)) :
    ContDiffOn ℝ 3 N S := by
  have hR : ContDiffOn ℝ 2 (fun ρ => (g ρ * p ρ / 2 - N ρ) / (2 * ρ)) S :=
    (((hg.mul hp).div_const 2).sub hN).div
      (contDiffOn_const.mul contDiffOn_id) (fun ρ hρS => mul_ne_zero (by norm_num) (hρ ρ hρS))
  have hd : ContDiffOn ℝ 2 (derivWithin N S) S :=
    hR.congr (fun ρ hρS => hTransport ρ hρS)
  rw [show (3 : ℕ∞ω) = 2 + 1 from rfl, contDiffOn_succ_iff_derivWithin hS]
  exact ⟨hN.differentiableOn (by norm_num), by norm_num, hd⟩

/-- Graph node P:exterior-region-epsilon-proposition#bondi-c3-exterior
( C3): the corrected first n-phi transport formula has
weight |u|^-2. Here x=|u|, radius>=x/C, gammabar<=C, phi_r<=C/x,
and n-phi<=C/x. The bound is quantitative and uses no derivative of n-phi. -/
theorem bondiN_first_bound {x C ρ g p N : ℝ}
    (hx : 0 < x) (hC : 1 ≤ C) (hr : x/C ≤ ρ)
    (hg : |g| ≤ C) (hp : |p| ≤ C/x) (hN : |N| ≤ C/x) :
    |(g*p/2-N)/(2*ρ)| ≤ C ^ 3 / x ^ 2 := by
  have hC0 : 0 < C := by linarith
  have hr0 : 0 < ρ := lt_of_lt_of_le (div_pos hx hC0) hr
  rw [abs_div, abs_of_pos (mul_pos (by norm_num) hr0)]
  apply (div_le_iff₀ (mul_pos (by norm_num) hr0)).mpr
  have hb : |g*p/2-N| ≤ C^2/(2*x) + C/x := by
    calc
      _ ≤ |g*p/2| + |N| := abs_sub _ _
      _ = |g| * |p|/2 + |N| := by rw [abs_div, abs_mul]; norm_num
      _ ≤ C*(C/x)/2 + C/x := by gcongr
      _ = _ := by ring
  have hlow : C^3/x^2*(2*(x/C)) ≤ C^3/x^2*(2*ρ) := by gcongr
  have hnum : C^2/(2*x) + C/x ≤ C^3/x^2*(2*(x/C)) := by
    field_simp
    nlinarith [sq_nonneg C, mul_nonneg (sub_nonneg.mpr hC) (sq_nonneg C)]
  exact hb.trans (hnum.trans hlow)

end CriticalCollapse.P66ExtA
