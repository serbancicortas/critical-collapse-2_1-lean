module

public import CriticalCollapse.Proofs.BdBondi.Identities
public import CriticalCollapse.Proofs.MiscBGB.CommonBackgroundChart
public import CriticalCollapse.Proofs.RiiOwnerB.ChartSourceBounds

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 Elem MiscBGB BdBondi

set_option autoImplicit false

private theorem partialV_pullback_at {n : ℕ} {D T : Set (ℝ × ℝ)}
    {p : ℝ × ℝ} {f : ℝ × ℝ → ℝ}
    (hp : p ∈ T) (hv : p.2 < 0) (hT : UniqueDiffOn ℝ T)
    (hm : MapsTo (Eiib299.chartW n) T D)
    (hf : DifferentiableWithinAt ℝ f D (Eiib299.chartW n p)) :
    partialV T (f ∘ Eiib299.chartW n) p =
      (2 * (n : ℝ) * |p.2| ^ (2 * n - 1)) *
        partialV D f (Eiib299.chartW n p) := by
  have hd := hf.hasFDerivWithinAt.comp p
    (Eiib299.chartW_hasFDerivAt hv).hasFDerivWithinAt hm
  have he : (0, 2 * (n : ℝ) * |p.2| ^ (2 * n - 1)) =
      (2 * (n : ℝ) * |p.2| ^ (2 * n - 1)) • ((0, 1) : ℝ × ℝ) := by simp
  have he' : partialV T (f ∘ Eiib299.chartW n) p =
      fderivWithin ℝ f D (Eiib299.chartW n p) (0, 2 * (n : ℝ) * |p.2| ^ (2 * n - 1)) := by
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply, Eiib299.chartW,
      ContinuousLinearMap.prod_apply, smul_eq_mul, partialV] using
      DoubleNull.partialV_eq_of_hasFDerivWithinAt hd (hT p hp)
  rw [he, map_smul, smul_eq_mul] at he'
  exact he'

/-- The first two radial scalar jets are invariant under the negative
power chart, including at within-domain boundary points. The second
identity needs a nonzero radial denominator only at the observation point. -/
theorem firstStrip_bondi_radial_power_chart {n : ℕ} (hn : 1 ≤ n)
    {D T : Set (ℝ × ℝ)} {r f R F : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hT : UniqueDiffOn ℝ T)
    (hneg : ∀ p ∈ T, p.2 < 0)
    (hm : MapsTo (Eiib299.chartW n) T D)
    (hr : ContDiffOn ℝ 2 r D) (hf : ContDiffOn ℝ 2 f D)
    (hR : EqOn R (r ∘ Eiib299.chartW n) T)
    (hF : EqOn F (f ∘ Eiib299.chartW n) T)
    {p : ℝ × ℝ} (hp : p ∈ T) (hV : partialV D r (Eiib299.chartW n p) ≠ 0) :
    radial T R F p = radial D r f (Eiib299.chartW n p) ∧
      radial T R (radial T R F) p =
        radial D r (radial D r f) (Eiib299.chartW n p) := by
  let J := fun z : ℝ × ℝ => 2*(n:ℝ)*|z.2|^(2*n-1)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hJ (z : ℝ × ℝ) (hz : z ∈ T) : J z ≠ 0 := by
    dsimp only [J]
    exact (mul_pos (by positivity) (pow_pos (abs_pos.mpr (hneg z hz).ne) _)).ne'
  have hrV (z : ℝ × ℝ) (hz : z ∈ T) : partialV T R z =
      J z * partialV D r (Eiib299.chartW n z) := by
    rw [Calc.partialV_congr hR hz]
    exact partialV_pullback_at hz (hneg z hz) hT hm
      (hr.differentiableOn (by norm_num) _ (hm hz))
  have hfV (z : ℝ × ℝ) (hz : z ∈ T) : partialV T F z =
      J z * partialV D f (Eiib299.chartW n z) := by
    rw [Calc.partialV_congr hF hz]
    exact partialV_pullback_at hz (hneg z hz) hT hm
      (hf.differentiableOn (by norm_num) _ (hm hz))
  have h₁ : EqOn (radial T R F) (radial D r f ∘ Eiib299.chartW n) T := by
    intro z hz
    change partialV T F z / partialV T R z = _
    rw [hfV z hz, hrV z hz, mul_div_mul_left _ _ (hJ z hz)]
    rfl
  have hd : DifferentiableWithinAt ℝ (radial D r f) D (Eiib299.chartW n p) := by
    change DifferentiableWithinAt ℝ (fun q => partialV D f q / partialV D r q) D
      (Eiib299.chartW n p)
    simp only [div_eq_mul_inv]
    have hnum := DoubleNull.differentiableWithinAt_partialV hf hD (hm hp)
    have hden := DoubleNull.differentiableWithinAt_partialV hr hD (hm hp)
    have hinv := (hasFDerivAt_inv (𝕜 := ℝ) hV).comp_hasFDerivWithinAt
      (Eiib299.chartW n p) hden.hasFDerivWithinAt
    exact (hnum.hasFDerivWithinAt.mul hinv).differentiableWithinAt
  refine ⟨h₁ hp, ?_⟩
  change partialV T (radial T R F) p / partialV T R p = _
  rw [Calc.partialV_congr h₁ hp, partialV_pullback_at hp (hneg p hp) hT hm hd, hrV p hp,
    mul_div_mul_left _ _ (hJ p hp)]
  rfl

end CriticalCollapse.Cond
