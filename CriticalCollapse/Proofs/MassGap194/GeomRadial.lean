module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace CriticalCollapse.MassGap194

open Set

/-- Monotonicity on a closed interval from a nonnegative within-derivative. -/
lemma mono_Icc {u v : ℝ} {f f' : ℝ → ℝ}
    (hd : ∀ t ∈ Icc u v, HasDerivWithinAt f (f' t) (Icc u v) t)
    (h0 : ∀ t ∈ Icc u v, 0 ≤ f' t) : MonotoneOn f (Icc u v) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc u v)
    (fun t ht => (hd t ht).continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
  · rw [interior_Icc] at ht ⊢
    exact (hd t (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self
  · rw [interior_Icc] at ht
    exact h0 t (Ioo_subset_Icc_self ht)

/-- Graph node MG-GEOM (WCC2 l.994-1004), radial step: along a
radial section `t ∈ [u,v]` (radius `ρ`, `ρ(u) = 0`, `ρ' > 0`), with `(B3)` `g' = |Λ| ρ G ρ'`,
`(B2)` `(log G)' ≥ 0`, `(B6)` `2g/G = 1 - M + |Λ|ρ²`, the mass gap `M ≤ 1 - δ` and the centre
values `g(u) = 1`, `G(u) = 2`: `1 ≤ g(v) ≤ 1 + |Λ|ρ(v)²/δ` and `2 ≤ G(v)`. -/
theorem geom_radial {Λ δ u v : ℝ} (hδ : 0 < δ) (huv : u ≤ v)
    {ρ ρ' g G M L : ℝ → ℝ}
    (hρ : ∀ t ∈ Icc u v, HasDerivWithinAt ρ (ρ' t) (Icc u v) t)
    (hρ0 : ∀ t ∈ Icc u v, 0 ≤ ρ t) (hρ'0 : ∀ t ∈ Icc u v, 0 ≤ ρ' t) (hρu : ρ u = 0)
    (hg : ∀ t ∈ Icc u v, HasDerivWithinAt g (|Λ| * ρ t * G t * ρ' t) (Icc u v) t)
    (hG : ∀ t ∈ Icc u v, HasDerivWithinAt (fun s => Real.log (G s)) (L t) (Icc u v) t)
    (hL : ∀ t ∈ Icc u v, 0 ≤ L t) (hGpos : ∀ t ∈ Icc u v, 0 < G t)
    (hB6 : ∀ t ∈ Icc u v, M t = 1 - 2 * g t / G t + |Λ| * ρ t ^ 2)
    (hgap : ∀ t ∈ Icc u v, M t ≤ 1 - δ)
    (hgu : g u = 1) (hGu : G u = 2) :
    1 ≤ g v ∧ g v ≤ 1 + |Λ| * ρ v ^ 2 / δ ∧ 2 ≤ G v := by
  have hu : u ∈ Icc u v := ⟨le_rfl, huv⟩
  have hv : v ∈ Icc u v := ⟨huv, le_rfl⟩
  have hΛ := abs_nonneg Λ
  -- γ̄ ≥ 1
  have hgmono : MonotoneOn g (Icc u v) := mono_Icc hg (fun t ht => by
    have := hρ0 t ht; have := hρ'0 t ht; have := (hGpos t ht).le; positivity)
  have h1 : 1 ≤ g v := hgu ▸ hgmono hu hv huv
  -- γ ≥ 2
  have hGmono : MonotoneOn (fun s => Real.log (G s)) (Icc u v) := mono_Icc hG hL
  have h2 : 2 ≤ G v := by
    have := hGmono hu hv huv
    simp only [hGu] at this
    exact (Real.log_le_log_iff (by norm_num) (hGpos v hv)).1 this
  -- γ̄ ≤ 1 + |Λ|ρ²/δ: `t ↦ g δ / (δ + |Λ|ρ²)` is nonincreasing
  have hden : ∀ t ∈ Icc u v, 0 < δ + |Λ| * ρ t ^ 2 := fun t ht => by positivity
  have hkey : ∀ t ∈ Icc u v, G t * (δ + |Λ| * ρ t ^ 2) ≤ 2 * g t := by
    intro t ht
    have hGt := hGpos t ht
    have e : 2 * g t = G t * (1 - M t + |Λ| * ρ t ^ 2) := by
      rw [hB6 t ht]; field_simp; ring
    rw [e]
    have := hgap t ht
    exact mul_le_mul_of_nonneg_left (by linarith) hGt.le
  have hh : ∀ t ∈ Icc u v, HasDerivWithinAt (fun s => -(g s * δ / (δ + |Λ| * ρ s ^ 2)))
      (-(((|Λ| * ρ t * G t * ρ' t) * δ * (δ + |Λ| * ρ t ^ 2) -
        g t * δ * (|Λ| * ((2 : ℕ) * ρ t ^ (2 - 1) * ρ' t))) / (δ + |Λ| * ρ t ^ 2) ^ 2))
      (Icc u v) t := by
    intro t ht
    have hq := ((hg t ht).mul_const δ).div ((((hρ t ht).pow 2).const_mul |Λ|).const_add δ)
      (hden t ht).ne'
    exact hq.neg
  have hhmono := mono_Icc hh (fun t ht => by
    rw [neg_nonneg]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have hk := hkey t ht
    have hp : 0 ≤ |Λ| * ρ t * ρ' t * δ := by
      have := hρ0 t ht; have := hρ'0 t ht; positivity
    have e : (|Λ| * ρ t * G t * ρ' t) * δ * (δ + |Λ| * ρ t ^ 2) -
        g t * δ * (|Λ| * ((2 : ℕ) * ρ t ^ (2 - 1) * ρ' t)) =
        (|Λ| * ρ t * ρ' t * δ) * (G t * (δ + |Λ| * ρ t ^ 2) - 2 * g t) := by
      push_cast; ring
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos hp (by linarith))
  have h3 := hhmono hu hv huv
  simp only [hgu, hρu] at h3
  have hdv := hden v hv
  have h3' : g v * δ / (δ + |Λ| * ρ v ^ 2) ≤ 1 := by
    have : (1 : ℝ) * δ / (δ + |Λ| * (0 : ℝ) ^ 2) = 1 := by simp [hδ.ne']
    linarith
  rw [div_le_one hdv] at h3'
  refine ⟨h1, ?_, h2⟩
  rw [← sub_nonneg]
  have : 1 + |Λ| * ρ v ^ 2 / δ - g v = (δ + |Λ| * ρ v ^ 2 - g v * δ) / δ := by
    field_simp
  rw [this]
  exact div_nonneg (by linarith) hδ.le

end CriticalCollapse.MassGap194
