module

public import CriticalCollapse.Proofs.YClass.Basic
public import CriticalCollapse.Proofs.Cext206.HolderOne

@[expose] public section
namespace CriticalCollapse.Cext206
open Set YClass

/-- Graph node CTX-GC(c): a bi-Lipschitz vertex
map transports the one-dimensional weighted quotient by a fixed finite
chain. The coefficient depends only on its slope bounds and α, and the
subdivision count is independent of the datum, pair and interval lengths. -/
theorem ctxGc_vertexWeighted_comp_bound {α c L δ S x y : ℝ} {N : ℕ}
    {g q : ℝ → ℝ} (hα : 0 ≤ α) (hc : 0 < c) (hN : 0 < N)
    (hNc : 2 ≤ c^2*(N:ℝ)) (hS : 0 ≤ S)
    (hg : ContDiffOn ℝ 1 g (Icc 0 δ)) (hg0 : g 0 = 0)
    (hm : MapsTo g (Icc 0 δ) (Icc 0 L))
    (hd : ∀ z ∈ Icc 0 δ, c ≤ derivWithin g (Icc 0 δ) z ∧
      derivWithin g (Icc 0 δ) z ≤ c⁻¹)
    (hq : ∀ z w : ℝ, 0 < z → z ≤ L → 0 ≤ w → w ≤ L →
      0 < |z-w| → |z-w| ≤ z/2 → z^(1/2:ℝ)*|q z-q w| ≤ S*|z-w|^α)
    (hx : x ∈ Ioc 0 δ) (hy : y ∈ Icc 0 δ)
    (hxy : 0 < |x-y|) (hsmall : |x-y| ≤ x/2) :
    x^(1/2:ℝ)*|q (g x)-q (g y)| ≤
      ((N:ℝ)*(c⁻¹)^α/(c/2)^(1/2:ℝ))*S*|x-y|^α := by
  have hδ : 0 < δ := hx.1.trans_le hx.2
  have hxi : x ∈ Icc (0:ℝ) δ := ⟨hx.1.le,hx.2⟩
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) δ := ⟨le_rfl,hδ.le⟩
  have hgl (z : ℝ) (hz : z ∈ Icc (0:ℝ) δ) : c*z ≤ g z := by
    have hh := mul_sub_le_sub_of_le_deriv (hg.differentiableOn (by norm_num))
      (fun t ht => (hd t ht).1) (a := 0) le_rfl hz.1 hz.2
    simpa only [hg0,sub_zero] using hh
  have hnorm : ∀ z ∈ Icc (0:ℝ) δ, ‖derivWithin g (Icc 0 δ) z‖ ≤ c⁻¹ := by
    intro z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (hc.le.trans (hd z hz).1)]
    exact (hd z hz).2
  have hder : ∀ z ∈ Icc (0:ℝ) δ,
      HasDerivWithinAt g (derivWithin g (Icc 0 δ) z) (Icc 0 δ) z :=
    fun z hz => (hg.differentiableOn (by norm_num) z hz).hasDerivWithinAt
  have hlip : |g x-g y| ≤ c⁻¹*|x-y| := by
    have hh := (convex_Icc (0:ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le hder hnorm hy hxi
    simpa only [Real.norm_eq_abs] using hh
  have hyx : x/2 ≤ y := by
    have hh := (le_of_abs_le hsmall)
    linarith
  have hlowx : c*x/2 ≤ g x := by nlinarith [hgl x hxi]
  have hlowy : c*x/2 ≤ g y := by nlinarith [hgl y hy]
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hstep : |g x-g y|/(N:ℝ) ≤ (c*x/2)/2 := by
    apply (div_le_iff₀ hNR).mpr
    have hcN : 2*c⁻¹ ≤ c*(N:ℝ) := by
      calc 2*c⁻¹ = c⁻¹*2 := by ring
           _ ≤ c⁻¹*(c^2*(N:ℝ)) := mul_le_mul_of_nonneg_left hNc (inv_nonneg.mpr hc.le)
           _ = c*(N:ℝ) := by field_simp
    nlinarith [hlip,mul_le_mul_of_nonneg_left hsmall (inv_nonneg.mpr hc.le),
      mul_le_mul_of_nonneg_right hcN hx.1.le]
  have hchain := chain_bound hN hS (div_pos (mul_pos hc hx.1) (by norm_num) : 0 < c*x/2) hq
    hlowx hlowy (hm hxi).2 (hm hy).2 hstep
  have hbase : |g x-g y|/(N:ℝ) ≤ c⁻¹*|x-y| :=
    (div_le_self (abs_nonneg _) hN1).trans hlip
  have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ |g x-g y|/(N:ℝ)) hbase hα
  rw [Real.mul_rpow (inv_nonneg.mpr hc.le) (abs_nonneg _)] at hpow
  have hh := hchain.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hpow hS) hNR.le)
  have hmhalf : (c*x/2)^(1/2:ℝ) = (c/2)^(1/2:ℝ)*x^(1/2:ℝ) := by
    rw [show c*x/2 = (c/2)*x by ring,Real.mul_rpow (by positivity) hx.1.le]
  rw [hmhalf] at hh
  have hcp : 0 < (c/2)^(1/2:ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have he : (N:ℝ)*(S*((c⁻¹)^α*|x-y|^α)) =
      (c/2)^(1/2:ℝ)*(((N:ℝ)*(c⁻¹)^α/(c/2)^(1/2:ℝ))*S*|x-y|^α) := by
    field_simp
  rw [he] at hh
  nlinarith

end CriticalCollapse.Cext206
