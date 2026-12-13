module

public import CriticalCollapse.Proofs.BnChainD.Inverse
public import CriticalCollapse.Proofs.BnChainD.InverseJets
public import CriticalCollapse.Proofs.BnChainD.UniformAlgebra

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology

/-- Graph node BNC-07, C² inverse convergence
: C² convergence of the radial maps,
the common positive slope lower bound and the source's classical
inverse regularity imply uniform convergence of all inverse jets
through order two on the entire closed radius interval. The
inverse formulas are derived, not assumed. -/
theorem bnc07_inverse_c2 {a b H c : ℝ} (hab : a < b) (hH : 0 < H) (hc : 0 < c)
    {rn ξn : ℕ → ℝ → ℝ} {r ξ : ℝ → ℝ}
    (hrn : ∀ n, ContDiffOn ℝ 2 (rn n) (Icc a b))
    (hr : ContDiffOn ℝ 2 r (Icc a b))
    (hξn : ∀ n, ContDiffOn ℝ 2 (ξn n) (Icc 0 H))
    (hξ : ContDiffOn ℝ 2 ξ (Icc 0 H))
    (hmn : ∀ n, MapsTo (ξn n) (Icc 0 H) (Icc a b))
    (hm : MapsTo ξ (Icc 0 H) (Icc a b))
    (hen : ∀ n, ∀ ρ ∈ Icc 0 H, rn n (ξn n ρ)=ρ)
    (he : ∀ ρ ∈ Icc 0 H, r (ξ ρ)=ρ)
    (hlown : ∀ n, ∀ x ∈ Icc a b, c ≤ derivWithin (rn n) (Icc a b) x)
    (hlow : ∀ x ∈ Icc a b, c ≤ derivWithin r (Icc a b) x)
    (hconv : ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (rn n) (Icc a b))
      (iteratedDerivWithin j r (Icc a b)) atTop (Icc a b)) :
    ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (ξn n) (Icc 0 H))
      (iteratedDerivWithin j ξ (Icc 0 H)) atTop (Icc 0 H) := by
  have huv := uniqueDiffOn_Icc hab
  have h₀ : TendstoUniformlyOn ξn ξ atTop (Icc 0 H) := by
    apply bnc07_inverse_uniform hc hr.continuousOn
      (fun x hx => (hr.differentiableOn (by norm_num) x hx).hasDerivWithinAt)
      hlow hm hmn he hen
    simpa only [iteratedDerivWithin_zero] using hconv 0 (by omega)
  have hcont (j : ℕ) (hj : j ≤ 2) :
      UniformContinuousOn (iteratedDerivWithin j r (Icc a b)) (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (hr.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) huv)
  have hcomp (j : ℕ) (hj : j ≤ 2) := bnc07_composition_uniform
    (hcont j hj) (hconv j hj) h₀ hm hmn
  have h₁ : TendstoUniformlyOn
      (fun n ρ => derivWithin (rn n) (Icc a b) (ξn n ρ))
      (fun ρ => derivWithin r (Icc a b) (ξ ρ)) atTop (Icc 0 H) := by
    simpa only [iteratedDerivWithin_one] using hcomp 1 (by omega)
  have hInv := bnc07_uniform_reciprocal hc
    (fun n ρ hρ => hlown n (ξn n ρ) (hmn n hρ))
    (fun ρ hρ => hlow (ξ ρ) (hm hρ)) h₁
  have hci : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  have hIb (ρ : ℝ) (hρ : ρ ∈ Icc 0 H) :
      |(derivWithin r (Icc a b) (ξ ρ))⁻¹| ≤ c⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr (hc.trans_le (hlow (ξ ρ) (hm hρ))))]
    exact inv_anti₀ hc (hlow (ξ ρ) (hm hρ))
  have hInv2 := bnc07_uniform_product hci hci hIb hIb hInv hInv
  have hIb2 (ρ : ℝ) (hρ : ρ ∈ Icc 0 H) :
      |(derivWithin r (Icc a b) (ξ ρ))⁻¹*(derivWithin r (Icc a b) (ξ ρ))⁻¹| ≤ c⁻¹*c⁻¹ := by
    rw [abs_mul]
    exact mul_le_mul (hIb ρ hρ) (hIb ρ hρ) (abs_nonneg _) hci
  have hInv3 := bnc07_uniform_product (mul_nonneg hci hci) hci hIb2 hIb hInv2 hInv
  have hIb3 (ρ : ℝ) (hρ : ρ ∈ Icc 0 H) :
      |(derivWithin r (Icc a b) (ξ ρ))⁻¹*(derivWithin r (Icc a b) (ξ ρ))⁻¹*
        (derivWithin r (Icc a b) (ξ ρ))⁻¹| ≤ c⁻¹*c⁻¹*c⁻¹ := by
    rw [abs_mul]
    exact mul_le_mul (hIb2 ρ hρ) (hIb ρ hρ) (abs_nonneg _) (mul_nonneg hci hci)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hr.continuousOn_iteratedDerivWithin (by norm_num : (2:WithTop ℕ∞) ≤ 2) huv)
  let M := max B 0
  have hM : 0 ≤ M := le_max_right _ _
  have hsecBound (ρ : ℝ) (hρ : ρ ∈ Icc 0 H) :
      |-iteratedDerivWithin 2 r (Icc a b) (ξ ρ)| ≤ M := by
    simpa only [abs_neg,← Real.norm_eq_abs] using (hB (ξ ρ) (hm hρ)).trans (le_max_left B 0)
  have hsecond := bnc07_uniform_product hM (mul_nonneg (mul_nonneg hci hci) hci)
    hsecBound hIb3 (hcomp 2 (by omega)).neg hInv3
  have hformula (f g : ℝ → ℝ) (hf : ContDiffOn ℝ 2 f (Icc a b))
      (hg : ContDiffOn ℝ 2 g (Icc 0 H)) (hmap : MapsTo g (Icc 0 H) (Icc a b))
      (hid : ∀ ρ ∈ Icc 0 H, f (g ρ)=ρ)
      (hlo : ∀ x ∈ Icc a b, c ≤ derivWithin f (Icc a b) x) :=
    bnc07_inverse_jets hab hH hf hg hmap hid (fun x hx => hc.trans_le (hlo x hx))
  intro j hj
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl | rfl | rfl
  · simpa only [iteratedDerivWithin_zero] using h₀
  · apply (hInv.congr (Eventually.of_forall (fun n ρ hρ => ?_))).congr_right (fun ρ hρ => ?_)
    · simpa only [iteratedDerivWithin_one,one_div] using
        (hformula (rn n) (ξn n) (hrn n) (hξn n) (hmn n) (hen n) (hlown n) ρ hρ).1.symm
    · simpa only [iteratedDerivWithin_one,one_div] using
        (hformula r ξ hr hξ hm he hlow ρ hρ).1.symm
  · apply (hsecond.congr (Eventually.of_forall (fun n ρ hρ => ?_))).congr_right (fun ρ hρ => ?_)
    · rw [(hformula (rn n) (ξn n) (hrn n) (hξn n) (hmn n) (hen n) (hlown n) ρ hρ).2]
      simp only [Pi.neg_apply]
      ring
    · rw [(hformula r ξ hr hξ hm he hlow ρ hρ).2]
      ring

end CriticalCollapse.BnChainD
