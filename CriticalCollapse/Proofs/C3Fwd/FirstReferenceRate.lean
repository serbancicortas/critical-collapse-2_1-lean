module

public import CriticalCollapse.Proofs.C3Fwd.NormalReferenceRates
public import CriticalCollapse.Proofs.C3Fwd.JetErrorClosure

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set Filter Topology GtCt14

/-- P53G-CONV (P52-GAPS L268–270), first errors against the same limit.
The actual first Frechet Cauchy estimates pass to that limit and control
both ordered coordinate derivatives with the same power rate. -/
theorem p53gConv_first_reference_rate {D : Set (ℝ × ℝ)}
    (hD : UniqueDiffOn ℝ D) {F : ℝ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    {C χ ε₀ : ℝ}
    (hCauchy : ∀ δ ε : ℝ, 0 < δ → δ < ε → ε ≤ ε₀ → ∀ j ≤ 1, ∀ p ∈ D,
      ‖iteratedFDerivWithin ℝ j (F δ) D p-iteratedFDerivWithin ℝ j (F ε) D p‖ ≤ C*ε^χ)
    (hlimit : ∀ j ≤ 1, TendstoUniformlyOn
      (fun ε => iteratedFDerivWithin ℝ j (F ε) D)
      (iteratedFDerivWithin ℝ j f D) (𝓝[>] (0:ℝ)) D) :
    ∀ ε ∈ Ioc 0 ε₀, JetDist 1 D (F ε) f (C*ε^χ) := by
  have hrate (j : ℕ) (hj : j ≤ 1) := p53gConv_rate_of_ordered_Cauchy
    (fun δ ε hδ hδε hεε₀ p hp => hCauchy δ ε hδ hδε hεε₀ j hj p hp)
    (fun p hp => (hlimit j hj).tendsto_at hp)
  intro ε hε
  refine ⟨fun p hp => ?_,fun p hp => ?_,fun p hp => ?_⟩
  · simpa only [← dist_eq_norm,dist_iteratedFDerivWithin_zero,Real.dist_eq]
      using hrate 0 (by omega) ε hε p hp
  all_goals
    have hh := hrate 1 le_rfl ε hε p hp
    rw [← dist_eq_norm,dist_iteratedFDerivWithin_one _ _ (hD p hp) (hD p hp),dist_eq_norm] at hh
  · change |(fderivWithin ℝ (F ε) D p-fderivWithin ℝ f D p) (1,0)| ≤ C*ε^χ
    have hb : |(fderivWithin ℝ (F ε) D p-fderivWithin ℝ f D p) (1,0)| ≤
        ‖fderivWithin ℝ (F ε) D p-fderivWithin ℝ f D p‖ := by
      simpa only [Real.norm_eq_abs,Prod.norm_def,norm_one,norm_zero,max_eq_left zero_le_one,mul_one]
        using (ContinuousLinearMap.le_opNorm (fderivWithin ℝ (F ε) D p-fderivWithin ℝ f D p) (1,0))
    exact hb.trans hh
  · change |(fderivWithin ℝ (F ε) D p-fderivWithin ℝ f D p) (0,1)| ≤ C*ε^χ
    have hb : |(fderivWithin ℝ (F ε) D p-fderivWithin ℝ f D p) (0,1)| ≤
        ‖fderivWithin ℝ (F ε) D p-fderivWithin ℝ f D p‖ := by
      simpa only [Real.norm_eq_abs,Prod.norm_def,norm_one,norm_zero,max_eq_right zero_le_one,mul_one]
        using (ContinuousLinearMap.le_opNorm (fderivWithin ℝ (F ε) D p-fderivWithin ℝ f D p) (0,1))
    exact hb.trans hh

end CriticalCollapse.C3Fwd
