module

public import CriticalCollapse.Proofs.C3Fwd.FrechetJetBridge

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set Filter Topology GtCt14

/-- P53G-CONV (P52-GAPS L249,L268–270), all consequences of a compact
ordered-jet rate: absolute bounds, ordered Cauchy bounds and uniform
convergence of the actual full Frechet jets of the prescribed limit. -/
theorem p53gConv_compact_jet_consequences {D : Set (ℝ × ℝ)}
    (hcomp : IsCompact D) (hD : UniqueDiffOn ℝ D) (n : ℕ)
    {F : ℝ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ} {C χ ε₀ : ℝ}
    (hC : 0 ≤ C) (hχ : 0 < χ) (hε₀ : 0 < ε₀) (hε₀1 : ε₀ ≤ 1)
    (hf : ContDiffOn ℝ n f D)
    (hF : ∀ ε ∈ Ioc 0 ε₀, ContDiffOn ℝ n (F ε) D)
    (hrate : ∀ ε ∈ Ioc 0 ε₀, JetDist n D (F ε) f (C*ε^χ)) :
    (∃ M ≥ 1,
      (∀ ε ∈ Ioc 0 ε₀, ∀ j ≤ n, ∀ p ∈ D,
        ‖iteratedFDerivWithin ℝ j (F ε) D p‖ ≤ M ∧
        ‖iteratedFDerivWithin ℝ j (F ε) D p-iteratedFDerivWithin ℝ j f D p‖ ≤ M*ε^χ) ∧
      (∀ δ ε : ℝ, 0 < δ → δ < ε → ε ≤ ε₀ → ∀ j ≤ n, ∀ p ∈ D,
        ‖iteratedFDerivWithin ℝ j (F δ) D p-iteratedFDerivWithin ℝ j (F ε) D p‖ ≤ M*ε^χ)) ∧
    (∀ j ≤ n, TendstoUniformlyOn (fun ε => iteratedFDerivWithin ℝ j (F ε) D)
      (iteratedFDerivWithin ℝ j f D) (𝓝[>] (0:ℝ)) D) := by
  obtain ⟨B,hB,hb⟩ := p53gConv_compact_jet_bound n hcomp hD hf
  let A := (2:ℝ)^n*C
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let M := 1+B+2*A
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hAM : A ≤ M := by dsimp [M]; linarith
  have h2AM : 2*A ≤ M := by dsimp [M]; linarith
  have hχ0 : 0 ≤ χ := hχ.le
  have hd (ε : ℝ) (hε : ε ∈ Ioc 0 ε₀) (j : ℕ) (hj : j ≤ n) (p : ℝ × ℝ) (hp : p ∈ D) :
      ‖iteratedFDerivWithin ℝ j (F ε) D p-iteratedFDerivWithin ℝ j f D p‖ ≤ A*ε^χ := by
    have hh := p53gConv_frechet_error_of_jetDist hD
      (mul_nonneg hC (Real.rpow_nonneg hε.1.le _)) (hF ε hε) hf (hrate ε hε) j hj p hp
    simpa only [A,mul_assoc] using hh
  have hu (j : ℕ) (hj : j ≤ n) : TendstoUniformlyOn
      (fun ε => iteratedFDerivWithin ℝ j (F ε) D)
      (iteratedFDerivWithin ℝ j f D) (𝓝[>] (0:ℝ)) D := by
    have ht : Tendsto (fun ε : ℝ => A*ε^χ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have hc : ContinuousAt (fun ε : ℝ => A*ε^χ) 0 := by fun_prop
      simpa only [Real.zero_rpow hχ.ne',mul_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
    rw [Metric.tendstoUniformlyOn_iff]
    intro d hdp
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hε₀).filter_mono nhdsWithin_le_nhds,
      ht.eventually (eventually_lt_nhds hdp)] with ε hε hεup hsmall
    intro p hp
    rw [dist_eq_norm,norm_sub_rev]
    exact (hd ε ⟨hε,hεup.le⟩ j hj p hp).trans_lt hsmall
  refine ⟨⟨M,hM,?_,?_⟩,hu⟩
  · intro ε hε j hj p hp
    have he1 := Real.rpow_le_one hε.1.le (hε.2.trans hε₀1) hχ.le
    have hsmall : A*ε^χ ≤ A := by nlinarith only [mul_le_mul_of_nonneg_left he1 hA]
    have hnorm := norm_le_norm_sub_add (iteratedFDerivWithin ℝ j (F ε) D p)
      (iteratedFDerivWithin ℝ j f D p)
    refine ⟨?_,(hd ε hε j hj p hp).trans (mul_le_mul_of_nonneg_right hAM (Real.rpow_nonneg hε.1.le _))⟩
    dsimp only [M]
    linarith only [hd ε hε j hj p hp,hsmall,hnorm,hb j hj p hp,hA]
  · intro δ ε hδ hδε hεle j hj p hp
    have ht := dist_triangle (iteratedFDerivWithin ℝ j (F δ) D p)
      (iteratedFDerivWithin ℝ j f D p) (iteratedFDerivWithin ℝ j (F ε) D p)
    simp only [dist_eq_norm] at ht
    rw [norm_sub_rev (iteratedFDerivWithin ℝ j f D p)] at ht
    have hpw := Real.rpow_le_rpow hδ.le hδε.le hχ.le
    have hdδ := hd δ ⟨hδ,hδε.le.trans hεle⟩ j hj p hp
    have hdε := hd ε ⟨hδ.trans hδε,hεle⟩ j hj p hp
    have hmul := mul_le_mul_of_nonneg_left hpw hA
    have hfinal := mul_le_mul_of_nonneg_right h2AM (Real.rpow_nonneg (hδ.trans hδε).le χ)
    linarith only [ht,hdδ,hdε,hmul,hfinal]

end CriticalCollapse.C3Fwd
