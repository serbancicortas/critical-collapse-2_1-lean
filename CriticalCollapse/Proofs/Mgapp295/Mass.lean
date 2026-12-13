module

public import CriticalCollapse.Proofs.Mgapp295.GammaLimit

@[expose] public section
namespace CriticalCollapse.Mgapp295
open Set Filter Topology CextO

/-- Graph node MG-APP-MASS, final implication
(854): the source gamma product bound gives the exact
7/(4 gamma) endpoint mass margin. The missing gamma product estimate
is isolated explicitly; the data-mass inequality is proved internally. -/
theorem mgApp_mass_margin_of_gamma_bound {Λ R : ℝ} {d : ℝ → ℝ}
    (hΛ : Λ < 0) (hR : 0 ≤ R) (hd : ContDiffOn ℝ 1 d (Icc 0 R))
    (hsmall : |Λ| *R^2*Elem.dataGamma R d R ≤ 1/4) :
    Elem.dataMass Λ R d R ≤ 1-(7/4)/Elem.dataGamma R d R ∧
    0 < (7/4:ℝ)/Elem.dataGamma R d R ∧
    Elem.dataMass Λ R d R < 1 ∧
    (7/4:ℝ)/Elem.dataGamma R d R ≤ 1-Elem.dataMass Λ R d R := by
  have hg : 0 < Elem.dataGamma R d R := by
    dsimp only [Elem.dataGamma]
    exact mul_pos (by norm_num) (Elem.dataOmega2_pos R d R)
  have hh := Elem.mgDataMassp hΛ hd (show R ∈ Icc 0 R from ⟨hR,le_rfl⟩)
  have hb : |Λ| *R^2 ≤ (1/4:ℝ)/Elem.dataGamma R d R := (le_div_iff₀ hg).mpr hsmall
  have hmargin : Elem.dataMass Λ R d R ≤ 1-(7/4)/Elem.dataGamma R d R := by
    simp only [div_eq_mul_inv] at hb hh ⊢
    linarith only [hb,hh]
  have hpos : 0 < (7/4:ℝ)/Elem.dataGamma R d R := div_pos (by norm_num) hg
  exact ⟨hmargin,hpos,by linarith only [hmargin,hpos],by linarith only [hmargin]⟩

/-- Graph node MG-APP-MASS: the constant-estimate
predecessor's actual endpoint gamma bound yields the exact mass margin,
strict mass gap, and positive lower bound for delta, in source order. -/
theorem mgAppMass_of_inputs {Λ V0 ε : ℝ} {n : ℕ} {rbg φbg : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hR : 0 < forwardRadius rbg V0 ε)
    (hd : ContDiffOn ℝ 3 (forwardDatum n rbg φbg V0 ε) (Icc 0 (forwardRadius rbg V0 ε)))
    (MG_APP_MASS_constant_estimate :
      |Λ| * (forwardRadius rbg V0 ε)^2 *
        Elem.dataGamma (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε)
          (forwardRadius rbg V0 ε) ≤ 1/4) :
    |Λ| * (forwardRadius rbg V0 ε)^2 *
      Elem.dataGamma (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε)
        (forwardRadius rbg V0 ε) ≤ 1/4 ∧
    Elem.dataMass Λ (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε)
      (forwardRadius rbg V0 ε) ≤
      1 - (7/4) / Elem.dataGamma (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε)
        (forwardRadius rbg V0 ε) ∧
    Elem.dataMass Λ (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε)
      (forwardRadius rbg V0 ε) < 1 ∧
    (7/4) / Elem.dataGamma (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε)
      (forwardRadius rbg V0 ε) ≤
      1 - Elem.dataMass Λ (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε)
        (forwardRadius rbg V0 ε) ∧
    0 < (7/4 : ℝ) / Elem.dataGamma (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε)
      (forwardRadius rbg V0 ε) := by
  have hh := mgApp_mass_margin_of_gamma_bound hΛ hR.le
    (hd.of_le (by norm_num)) MG_APP_MASS_constant_estimate
  exact ⟨MG_APP_MASS_constant_estimate,hh.1,hh.2.2.1,hh.2.2.2,hh.2.1⟩

/-- Graph node MG-APP-MASS, asymptotic margin component
: the displayed positive gamma error power
implies that the source lower mass-gap margin divided by |u_eps|²
converges to 28/A, which is 7|Lambda|/(c²+2) for the source A. -/
theorem mgAppMass_margin_asymptotic_of_inputs {A β C : ℝ}
    (hA : 0 < A) (hβ : 0 < β) (g η G : ℝ → ℝ)
    (MG_APP_MASS_gamma_asymptotics :
      ∀ᶠ ε : ℝ in 𝓝[>] 0,
        g ε = A * |Elem.uEps ε| ^ (-2 : ℝ) * (1 + η ε) ∧
        |η ε| ≤ C * |Elem.uEps ε| ^ β ∧
        G ε = (2 : ℝ) ^ (ε*(2-ε)) * (g ε) ^ ((1-ε)^2)) :
    Tendsto (fun ε : ℝ => ((7/4) / G ε) / |Elem.uEps ε|^2)
      (𝓝[>] 0) (𝓝 (28/A)) := by
  have he := mgApp_error_tendsto_zero hβ η
    (MG_APP_MASS_gamma_asymptotics.mono (fun _ h => h.2.1))
  have hfactor := mgApp_gamma_factor_limit hA η he
  have h1η : Tendsto (fun ε : ℝ => 1+η ε) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] 0) (𝓝 1)).add he
  have hη : Tendsto (fun ε : ℝ => A * (1+η ε)) (𝓝[>] 0) (𝓝 A) := by
    simpa only [mul_one] using h1η.const_mul A
  have hden := hη.mul hfactor
  have hlim : Tendsto (fun ε : ℝ => (7/4 : ℝ) /
      (A * (1+η ε) * ((2 : ℝ) ^ (ε*(2-ε)) *
        (A * |Elem.uEps ε| ^ (-2 : ℝ) * (1+η ε)) ^ (-ε*(2-ε)))))
      (𝓝[>] 0) (𝓝 (28/A)) := by
    convert tendsto_const_nhds.div hden (mul_ne_zero hA.ne' (by norm_num : (1/16 : ℝ) ≠ 0)) using 1
    field_simp
    ring
  apply hlim.congr'
  filter_upwards [MG_APP_MASS_gamma_asymptotics,
    h1η.eventually (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num))]
    with ε hε hepos
  have hu : 0 < |Elem.uEps ε| := by rw [Elem.abs_uEps]; positivity
  have hg : 0 < g ε := by rw [hε.1]; positivity
  have hpow : (1-ε)^2 = 1 + (-ε*(2-ε)) := by ring
  rw [hε.2.2,hpow,Real.rpow_add hg,Real.rpow_one]
  have hcancel : |Elem.uEps ε| ^ (-2 : ℝ) * |Elem.uEps ε|^2 = 1 := by
    rw [Real.rpow_neg (le_of_lt hu)]
    norm_num only [Real.rpow_two]
    exact inv_mul_cancel₀ (pow_ne_zero _ hu.ne')
  rw [hε.1]
  have hne : A * |Elem.uEps ε| ^ (-2 : ℝ) * (1 + η ε) ≠ 0 := by positivity
  field_simp [hu.ne',hA.ne',hne,hepos.ne']
  nlinarith only [hcancel]

end CriticalCollapse.Mgapp295
