module

public import CriticalCollapse.Proofs.Mgapp295.Mass

@[expose] public section
namespace CriticalCollapse.Mgapp295
open Set Filter Topology CextO

/-- Graph node MG-APP-MASS, all source clauses
for the actual forward family: the product bound, endpoint mass bound,
strict gap, positive delta margin, and its displayed asymptotic. The two
open quantitative predecessor conclusions remain named explicitly. -/
theorem mgAppMass_family_of_inputs {n : ℕ} {Λ V0 ε₁ C : ℝ}
    {rbg φbg : ℝ × ℝ → ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (MG_APP_DATA : ∀ ε ∈ Ioo 0 ε₁,
      0 < forwardRadius rbg V0 ε ∧
      ContDiffOn ℝ 3 (forwardDatum n rbg φbg V0 ε) (Icc 0 (forwardRadius rbg V0 ε)))
    (MG_APP_MASS_constant_estimate : ∀ ε ∈ Ioo 0 ε₁,
      |Λ| * (forwardRadius rbg V0 ε)^2 *
        Elem.dataGamma (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε)
          (forwardRadius rbg V0 ε) ≤ 1/4)
    (g η : ℝ → ℝ)
    (MG_APP_MASS_gamma_asymptotics :
      ∀ᶠ ε : ℝ in 𝓝[>] 0,
        g ε =
            (4*(Elem.b0c n^2+2)/|Λ|) * |Elem.uEps ε|^(-2 : ℝ) * (1+η ε) ∧
        |η ε| ≤ C * |Elem.uEps ε|^(2-Elem.b0alpha n) ∧
        Elem.dataGamma (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε)
          (forwardRadius rbg V0 ε) = (2 : ℝ)^(ε*(2-ε))*(g ε)^((1-ε)^2)) :
    (∀ ε ∈ Ioo 0 ε₁,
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
        (forwardRadius rbg V0 ε)) ∧
    Tendsto (fun ε : ℝ =>
      ((7/4) / Elem.dataGamma (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε)
        (forwardRadius rbg V0 ε)) / |Elem.uEps ε|^2)
      (𝓝[>] 0) (𝓝 (7*|Λ|/(Elem.b0c n^2+2))) := by
  refine ⟨fun ε hε => mgAppMass_of_inputs hΛ (MG_APP_DATA ε hε).1 (MG_APP_DATA ε hε).2
    (MG_APP_MASS_constant_estimate ε hε),?_⟩
  have hA : 0 < 4*(Elem.b0c n^2+2)/|Λ| := div_pos (by positivity) (abs_pos.mpr hΛ.ne)
  have hh := mgAppMass_margin_asymptotic_of_inputs hA (Elem.b0Par_two_sub_alpha n hn).2.1 g η
    (fun ε => Elem.dataGamma (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε)
      (forwardRadius rbg V0 ε))
    MG_APP_MASS_gamma_asymptotics
  convert hh using 1
  congr 1
  field_simp
  ring

end CriticalCollapse.Mgapp295
