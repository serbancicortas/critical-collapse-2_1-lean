module

public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.FrozenM1
public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.FirstStripM2
public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.RegionIRows
public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.LowerCut

public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.FrozenRowConstants

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 DoubleNull Elem Geom NCData
open FirstStripFrozen (hHatFn dVh3 dVh4)
set_option autoImplicit false

/-- Proposition 6.2 at the corrected frozen cut. All clauses hold on one
family with one estimate constant, with lower M4 partner existence expressed
as its equivalent strict endpoint comparison. -/
theorem mainNoncollapsing_frozenRowsAndEndpoint
    (hExterior : Skel.P_exterior_region_epsilon_proposition)
    (hFirst : Skel.P_region_ii_epsilon_part_1_proposition)
    (hSecond : Skel.P_region_ii_epsilon_part_2_proposition)
    (hRegion : Skel.P_region_i_epsilon_proposition)
    (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ : ℝ) (hΛ : Λ < 0) :
    ∀ (Cbg : ℝ), Cbg > 0 → ∃ (η₀ : ℝ), η₀ > 0 ∧ ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
      ∃ (U VStar C : ℝ), U > 0 ∧ VStar > 0 ∧ C > 0 ∧
      ∀ uIn ∈ Set.Ico (-U) 0, ∀ V₀ ∈ Set.Ioc 0 VStar, ∀ Ω2 r φ Ω2V rV φV : ℝ × ℝ → ℝ,
      IsSection3to5Background n c Λ uIn V₀ Cbg Ω2 r φ Ω2V rV φV →
      ∃ VSharp ∈ Set.Ioc (0 : ℝ) V₀, ∃ (rIn : ℝ), rIn > 0 ∧ ∃ φd0 : ℝ → ℝ,
      rIn ≤ rV (uIn, V₀) ∧
      ContDiffOn ℝ 3 φd0 (Set.Icc 0 rIn) ∧
      (∀ v, (uIn, v) ∈ regionI c Λ uIn ∪ regionII c Λ uIn →
        r (uIn, v) ≤ rIn → φ (uIn, v) = φd0 (r (uIn, v))) ∧
      (∀ V, (uIn, V) ∈ regionIIV n c Λ uIn ∪
          {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀} →
        rV (uIn, V) ≤ rIn → φV (uIn, V) = φd0 (rV (uIn, V))) ∧
      ∃ (ε₀ C_in : ℝ), ε₀ > 0 ∧ C_in > 0 ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        let uEps := uEpsVal ε
        let cε := (1 - ε) * c
        let αε := alphaC cε
        let α := alphaC c
        let N : ℝ := n
        let nε : ℝ := 1 / (2 * (1 - cε ^ 2))
        let vEps := vCurve cε Λ uEps
        let VEps := coordV n vEps
        let D_bg := regionI c Λ uIn ∪ regionII c Λ uIn
        let P_bg := regionIIV n c Λ uIn ∪
          {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀}
        let P_bg_full :=
          {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ coordV n p.1 ≤ p.2 ∧ p.2 ≤ V₀}
        let Ω2V_full : ℝ × ℝ → ℝ := fun p =>
          if p.2 < 0 then 2 * N * |p.2| ^ (2 * N - 1) * Ω2 (p.1, -|p.2| ^ (2 * N))
          else Ω2V p
        let rV_full : ℝ × ℝ → ℝ := fun p =>
          if p.2 < 0 then r (p.1, -|p.2| ^ (2 * N)) else rV p
        let φV_full : ℝ × ℝ → ℝ := fun p =>
          if p.2 < 0 then φ (p.1, -|p.2| ^ (2 * N)) else φV p
        let RIε := regionIEpsSet c Λ uIn ε
        let S1 := regionIIEpsS1Set c Λ uIn ε
        let D1 := RIε ∪ S1
        let coordVε : ℝ → ℝ := coordVEpsMap c ε
        let S1V := (fun p : ℝ × ℝ => (p.1, coordVε p.2)) '' S1
        let tildeV : ℝ → ℝ := tildeVMap P_bg_full c uEps ε Ω2V_full rV_full
        let tildeVEps := tildeV VEps
        let tildeV₀ := tildeV V₀
        let S2V := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ VEps ≤ p.2 ∧ p.2 ≤ 0}
        let S2T := (fun p : ℝ × ℝ => (p.1, tildeV p.2)) '' S2V
        let RExtT := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ 0 ≤ p.2 ∧ p.2 ≤ tildeV₀}
        let PT := S2T ∪ RExtT
        let RExtSharp := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ 0 ≤ p.2 ∧ p.2 ≤ VSharp}
        ∃ Ω2ε rε φε Ω2Veε rVeε φVeε Ω2Tε rTε φTε : ℝ × ℝ → ℝ, ∃ φdε : ℝ → ℝ,
          let Hhat : ℝ → ℝ := hHatFn c Λ uIn ε r
          let uCVε : ℝ → ℝ := fun W => uCurve cε Λ (-|W| ^ (2 * nε))
          -- (M1) Glued `C³` solution on `ℛ^I_ε ∪ ℛ^II_ε ∪ ℛ^Ext_ε` and Def. 6.1 data
          uIn < uEps ∧
          VSharp ≤ tildeV₀ ∧
          rIn ≤ rTε (uIn, VSharp) ∧
          IsDoubleNullSolution 3 Λ D1 Ω2ε rε φε ∧
          HasCenterData D1 (phiCenterLog cε) Ω2ε rε φε ∧
          (∀ v, (uEps, v) ∈ D1 → rε (uEps, v) = r (uEps, v) ∧
            φε (uEps, v) = (1 - ε) * φ (uEps, v)) ∧
          (∀ p ∈ D1, 0 < partialV D1 rε p) ∧
          IsDoubleNullSolution 3 Λ S1V Ω2Veε rVeε φVeε ∧
          (∀ p ∈ S1, rVeε (p.1, coordVε p.2) = rε p ∧ φVeε (p.1, coordVε p.2) = φε p ∧
            Ω2Veε (p.1, coordVε p.2) = 2 * nε * |coordVε p.2| ^ (2 * nε - 1) * Ω2ε p) ∧
          (∀ p ∈ S1V, 0 < rVeε p ∧ 0 < partialV S1V rVeε p) ∧
          IsDoubleNullSolution 3 Λ PT Ω2Tε rTε φTε ∧
          (∀ p ∈ PT, 0 < rTε p ∧ 0 < partialV PT rTε p) ∧
          (∀ u ∈ Set.Icc uIn uEps,
            rTε (u, tildeVEps) = rε (u, vEps) ∧ φTε (u, tildeVEps) = φε (u, vEps) ∧
            Ω2Tε (u, tildeVEps) * deriv tildeV VEps =
              2 * N * |VEps| ^ (2 * N - 1) * Ω2ε (u, vEps)) ∧
          (∀ V ∈ Set.Icc VEps V₀,
            rTε (uEps, tildeV V) = rV_full (uEps, V) ∧
            φTε (uEps, tildeV V) = (1 - ε) * φV_full (uEps, V) ∧
            Ω2Tε (uEps, tildeV V) = |uEps| ^ (-(ε * c ^ 2 * (2 - ε))) * Ω2V_full (uEps, V)) ∧
          -- (M2) Weighted `C³` estimates on `ℛ^I_ε`, `S₁`, `S₂`, `ℛ^Ext_ε`
          (∀ p ∈ RIε,
            let φtε : ℝ × ℝ → ℝ := fun q => φε q - garfinklePhi cε q
            let γε := lapseGamma D1 Ω2ε rε
            let γGε := garfinkleGamma cε
            let lΩε : ℝ × ℝ → ℝ := fun q => Real.log (Ω2ε q)
            let lΩGε : ℝ × ℝ → ℝ := fun q => Real.log (garfinkleOmega2 cε q)
            let γBarε := lapseGammaBar D1 rε
            let e₁ε : ℝ := e1Exponent cε
            C⁻¹ * |γGε p| ≤ |γε p| ∧ |γε p| ≤ C * |γGε p| ∧
            C⁻¹ * (|p.1| - |p.2|) ≤ rε p ∧ rε p ≤ C * (|p.1| - |p.2|) ∧
            |φtε p| ≤ C * (rε p * |p.1| ^ e₁ε) ∧
            |partialU D1 φtε p| ≤ C * |p.1| ^ e₁ε ∧
            |partialV D1 lΩε p - partialV D1 lΩGε p| ≤
              C * (|p.1| ^ ((3 / 2 : ℝ) + αε / (2 * cε ^ 2) - αε) /
                  |p.2| ^ (1 / 2 : ℝ)) +
                (if uEps < p.2 then C * ε * |uEps| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 1)
                  else 0) ∧
            |partialV D1 (partialV D1 (partialV D1 rε)) p| ≤
              C * (|p.1| ^ (cε ^ 2 + 2) * |p.2| ^ (-cε ^ 2 - 2)) ∧
            |partialV D1 (partialV D1 (partialV D1 φtε)) p| ≤
              C * (|p.1| ^ (cε ^ 2 + 1) * |p.2| ^ (-cε ^ 2 - 2)) ∧
            |partialV D1 (partialV D1 (partialV D1 lΩε)) p -
                partialV D1 (partialV D1 (partialV D1 lΩGε)) p| ≤
              C * (|p.1| ^ (cε ^ 2 + 1) * |p.2| ^ (-cε ^ 2 - 2)) +
                (if uEps < p.2 then C * ε * |uEps| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 3)
                  else 0) ∧
            |bondiDr1 D1 rε γε p| ≤ C * (|p.1 / p.2| ^ (cε ^ 2) * |p.2| ^ (-1 : ℝ)) ∧
            |bondiDr2 D1 rε γε p| ≤ C * (|p.1 / p.2| ^ (cε ^ 2) * |p.2| ^ (-2 : ℝ)) ∧
            |bondiDr3 D1 rε γε p| ≤ C * (|p.1 / p.2| ^ (cε ^ 2) * |p.2| ^ (-3 : ℝ)) ∧
            |γBarε p| ≤ C ∧
            |bondiDr1 D1 rε γBarε p| ≤ C * (rε p * |p.1 / p.2| ^ (cε ^ 2)) ∧
            |bondiDr2 D1 rε γBarε p| ≤
              C * (|p.1 / p.2| ^ (cε ^ 2) * |p.1| * |p.2| ^ (-1 : ℝ)) ∧
            |bondiDr3 D1 rε γBarε p| ≤
              C * (|p.1 / p.2| ^ (cε ^ 2) * |p.1| * |p.2| ^ (-2 : ℝ)) ∧
            |bondiDr1 D1 rε φε p| ≤ C * |p.1 * p.2| ^ (-(1 / 2) : ℝ) ∧
            |bondiDr2 D1 rε φε p| ≤
              C * (|p.1| ^ (-(1 / 2) : ℝ) * |p.2| ^ (-(3 / 2) : ℝ)) ∧
            |bondiDr3 D1 rε φε p| ≤
              C * (|p.1| ^ (-(1 / 2) : ℝ) * |p.2| ^ (-(5 / 2) : ℝ))) ∧
          (∀ p ∈ S1V,
            let γVeε := lapseGamma S1V Ω2Veε rVeε
            let lΩVeε : ℝ × ℝ → ℝ := fun q => Real.log (Ω2Veε q)
            let lΩVh : ℝ × ℝ → ℝ := fun q => lΩVeε q - Hhat q.2
            C⁻¹ * |p.1| ≤ rVeε p ∧ rVeε p ≤ C * |p.1| ∧
            C⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * nε - 1) * |p.1| ^ (-cε ^ 2))⁻¹ ≤ γVeε p ∧
            γVeε p ≤ C * (|p.1| ^ 2 + |p.2| ^ (2 * nε - 1) * |p.1| ^ (-cε ^ 2))⁻¹ ∧
            C⁻¹ * |p.1| ^ (cε ^ 2) ≤ Ω2Veε p ∧ Ω2Veε p ≤ C * |p.1| ^ (cε ^ 2) ∧
            (p.2 ≠ coordVε uEps →
              |dVh3 S1V Hhat rVeε p| ≤ C * (|p.1| ^ (3 * cε ^ 2 + 4) +
                |p.1| ^ (cε ^ 2 + 2) * |p.2| ^ (nε - 2) * |uCVε p.2| ^ (-(1 / 2) : ℝ) +
                |p.2| ^ (2 * nε - 3)) ∧
              |dVh3 S1V Hhat lΩVh p| ≤ C * (|p.1| ^ (3 * cε ^ 2 + 3) +
                |p.2| ^ (nε - 2) * |uCVε p.2| ^ (-(1 / 2) : ℝ) +
                |p.2| ^ (nε - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
              |dVh4 S1V Hhat rVeε p| ≤ C * (|p.1| ^ (4 * cε ^ 2 + 5) +
                |p.1| ^ (cε ^ 2 + 2) * |p.2| ^ (nε - 2) * |uCVε p.2| ^ (-(1 / 2) : ℝ) +
                |p.2| ^ (nε - 3)))) ∧
          (∀ p ∈ S2V,
            let q : ℝ × ℝ := (p.1, tildeV p.2)
            let lΩTε : ℝ × ℝ → ℝ := fun q' => Real.log (Ω2Tε q')
            C⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |q.2| ^ (2 * N - 1)) ≤ partialV PT rTε q ∧
            partialV PT rTε q ≤ C * (|p.1| ^ (c ^ 2 + 2) + |q.2| ^ (2 * N - 1)) ∧
            C⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω2Tε q ∧ Ω2Tε q ≤ C * |p.1| ^ (c ^ 2) ∧
            |partialV PT (partialV PT (partialV PT lΩTε)) q| ≤
              C * |uEps| ^ (-(1 / (4 * N - 2))) *
                (|p.1| ^ (3 * c ^ 2 + 3) + |q.2| ^ (N - 2 - N / (c ^ 2 + 2)) +
                  |q.2| ^ (N - 3) * |uEps| ^ (-(1 / 2) : ℝ)) ∧
            |partialV PT (partialV PT (partialV PT (partialV PT rTε))) q| ≤
              C * |uEps| ^ (-(1 / (4 * N - 2))) *
                (|p.1| ^ (4 * c ^ 2 + 5) +
                  |p.1| ^ (c ^ 2 + 2) * |q.2| ^ (N - 2 - N / (c ^ 2 + 2)) +
                  |q.2| ^ (N - 3) +
                  (|p.1| ^ (c ^ 2 + 2) + |q.2| ^ (2 * N - 1)) * |q.2| ^ (N - 3) *
                    |uEps| ^ (-(1 / 2) : ℝ))) ∧
          (∀ p ∈ RExtT,
            |rTε p - -p.1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
            |partialU PT rTε p + 1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 1) ∧
            C⁻¹ * |p.1| ^ (c ^ 2 + 2) ≤ partialV PT rTε p ∧
            partialV PT rTε p ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
            C⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω2Tε p ∧ Ω2Tε p ≤ C * |p.1| ^ (c ^ 2) ∧
            |bondiDr1 PT rTε φTε p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
            |bondiDr2 PT rTε φTε p| ≤ C * |p.1| ^ (-2 : ℝ) ∧
            |bondiDr3 PT rTε φTε p| ≤ C * |p.1| ^ (-3 : ℝ)) ∧
          -- (M3) Weighted `C²` Bondi differences on `ℛ^I_ε`, `S₁`, `S₂`, `C₀⁻`, `ℛ^Ext_ε`
          (∀ p ∈ RIε,
            let γε := lapseGamma D1 Ω2ε rε
            let γ_bg := lapseGamma D_bg Ω2 r
            let γBarε := lapseGammaBar D1 rε
            let γBar_bg := lapseGammaBar D_bg r
            |γε p - γ_bg p| ≤ C * (ε * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
            |bondiDr1 D1 rε γε p - bondiDr1 D_bg r γ_bg p| ≤
              C * (ε * |p.2| ^ (-1 : ℝ) * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
            |bondiDr2 D1 rε γε p - bondiDr2 D_bg r γ_bg p| ≤
              C * (ε * |p.2| ^ (-2 : ℝ) * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
            |γBarε p - γBar_bg p| ≤ C * (ε * r p * |p.1| ^ (1 - η / (10 * N))) ∧
            |bondiDr1 D1 rε γBarε p - bondiDr1 D_bg r γBar_bg p| ≤
              C * (ε * r p * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
            |bondiDr2 D1 rε γBarε p - bondiDr2 D_bg r γBar_bg p| ≤
              C * (ε * |p.1 / p.2| ^ (c ^ 2 + 1 + η / (10 * N))) ∧
            |bondiDr1 D1 rε φε p - (1 - ε) * bondiDr1 D_bg r φ p| ≤
              C * (ε * r p * |p.1 / p.2| ^ (c ^ 2 + (1 / 2 : ℝ) + η / (10 * N))) ∧
            |bondiDr2 D1 rε φε p - (1 - ε) * bondiDr2 D_bg r φ p| ≤
              C * (ε * r p * |p.2| ^ (-1 : ℝ) *
                |p.1 / p.2| ^ (c ^ 2 + (1 / 2 : ℝ) + η / (10 * N))) ∧
            |partialU D1 φε p - (1 - ε) * partialU D_bg φ p| ≤
              C * (ε * |p.1| ^ (1 + α / (2 * c ^ 2) - α - η / (10 * N))) ∧
            |bondiDr1 D1 rε (partialU D1 φε) p -
                (1 - ε) * bondiDr1 D_bg r (partialU D_bg φ) p| ≤
              C * (ε * |p.1 / p.2| ^ (c ^ 2 + (1 / 2 : ℝ) + η / (10 * N)))) ∧
          (∀ p ∈ S1,
            let V := coordV n p.2
            let γε := lapseGamma D1 Ω2ε rε
            let γ_bg := lapseGamma D_bg Ω2 r
            let γBarε := lapseGammaBar D1 rε
            let γBar_bg := lapseGammaBar D_bg r
            |γε p - γ_bg p| ≤ C * (ε * |p.1| ^ (-2 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |bondiDr1 D1 rε γε p - bondiDr1 D_bg r γ_bg p| ≤
              C * (ε * |p.1| ^ (-3 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |bondiDr2 D1 rε γε p - bondiDr2 D_bg r γ_bg p| ≤
              C * (ε * |p.1| ^ (-4 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |γBarε p - γBar_bg p| ≤ C * (ε * |p.1| ^ (2 - η)) ∧
            |bondiDr1 D1 rε γBarε p - bondiDr1 D_bg r γBar_bg p| ≤
              C * (ε * |p.1| ^ (-1 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |bondiDr2 D1 rε γBarε p - bondiDr2 D_bg r γBar_bg p| ≤
              C * (ε * |p.1| ^ (-2 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |bondiDr1 D1 rε φε p - (1 - ε) * bondiDr1 D_bg r φ p| ≤
              C * (ε * |p.1| ^ (-1 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |bondiDr2 D1 rε φε p - (1 - ε) * bondiDr2 D_bg r φ p| ≤
              C * (ε * |p.1| ^ (-2 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
            |partialU D1 φε p - (1 - ε) * partialU D_bg φ p| ≤
              C * (ε * |p.1| ^ (1 - α - η)) ∧
            |bondiDr1 D1 rε (partialU D1 φε) p -
                (1 - ε) * bondiDr1 D_bg r (partialU D_bg φ) p| ≤
              C * (ε * |p.1| ^ (-2 - η) + ε * |V| * |p.1| ^ (-10 : ℝ))) ∧
          (∀ p ∈ S2V,
            let u := p.1
            let qε : ℝ × ℝ := (u, tildeV p.2)
            let γTε := lapseGamma PT Ω2Tε rTε
            let γV_bg := lapseGamma P_bg_full Ω2V_full rV_full
            let γBarTε := lapseGammaBar PT rTε
            let γBarV_bg := lapseGammaBar P_bg_full rV_full
            |γTε qε - γV_bg p| ≤
              C * (ε * |u| ^ (-2 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |bondiDr1 PT rTε γTε qε - bondiDr1 P_bg_full rV_full γV_bg p| ≤
              C * (ε * |u| ^ (-3 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |bondiDr2 PT rTε γTε qε - bondiDr2 P_bg_full rV_full γV_bg p| ≤
              C * (ε * |u| ^ (-4 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |γBarTε qε - γBarV_bg p| ≤ C * (ε * |u| ^ (2 - η)) ∧
            |bondiDr1 PT rTε γBarTε qε - bondiDr1 P_bg_full rV_full γBarV_bg p| ≤
              C * (ε * |u| ^ (-1 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |bondiDr2 PT rTε γBarTε qε - bondiDr2 P_bg_full rV_full γBarV_bg p| ≤
              C * (ε * |u| ^ (-2 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |bondiDr1 PT rTε φTε qε - (1 - ε) * bondiDr1 P_bg_full rV_full φV_full p| ≤
              C * (ε * |u| ^ (-1 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |bondiDr2 PT rTε φTε qε - (1 - ε) * bondiDr2 P_bg_full rV_full φV_full p| ≤
              C * (ε * |u| ^ (-2 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |partialU PT φTε qε - (1 - ε) * partialU P_bg_full φV_full p| ≤
              C * (ε * |u| ^ (1 - α - η)) ∧
            |bondiDr1 PT rTε (partialU PT φTε) qε -
                (1 - ε) * bondiDr1 P_bg_full rV_full (partialU P_bg_full φV_full) p| ≤
              C * (ε * |u| ^ (-2 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ))) ∧
          (∀ p ∈ RExtSharp,
            let γTε := lapseGamma PT Ω2Tε rTε
            let γV_bg := lapseGamma P_bg Ω2V rV
            let γBarTε := lapseGammaBar PT rTε
            let γBarV_bg := lapseGammaBar P_bg rV
            |γTε p - γV_bg p| ≤ C * (ε * |p.1| ^ (-2 - 2 * η)) ∧
            |bondiDr1 PT rTε γTε p - bondiDr1 P_bg rV γV_bg p| ≤
              C * (ε * |p.1| ^ (-3 - 2 * η)) ∧
            |bondiDr2 PT rTε γTε p - bondiDr2 P_bg rV γV_bg p| ≤
              C * (ε * |p.1| ^ (-4 - 2 * η)) ∧
            |γBarTε p - γBarV_bg p| ≤
              C * (ε * (|p.1| ^ (2 - 2 * η) + p.2 * |p.1| ^ (c ^ 2 + 1 - 2 * η))) ∧
            |bondiDr1 PT rTε γBarTε p - bondiDr1 P_bg rV γBarV_bg p| ≤
              C * (ε * |p.1| ^ (-1 - 2 * η)) ∧
            |bondiDr2 PT rTε γBarTε p - bondiDr2 P_bg rV γBarV_bg p| ≤
              C * (ε * |p.1| ^ (-2 - 2 * η)) ∧
            |bondiDr1 PT rTε φTε p - (1 - ε) * bondiDr1 P_bg rV φV p| ≤
              C * (ε * |p.1| ^ (-1 - 2 * η)) ∧
            |bondiDr2 PT rTε φTε p - (1 - ε) * bondiDr2 P_bg rV φV p| ≤
              C * (ε * |p.1| ^ (-2 - 2 * η)) ∧
            |partialU PT φTε p - (1 - ε) * partialU P_bg φV p| ≤
              C * (ε * |p.1| ^ (1 - α - 2 * η)) ∧
            |bondiDr1 PT rTε (partialU PT φTε) p -
                (1 - ε) * bondiDr1 P_bg rV (partialU P_bg φV) p| ≤
              C * (ε * |p.1| ^ (-2 - 2 * η))) ∧
          -- (M4) Equal-radius `C²` convergence on `C_in^+`
          ((∀ v, (uIn, v) ∈ D1 → ∃ v', (uIn, v') ∈ D_bg ∧ rε (uIn, v) = r (uIn, v')) ↔
            rε (uIn, vEps) < rV (uIn, 0)) ∧
          (∀ v v', (uIn, v) ∈ D1 → (uIn, v') ∈ D_bg → rε (uIn, v) = r (uIn, v') →
            |φε (uIn, v) - φ (uIn, v')| ≤ C_in * ε ∧
            |bondiDr1 D1 rε φε (uIn, v) - bondiDr1 D_bg r φ (uIn, v')| ≤ C_in * ε ∧
            |bondiDr2 D1 rε φε (uIn, v) - bondiDr2 D_bg r φ (uIn, v')| ≤ C_in * ε) ∧
          (∀ W ∈ Set.Icc tildeVEps VSharp,
            ∃ V', (uIn, V') ∈ P_bg ∧ rTε (uIn, W) = rV (uIn, V')) ∧
          (∀ W V', W ∈ Set.Icc tildeVEps VSharp → (uIn, V') ∈ P_bg →
            rTε (uIn, W) = rV (uIn, V') →
            |φTε (uIn, W) - φV (uIn, V')| ≤ C_in * ε ∧
            |bondiDr1 PT rTε φTε (uIn, W) - bondiDr1 P_bg rV φV (uIn, V')| ≤ C_in * ε ∧
            |bondiDr2 PT rTε φTε (uIn, W) - bondiDr2 P_bg rV φV (uIn, V')| ≤ C_in * ε) ∧
          -- (M5) Realized `C³` data `φ_{d,ε}` on `[0, r_in]`, `C²` closeness, non-collapsing
          ContDiffOn ℝ 3 φdε (Set.Icc 0 rIn) ∧
          (∀ v, (uIn, v) ∈ D1 → rε (uIn, v) ≤ rIn → φε (uIn, v) = φdε (rε (uIn, v))) ∧
          (∀ W ∈ Set.Icc tildeVEps VSharp,
            rTε (uIn, W) ≤ rIn → φTε (uIn, W) = φdε (rTε (uIn, W))) ∧
          (∀ i ≤ 2, ∀ ρ ∈ Set.Icc 0 rIn,
            |iteratedDerivWithin i φdε (Set.Icc 0 rIn) ρ -
              iteratedDerivWithin i φd0 (Set.Icc 0 rIn) ρ| ≤ C_in * ε) ∧
          (∃ (D : Set (ℝ × ℝ)) (Ω2d rd φd : ℝ × ℝ → ℝ),
            IsMaximalDevelopment 3 Λ rIn φdε D Ω2d rd φd) ∧
          (∀ (D : Set (ℝ × ℝ)) (Ω2d rd φd : ℝ × ℝ → ℝ),
            IsMaximalDevelopment 3 Λ rIn φdε D Ω2d rd φd → ¬ FormsSingularity rIn D) := by
  have hcEq : c = b0c n := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hcn.trans (b0c_sq_eq n hn).symm) with h | h
    · exact h
    · exact (hc.not_ge (h ▸ neg_nonpos.mpr (b0Par_c_pos n hn).le)).elim
  subst c
  let c := b0c n
  intro Cbg hCbg
  obtain ⟨eA,heA,assembly⟩ := mainNoncollapsing_frozenM1 hExterior hSecond hFirst n hn c hc hcn Λ hΛ Cbg hCbg
  obtain ⟨eI,heI,region⟩ := mainNoncollapsing_regionIRows hRegion n hn Λ hΛ
  obtain ⟨US,hUS,ES,hES,CS,hCS,strip⟩ := mainNoncollapsing_firstStripM2 hn hΛ
  obtain ⟨UG,hUG,geometry⟩ := mainNoncollapsing_lowerCut hn hΛ
  obtain ⟨UB,hUB,background⟩ := mainNoncollapsing_fullBackground n hn Λ hΛ
  obtain ⟨UD,hUD,domain⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  refine ⟨min eA eI,lt_min heA heI,?_⟩
  intro η hη
  obtain ⟨UA,VA,CA,CE,CF,hUA,hVA,hCA,hCE,hCF,buildA⟩ :=
    assembly η ⟨hη.1,hη.2.trans_le (min_le_left _ _)⟩
  obtain ⟨UI,hUI,CI,hCI,buildI⟩ := region η ⟨hη.1,hη.2.trans_le (min_le_right _ _)⟩
  let U := min (min UA UI) (min (min US UG) (min UB (min UD (1/2))))
  let C := max (max CA CE) (max CF (max CI CS))
  have hAC : CA ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hEC : CE ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hFC : CF ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hIC : CI ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hSC : CS ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨U,VA,C,lt_min (lt_min hUA hUI) (lt_min (lt_min hUS hUG) (lt_min hUB (lt_min hUD (by norm_num)))),
    hVA,hCA.trans_le hAC,?_⟩
  intro a ha V₀ hV Ω r φ ΩV rV φV hBg
  have ha' {u : ℝ} (h : U ≤ u) : a ∈ Ico (-u) 0 := ⟨(neg_le_neg h).trans ha.1,ha.2⟩
  have aA := ha' ((min_le_left _ _).trans (min_le_left _ _))
  have aI := ha' ((min_le_left _ _).trans (min_le_right _ _))
  have aS := ha' ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have aG := ha' ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have aB := ha' ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have uBoth : U ≤ min UD (1/2) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have aD := ha' (uBoth.trans (min_le_left _ _))
  obtain ⟨VSharp,hSharp,rIn,hrIn,φd0,hrMax,hReg0,hPaper0,hChart0,EA,Cin,hEA,hCin,family⟩ :=
    buildA a aA V₀ hV Ω r φ ΩV rV φV hBg
  obtain ⟨EI,hEI,interiorRows⟩ := buildI a aI V₀ hV.1
  obtain ⟨hs,hAg,hPull⟩ := background a aB V₀ hV.1 Cbg Ω r φ ΩV rV φV hBg
  have hDP : regionI c Λ a ∪ regionII c Λ a = b0D a := domain c hcn a aD
  have hb := mainNoncollapsing_fullBackgroundPredicate hΛ hBg hDP hAg hPull
  have hSlopeB := mainNoncollapsing_fullBackgroundSlope hn ha.2 hV.1 hb hs (hDP ▸ hb.2.2.2.2.2.1)
  have hSolB : IsDoubleNullSolution 3 Λ (b0D a) Ω r φ := hDP ▸ hBg.1 3 (by norm_num)
  have hSlopePaper : ∀ p ∈ b0D a, 0 < partialV (b0D a) r p := hDP ▸ hBg.2.2.2.2.2.1
  have hCenB : HasCenterData (b0D a) (phiCenterLog c) Ω r φ := hDP ▸ hBg.2.1
  have regI := interiorRows Cbg hCbg _ _ _ Ω r φ hs hb hSolB hSlopePaper hPull.1 hPull.2.1 hPull.2.2
  have stripS := strip a aS V₀ hV.1 Cbg Ω r φ ΩV rV φV hBg
  have haSmall : -1 < a := (by norm_num : (-1:ℝ) < -(1/2)).trans_le
    (ha' (uBoth.trans (min_le_right _ _))).1
  have hEps1 : 0 < eps1 a := by
    unfold eps1
    apply one_div_pos.mpr (Real.logb_pos (by norm_num) ?_)
    rw [lt_div_iff₀ (abs_pos.mpr ha.2.ne),one_mul,abs_of_neg ha.2]
    linarith
  let cut := min (min EA EI) (min (min ES (eps1 a)) (1/16))
  refine ⟨VSharp,hSharp,rIn,hrIn,φd0,hrMax,hReg0,hPaper0,hChart0,
    cut,Cin,lt_min (lt_min hEA hEI) (lt_min (lt_min hES hEps1) (by norm_num)),hCin,?_⟩
  intro ε he t d αd α N m v V Db Pb Pfull Ωb rb φb RI S D F T χ W0 WMax S2 S2T Ext PT ExtSharp
  have heA' : ε < EA := he.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have heI' : ε < EI := he.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have heS' : ε < min ES (eps1 a) := he.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have he16 : ε < 1/16 := he.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨O,R,Φ,OV,RV,ΦV,OT,RT,ΦT,fd,hat,hEnd,hRad,hSol,hCentre,hTrace,hPos,
    hSolV,hFields,hPosV,hSolT,hPosT,hSeam,hTop,hM2s,hM3s,hM2e,hM3e,hM3f,
    _,hLowerData,hUpperPartner,hUpperData,hData⟩ := family ε ⟨he.1,heA'⟩
  obtain ⟨htv,hv,hDom⟩ := geometry a aG ε ⟨he.1,he16⟩ hat
  change D = kM a t v at hDom
  change IsDoubleNullSolution 3 Λ D O R Φ at hSol
  change HasCenterData D (phiCenterLog d) O R Φ at hCentre
  change ∀ p ∈ D, 0 < partialV D R p at hPos
  change ∀ w, (t,w) ∈ D → R (t,w) = r (t,w) ∧ Φ (t,w) = (1-ε)*φ (t,w) at hTrace
  have hTrace' (w : ℝ) (hw : w ∈ Icc t v) := hTrace w
    (hDom.symm ▸ (show (t,w) ∈ kM a t v from ⟨hat.le,le_rfl,hw⟩))
  have hRI : RI ⊆ kM a t v := hDom ▸ (subset_union_left : RI ⊆ D)
  have hIRows := regI ε ⟨he.1,lt_min heI' (heS'.trans_le (min_le_right _ _))⟩ O R Φ hat hRI
    (Cext206.bn17_mem_closure_interior hat htv) (hDom ▸ hSol) (hDom ▸ hCentre) (hDom ▸ hPos) hTrace'
  have hSRows := stripS ε ⟨he.1,heS'⟩ O R Φ OV RV hat (hDom ▸ hSol) (hDom ▸ hCentre)
    hTrace' (fun p hp => ⟨(hFields p hp).1,(hFields p hp).2.2⟩)
  have hLowerEquiv := mainNoncollapsing_lowerCutPartners (by omega : 1 ≤ n) hat htv hv hV.1.le
    hs hSlopeB hPull.2.1 ((hCenB.1 (a,a) ⟨le_rfl,le_rfl,ha.2⟩).2.mpr rfl)
    (hDom ▸ hSol) (hDom ▸ hCentre) (hDom ▸ hPos)
  have h0 : rb (a,0) = rV (a,0) := by simp [rb]
  have hεpos : 0 < ε := he.1
  refine ⟨O,R,Φ,OV,RV,ΦV,OT,RT,ΦT,fd,hat,hEnd,hRad,hSol,hCentre,hTrace,hPos,
    hSolV,hFields,hPosV,hSolT,hPosT,hSeam,hTop,?_,?_,?_,?_,?_,?_,?_,?_,?_,hLowerData,
    hUpperPartner,hUpperData,hData⟩
  · intro p hp
    have hRpos := (hCentre.1 p (Or.inl hp)).1
    have hPaper := hRI hp
    have hNeg := hPaper.2.2.2.trans_lt hv
    have hDiff : 0 ≤ |p.1|-|p.2| := by
      rw [abs_of_neg hNeg,abs_of_neg (hPaper.2.2.1.trans_lt hNeg)]
      linarith only [hPaper.2.2.1]
    rw [hDom]
    exact FrozenRowConstants.interiorM2 (kM a t v) O R Φ d αd ε t c p hRpos hDiff hεpos.le hCI hIC (hIRows.1 p hp)
  · intro p hp
    exact FrozenRowConstants.powerM2 T OV RV (hHatFn c Λ a ε r) F (fun W => uCurve d Λ (-|W| ^ (2*m))) d t m p hCS hSC (hSRows p hp)
  · intro p hp
    exact FrozenRowConstants.secondM2 PT RT OT χ t c N p hCA hAC (hM2s p hp)
  · intro p hp
    exact FrozenRowConstants.exteriorM2 PT RT OT ΦT c p hCE hEC (hM2e p hp)
  · intro p hp
    have hD' : p ∈ b0D a := ⟨(hRI hp).1,(hRI hp).2.2.1,(hRI hp).2.2.2.trans_lt hv⟩
    have hRpos := (hCenB.1 p hD').1
    change Db = b0D a at hDP
    rw [hDom,hDP]
    exact FrozenRowConstants.interiorM3 (kM a t v) (b0D a) O R Φ Ω r φ ε c N η α p hRpos hεpos.le hCI hIC (hIRows.2 p hp)
  · intro p hp
    exact FrozenRowConstants.powerM3 D Db O R Φ Ω r φ n ε η α p hεpos.le hCF hFC (hM3f p hp)
  · intro p hp
    exact FrozenRowConstants.secondM3 PT Pfull RT OT ΦT Ωb rb φb χ ε η W0 α p hεpos.le hCA hAC (hM3s p hp)
  · intro p hp
    have hNonneg : 0 ≤ p.2 := hp.2.2.1
    exact FrozenRowConstants.exteriorM3 PT Pb RT OT ΦT ΩV rV φV ε c η α p hεpos.le hNonneg hCE hEC (hM3e p ⟨⟨hp.1,hp.2.1⟩,hp.2.2⟩)
  · change Db = b0D a at hDP
    rw [hDom,hDP,← h0]
    exact hLowerEquiv

end CriticalCollapse.Cond
