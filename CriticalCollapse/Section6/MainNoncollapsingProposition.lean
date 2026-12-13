-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Model.IsMaximalDevelopment
public import CriticalCollapse.Model.FormsSingularity
public import CriticalCollapse.Section2.HasCenterData
public import CriticalCollapse.Section3.AlphaC
public import CriticalCollapse.Section3.ZC
public import CriticalCollapse.Section3.RegionI
public import CriticalCollapse.Section3.PhiCenterLog
public import CriticalCollapse.Section3.GarfinkleR
public import CriticalCollapse.Section3.GarfinklePhi
public import CriticalCollapse.Section3.GarfinkleGamma
public import CriticalCollapse.Section3.GarfinkleOmega2
public import CriticalCollapse.Section4.RegionII
public import CriticalCollapse.Section4.RegionIIV
public import CriticalCollapse.Section4.CoordV
public import CriticalCollapse.Section4.VCurve
public import CriticalCollapse.Section4.UCurve
public import CriticalCollapse.Section4.GammaA
public import CriticalCollapse.Section4.DvRA
public import CriticalCollapse.Section4.KappaLN
public import CriticalCollapse.Section4.HasCurveCData
public import CriticalCollapse.Section6.IsSection3to5Background
public import CriticalCollapse.Section6.BondiDr1
public import CriticalCollapse.Section6.BondiDr2
public import CriticalCollapse.Section6.BondiDr3
public import CriticalCollapse.Section6.LapseGamma
public import CriticalCollapse.Section6.LapseGammaBar
public import CriticalCollapse.Section6.E1Exponent
public import CriticalCollapse.Section6.UEpsVal
public import CriticalCollapse.Section6.RegionIEpsSet
public import CriticalCollapse.Section6.RegionIIEpsS1Set
public import CriticalCollapse.Section6.CoordVEpsMap
public import CriticalCollapse.Section6.HHatFn
public import CriticalCollapse.Section6.DVh1
public import CriticalCollapse.Section6.DVh2
public import CriticalCollapse.Section6.DVh3
public import CriticalCollapse.Section6.DVh4
public import CriticalCollapse.Section6.TildeVMap
import CriticalCollapse.Internal.MainNoncollapsingProposition

@[expose] public section

namespace CriticalCollapse

/-- **Proposition 6.2** (`main noncollapsing proposition`, paper L.2398–2400; proof outline
L.2401–2496; graph node `P:main-noncollapsing-proposition`). Let `n ≥ 4` be an integer, `c > 0`
with `c² = (2n - 1)/(2n)`, and `Λ < 0`. Given a background locally naked singularity solution of
Sections 3–5 with constant `C_bg`, fix `η > 0` sufficiently small in terms of `n`, `|Λ|`
(L.2402, AR-2026-12-06-03), then `|u_in|`, `V₀ > 0` sufficiently small; let `V_♯ ∈ (0, V₀]` and
`r_in > 0` be independent of `ε`, and then fix `ε > 0` sufficiently small with
`u_ε = -2^{-1/ε}`. Then the perturbed solution of Definition 6.2 exists globally on
`ℛ^I_ε ∪ ℛ^II_ε ∪ ℛ^Ext_ε` in the glued `C³` double-null charts (`M1`), satisfies the weighted
`C³` estimates of Propositions 6.3–6.6 (`M2`), satisfies the weighted `C²` Bondi difference
estimates against the background solution (`M3`), and converges in `C²` along `C_in^+` (`M4`).
In particular (`M5`), there exist `C³` Bondi initial data `φ_{d,ε}, φ_{d,0}` on `[0, r_in]`
(`ContDiffOn ℝ 3`) realized by the perturbed and background solutions on `C_in^+`, satisfying
`‖φ_{d,ε} - φ_{d,0}‖_{C²([0, r_in])} ≤ C_in ε`, and every maximal `C³` development of `φ_{d,ε}`
is regular in the domain of dependence (`¬ FormsSingularity r_in D`). -/
theorem mainNoncollapsingProposition (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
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
          (∀ v, (uIn, v) ∈ D1 → ∃ v', (uIn, v') ∈ D_bg ∧ rε (uIn, v) = r (uIn, v')) ∧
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
            IsMaximalDevelopment 3 Λ rIn φdε D Ω2d rd φd → ¬ FormsSingularity rIn D) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact CriticalCollapse.Internal.mainNoncollapsingProposition n hn c hc hcn Λ hΛ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end CriticalCollapse
-- FROZEN_ANCHOR_SUFFIX_END
