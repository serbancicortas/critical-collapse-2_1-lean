-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Section2.HasCenterData
public import CriticalCollapse.Section3.AlphaC
public import CriticalCollapse.Section3.ZC
public import CriticalCollapse.Section3.RegionI
public import CriticalCollapse.Section3.PhiCenterLog
public import CriticalCollapse.Section4.RegionII
public import CriticalCollapse.Section4.RegionIIV
public import CriticalCollapse.Section4.CoordV
public import CriticalCollapse.Section4.VCurve
public import CriticalCollapse.Section4.KappaLN
public import CriticalCollapse.Section4.HasCurveCData
public import CriticalCollapse.Section6.IsSection3to5Background
public import CriticalCollapse.Section6.BondiDr1
public import CriticalCollapse.Section6.BondiDr2
public import CriticalCollapse.Section6.BondiDr3
public import CriticalCollapse.Section6.LapseGamma
public import CriticalCollapse.Section6.LapseGammaBar
public import CriticalCollapse.Section6.UEpsVal
public import CriticalCollapse.Section6.RegionIEpsSet
public import CriticalCollapse.Section6.RegionIIEpsS1Set
public import CriticalCollapse.Section6.CoordVEpsMap
public import CriticalCollapse.Section6.TildeVMap
import CriticalCollapse.Internal.RegionIIEpsilonPart2Proposition

@[expose] public section

namespace CriticalCollapse

/-- **Proposition 6.5** (`region II epsilon part 2 proposition`, paper L.2636–2638; proof
L.2639–2765; graph node `P:region-ii-epsilon-part-2-proposition`, `CONTRACT_VERSION 2`). Let
`n ≥ 4` be an integer, `c > 0` with `c² = (2n - 1)/(2n)`, and `Λ < 0`. Given a background locally
naked singularity solution of Sections 3–5 with constant `C_bg`, fix `η > 0` sufficiently small in
terms of `n`, `|Λ|` (L.2402, AR-2026-12-06-03), then `|u_in|`, `V₀ > 0` sufficiently small, and
then `ε > 0` sufficiently small with `u_ε = -2^{-1/ε}`, `v_ε = v_{𝒞_ε}(u_ε)`, and
`V_ε = -|v_ε|^{1/(2n)}`. With the renormalized outgoing coordinate `Ṽ` (`L.2686–2688`), the
perturbed solution of Definition 6.2 exists on `S₂ := [u_in, u_ε] × [Ṽ_ε, 0]` as a `C³` solution
(`IsDoubleNullSolution 3`, qualitative closed-strip regularity `J-Q` up to `Ṽ = 0`), satisfies
the displayed `(u, Ṽ)` estimates (`L.2699–2717`) and the `L.2719` `J-U` estimates for
`∂³_{Ṽ} log Ω̃_ε²` and `∂⁴_{Ṽ} r_ε`, satisfies the Bondi `C³` estimates (`L.2723–2728`),
satisfies the six Bondi `C²` difference families `(Bondi gamma diff RII 2)`–
`(Bondi drn phi diff RII 2)` (`L.2740–2745`, under the reviewed `P₅` pairing `S-F5` and
`RR-F3` `|Ṽ_ε|^{1/2}` remainder) on `S₂` and `(Bondi gamma diff C0-)`–`(Bondi drn phi diff C0-)`
(`L.2749–2754`) on `C₀⁻ ∩ ℛ^II_ε`, and converges in `C²` on `C_in^+ ∩ ℛ^II_ε ∩ {v ≥ v_ε}`
(`C_in RII difference 2`, `L.2762`) with constant `C_in(n, |Λ|, |u_in|)`. -/
theorem regionIIEpsilonPart2Proposition (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ : ℝ) (hΛ : Λ < 0) :
    ∀ (Cbg : ℝ), Cbg > 0 → ∃ (η₀ : ℝ), η₀ > 0 ∧ ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
      ∃ (U VStar C : ℝ), U > 0 ∧ VStar > 0 ∧ C > 0 ∧
      ∀ uIn ∈ Set.Ico (-U) 0, ∀ V₀ ∈ Set.Ioc 0 VStar, ∀ Ω2 r φ Ω2V rV φV : ℝ × ℝ → ℝ,
      IsSection3to5Background n c Λ uIn V₀ Cbg Ω2 r φ Ω2V rV φV →
      ∃ (ε₀ C_in : ℝ), ε₀ > 0 ∧ C_in > 0 ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        let uEps := uEpsVal ε
        let cε := (1 - ε) * c
        let α := alphaC c
        let N : ℝ := n
        let nε : ℝ := 1 / (2 * (1 - cε ^ 2))
        let vEps := vCurve cε Λ uEps
        let VEps := coordV n vEps
        let P_bg := regionIIV n c Λ uIn ∪
          {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀}
        let D_bg := regionI c Λ uIn ∪ regionII c Λ uIn
        let D_bgV := (fun p : ℝ × ℝ => (p.1, coordV n p.2)) '' D_bg
        let P_full := D_bgV ∪
          {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀}
        let Ω2BgV : ℝ × ℝ → ℝ := fun q =>
          if q.2 < 0 then
            2 * N * |q.2| ^ (2 * N - 1) * Ω2 (q.1, -|q.2| ^ (2 * N))
          else Ω2V q
        let rBgV : ℝ × ℝ → ℝ := fun q =>
          if q.2 < 0 then r (q.1, -|q.2| ^ (2 * N)) else rV q
        let φBgV : ℝ × ℝ → ℝ := fun q =>
          if q.2 < 0 then φ (q.1, -|q.2| ^ (2 * N)) else φV q
        let RIε := regionIEpsSet c Λ uIn ε
        let S1 := regionIIEpsS1Set c Λ uIn ε
        let D1 := RIε ∪ S1
        let coordVε : ℝ → ℝ := coordVEpsMap c ε
        let S1V := (fun p : ℝ × ℝ => (p.1, coordVε p.2)) '' S1
        let tildeV : ℝ → ℝ := tildeVMap P_full c uEps ε Ω2BgV rBgV
        let tildeVEps := tildeV VEps
        let S2V := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ VEps ≤ p.2 ∧ p.2 ≤ 0}
        let S2T := (fun p : ℝ × ℝ => (p.1, tildeV p.2)) '' S2V
        ∃ Ω2ε rε φε Ω2Veε rVeε φVeε Ω2Tε rTε φTε : ℝ × ℝ → ℝ,
          uIn < uEps ∧
          IsDoubleNullSolution 3 Λ D1 Ω2ε rε φε ∧
          HasCenterData D1 (phiCenterLog cε) Ω2ε rε φε ∧
          (∀ v, (uEps, v) ∈ D1 → rε (uEps, v) = r (uEps, v) ∧
            φε (uEps, v) = (1 - ε) * φ (uEps, v)) ∧
          (∀ p ∈ D1, 0 < partialV D1 rε p) ∧
          IsDoubleNullSolution 3 Λ S1V Ω2Veε rVeε φVeε ∧
          (∀ p ∈ S1, rVeε (p.1, coordVε p.2) = rε p ∧ φVeε (p.1, coordVε p.2) = φε p ∧
            Ω2Veε (p.1, coordVε p.2) = 2 * nε * |coordVε p.2| ^ (2 * nε - 1) * Ω2ε p) ∧
          IsDoubleNullSolution 3 Λ S2T Ω2Tε rTε φTε ∧
          (∀ p ∈ S2T, 0 < rTε p ∧ 0 < partialV S2T rTε p) ∧
          (∀ u ∈ Set.Icc uIn uEps,
            rTε (u, tildeVEps) = rε (u, vEps) ∧ φTε (u, tildeVEps) = φε (u, vEps) ∧
            Ω2Tε (u, tildeVEps) * deriv tildeV VEps =
              2 * N * |VEps| ^ (2 * N - 1) * Ω2ε (u, vEps)) ∧
          (∀ V ∈ Set.Icc VEps 0,
            rTε (uEps, tildeV V) = rBgV (uEps, V) ∧
            φTε (uEps, tildeV V) = (1 - ε) * φBgV (uEps, V) ∧
            Ω2Tε (uEps, tildeV V) =
              |uEps| ^ (-(ε * c ^ 2 * (2 - ε))) * Ω2BgV (uEps, V)) ∧
          -- Step 4 `(u, Ṽ)` pointwise `C³` estimates (L.2699–2717) and `J-U` for L.2719
          (∀ p ∈ S2V,
            let u := p.1
            let V := p.2
            let W := tildeV V
            let q : ℝ × ℝ := (u, W)
            let γTε := lapseGamma S2T Ω2Tε rTε
            let lΩTε : ℝ × ℝ → ℝ := fun q' => Real.log (Ω2Tε q')
            C⁻¹ * (|u| ^ (c ^ 2 + 2) + |W| ^ (2 * N - 1)) ≤ partialV S2T rTε q ∧
            partialV S2T rTε q ≤ C * (|u| ^ (c ^ 2 + 2) + |W| ^ (2 * N - 1)) ∧
            C⁻¹ * (|u| ^ (c ^ 2) / (|u| ^ (c ^ 2 + 2) + |W| ^ (2 * N - 1))) ≤ γTε q ∧
            γTε q ≤ C * (|u| ^ (c ^ 2) / (|u| ^ (c ^ 2 + 2) + |W| ^ (2 * N - 1))) ∧
            C⁻¹ * |u| ^ (c ^ 2) ≤ Ω2Tε q ∧ Ω2Tε q ≤ C * |u| ^ (c ^ 2) ∧
            |partialV S2T φTε q| ≤ C * (|u| ^ (c ^ 2 + 1) + |W| ^ (N - 1) * |u| ^ (-(1 / 2) : ℝ)) ∧
            |partialV S2T lΩTε q| ≤
              C * (|u| ^ (c ^ 2 + 1) + |W| ^ (N - 1 - N / (c ^ 2 + 2))) ∧
            |partialV S2T (partialV S2T rTε) q| ≤
              C * (|u| ^ (2 * c ^ 2 + 3) + |u| ^ (c ^ 2 + 2) * |W| ^ (N - 1 - N / (c ^ 2 + 2)) +
                |W| ^ (2 * N - 2)) ∧
            |partialV S2T (partialV S2T φTε) q| ≤
              C * (|u| ^ (2 * c ^ 2 + 2) + |V| ^ (N - 2) * |u| ^ (-(1 / 2) : ℝ)) ∧
            |partialV S2T (partialV S2T lΩTε) q| ≤
              C * (|u| ^ (2 * c ^ 2 + 2) + |V| ^ (N - 2 - N / (c ^ 2 + 2))) ∧
            |partialV S2T (partialV S2T (partialV S2T rTε)) q| ≤
              C * (|u| ^ (3 * c ^ 2 + 4) + |u| ^ (c ^ 2 + 2) * |V| ^ (N - 2 - N / (c ^ 2 + 2)) +
                |V| ^ (2 * N - 3)) ∧
            |partialV S2T (partialV S2T (partialV S2T φTε)) q| ≤
              C * (|u| ^ (3 * c ^ 2 + 3) + |V| ^ (N - 3) * |u| ^ (-(1 / 2) : ℝ) +
                |V| ^ (N - 2 - N / (c ^ 2 + 2)) * |u| ^ (c ^ 2 + 1)) ∧
            |partialV S2T (partialV S2T (partialV S2T lΩTε)) q| ≤
              C * |uEps| ^ (-(1 / (4 * N - 2))) *
                (|u| ^ (3 * c ^ 2 + 3) + |W| ^ (N - 2 - N / (c ^ 2 + 2)) +
                  |W| ^ (N - 3) * |uEps| ^ (-(1 / 2) : ℝ)) ∧
            |partialV S2T (partialV S2T (partialV S2T (partialV S2T rTε))) q| ≤
              C * |uEps| ^ (-(1 / (4 * N - 2))) *
                (|u| ^ (4 * c ^ 2 + 5) +
                  |u| ^ (c ^ 2 + 2) * |W| ^ (N - 2 - N / (c ^ 2 + 2)) +
                  |W| ^ (N - 3) +
                  (|u| ^ (c ^ 2 + 2) + |W| ^ (2 * N - 1)) * |W| ^ (N - 3) *
                    |uEps| ^ (-(1 / 2) : ℝ))) ∧
          -- Bondi `C³` estimates (L.2723–2728)
          (∀ q ∈ S2T,
            let γTε := lapseGamma S2T Ω2Tε rTε
            let γBarTε := lapseGammaBar S2T rTε
            |bondiDr1 S2T rTε γTε q| ≤
              C * (|q.1| ^ (-3 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
            |bondiDr2 S2T rTε γTε q| ≤
              C * (|q.1| ^ (-4 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
            |bondiDr3 S2T rTε γTε q| ≤
              C * (|q.1| ^ (-5 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
            |γBarTε q| ≤ C ∧
            |bondiDr1 S2T rTε γBarTε q| ≤
              C * (|q.1| ^ (-1 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
            |bondiDr2 S2T rTε γBarTε q| ≤
              C * (|q.1| ^ (-2 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
            |bondiDr3 S2T rTε γBarTε q| ≤
              C * (|q.1| ^ (-3 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
            |bondiDr1 S2T rTε φTε q| ≤
              C * (|q.1| ^ (-1 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
            |bondiDr2 S2T rTε φTε q| ≤
              C * (|q.1| ^ (-2 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
            |bondiDr3 S2T rTε φTε q| ≤
              C * (|q.1| ^ (-3 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
            |partialU S2T φTε q| ≤ C * |q.1| ^ (-1 : ℝ) ∧
            |bondiDr1 S2T rTε (partialU S2T φTε) q| ≤
              C * (|q.1| ^ (-2 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
            |bondiDr2 S2T rTε (partialU S2T φTε) q| ≤
              C * (|q.1| ^ (-3 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ)) ∧
            |bondiDr3 S2T rTε (partialU S2T φTε) q| ≤
              C * (|q.1| ^ (-4 : ℝ) + |q.2| ^ (1 / 2 : ℝ) * |q.1| ^ (-20 : ℝ))) ∧
          (∀ W ∈ Set.Icc tildeVEps 0,
            |φTε (uIn, W)| ≤ C_in ∧ |bondiDr1 S2T rTε φTε (uIn, W)| ≤ C_in ∧
            |bondiDr2 S2T rTε φTε (uIn, W)| ≤ C_in ∧ |bondiDr3 S2T rTε φTε (uIn, W)| ≤ C_in) ∧
          -- Bondi `C²` differences on `S₂` (L.2740–2745, `P₅` pairing, `RR-F3` `|Ṽ_ε|^{1/2}` term)
          (∀ p ∈ S2V,
            let u := p.1
            let qε : ℝ × ℝ := (u, tildeV p.2)
            let q0 : ℝ × ℝ := p
            let γTε := lapseGamma S2T Ω2Tε rTε
            let γV_bg := lapseGamma P_full Ω2BgV rBgV
            let γBarTε := lapseGammaBar S2T rTε
            let γBarV_bg := lapseGammaBar P_full rBgV
            |γTε qε - γV_bg q0| ≤
              C * (ε * |u| ^ (-2 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |bondiDr1 S2T rTε γTε qε - bondiDr1 P_full rBgV γV_bg q0| ≤
              C * (ε * |u| ^ (-3 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |bondiDr2 S2T rTε γTε qε - bondiDr2 P_full rBgV γV_bg q0| ≤
              C * (ε * |u| ^ (-4 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |γBarTε qε - γBarV_bg q0| ≤ C * (ε * |u| ^ (2 - η)) ∧
            |bondiDr1 S2T rTε γBarTε qε - bondiDr1 P_full rBgV γBarV_bg q0| ≤
              C * (ε * |u| ^ (-1 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |bondiDr2 S2T rTε γBarTε qε - bondiDr2 P_full rBgV γBarV_bg q0| ≤
              C * (ε * |u| ^ (-2 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |bondiDr1 S2T rTε φTε qε - (1 - ε) * bondiDr1 P_full rBgV φBgV q0| ≤
              C * (ε * |u| ^ (-1 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |bondiDr2 S2T rTε φTε qε - (1 - ε) * bondiDr2 P_full rBgV φBgV q0| ≤
              C * (ε * |u| ^ (-2 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ)) ∧
            |partialU S2T φTε qε - (1 - ε) * partialU P_full φBgV q0| ≤
              C * (ε * |u| ^ (1 - α - η)) ∧
            |bondiDr1 S2T rTε (partialU S2T φTε) qε -
                (1 - ε) * bondiDr1 P_full rBgV (partialU P_full φBgV) q0| ≤
              C * (ε * |u| ^ (-2 - η) + ε * |tildeVEps| ^ (1 / 2 : ℝ) * |u| ^ (-20 : ℝ))) ∧
          -- Bondi `C²` differences on `C₀⁻ ∩ ℛ^II_ε` (L.2749–2754)
          (∀ u ∈ Set.Icc uIn uEps,
            let q0 : ℝ × ℝ := (u, 0)
            let γTε := lapseGamma S2T Ω2Tε rTε
            let γV_bg := lapseGamma P_full Ω2BgV rBgV
            let γBarTε := lapseGammaBar S2T rTε
            let γBarV_bg := lapseGammaBar P_full rBgV
            |γTε q0 - γV_bg q0| ≤ C * (ε * |u| ^ (-2 - η)) ∧
            |bondiDr1 S2T rTε γTε q0 - bondiDr1 P_full rBgV γV_bg q0| ≤ C * (ε * |u| ^ (-3 - η)) ∧
            |bondiDr2 S2T rTε γTε q0 - bondiDr2 P_full rBgV γV_bg q0| ≤ C * (ε * |u| ^ (-4 - η)) ∧
            |γBarTε q0 - γBarV_bg q0| ≤ C * (ε * |u| ^ (2 - η)) ∧
            |bondiDr1 S2T rTε γBarTε q0 - bondiDr1 P_full rBgV γBarV_bg q0| ≤ C * (ε * |u| ^ (-1 - η)) ∧
            |bondiDr2 S2T rTε γBarTε q0 - bondiDr2 P_full rBgV γBarV_bg q0| ≤ C * (ε * |u| ^ (-2 - η)) ∧
            |bondiDr1 S2T rTε φTε q0 - (1 - ε) * bondiDr1 P_full rBgV φBgV q0| ≤
              C * (ε * |u| ^ (-1 - η)) ∧
            |bondiDr2 S2T rTε φTε q0 - (1 - ε) * bondiDr2 P_full rBgV φBgV q0| ≤
              C * (ε * |u| ^ (-2 - η)) ∧
            |partialU S2T φTε q0 - (1 - ε) * partialU P_full φBgV q0| ≤
              C * (ε * |u| ^ (1 - α - η)) ∧
            |bondiDr1 S2T rTε (partialU S2T φTε) q0 -
                (1 - ε) * bondiDr1 P_full rBgV (partialU P_full φBgV) q0| ≤
              C * (ε * |u| ^ (-2 - η))) ∧
          -- `C_in RII difference 2` (L.2762): equal-radius `C²` convergence on `C_in^+ ∩ S₂`
          (∀ W ∈ Set.Icc tildeVEps 0,
            ∃ V', (uIn, V') ∈ P_full ∧ rTε (uIn, W) = rBgV (uIn, V')) ∧
          (∀ W V', W ∈ Set.Icc tildeVEps 0 → (uIn, V') ∈ P_full →
            rTε (uIn, W) = rBgV (uIn, V') →
            |φTε (uIn, W) - φBgV (uIn, V')| ≤ C_in * ε ∧
            |bondiDr1 S2T rTε φTε (uIn, W) -
              bondiDr1 P_full rBgV φBgV (uIn, V')| ≤ C_in * ε ∧
            |bondiDr2 S2T rTε φTε (uIn, W) -
              bondiDr2 P_full rBgV φBgV (uIn, V')| ≤ C_in * ε) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact CriticalCollapse.Internal.regionIIEpsilonPart2Proposition n hn c hc hcn Λ hΛ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end CriticalCollapse
-- FROZEN_ANCHOR_SUFFIX_END
