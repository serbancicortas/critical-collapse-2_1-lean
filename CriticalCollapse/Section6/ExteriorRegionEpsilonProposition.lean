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
import CriticalCollapse.Internal.ExteriorRegionEpsilonProposition

@[expose] public section

namespace CriticalCollapse

/-- **Proposition 6.6** (`exterior region epsilon proposition`, paper L.2785–2787; proof
L.2788–2849; graph node `P:exterior-region-epsilon-proposition`). Let `n ≥ 4` be an integer,
`c > 0` with `c² = (2n - 1)/(2n)`, and `Λ < 0`. Given a background locally naked singularity
solution of Sections 3–5 with constant `C_bg`, fix `η > 0` sufficiently small in terms of `n`,
`|Λ|` (L.2402, AR-2026-12-06-03), then `|u_in|`, `V₀ > 0` sufficiently small; let
`V_♯ ∈ (0, V₀]` be the `ε`-independent comparison width (`L.2816`, reading `VP-18`/`EXT-RECT`
for the literal `V₀ < Ṽ₀`), and then fix `ε > 0` sufficiently small with `u_ε = -2^{-1/ε}`.
With `Ṽ` extended to `[0, V₀]` (`L.2779`, `L.2686–2688`), the perturbed solution of
Definition 6.2 extends from `S₂` across `C₀⁻` to `ℛ^Ext_ε` in `(u, Ṽ)` as a `C³` solution
(`IsDoubleNullSolution 3`), satisfies the weighted `C³` estimates `(r exterior epsilon)`–
`(phi exterior epsilon)` (`L.2805–2807`) in `(u, Ṽ)` and the Bondi `C³` bounds
(`L.2811–2812`), satisfies `V_♯ ≤ Ṽ(V₀)` and the `C¹` double-null and six Bondi `C²`
difference families `(Bondi gamma diff exterior)`–`(Bondi drn phi diff exterior)`
(`L.2830–2841`) on `[u_in, u_ε] × [0, V_♯]` under the `P_ext` pairing `(u, Ṽ = V)` against
`(u, V)`, and converges in `C²` on `C_in^+ ∩ ℛ^Ext_ε` (`C_in ext difference`, `L.2846`) with
constant `C_in(n, |Λ|, |u_in|)`. -/
theorem exteriorRegionEpsilonProposition (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ : ℝ) (hΛ : Λ < 0) :
    ∀ (Cbg : ℝ), Cbg > 0 → ∃ (η₀ : ℝ), η₀ > 0 ∧ ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
      ∃ (U VStar C : ℝ), U > 0 ∧ VStar > 0 ∧ C > 0 ∧
      ∀ uIn ∈ Set.Ico (-U) 0, ∀ V₀ ∈ Set.Ioc 0 VStar, ∀ Ω2 r φ Ω2V rV φV : ℝ × ℝ → ℝ,
      IsSection3to5Background n c Λ uIn V₀ Cbg Ω2 r φ Ω2V rV φV →
      ∃ VSharp ∈ Set.Ioc (0 : ℝ) V₀, ∃ (ε₀ C_in : ℝ), ε₀ > 0 ∧ C_in > 0 ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        let uEps := uEpsVal ε
        let cε := (1 - ε) * c
        let α := alphaC c
        let N : ℝ := n
        let nε : ℝ := 1 / (2 * (1 - cε ^ 2))
        let vEps := vCurve cε Λ uEps
        let VEps := coordV n vEps
        let D_bg := regionI c Λ uIn ∪ regionII c Λ uIn
        let P_bg := regionIIV n c Λ uIn ∪
          {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀}
        let D_bgV := (fun p : ℝ × ℝ => (p.1, coordV n p.2)) '' D_bg
        let P_full := D_bgV ∪
          {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀}
        let rBgV : ℝ × ℝ → ℝ := fun q =>
          if q.2 < 0 then r (q.1, -|q.2| ^ (2 * N)) else rV q
        let φBgV : ℝ × ℝ → ℝ := fun q =>
          if q.2 < 0 then φ (q.1, -|q.2| ^ (2 * N)) else φV q
        let Ω2BgV : ℝ × ℝ → ℝ := fun q =>
          if q.2 < 0 then
            2 * N * |q.2| ^ (2 * N - 1) * Ω2 (q.1, -|q.2| ^ (2 * N))
          else Ω2V q
        let RIε := regionIEpsSet c Λ uIn ε
        let S1 := regionIIEpsS1Set c Λ uIn ε
        let D1 := RIε ∪ S1
        let coordVε : ℝ → ℝ := coordVEpsMap c ε
        let S1V := (fun p : ℝ × ℝ => (p.1, coordVε p.2)) '' S1
        let tildeV : ℝ → ℝ := tildeVMap P_full c uEps ε Ω2BgV rBgV
        let tildeVEps := tildeV VEps
        let tildeV₀ := tildeV V₀
        let S2V := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ VEps ≤ p.2 ∧ p.2 ≤ 0}
        let S2T := (fun p : ℝ × ℝ => (p.1, tildeV p.2)) '' S2V
        let RExtT := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ 0 ≤ p.2 ∧ p.2 ≤ tildeV₀}
        let PT := S2T ∪ RExtT
        let RExtSharp := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ 0 ≤ p.2 ∧ p.2 ≤ VSharp}
        ∃ Ω2ε rε φε Ω2Veε rVeε φVeε Ω2Tε rTε φTε : ℝ × ℝ → ℝ,
          uIn < uEps ∧
          VSharp ≤ tildeV₀ ∧
          IsDoubleNullSolution 3 Λ D1 Ω2ε rε φε ∧
          HasCenterData D1 (phiCenterLog cε) Ω2ε rε φε ∧
          (∀ v, (uEps, v) ∈ D1 → rε (uEps, v) = r (uEps, v) ∧
            φε (uEps, v) = (1 - ε) * φ (uEps, v)) ∧
          (∀ p ∈ D1, 0 < partialV D1 rε p) ∧
          IsDoubleNullSolution 3 Λ S1V Ω2Veε rVeε φVeε ∧
          (∀ p ∈ S1, rVeε (p.1, coordVε p.2) = rε p ∧ φVeε (p.1, coordVε p.2) = φε p ∧
            Ω2Veε (p.1, coordVε p.2) = 2 * nε * |coordVε p.2| ^ (2 * nε - 1) * Ω2ε p) ∧
          IsDoubleNullSolution 3 Λ PT Ω2Tε rTε φTε ∧
          (∀ p ∈ PT, 0 < rTε p ∧ 0 < partialV PT rTε p) ∧
          (∀ u ∈ Set.Icc uIn uEps,
            rTε (u, tildeVEps) = rε (u, vEps) ∧ φTε (u, tildeVEps) = φε (u, vEps) ∧
            Ω2Tε (u, tildeVEps) * deriv tildeV VEps =
              2 * N * |VEps| ^ (2 * N - 1) * Ω2ε (u, vEps)) ∧
          (∀ V ∈ Set.Icc VEps V₀,
            rTε (uEps, tildeV V) = rBgV (uEps, V) ∧
            φTε (uEps, tildeV V) = (1 - ε) * φBgV (uEps, V) ∧
            Ω2Tε (uEps, tildeV V) = |uEps| ^ (-(ε * c ^ 2 * (2 - ε))) * Ω2BgV (uEps, V)) ∧
          -- Weighted `C³` estimates in `(u, Ṽ)` (L.2805–2807)
          (∀ p ∈ RExtT,
            let lΩTε : ℝ × ℝ → ℝ := fun q => Real.log (Ω2Tε q)
            |rTε p - -p.1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
            |partialU PT rTε p + 1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 1) ∧
            C⁻¹ * |p.1| ^ (c ^ 2 + 2) ≤ partialV PT rTε p ∧
            partialV PT rTε p ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
            |rTε p| ≤ C * |p.1| ∧
            |partialV PT rTε p| ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
            |partialV PT (partialV PT rTε) p| ≤ C * |p.1| ^ (2 * (c ^ 2 + 1) + 1) ∧
            |partialV PT (partialV PT (partialV PT rTε)) p| ≤
              C * |p.1| ^ (3 * (c ^ 2 + 1) + 1) ∧
            |partialV PT (partialV PT (partialV PT (partialV PT rTε))) p| ≤
              C * |p.1| ^ (4 * (c ^ 2 + 1) + 1) ∧
            C⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω2Tε p ∧ Ω2Tε p ≤ C * |p.1| ^ (c ^ 2) ∧
            |partialV PT lΩTε p| ≤ C * |p.1| ^ (c ^ 2 + 1) ∧
            |partialV PT (partialV PT lΩTε) p| ≤ C * |p.1| ^ (2 * (c ^ 2 + 1)) ∧
            |partialV PT (partialV PT (partialV PT lΩTε)) p| ≤
              C * |p.1| ^ (3 * (c ^ 2 + 1)) ∧
            |partialV PT φTε p| ≤ C * |p.1| ^ (c ^ 2 + 1) ∧
            |partialV PT (partialV PT φTε) p| ≤ C * |p.1| ^ (2 * (c ^ 2 + 1)) ∧
            |partialV PT (partialV PT (partialV PT φTε)) p| ≤
              C * |p.1| ^ (3 * (c ^ 2 + 1)) ∧
            |partialU PT φTε p| ≤ C * |p.1| ^ (-1 : ℝ)) ∧
          -- Bondi `C³` estimates (L.2811–2812)
          (∀ p ∈ RExtT,
            let γTε := lapseGamma PT Ω2Tε rTε
            let γBarTε := lapseGammaBar PT rTε
            C⁻¹ * |p.1| ^ (-2 : ℝ) ≤ γTε p ∧ γTε p ≤ C * |p.1| ^ (-2 : ℝ) ∧
            |bondiDr1 PT rTε γTε p| ≤ C * |p.1| ^ (-3 : ℝ) ∧
            |bondiDr2 PT rTε γTε p| ≤ C * |p.1| ^ (-4 : ℝ) ∧
            |bondiDr3 PT rTε γTε p| ≤ C * |p.1| ^ (-5 : ℝ) ∧
            |γBarTε p| ≤ C ∧
            |bondiDr1 PT rTε γBarTε p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
            |bondiDr2 PT rTε γBarTε p| ≤ C * |p.1| ^ (-2 : ℝ) ∧
            |bondiDr3 PT rTε γBarTε p| ≤ C * |p.1| ^ (-3 : ℝ) ∧
            |bondiDr1 PT rTε φTε p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
            |bondiDr2 PT rTε φTε p| ≤ C * |p.1| ^ (-2 : ℝ) ∧
            |bondiDr3 PT rTε φTε p| ≤ C * |p.1| ^ (-3 : ℝ) ∧
            |partialU PT φTε p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
            |bondiDr1 PT rTε (partialU PT φTε) p| ≤ C * |p.1| ^ (-2 : ℝ) ∧
            |bondiDr2 PT rTε (partialU PT φTε) p| ≤ C * |p.1| ^ (-3 : ℝ) ∧
            |bondiDr3 PT rTε (partialU PT φTε) p| ≤ C * |p.1| ^ (-4 : ℝ)) ∧
          (∀ W ∈ Set.Icc 0 tildeV₀,
            |φTε (uIn, W)| ≤ C_in ∧ |bondiDr1 PT rTε φTε (uIn, W)| ≤ C_in ∧
            |bondiDr2 PT rTε φTε (uIn, W)| ≤ C_in ∧ |bondiDr3 PT rTε φTε (uIn, W)| ≤ C_in) ∧
          -- `C¹` double-null and Bondi `C²` differences on `[u_in, u_ε] × [0, V_♯]` (L.2830–2841)
          (∀ p ∈ RExtSharp,
            let γTε := lapseGamma PT Ω2Tε rTε
            let γV_bg := lapseGamma P_bg Ω2V rV
            let γBarTε := lapseGammaBar PT rTε
            let γBarV_bg := lapseGammaBar P_bg rV
            |rTε p - rV p| ≤ C * (ε * |p.1| ^ (c ^ 2 + 2 - 2 * η)) ∧
            |partialU PT rTε p - partialU P_bg rV p| ≤
              C * (ε * (|p.1| ^ (2 - 2 * η) + p.2 * |p.1| ^ (c ^ 2 + 1 - 2 * η))) ∧
            |partialU PT φTε p - (1 - ε) * partialU P_bg φV p| ≤
              C * (ε * |p.1| ^ (1 - α - 2 * η)) ∧
            |partialV PT φTε p - (1 - ε) * partialV P_bg φV p| ≤
              C * (ε * |p.1| ^ (c ^ 2 + 1 - 2 * η)) ∧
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
          -- `C_in ext difference` (L.2846): equal-radius `C²` convergence on `C_in^+ ∩ ℛ^Ext_ε`
          (∀ W ∈ Set.Icc 0 VSharp, ∃ V', (uIn, V') ∈ P_bg ∧ rTε (uIn, W) = rV (uIn, V')) ∧
          (∀ W V', W ∈ Set.Icc 0 VSharp → (uIn, V') ∈ P_bg → rTε (uIn, W) = rV (uIn, V') →
            |φTε (uIn, W) - φV (uIn, V')| ≤ C_in * ε ∧
            |bondiDr1 PT rTε φTε (uIn, W) - bondiDr1 P_bg rV φV (uIn, V')| ≤ C_in * ε ∧
            |bondiDr2 PT rTε φTε (uIn, W) - bondiDr2 P_bg rV φV (uIn, V')| ≤ C_in * ε) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact CriticalCollapse.Internal.exteriorRegionEpsilonProposition n hn c hc hcn Λ hΛ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end CriticalCollapse
-- FROZEN_ANCHOR_SUFFIX_END
