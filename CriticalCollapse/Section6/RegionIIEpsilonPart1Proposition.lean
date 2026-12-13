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
public import CriticalCollapse.Section6.UEpsVal
public import CriticalCollapse.Section6.RegionIEpsSet
public import CriticalCollapse.Section6.RegionIIEpsS1Set
public import CriticalCollapse.Section6.CoordVEpsMap
public import CriticalCollapse.Section6.HHatFn
public import CriticalCollapse.Section6.DVh1
public import CriticalCollapse.Section6.DVh2
public import CriticalCollapse.Section6.DVh3
public import CriticalCollapse.Section6.DVh4
import CriticalCollapse.Internal.RegionIIEpsilonPart1Proposition

@[expose] public section

namespace CriticalCollapse

/-- **Proposition 6.4** (`region II epsilon part 1 proposition`, paper L.2561–2563; proof
L.2564–2630; graph node `P:region-ii-epsilon-part-1-proposition`). Let `n ≥ 4` be an integer,
`c > 0` with `c² = (2n - 1)/(2n)`, and `Λ < 0`. Given a background locally naked singularity
solution of Sections 3–5 with constant `C_bg`, fix `η > 0` sufficiently small in terms of `n`,
`|Λ|` (L.2402, AR-2026-12-06-03), then `|u_in|`, `V₀ > 0` sufficiently small, and then `ε > 0`
sufficiently small with `u_ε = -2^{-1/ε}`. Set `c_ε = (1 - ε)c`, `c_ε² = 1 - 1/(2n_ε)`,
`V^ε = -|v|^{1/(2n_ε)}`, and `v_ε = v_{𝒞_ε}(u_ε)`. Then the perturbed solution of Definition 6.2
exists on `S₁ := ℛ^II_ε ∩ {v ≤ v_ε}` (extending `ℛ^I_ε`), is `C³` in `(u, V^ε)` and `(u, v)`,
satisfies the first-order `c_ε`-analogues of Section 4 in `(u, V^ε)`, the `RR-64-B'` corrected
higher-order `C²/C³` estimates in the renormalized chart `V̂` (L.2565, avoiding the `RR-F1-FA`
source error in `V^ε`), and the Bondi `C³` bounds (including `|∂^j_{r_ε} φ_ε(u_in, ·)| ≤ C_in`,
`j ≤ 3`), satisfies the displayed difference bootstrap (`A1 II diffference`–`A4 II diffference`,
L.2576–2579) and `C¹` double-null differences (`L.2609–2611`) with operators `D_u`, `D_V`
(`L.2571`), satisfies the six Bondi `C²` difference families `(Bondi gamma diff RII)`–
`(Bondi drn phi diff RII)` (`L.2616–2621`, with the printed `-10` exponent), and converges in
`C²` on `C_in^+ ∩ S₁` (`C_in RII difference`, `L.2627`) with constant `C_in(n, |Λ|, |u_in|)`. -/
theorem regionIIEpsilonPart1Proposition (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ : ℝ) (hΛ : Λ < 0) :
    ∀ (Cbg : ℝ), Cbg > 0 → ∃ (η₀ : ℝ), η₀ > 0 ∧ ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
      ∃ (U VStar C : ℝ), U > 0 ∧ VStar > 0 ∧ C > 0 ∧
      ∀ uIn ∈ Set.Ico (-U) 0, ∀ V₀ ∈ Set.Ioc 0 VStar, ∀ Ω2 r φ Ω2V rV φV : ℝ × ℝ → ℝ,
      IsSection3to5Background n c Λ uIn V₀ Cbg Ω2 r φ Ω2V rV φV →
      ∃ (ε₀ C_in : ℝ), ε₀ > 0 ∧ C_in > 0 ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        let uEps := uEpsVal ε
        let cε := (1 - ε) * c
        let αε := alphaC cε
        let α := alphaC c
        let N : ℝ := n
        let nε : ℝ := 1 / (2 * (1 - cε ^ 2))
        let D_bg := regionI c Λ uIn ∪ regionII c Λ uIn
        let P_bg := regionIIV n c Λ uIn ∪
          {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀}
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
        ∃ Ω2ε rε φε Ω2Veε rVeε φVeε : ℝ × ℝ → ℝ,
          let Hhat : ℝ → ℝ := hHatFn c Λ uIn ε r
          let VCε : ℝ → ℝ := fun u' => coordV n (vCurve cε Λ u')
          let uCε : ℝ → ℝ := fun V' => uCurve cε Λ (-|V'| ^ (2 * N))
          let uCVε : ℝ → ℝ := fun W => uCurve cε Λ (-|W| ^ (2 * nε))
          uIn < uEps ∧
          IsDoubleNullSolution 3 Λ D1 Ω2ε rε φε ∧
          HasCenterData D1 (phiCenterLog cε) Ω2ε rε φε ∧
          (∀ v : ℝ, (uEps, v) ∈ D1 → rε (uEps, v) = r (uEps, v) ∧
            φε (uEps, v) = (1 - ε) * φ (uEps, v)) ∧
          (∀ p ∈ D1, 0 < partialV D1 rε p) ∧
          IsDoubleNullSolution 3 Λ S1V Ω2Veε rVeε φVeε ∧
          (∀ p ∈ S1, rVeε (p.1, coordVε p.2) = rε p ∧ φVeε (p.1, coordVε p.2) = φε p ∧
            Ω2Veε (p.1, coordVε p.2) = 2 * nε * |coordVε p.2| ^ (2 * nε - 1) * Ω2ε p) ∧
          (∀ p ∈ S1V, 0 < rVeε p ∧ 0 < partialV S1V rVeε p) ∧
          -- `c_ε`-analogues on `S₁` (Section 4 `A3/A4`, `preliminary bounds II`, `L.1537–1648`)
          (∀ p ∈ S1,
            let γε := lapseGamma D1 Ω2ε rε
            |γε p - gammaA cε Λ p| ≤
              |p.1| ^ ((2 - αε) / 2) * (|p.2| ^ (cε ^ 2) * |p.1| ^ (-cε ^ 2) + |p.1| ^ 2)⁻¹ ∧
            |partialV D1 rε p - dvRA cε Λ p| ≤
              |p.1| ^ ((2 - αε) / 2) * (1 + |p.1| ^ (cε ^ 2 + 2) * |p.2| ^ (-cε ^ 2)) ∧
            C⁻¹ * (|p.2| ^ (cε ^ 2) * |p.1| ^ (-cε ^ 2) + |p.1| ^ 2)⁻¹ ≤ γε p ∧
            γε p ≤ C * (|p.2| ^ (cε ^ 2) * |p.1| ^ (-cε ^ 2) + |p.1| ^ 2)⁻¹ ∧
            C⁻¹ * (1 + |p.1| ^ (cε ^ 2 + 2) * |p.2| ^ (-cε ^ 2)) ≤ partialV D1 rε p ∧
            partialV D1 rε p ≤ C * (1 + |p.1| ^ (cε ^ 2 + 2) * |p.2| ^ (-cε ^ 2)) ∧
            |rε p - -p.1 / 2| ≤ C * |p.1| ^ (cε ^ 2 + 2) ∧
            |partialU D1 rε p + 1 / 2| ≤ C * |p.1| ^ 2) ∧
          -- `C³` estimates in `(u, V^ε)` / `V̂` (`RR-64-B'`, L.1685–1817 with `c → c_ε`)
          (∀ p ∈ S1V,
            let γVeε := lapseGamma S1V Ω2Veε rVeε
            let lΩVeε : ℝ × ℝ → ℝ := fun q => Real.log (Ω2Veε q)
            let lΩVh : ℝ × ℝ → ℝ := fun q => lΩVeε q - Hhat q.2
            C⁻¹ * |p.1| ≤ rVeε p ∧ rVeε p ≤ C * |p.1| ∧
            C⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * nε - 1) * |p.1| ^ (-cε ^ 2))⁻¹ ≤ γVeε p ∧
            γVeε p ≤ C * (|p.1| ^ 2 + |p.2| ^ (2 * nε - 1) * |p.1| ^ (-cε ^ 2))⁻¹ ∧
            C⁻¹ * (|p.1| ^ (cε ^ 2 + 2) + |p.2| ^ (2 * nε - 1)) ≤ partialV S1V rVeε p ∧
            partialV S1V rVeε p ≤ C * (|p.1| ^ (cε ^ 2 + 2) + |p.2| ^ (2 * nε - 1)) ∧
            C⁻¹ * |p.1| ^ (cε ^ 2) ≤ Ω2Veε p ∧ Ω2Veε p ≤ C * |p.1| ^ (cε ^ 2) ∧
            |partialU S1V φVeε p - (cε / |p.1|)| ≤ C * |p.1| ^ (1 - αε) ∧
            |partialV S1V φVeε p| ≤
              C * (|p.2| ^ (nε - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ (cε ^ 2 + 1)) ∧
            |partialU S1V (partialV S1V φVeε) p| ≤
              C * (|p.2| ^ (nε - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ (cε ^ 2)) ∧
            |partialU S1V lΩVeε p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
            |partialU S1V (partialU S1V rVeε) p| ≤ C * |p.1| ∧
            (p.2 ≠ coordVε uEps →
              |dVh1 S1V Hhat lΩVh p| + |dVh1 S1V Hhat lΩVh (uCVε p.2, p.2)| ≤
                C * (|p.1| ^ (cε ^ 2 + 1) + |p.2| ^ (nε - 1) * |uCVε p.2| ^ (-(1 / 2) : ℝ)) ∧
              |dVh2 S1V Hhat rVeε p| ≤ C * (|p.1| ^ (2 * cε ^ 2 + 3) +
                |p.1| ^ (cε ^ 2 + 2) * |p.2| ^ (nε - 1) * |uCVε p.2| ^ (-(1 / 2) : ℝ) +
                |p.2| ^ (2 * nε - 2)) ∧
              |Real.sqrt (rVeε p) * dVh2 S1V Hhat φVeε p| ≤
                C * (|p.2| ^ (nε - 2) + |p.1| ^ (2 * cε ^ 2 + (5 / 2 : ℝ))) ∧
              |partialU S1V (dVh2 S1V Hhat φVeε) p| ≤
                C * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ (nε - 2) + |p.1| ^ (2 * cε ^ 2 + 1)) ∧
              |partialU S1V (dVh1 S1V Hhat lΩVh) p| ≤
                C * (|p.1| ^ (cε ^ 2) + |p.2| ^ (nε - 1) * |p.1| ^ (-(3 / 2) : ℝ)) ∧
              |dVh2 S1V Hhat lΩVh p| ≤
                C * (|p.1| ^ (2 * cε ^ 2 + 2) + |p.2| ^ (nε - 2) * |uCVε p.2| ^ (-(1 / 2) : ℝ)) ∧
              |partialU S1V (partialU S1V (dVh1 S1V Hhat rVeε)) p| ≤ C * |p.1| ^ (cε ^ 2) ∧
              |partialU S1V (dVh2 S1V Hhat rVeε) p| ≤ C * (|p.1| ^ (2 * cε ^ 2 + 2) +
                |p.2| ^ (nε - 1) * |uCVε p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ (cε ^ 2 + 1)) ∧
              |dVh3 S1V Hhat rVeε p| ≤ C * (|p.1| ^ (3 * cε ^ 2 + 4) +
                |p.1| ^ (cε ^ 2 + 2) * |p.2| ^ (nε - 2) * |uCVε p.2| ^ (-(1 / 2) : ℝ) +
                |p.2| ^ (2 * nε - 3)) ∧
              |Real.sqrt (rVeε p) * dVh3 S1V Hhat φVeε p| ≤
                C * (|p.1| ^ (3 * cε ^ 2 + (7 / 2 : ℝ)) + |p.2| ^ (nε - 3) +
                |p.2| ^ (nε - 2) * |uCVε p.2| ^ (-(1 / 2) : ℝ) *
                  |p.1| ^ (cε ^ 2 + (3 / 2 : ℝ))) ∧
              |dVh3 S1V Hhat lΩVh p| ≤ C * (|p.1| ^ (3 * cε ^ 2 + 3) +
                |p.2| ^ (nε - 2) * |uCVε p.2| ^ (-(1 / 2) : ℝ) +
                |p.2| ^ (nε - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
              |dVh4 S1V Hhat rVeε p| ≤ C * (|p.1| ^ (4 * cε ^ 2 + 5) +
                |p.1| ^ (cε ^ 2 + 2) * |p.2| ^ (nε - 2) * |uCVε p.2| ^ (-(1 / 2) : ℝ) +
                |p.2| ^ (nε - 3)))) ∧
          -- Bondi `C³` estimates (`L.2562`, `RR-64-D1`)
          (∀ p ∈ S1,
            |lapseGammaBar D1 rε p| ≤ C ∧ |partialU D1 φε p| ≤ C * |p.1| ^ (-1 : ℝ)) ∧
          (∀ v : ℝ, (uIn, v) ∈ S1 →
            |φε (uIn, v)| ≤ C_in ∧ |bondiDr1 D1 rε φε (uIn, v)| ≤ C_in ∧
            |bondiDr2 D1 rε φε (uIn, v)| ≤ C_in ∧ |bondiDr3 D1 rε φε (uIn, v)| ≤ C_in) ∧
          -- Difference bootstrap `(A1 II diffference)`–`(A4 II diffference)` (L.2576–2579)
          (∀ p ∈ S1,
            let V := coordV n p.2
            let γε := lapseGamma D1 Ω2ε rε
            let γ_bg := lapseGamma D_bg Ω2 r
            let dVφ : ℝ × ℝ → ℝ := fun q =>
              partialV S1V φVeε (q.1, coordVε (-|q.2| ^ (2 * n))) -
                (1 - ε) * partialV P_full φBgV q
            let dUφ : ℝ × ℝ → ℝ := fun q =>
              partialU S1V φVeε (q.1, coordVε (-|q.2| ^ (2 * n))) -
                (1 - ε) * partialU P_full φBgV q
            (∫ V' in VCε p.1..V, dVφ (p.1, V') ^ 2) +
                (∫ u' in p.1..uCε V, ∫ V' in VCε u'..V, |u'|⁻¹ * dVφ (u', V') ^ 2) ≤
              C * (ε ^ 2 * |p.1| ^ (2 - (8 * N - 1) / (2 * N ^ 2) - 2 * η)) ∧
            (∫ u' in p.1..uCε V, |u'| ^ (c ^ 2) * dUφ (u', V) ^ 2) ≤
              C * (ε ^ 2 * |p.1| ^ ((5 * N - 1) / (4 * N ^ 2) - 2 * η)) ∧
            |(γε p)⁻¹ - (γ_bg p)⁻¹| ≤
              C * (ε * (|p.2 / p.1| ^ (c ^ 2 - η) + |p.1| ^ (2 - η))) ∧
            |partialV S1V rVeε (p.1, coordVε p.2) - partialV P_full rBgV (p.1, V)| ≤
              C * (ε * (|V| ^ (2 * N - 1 - η) + |p.1| ^ (c ^ 2 + 2 - η)))) ∧
          -- `C¹` double-null difference estimates (L.2609–2611)
          (∀ p ∈ S1,
            let V := coordV n p.2
            let γV_bg := lapseGamma P_full Ω2BgV rBgV
            let qε : ℝ × ℝ := (p.1, coordVε p.2)
            let q0 : ℝ × ℝ := (p.1, V)
            |rε p - r p| ≤ C * (ε * |p.1| ^ (c ^ 2 + 2 - η)) ∧
            |partialU D1 rε p - partialU D_bg r p| ≤ C * (ε * |p.1| ^ (2 - η)) ∧
            |partialV S1V (partialU S1V rVeε) qε - partialV P_full (partialU P_full rBgV) q0| ≤
              C * (ε * |p.1| ^ (c ^ 2 + 1 - η) + ε * |V| ^ (2 * N - 1 - η) * |p.1| ^ (-1 : ℝ)) ∧
            |partialU D1 φε p - (1 - ε) * partialU D_bg φ p| ≤
              C * (ε * |p.1| ^ (1 - α - η)) ∧
            |partialV S1V φVeε qε - (1 - ε) * partialV P_full φBgV q0| ≤
              C * (ε * |p.1| ^ (c ^ 2 + 1 - η) +
                ε * |V| ^ (N - 1 - η) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
            |partialV S1V (lapseGamma S1V Ω2Veε rVeε) qε - partialV P_full γV_bg q0| ≤
              C * (ε * |p.1| ^ (c ^ 2 - 1 - η) +
                ε * |V| ^ (2 * N - 2 - η) * |p.1| ^ (-c ^ 2 - 4))) ∧
          -- Bondi `C²` difference estimates `(Bondi gamma diff RII)`–`(Bondi drn phi diff RII)`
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
          -- `C_in RII difference` (L.2627): equal-radius `C²` convergence on `C_in^+ ∩ S₁`
          (∀ v, (uIn, v) ∈ S1 → ∃ v', (uIn, v') ∈ D_bg ∧ rε (uIn, v) = r (uIn, v')) ∧
          (∀ v v', (uIn, v) ∈ S1 → (uIn, v') ∈ D_bg → rε (uIn, v) = r (uIn, v') →
            |φε (uIn, v) - φ (uIn, v')| ≤ C_in * ε ∧
            |bondiDr1 D1 rε φε (uIn, v) - bondiDr1 D_bg r φ (uIn, v')| ≤ C_in * ε ∧
            |bondiDr2 D1 rε φε (uIn, v) - bondiDr2 D_bg r φ (uIn, v')| ≤ C_in * ε) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact CriticalCollapse.Internal.regionIIEpsilonPart1Proposition n hn c hc hcn Λ hΛ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end CriticalCollapse
-- FROZEN_ANCHOR_SUFFIX_END
