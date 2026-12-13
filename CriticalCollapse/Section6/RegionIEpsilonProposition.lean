-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import CriticalCollapse.Model.IsDoubleNullSolution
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
public import CriticalCollapse.Section6.RiDiffWeight
import CriticalCollapse.Internal.RegionIEpsilonProposition

@[expose] public section

namespace CriticalCollapse

/-- **Proposition 6.3** (`region I epsilon proposition`, paper L.2501–2503; proof L.2504–2557;
graph node `P:region-i-epsilon-proposition`). Let `n ≥ 4` be an integer, `c > 0` with
`c² = (2n - 1)/(2n)`, and `Λ < 0`. Given a background locally naked singularity solution of
Sections 3–5 (`(Ω², r, φ)` on `ℛ^I ∪ ℛ^II` and `(Ω̄², r̄, φ̄)` on `ℛ^II_V ∪ ℛ_Ext`) with
constant `C_bg`, fix `η > 0` sufficiently small in terms of `n`, `|Λ|` (L.2402, AR-2026-12-06-03),
then `|u_in|`, `V₀ > 0` sufficiently small, and then `ε > 0` sufficiently small with
`u_ε = -2^{-1/ε}`. Then the perturbed solution of Definition 6.2 exists on `ℛ^I_ε` as a `C³_{u,v}`
solution (`IsDoubleNullSolution 3`) with centre data `φ_ε(u, u) = -c_ε log(-u)` and `C_ε^+` data
`(1 - ε)φ`, `r` at `u = u_ε`, satisfies the weighted `C³` estimates in `(u, v)` (with the `RR-F1`
anomaly correction `1_{v > u_ε}` on the four tilde-lapse `∂_v`-bounds per `RR-63-B(v)`/`RIE-A`)
and in Bondi coordinates `(u, r_ε)`, satisfies the `C²_{u,v}` difference estimates (`L.2517–2519`,
the order `≤ 2` Section 3 difference analogues with modifications 1–4 of `L.2524–2529`, and
`gamma difference RI estimate` `L.2532`), satisfies the six Bondi `C²` difference families
`(Bondi gamma diff RI)`–`(Bondi drn phi diff RI)` (`L.2538–2549`), and converges in `C²` on
`C_in^+ ∩ ℛ^I_ε` (`C_in RI difference`, `L.2554`) with constant `C_in(n, |Λ|, |u_in|)`. -/
theorem regionIEpsilonProposition (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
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
        let D_bg := regionI c Λ uIn ∪ regionII c Λ uIn
        let RIε := regionIEpsSet c Λ uIn ε
        ∃ Ω2ε rε φε : ℝ × ℝ → ℝ,
          uIn < uEps ∧
          IsDoubleNullSolution 3 Λ RIε Ω2ε rε φε ∧
          HasCenterData RIε (phiCenterLog cε) Ω2ε rε φε ∧
          (∀ v, (uEps, v) ∈ RIε → rε (uEps, v) = r (uEps, v) ∧
            φε (uEps, v) = (1 - ε) * φ (uEps, v)) ∧
          (∀ p ∈ RIε, 0 < partialV RIε rε p) ∧
          -- Weighted `C³_{u,v}` estimates (Section 3 analogues at `c_ε`, `RR-F1`-corrected)
          (∀ p ∈ RIε,
            let φtε : ℝ × ℝ → ℝ := fun q => φε q - garfinklePhi cε q
            let γε : ℝ × ℝ → ℝ := lapseGamma RIε Ω2ε rε
            let γGε := garfinkleGamma cε
            let lΩε : ℝ × ℝ → ℝ := fun q => Real.log (Ω2ε q)
            let lΩGε : ℝ × ℝ → ℝ := fun q => Real.log (garfinkleOmega2 cε q)
            |γε p - γGε p| ≤ C * (|p.1| ^ ((2 - αε) / 2) * |γGε p|) ∧
            C⁻¹ * |γGε p| ≤ |γε p| ∧ |γε p| ≤ C * |γGε p| ∧
            |rε p - garfinkleR p| ≤ C * (|p.1| ^ ((2 - αε) / 2) * |p.2 - p.1|) ∧
            C⁻¹ * (|p.1| - |p.2|) ≤ rε p ∧ rε p ≤ C * (|p.1| - |p.2|) ∧
            |partialV RIε rε p - partialV RIε garfinkleR p| ≤
              C * (rε p ^ 2 * |p.1 / p.2| ^ (cε ^ 2)) ∧
            |partialV RIε rε p - partialV RIε garfinkleR p| ≤ C * |p.1| ^ (2 - αε) ∧
            |partialU RIε rε p - partialU RIε garfinkleR p| ≤
              C * min (rε p ^ 2 * |p.1 / p.2| ^ (cε ^ 2)) (rε p * |p.1|) ∧
            |rε p - garfinkleR p| ≤
              C * min (rε p ^ 3 * |p.1 / p.2| ^ (cε ^ 2)) (rε p ^ 2 * |p.1|) ∧
            (∫ v' in p.1..p.2, partialV RIε φtε (p.1, v') ^ 2) +
                (∫ u' in p.1..p.2, partialU RIε φtε (u', p.2) ^ 2) ≤
              C * (rε p * |p.1| ^ (2 - αε + αε * ((1 - cε ^ 2) / cε ^ 2))) ∧
            |Real.log (γε p) - Real.log (γGε p)| ≤ C * |p.1| ^ (2 - αε) ∧
            C⁻¹ * |p.1 / p.2| ^ (cε ^ 2) ≤ Ω2ε p ∧ Ω2ε p ≤ C * |p.1 / p.2| ^ (cε ^ 2) ∧
            C⁻¹ * |p.1 / p.2| ^ (cε ^ 2) ≤ γε p ∧ γε p ≤ C * |p.1 / p.2| ^ (cε ^ 2) ∧
            |φtε p| ≤ C * (rε p * |p.1| ^ (e1Exponent cε)) ∧
            |partialU RIε φtε p| ≤ C * |p.1| ^ (e1Exponent cε) ∧
            |partialV RIε φtε p| ≤
              C * (|p.1| ^ (cε ^ 2 + 1) * |p.2| ^ (-cε ^ 2) + |p.1| ^ (e1Exponent cε)) ∧
            |partialV RIε lΩε p - partialV RIε lΩGε p| ≤
              C * (|p.1| ^ ((3 / 2 : ℝ) + αε / (2 * cε ^ 2) - αε) /
                  |p.2| ^ (1 / 2 : ℝ)) +
                (if uEps < p.2 then C * ε * |uEps| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 1)
                  else 0) ∧
            |partialU RIε lΩε p - partialU RIε lΩGε p| ≤ C * |p.1| ^ (e1Exponent cε) ∧
            |partialV RIε Ω2ε p| ≤ C * (|p.1| ^ (cε ^ 2) * |p.2| ^ (-cε ^ 2 - 1)) ∧
            |partialU RIε (partialV RIε (partialV RIε rε)) p| ≤
              C * |p.1 / p.2| ^ (cε ^ 2 + 1) ∧
            |partialU RIε (partialU RIε (partialV RIε rε)) p| ≤
              C * |p.1 / p.2| ^ (cε ^ 2) ∧
            |partialV RIε (partialV RIε rε) p| ≤ C * (rε p * |p.1 / p.2| ^ (cε ^ 2 + 1)) ∧
            |partialU RIε (partialU RIε rε) p| ≤ C * |p.1| ∧
            |φtε p| ≤
              C * min (rε p ^ 3 * |p.1| ^ (cε ^ 2 - (1 / 2 : ℝ)) *
                  |p.2| ^ (-cε ^ 2 - (1 / 2 : ℝ)))
                (rε p ^ 2 * |p.1| ^ (cε ^ 2 - (1 / 2 : ℝ)) *
                  |p.2| ^ (-cε ^ 2 + (1 / 2 : ℝ))) ∧
            |partialU RIε φtε p| ≤
              C * min (rε p ^ 2 * |p.1| ^ (cε ^ 2 - (1 / 2 : ℝ)) *
                  |p.2| ^ (-cε ^ 2 - (1 / 2 : ℝ)))
                (rε p * |p.1| ^ (cε ^ 2 - (1 / 2 : ℝ)) *
                  |p.2| ^ (-cε ^ 2 + (1 / 2 : ℝ))) ∧
            |partialV RIε φtε p| ≤
              C * (rε p ^ 2 * |p.1| ^ (cε ^ 2 - (1 / 2 : ℝ)) *
                |p.2| ^ (-cε ^ 2 - (1 / 2 : ℝ))) ∧
            |partialU RIε (partialV RIε φtε) p| ≤
              C * (rε p * |p.1| ^ (cε ^ 2 - (1 / 2 : ℝ)) *
                |p.2| ^ (-cε ^ 2 - (1 / 2 : ℝ))) ∧
            |partialV RIε lΩε p - partialV RIε lΩGε p| ≤
              C * (rε p * |p.1| ^ (cε ^ 2 + (1 / 2 : ℝ)) *
                  |p.2| ^ (-cε ^ 2 - (1 / 2 : ℝ))) +
                (if uEps < p.2 then C * ε * rε p * |uEps / p.2| ^ (c ^ 2 + 1) else 0) ∧
            |Ω2ε p - garfinkleOmega2 cε p| ≤
              C * (rε p * |p.1| ^ (2 * cε ^ 2 + (1 / 2 : ℝ)) *
                  |p.2| ^ (-2 * cε ^ 2 + (1 / 2 : ℝ))) +
                (if uEps < p.2 then C * ε * |uEps| ^ (2 - α) * |p.1 / p.2| ^ (cε ^ 2)
                  else 0) ∧
            |partialV RIε (partialV RIε φtε) p| ≤
              C * (rε p * |p.1| ^ (cε ^ 2) * |p.2| ^ (-cε ^ 2 - 1)) ∧
            |partialU RIε (partialV RIε (partialV RIε φtε)) p| ≤
              C * (|p.1| ^ (cε ^ 2) * |p.2| ^ (-cε ^ 2 - 1)) ∧
            |partialU RIε (partialV RIε (partialV RIε lΩε)) p -
                partialU RIε (partialV RIε (partialV RIε lΩGε)) p| ≤
              C * (|p.1| ^ (cε ^ 2) * |p.2| ^ (-cε ^ 2 - 1)) ∧
            |partialV RIε (partialV RIε lΩε) p - partialV RIε (partialV RIε lΩGε) p +
                Λ / 2| ≤
              C * |p.1 / p.2| ^ (cε ^ 2 + 1) +
                (if uEps < p.2 then
                  C * ε * (|uEps| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 2) +
                    rε p ^ 2 * |uEps / p.2| ^ (2 * c ^ 2 + 2)) else 0) ∧
            |partialV RIε (partialV RIε Ω2ε) p -
                partialV RIε (partialV RIε (garfinkleOmega2 cε)) p| ≤
              C * |p.1 / p.2| ^ (2 * cε ^ 2 + (3 / 2 : ℝ)) +
                (if uEps < p.2 then
                  C * |p.1 / p.2| ^ (cε ^ 2 : ℝ) *
                    (ε * (|uEps| ^ (c ^ 2 + 2 : ℝ) * |p.2| ^ (-c ^ 2 - 2 : ℝ) +
                        rε p ^ (2 : ℕ) * |uEps / p.2| ^ (2 * c ^ 2 + 2 : ℝ)) +
                      |p.2| ^ (-1 : ℝ) *
                        (ε * |uEps| ^ (c ^ 2 + 2 : ℝ) * |p.2| ^ (-c ^ 2 - 1 : ℝ)) +
                      |p.2| ^ (-2 : ℝ) * (ε * |uEps| ^ (2 - α : ℝ)))
                else (0 : ℝ)) ∧
            |partialV RIε (partialV RIε (partialV RIε rε)) p| ≤
              C * (|p.1| ^ (cε ^ 2 + 2) * |p.2| ^ (-cε ^ 2 - 2)) ∧
            (p.1 < p.2 →
              |partialU RIε (partialV RIε (partialV RIε (partialV RIε
                  (fun q => Real.sqrt (rε q) * φtε q)))) p| ≤
                C * (rε p ^ (-(1 / 2) : ℝ) * |p.1| ^ (cε ^ 2 + 1) * |p.2| ^ (-cε ^ 2 - 2))) ∧
            |partialV RIε (partialV RIε (partialV RIε φtε)) p| ≤
              C * (|p.1| ^ (cε ^ 2 + 1) * |p.2| ^ (-cε ^ 2 - 2)) ∧
            |partialV RIε (partialV RIε (partialV RIε lΩε)) p -
                partialV RIε (partialV RIε (partialV RIε lΩGε)) p| ≤
              C * (|p.1| ^ (cε ^ 2 + 1) * |p.2| ^ (-cε ^ 2 - 2)) +
                (if uEps < p.2 then C * ε * |uEps| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 3)
                  else 0)) ∧
          -- Weighted Bondi `C³` estimates (L.2536–2537)
          (∀ p ∈ RIε,
            let γε : ℝ × ℝ → ℝ := lapseGamma RIε Ω2ε rε
            let γBarε : ℝ × ℝ → ℝ := lapseGammaBar RIε rε
            |bondiDr1 RIε rε γε p| ≤ C * (|p.1 / p.2| ^ (cε ^ 2) * |p.2| ^ (-1 : ℝ)) ∧
            |bondiDr2 RIε rε γε p| ≤ C * (|p.1 / p.2| ^ (cε ^ 2) * |p.2| ^ (-2 : ℝ)) ∧
            |bondiDr3 RIε rε γε p| ≤ C * (|p.1 / p.2| ^ (cε ^ 2) * |p.2| ^ (-3 : ℝ)) ∧
            |γBarε p| ≤ C ∧
            |bondiDr1 RIε rε γBarε p| ≤ C * (rε p * |p.1 / p.2| ^ (cε ^ 2)) ∧
            |bondiDr2 RIε rε γBarε p| ≤
              C * (|p.1 / p.2| ^ (cε ^ 2) * |p.1| * |p.2| ^ (-1 : ℝ)) ∧
            |bondiDr3 RIε rε γBarε p| ≤
              C * (|p.1 / p.2| ^ (cε ^ 2) * |p.1| * |p.2| ^ (-2 : ℝ)) ∧
            |bondiDr1 RIε rε φε p| ≤ C * |p.1 * p.2| ^ (-(1 / 2) : ℝ) ∧
            |bondiDr2 RIε rε φε p| ≤
              C * (|p.1| ^ (-(1 / 2) : ℝ) * |p.2| ^ (-(3 / 2) : ℝ)) ∧
            |bondiDr3 RIε rε φε p| ≤
              C * (|p.1| ^ (-(1 / 2) : ℝ) * |p.2| ^ (-(5 / 2) : ℝ)) ∧
            |partialU RIε φε p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
            |bondiDr1 RIε rε (partialU RIε φε) p| ≤
              C * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ (-(1 / 2) : ℝ)) ∧
            |bondiDr2 RIε rε (partialU RIε φε) p| ≤ C * |p.1 * p.2| ^ (-(3 / 2) : ℝ)) ∧
          (∀ v : ℝ, (uIn, v) ∈ RIε →
            |φε (uIn, v)| ≤ C_in ∧ |bondiDr1 RIε rε φε (uIn, v)| ≤ C_in ∧
            |bondiDr2 RIε rε φε (uIn, v)| ≤ C_in ∧ |bondiDr3 RIε rε φε (uIn, v)| ≤ C_in) ∧
          -- `C²_{u,v}` difference estimates (L.2517–2534)
          (∀ p ∈ RIε,
            let γε : ℝ × ℝ → ℝ := lapseGamma RIε Ω2ε rε
            let γ_bg : ℝ × ℝ → ℝ := lapseGamma D_bg Ω2 r
            let δφ : ℝ × ℝ → ℝ := fun q => φε q - (1 - ε) * φ q
            let δr : ℝ × ℝ → ℝ := fun q => rε q - r q
            let wL : ℝ := riDiffWeight n η p
            (∫ v' in p.1..p.2,
                (partialV RIε φε (p.1, v') - (1 - ε) * partialV D_bg φ (p.1, v')) ^ 2) +
              (∫ u' in p.1..min p.2 uEps,
                (partialU RIε φε (u', p.2) - (1 - ε) * partialU D_bg φ (u', p.2)) ^ 2) ≤
                C * (ε ^ 2 * r p * |p.1| ^ (2 - α + α * ((1 - c ^ 2) / c ^ 2) - η / (10 * N))) ∧
            |Real.log (γε p) -
                Real.log ((2 : ℝ) ^ (ε * (2 - ε)) * γ_bg p ^ ((1 - ε) ^ 2))| ≤
              C * (ε * |p.1| ^ (2 - α - η / (10 * N))) ∧
            |partialV RIε rε p - partialV D_bg r p| ≤
              C * (ε * r p ^ 2 * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
            |partialU RIε rε p - partialU D_bg r p| ≤
              C * (ε * wL * min (r p ^ 2 * |p.1 / p.2| ^ (c ^ 2)) (r p * |p.1|)) ∧
            |δr p| ≤ C * (ε * wL * min (r p ^ 3 * |p.1 / p.2| ^ (c ^ 2)) (r p ^ 2 * |p.1|)) ∧
            |partialV RIε (partialV RIε rε) p - partialV D_bg (partialV D_bg r) p| ≤
              C * (ε * wL * r p * |p.1 / p.2| ^ (c ^ 2 + 1)) ∧
            |partialU RIε (partialV RIε rε) p - partialU D_bg (partialV D_bg r) p| ≤
              C * (ε * wL * r p * |p.1 / p.2| ^ (c ^ 2)) ∧
            |partialU RIε (partialU RIε rε) p - partialU D_bg (partialU D_bg r) p| ≤
              C * (ε * wL * |p.1|) ∧
            |δφ p| ≤ C * (ε * wL * min (r p * |p.1| ^ (e1Exponent c))
              (min (r p ^ 3 * |p.1| ^ (c ^ 2 - (1 / 2 : ℝ)) *
                    |p.2| ^ (-c ^ 2 - (1 / 2 : ℝ)))
                (r p ^ 2 * |p.1| ^ (c ^ 2 - (1 / 2 : ℝ)) *
                    |p.2| ^ (-c ^ 2 + (1 / 2 : ℝ))))) ∧
            |partialU RIε δφ p| ≤ C * (ε * wL * min (|p.1| ^ (e1Exponent c))
              (min (r p ^ 2 * |p.1| ^ (c ^ 2 - (1 / 2 : ℝ)) *
                    |p.2| ^ (-c ^ 2 - (1 / 2 : ℝ)))
                (r p * |p.1| ^ (c ^ 2 - (1 / 2 : ℝ)) *
                    |p.2| ^ (-c ^ 2 + (1 / 2 : ℝ))))) ∧
            |partialV RIε δφ p| ≤ C * (ε * wL *
              (r p ^ 2 * |p.1| ^ (c ^ 2 - (1 / 2 : ℝ)) * |p.2| ^ (-c ^ 2 - (1 / 2 : ℝ)))) ∧
            |partialU RIε (partialV RIε δφ) p| ≤ C * (ε * wL *
              (r p * |p.1| ^ (c ^ 2 - (1 / 2 : ℝ)) * |p.2| ^ (-c ^ 2 - (1 / 2 : ℝ)))) ∧
            |partialV RIε (partialV RIε δφ) p| ≤ C * (ε * wL *
              (r p * |p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2 - 1))) ∧
            |partialU RIε (partialU RIε δφ) p| ≤
              C * (ε * |p.1| ^ (-2 : ℝ) * |p.1 / p.2| ^ ((1 / 2 : ℝ) + η / (10 * N))) ∧
            |γε p - γ_bg p| ≤ C * (ε * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
            |partialV RIε γε p - partialV D_bg γ_bg p| ≤
              C * (ε * |p.2| ^ (-1 : ℝ) * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
            |partialV RIε (partialV RIε γε) p - partialV D_bg (partialV D_bg γ_bg) p| ≤
              C * (ε * |p.2| ^ (-2 : ℝ) * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N)))) ∧
          -- Bondi `C²` difference estimates (L.2538–2549)
          (∀ p ∈ RIε,
            let γε : ℝ × ℝ → ℝ := lapseGamma RIε Ω2ε rε
            let γ_bg : ℝ × ℝ → ℝ := lapseGamma D_bg Ω2 r
            let γBarε : ℝ × ℝ → ℝ := lapseGammaBar RIε rε
            let γBar_bg : ℝ × ℝ → ℝ := lapseGammaBar D_bg r
            |γε p - γ_bg p| ≤ C * (ε * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
            |bondiDr1 RIε rε γε p - bondiDr1 D_bg r γ_bg p| ≤
              C * (ε * |p.2| ^ (-1 : ℝ) * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
            |bondiDr2 RIε rε γε p - bondiDr2 D_bg r γ_bg p| ≤
              C * (ε * |p.2| ^ (-2 : ℝ) * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
            |γBarε p - γBar_bg p| ≤ C * (ε * r p * |p.1| ^ (1 - η / (10 * N))) ∧
            |bondiDr1 RIε rε γBarε p - bondiDr1 D_bg r γBar_bg p| ≤
              C * (ε * r p * |p.1 / p.2| ^ (c ^ 2 + η / (10 * N))) ∧
            |bondiDr2 RIε rε γBarε p - bondiDr2 D_bg r γBar_bg p| ≤
              C * (ε * |p.1 / p.2| ^ (c ^ 2 + 1 + η / (10 * N))) ∧
            |bondiDr1 RIε rε φε p - (1 - ε) * bondiDr1 D_bg r φ p| ≤
              C * (ε * r p * |p.1 / p.2| ^ (c ^ 2 + (1 / 2 : ℝ) + η / (10 * N))) ∧
            |bondiDr2 RIε rε φε p - (1 - ε) * bondiDr2 D_bg r φ p| ≤
              C * (ε * r p * |p.2| ^ (-1 : ℝ) *
                |p.1 / p.2| ^ (c ^ 2 + (1 / 2 : ℝ) + η / (10 * N))) ∧
            |partialU RIε φε p - (1 - ε) * partialU D_bg φ p| ≤
              C * (ε * |p.1| ^ (1 + α / (2 * c ^ 2) - α - η / (10 * N))) ∧
            |bondiDr1 RIε rε (partialU RIε φε) p -
                (1 - ε) * bondiDr1 D_bg r (partialU D_bg φ) p| ≤
              C * (ε * |p.1 / p.2| ^ (c ^ 2 + (1 / 2 : ℝ) + η / (10 * N)))) ∧
          -- `C_in RI difference` (L.2554): equal-radius `C²` convergence on `C_in^+ ∩ ℛ^I_ε`
          (∀ v : ℝ, (uIn, v) ∈ RIε → ∃ v' : ℝ, (uIn, v') ∈ D_bg ∧ rε (uIn, v) = r (uIn, v')) ∧
          (∀ v v' : ℝ, (uIn, v) ∈ RIε → (uIn, v') ∈ D_bg → rε (uIn, v) = r (uIn, v') →
            |φε (uIn, v) - φ (uIn, v')| ≤ C_in * ε ∧
            |bondiDr1 RIε rε φε (uIn, v) - bondiDr1 D_bg r φ (uIn, v')| ≤ C_in * ε ∧
            |bondiDr2 RIε rε φε (uIn, v) - bondiDr2 D_bg r φ (uIn, v')| ≤ C_in * ε) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact CriticalCollapse.Internal.regionIEpsilonProposition n hn c hc hcn Λ hΛ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end CriticalCollapse
-- FROZEN_ANCHOR_SUFFIX_END
