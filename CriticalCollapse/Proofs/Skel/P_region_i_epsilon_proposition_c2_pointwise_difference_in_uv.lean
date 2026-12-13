module

public import CriticalCollapse.Proofs.B0x287.Covering
public import CriticalCollapse.Proofs.Elem.BN01
public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.Model2.Displays
public import CriticalCollapse.Proofs.NCData.Regions
public import CriticalCollapse.Proofs.Ri211.Region
public import CriticalCollapse.Section2.HasCenterData
public import CriticalCollapse.Section3.GarfinkleGamma
public import CriticalCollapse.Section3.PhiCenterLog
public import CriticalCollapse.Section3.AlphaC
public import CriticalCollapse.Proofs.RiEps.DifferenceFields

@[expose] public section

namespace CriticalCollapse.Skel

open Set NCData Elem B0 B0x287 GammaCe Ri211 RiEps
open scoped Function

set_option autoImplicit false

/-- Region I pointwise scalar and radius differences, including the reviewed mixed companions and D-uu. -/
def P_region_i_epsilon_proposition_c2_pointwise_difference_in_uv : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    ∃ η₀ > 0, ∀ η ∈ Ioc (0 : ℝ) η₀,
    ∃ U > 0, ∃ e > 0, e ≤ 1 / (200 * (n : ℝ)^2) ∧ ∃ C > 0,
    ∀ uIn ∈ Ico (-U) (0 : ℝ),
    ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ ε ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let c := b0c n
      let uE := Elem.uEps ε
      let cε := cEps c ε
      let D := regionIEps uIn uE c Λ ε
      ∀ S : NonCollapsingSolutionData uE (vCurveEps c Λ ε uE) ε Λ,
      S.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
      S.domainEps = D →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData D (phiCenterLog cε) S.OmegaEpsSq S.radiusEps S.phiEps →
      (∀ v, (uE, v) ∈ D →
        S.OmegaSq (uE, v) = paperLapse n Ωb (uE, v) ∧
        S.radius (uE, v) = rb (toUV n (uE, v)) ∧
        S.phi (uE, v) = φb (toUV n (uE, v))) →
      (∀ v, (uE, v) ∈ D →
        let p := (uE, v)
        Real.log (Model2.renormLapse D S.OmegaEpsSq S.radiusEps p) -
            Real.log (garfinkleGamma cε p) =
          (1 - ε)^2 *
            (Real.log (Model2.renormLapse S.domain S.OmegaSq S.radius p) -
              Real.log (garfinkleGamma c p))) →
      let δφ := scalarDifference S.phi S.phiEps ε
      let δr := radiusDifference S.radius S.radiusEps
      let α := alphaC c
      let e₁ := 1 + α / (2 * c^2) - α
      let loss := η / (10 * (n : ℝ))
      ∀ p ∈ D,
        let r := S.radius p
        let u := |p.1|
        let v := |p.2|
        let X := |p.1 / p.2|
        let Z := u^(c^2 - (1 / 2 : ℝ)) * v^(-c^2 - (1 / 2 : ℝ)) * X^loss
        |δφ p| ≤ C * ε * min (r * u^(e₁ - loss)) (min (r^3 * Z) (r^2 * Z * v)) ∧
        |partialU D δφ p| ≤ C * ε * min (u^(e₁ - loss)) (min (r^2 * Z) (r * Z * v)) ∧
        |partialV D δφ p| ≤ C * ε * r^2 * Z ∧
        |partialV D δφ p| ≤ C * ε * (u * X^(c^2 + loss) + u^(e₁ - loss)) ∧
        |partialU D (partialV D δφ) p| ≤ C * ε * r * Z ∧
        |partialV D (partialV D δφ) p| ≤ C * ε * r * X^(c^2 + loss) / v ∧
        |partialU D (partialU D δφ) p| ≤
          C * ε * u^(-2 : ℝ) * X^((1 / 2 : ℝ) + loss) ∧
        |partialU D (partialV D (partialV D δφ)) p| ≤ C * ε * X^(c^2 + loss) / v ∧
        |δr p| ≤ C * ε * min (r^3 * X^(c^2 + loss)) (r^2 * u) ∧
        |partialU D δr p| ≤ C * ε * min (r^2 * X^(c^2 + loss)) (r * u) ∧
        |partialV D δr p| ≤ C * ε * r^2 * X^(c^2 + loss) ∧
        |partialU D (partialV D δr) p| ≤ C * ε * r * X^(c^2 + loss) ∧
        |partialV D (partialV D δr) p| ≤ C * ε * r * X^(c^2 + 1 + loss) ∧
        |partialU D (partialU D δr) p| ≤ C * ε * u^(1 - loss) ∧
        |partialU D (partialV D (partialV D δr)) p| ≤ C * ε * X^(c^2 + 1 + loss)

end CriticalCollapse.Skel
