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
public import CriticalCollapse.Proofs.BondiConv2.Null

@[expose] public section

namespace CriticalCollapse.Skel

open Set NCData Elem B0 B0x287 GammaCe Ri211
open scoped Function

set_option autoImplicit false

/-- Restricted Region I Bondi C³ estimates and the six C² difference families at paired chart points. -/
def P_region_i_epsilon_proposition_bondi_differences : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    ∃ η₀ > 0, ∀ η ∈ Ioc (0 : ℝ) η₀,
    ∃ U > 0, ∃ e > 0, e ≤ 1 / (200 * (n : ℝ)^2) ∧ ∃ C > 0,
    ∀ uIn ∈ Ico (-U) (0 : ℝ), ∃ C_in > 0,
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
      let γ := Model2.renormLapse S.domain S.OmegaSq S.radius
      let γε := Model2.renormLapse D S.OmegaEpsSq S.radiusEps
      let γbar := Gt36.bondiGammabar S.domain S.radius
      let γbarε := Gt36.bondiGammabar D S.radiusEps
      let chart := Gt36.bondiMap S.radius
      let chartε := Gt36.bondiMap S.radiusEps
      let B := chart '' S.domain
      let Bε := chartε '' D
      let inv := Function.invFunOn chart S.domain
      let invε := Function.invFunOn chartε D
      let f := S.phi ∘ inv
      let fε := S.phiEps ∘ invε
      let g := γ ∘ inv
      let gε := γε ∘ invε
      let h := γbar ∘ inv
      let hε := γbarε ∘ invε
      let N := fun q => BondiConv2.bondiN B (h q) f q
      let Nε := fun q => BondiConv2.bondiN Bε (hε q) fε q
      let α := alphaC c
      let loss := η / (10 * (n : ℝ))
      (∀ p ∈ D,
        let q := chart p
        let qε := chartε p
        let r := S.radius p
        let u := |p.1|
        let v := |p.2|
        let X := |p.1 / p.2|
        let w := X^(cε^2)
        (∀ a ∈ ({S.phiEps, γε, γbarε} : Set (ℝ × ℝ → ℝ)),
          let A := a ∘ invε
          let r₁ := partialV D S.radiusEps p
          let r₂ := partialV D (partialV D S.radiusEps) p
          let r₃ := partialV D (partialV D (partialV D S.radiusEps)) p
          let a₁ := partialV D a p
          let a₂ := partialV D (partialV D a) p
          let a₃ := partialV D (partialV D (partialV D a)) p
          A qε = a p ∧
          partialV Bε A qε = a₁ / r₁ ∧
          ((partialV Bε)^[2] A) qε = a₂ / r₁^2 - r₂ * a₁ / r₁^3 ∧
          ((partialV Bε)^[3] A) qε =
            a₃ / r₁^3 - 3 * r₂ * a₂ / r₁^4 - r₃ * a₁ / r₁^4 + 3 * r₂^2 * a₁ / r₁^5 ∧
          |partialV Bε A qε| ≤ 4 * |a₁| ∧
          |((partialV Bε)^[2] A) qε| ≤ 16 * |a₂| + 64 * |r₂| * |a₁| ∧
          |((partialV Bε)^[3] A) qε| ≤
            64 * |a₃| + 768 * |r₂| * |a₂| + 256 * |r₃| * |a₁| + 3072 * |r₂|^2 * |a₁|) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ 3 →
          |((partialV Bε)^[k] fε) qε| ≤ C / (Real.sqrt u * Real.sqrt v * v^(k - 1)) ∧
          |((partialV Bε)^[k] gε) qε| ≤ C * w / v^k ∧
          |((partialV Bε)^[k] hε) qε| ≤ C * w * u / v^(k - 1)) ∧
        Nε qε = partialU D S.phiEps p ∧
        partialV Bε Nε qε =
          partialV D (partialU D S.phiEps) p / partialV D S.radiusEps p ∧
        ((partialV Bε)^[2] Nε) qε =
          partialV D (partialV D (partialU D S.phiEps)) p / (partialV D S.radiusEps p)^2 -
            partialV D (partialV D S.radiusEps) p * partialV D (partialU D S.phiEps) p /
              (partialV D S.radiusEps p)^3 ∧
        |gε qε| ≤ C * w ∧
        |hε qε| ≤ C ∧
        |Nε qε| ≤ C / u ∧
        |partialV Bε Nε qε| ≤ C / u^2 * X^(1 / 2 : ℝ) ∧
        |((partialV Bε)^[2] Nε) qε| ≤ C / u^3 * X^(3 / 2 : ℝ) ∧
        (∀ i : ℕ, i ≤ 2 →
          |((partialV Bε)^[i] gε) qε - ((partialV B)^[i] g) q| ≤
            C * ε * v^(-(i : ℝ)) * X^(c^2 + loss)) ∧
        |hε qε - h q| ≤ C * ε * r * u^(1 - loss) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
          |((partialV Bε)^[j] hε) qε - ((partialV B)^[j] h) q| ≤
            C * ε * r^(2 - j) * X^(c^2 + (j : ℝ) - 1 + loss) ∧
          |((partialV Bε)^[j] fε) qε - (1 - ε) * ((partialV B)^[j] f) q| ≤
            C * ε * r * v^(1 - (j : ℝ)) * X^(c^2 + (1 / 2 : ℝ) + loss)) ∧
        |Nε qε - (1 - ε) * N q| ≤ C * ε * u^(1 + α / (2 * c^2) - α - loss) ∧
        |partialV Bε Nε qε - (1 - ε) * partialV B N q| ≤
          C * ε * X^(c^2 + (1 / 2 : ℝ) + loss)) ∧
      ∀ ρ : ℝ, (uIn, ρ) ∈ Bε → ∀ k : ℕ, k ≤ 3 →
        |((partialV Bε)^[k] fε) (uIn, ρ)| ≤ C_in

end CriticalCollapse.Skel
