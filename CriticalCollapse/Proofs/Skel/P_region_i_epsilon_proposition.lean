module

public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.Rij276.LapseIdentity
public import CriticalCollapse.Section3.GarfinkleOmega2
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
public import CriticalCollapse.Proofs.RrChainB.DeltaEnergy
public import CriticalCollapse.Proofs.RiEps.DifferenceFields
public import CriticalCollapse.Proofs.BondiConv2.Null
public import CriticalCollapse.Proofs.Gt36.BondiFields
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.FrozenCarriers

@[expose] public section

namespace CriticalCollapse.Skel

open Set MeasureTheory Geom NCData Elem Gcc258 LocRi191 B0 B0x287 RrChainC RrChainD
  DoubleNull GammaCe Rrx294 Ri211 Rij276 RiEps

set_option autoImplicit false

/-- Proposition 6.3 on the identified perturbed Region I solution. -/
def P_region_i_epsilon_proposition : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    ∃ η₀ > 0, ∀ η ∈ Ioc (0 : ℝ) η₀,
    ∃ U > 0, ∃ C > 0,
    ∀ uIn ∈ Ico (-U) (0 : ℝ), ∃ C_in > 0, ∀ V0 > 0,
    ∃ e > 0, e ≤ 1 / (200 * (n : ℝ)^2) ∧
    ∀ (Cbg : ℝ), 0 < Cbg →
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsSection3to5Background n (b0c n) Λ uIn V0 Cbg
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n)
        Ωb rb φb →
    ∀ ε ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let c := b0c n
      let uEps := Elem.uEps ε
      let cε := cEps c ε
      let cεSq : ℝ := cε ^ 2
      let α := alphaC c
      let αε := alphaC cε
      let e₁ := 1 + αε / (2 * cεSq) - αε
      let RIε := regionIEps uIn uEps c Λ ε
      let DB := b0D uIn
      let Ω := paperLapse n Ωb
      let r := rb ∘ toUV n
      let φ := φb ∘ toUV n
      ∃ source : NonCollapsingSolutionData uEps (vCurveEps c Λ ε uEps) ε Λ,
        source.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn ∧ source.domainEps = RIε ∧
        EqOn source.OmegaSq Ω source.domain ∧
        EqOn source.radius r source.domain ∧
        EqOn source.phi φ source.domain ∧
        HasCenterData source.domain (phiCenterLog c) source.OmegaSq source.radius source.phi ∧
        HasCenterData RIε (phiCenterLog cε) source.OmegaEpsSq source.radiusEps source.phiEps ∧
        (∀ v, (uEps, v) ∈ RIε →
          source.OmegaSq (uEps, v) = paperLapse n Ωb (uEps, v) ∧
          source.radius (uEps, v) = rb (toUV n (uEps, v)) ∧
          source.phi (uEps, v) = φb (toUV n (uEps, v))) ∧
        let Ω2ε := source.OmegaEpsSq
        let rε := source.radiusEps
        let φε := source.phiEps
        (∀ p ∈ RIε,
          partialV RIε rε p ∈ Icc (1/4 : ℝ) (3/4) ∧
          -partialU RIε rε p ∈ Icc (1/4 : ℝ) (3/4)) ∧
        (∀ v, (uEps, v) ∈ RIε →
          let p := (uEps, v)
          Real.log (Model2.renormLapse RIε Ω2ε rε p) - Real.log (garfinkleGamma cε p) =
            (1 - ε)^2 *
              (Real.log (Model2.renormLapse source.domain source.OmegaSq source.radius p) -
                Real.log (garfinkleGamma c p))) ∧
          (∀ p ∈ RIε,
            let φtε : ℝ × ℝ → ℝ := fun q => φε q - garfinklePhi cε q
            let γε : ℝ × ℝ → ℝ := Model2.renormLapse RIε Ω2ε rε
            let γGε := garfinkleGamma cε
            let lΩε : ℝ × ℝ → ℝ := fun q => Real.log (Ω2ε q)
            let lΩGε : ℝ × ℝ → ℝ := fun q => Real.log (garfinkleOmega2 cε q)
            let L := logLapseError Ω2ε cε
            let active := fun (h : ℝ → ℝ) v => if uEps < v then h v else 0
            let backgroundSlope := partialV source.domain source.radius
            let H := fun v => ε * (2 - ε) * Real.log (2 * backgroundSlope (uEps, v))
            let H₁ := fun v => ε * (2 - ε) *
              (partialV source.domain backgroundSlope (uEps, v) / backgroundSlope (uEps, v))
            let H₂ := fun v => ε * (2 - ε) *
              (partialV source.domain (partialV source.domain backgroundSlope) (uEps, v) /
                backgroundSlope (uEps, v) -
                (partialV source.domain backgroundSlope (uEps, v) / backgroundSlope (uEps, v))^2)
            let H₃ := derivWithin H₂ (Icc uEps (vCurveEps c Λ ε uEps))
            let h₀ := active H p.2
            let h₁ := active H₁ p.2
            let h₂ := active H₂ p.2
            let h₃ := active H₃ p.2
            |partialV RIε L p - h₁| ≤
              C * |p.1| ^ ((1 - cεSq) * (3 + 2*cεSq) / 2) * Real.sqrt |p.1 / p.2| ∧
            |partialV RIε L p - h₁| ≤
              C * rε p * |p.1| ^ (cεSq + 1 / 2) * |p.2| ^ (-cεSq - 1 / 2) ∧
            |partialV RIε (partialV RIε L) p + Λ / 2 - h₂| ≤
              C * |p.1 / p.2| ^ (cεSq + 1) ∧
            |partialV RIε (partialV RIε (partialV RIε L)) p - h₃| ≤
              C * |p.1| ^ (cεSq + 1) * |p.2| ^ (-cεSq - 2) ∧
            |GarfExact.lapse cε p * (Real.exp (L p - h₀) - 1)| ≤
              C * rε p * |p.1| ^ (2 * cεSq + 1 / 2) * |p.2| ^ (-2 * cεSq + 1 / 2) ∧
            |h₀| ≤ C * ε * |uEps| ^ (2 - α) ∧
            |h₁| ≤ C * ε * |uEps| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 1) ∧
            |h₂| ≤ C * ε * (|uEps| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 2) +
              rε p ^ 2 * |uEps / p.2| ^ (2 * c ^ 2 + 2)) ∧
            |h₃| ≤ C * ε * |uEps| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 3) ∧
            |γε p - γGε p| ≤ C * (|p.1| ^ ((2 - αε) / 2) * |γGε p|) ∧
            C⁻¹ * |γGε p| ≤ |γε p| ∧ |γε p| ≤ C * |γGε p| ∧
            |rε p - garfinkleR p| ≤ C * (|p.1| ^ ((2 - αε) / 2) * |p.2 - p.1|) ∧
            C⁻¹ * (|p.1| - |p.2|) ≤ rε p ∧ rε p ≤ C * (|p.1| - |p.2|) ∧
            |partialV RIε rε p - partialV RIε garfinkleR p| ≤
              C * (rε p ^ 2 * |p.1 / p.2| ^ (cεSq)) ∧
            |partialV RIε rε p - partialV RIε garfinkleR p| ≤ C * |p.1| ^ (2 - αε) ∧
            |partialU RIε rε p - partialU RIε garfinkleR p| ≤
              C * min (rε p ^ 2 * |p.1 / p.2| ^ (cεSq)) (rε p * |p.1|) ∧
            |rε p - garfinkleR p| ≤
              C * min (rε p ^ 3 * |p.1 / p.2| ^ (cεSq)) (rε p ^ 2 * |p.1|) ∧
            (∫ v' in p.1..p.2, partialV RIε φtε (p.1, v') ^ 2) +
                (∫ u' in p.1..min p.2 uEps, partialU RIε φtε (u', p.2) ^ 2) ≤
              C * (rε p * |p.1| ^ (2 - αε + αε * ((1 - cεSq) / cεSq))) ∧
            |Real.log (γε p) - Real.log (γGε p)| ≤ C * |p.1| ^ (2 - αε) ∧
            C⁻¹ * |p.1 / p.2| ^ (cεSq) ≤ Ω2ε p ∧ Ω2ε p ≤ C * |p.1 / p.2| ^ (cεSq) ∧
            C⁻¹ * |p.1 / p.2| ^ (cεSq) ≤ γε p ∧ γε p ≤ C * |p.1 / p.2| ^ (cεSq) ∧
            |φtε p| ≤ C * (rε p * |p.1| ^ (e₁)) ∧
            |partialU RIε φtε p| ≤ C * |p.1| ^ (e₁) ∧
            |partialV RIε φtε p| ≤
              C * (|p.1| ^ (cεSq + 1) * |p.2| ^ (-cεSq) + |p.1| ^ (e₁)) ∧
            |partialV RIε lΩε p - partialV RIε lΩGε p| ≤
              C * (|p.1| ^ ((3 / 2 : ℝ) + αε / (2 * cεSq) - αε) /
                  |p.2| ^ (1 / 2 : ℝ)) +
                (if uEps < p.2 then C * ε * |uEps| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 1)
                  else 0) ∧
            |partialU RIε lΩε p - partialU RIε lΩGε p| ≤ C * |p.1| ^ (e₁) ∧
            |partialV RIε Ω2ε p| ≤ C * (|p.1| ^ (cεSq) * |p.2| ^ (-cεSq - 1)) ∧
            |partialU RIε (partialV RIε (partialV RIε rε)) p| ≤
              C * |p.1 / p.2| ^ (cεSq + 1) ∧
            |partialU RIε (partialU RIε (partialV RIε rε)) p| ≤
              C * |p.1 / p.2| ^ (cεSq) ∧
            |partialV RIε (partialV RIε rε) p| ≤ C * (rε p * |p.1 / p.2| ^ (cεSq + 1)) ∧
            |partialU RIε (partialU RIε rε) p| ≤ C * |p.1| ∧
            |φtε p| ≤
              C * min (rε p ^ 3 * |p.1| ^ (cεSq - (1 / 2 : ℝ)) *
                  |p.2| ^ (-cεSq - (1 / 2 : ℝ)))
                (rε p ^ 2 * |p.1| ^ (cεSq - (1 / 2 : ℝ)) *
                  |p.2| ^ (-cεSq + (1 / 2 : ℝ))) ∧
            |partialU RIε φtε p| ≤
              C * min (rε p ^ 2 * |p.1| ^ (cεSq - (1 / 2 : ℝ)) *
                  |p.2| ^ (-cεSq - (1 / 2 : ℝ)))
                (rε p * |p.1| ^ (cεSq - (1 / 2 : ℝ)) *
                  |p.2| ^ (-cεSq + (1 / 2 : ℝ))) ∧
            |partialV RIε φtε p| ≤
              C * (rε p ^ 2 * |p.1| ^ (cεSq - (1 / 2 : ℝ)) *
                |p.2| ^ (-cεSq - (1 / 2 : ℝ))) ∧
            |partialU RIε (partialV RIε φtε) p| ≤
              C * (rε p * |p.1| ^ (cεSq - (1 / 2 : ℝ)) *
                |p.2| ^ (-cεSq - (1 / 2 : ℝ))) ∧
            |partialV RIε lΩε p - partialV RIε lΩGε p| ≤
              C * (rε p * |p.1| ^ (cεSq + (1 / 2 : ℝ)) *
                  |p.2| ^ (-cεSq - (1 / 2 : ℝ))) +
                (if uEps < p.2 then C * ε * rε p * |uEps / p.2| ^ (c ^ 2 + 1) else 0) ∧
            |Ω2ε p - garfinkleOmega2 cε p| ≤
              C * (rε p * |p.1| ^ (2 * cεSq + (1 / 2 : ℝ)) *
                  |p.2| ^ (-2 * cεSq + (1 / 2 : ℝ))) +
                (if uEps < p.2 then C * ε * |uEps| ^ (2 - α) * |p.1 / p.2| ^ (cεSq)
                  else 0) ∧
            |partialV RIε (partialV RIε φtε) p| ≤
              C * (rε p * |p.1| ^ (cεSq) * |p.2| ^ (-cεSq - 1)) ∧
            |partialU RIε (partialV RIε (partialV RIε φtε)) p| ≤
              C * (|p.1| ^ (cεSq) * |p.2| ^ (-cεSq - 1)) ∧
            |partialU RIε (partialV RIε (partialV RIε lΩε)) p -
                partialU RIε (partialV RIε (partialV RIε lΩGε)) p| ≤
              C * (|p.1| ^ (cεSq) * |p.2| ^ (-cεSq - 1)) ∧
            |partialV RIε (partialV RIε lΩε) p - partialV RIε (partialV RIε lΩGε) p +
                Λ / 2| ≤
              C * |p.1 / p.2| ^ (cεSq + 1) +
                (if uEps < p.2 then
                  C * ε * (|uEps| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 2) +
                    rε p ^ 2 * |uEps / p.2| ^ (2 * c ^ 2 + 2)) else 0) ∧
            |partialV RIε (partialV RIε Ω2ε) p -
                partialV RIε (partialV RIε (garfinkleOmega2 cε)) p| ≤
              C * |p.1 / p.2| ^ (2 * cεSq + (3 / 2 : ℝ)) +
                (if uEps < p.2 then
                  C * |p.1 / p.2| ^ (cεSq : ℝ) *
                    (ε * (|uEps| ^ (c ^ 2 + 2 : ℝ) * |p.2| ^ (-c ^ 2 - 2 : ℝ) +
                        rε p ^ (2 : ℕ) * |uEps / p.2| ^ (2 * c ^ 2 + 2 : ℝ)) +
                      |p.2| ^ (-1 : ℝ) *
                        (ε * |uEps| ^ (c ^ 2 + 2 : ℝ) * |p.2| ^ (-c ^ 2 - 1 : ℝ)) +
                      |p.2| ^ (-2 : ℝ) * (ε * |uEps| ^ (2 - α : ℝ)))
                else (0 : ℝ)) ∧
            |partialV RIε (partialV RIε (partialV RIε rε)) p| ≤
              C * (|p.1| ^ (cεSq + 2) * |p.2| ^ (-cεSq - 2)) ∧
            (p.1 < p.2 →
              |partialU RIε (partialV RIε (partialV RIε (partialV RIε
                  (fun q => Real.sqrt (rε q) * φtε q)))) p| ≤
                C * (rε p ^ (-(1 / 2) : ℝ) * |p.1| ^ (cεSq + 1) * |p.2| ^ (-cεSq - 2))) ∧
            |partialU RIε (partialV RIε (partialV RIε (partialV RIε
                (fun q => lΩε q - lΩGε q)))) p| ≤
              C * |p.1| ^ (cεSq) * |p.2| ^ (-cεSq - 2) ∧
            |partialV RIε (partialV RIε (partialV RIε φtε)) p| ≤
              C * (|p.1| ^ (cεSq + 1) * |p.2| ^ (-cεSq - 2)) ∧
            |partialV RIε (partialV RIε (partialV RIε lΩε)) p -
                partialV RIε (partialV RIε (partialV RIε lΩGε)) p| ≤
              C * (|p.1| ^ (cεSq + 1) * |p.2| ^ (-cεSq - 2)) +
                (if uEps < p.2 then C * ε * |uEps| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 3)
                  else 0)) ∧
        let D := RIε
        let S := source
        let γ := Model2.renormLapse DB Ω r
        let γε := Model2.renormLapse D Ω2ε rε
        let δφ := scalarDifference φ φε ε
        let δr := radiusDifference r rε
        let δℓ := logarithmicGammaDifference γ γε ε
        let θ := η / (40 * (n : ℝ))
        let loss := η / (10 * (n : ℝ))
        let δ₁ := 1 + α / (2 * c^2) - α
        (∀ p ∈ D,
          RrChainB.deltaEnergy D δφ uEps p ≤
            C * ε^2 * r p * |p.1|^(2 - α + α * ((1 - c^2) / c^2) - loss) ∧
          |δℓ p| ≤ C * ε * |p.1|^(2 - α - loss) ∧
          |partialV D δr p| ≤ C * ε * (r p)^2 * |p.1 / p.2|^(c^2 + loss)) ∧
        (∀ p ∈ D,
          let r := r p
          let u := |p.1|
          let v := |p.2|
          let X := |p.1 / p.2|
          let Z := u^(c^2 - (1 / 2 : ℝ)) * v^(-c^2 - (1 / 2 : ℝ)) * X^loss
          |δφ p| ≤ C * ε * min (r * u^(δ₁ - loss)) (min (r^3 * Z) (r^2 * Z * v)) ∧
          |partialU D δφ p| ≤ C * ε * min (u^(δ₁ - loss)) (min (r^2 * Z) (r * Z * v)) ∧
          |partialV D δφ p| ≤ C * ε * r^2 * Z ∧
          |partialV D δφ p| ≤ C * ε * (u * X^(c^2 + θ) + u^(δ₁ - loss)) ∧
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
          |partialU D (partialV D (partialV D δr)) p| ≤ C * ε * X^(c^2 + 1 + loss)) ∧
        (∀ p ∈ D, ∀ i : ℕ, i ≤ 2 →
          |((partialV D)^[i] (fun q => γε q - γ q)) p| ≤
            C * ε * |p.2|^(-(i : ℝ)) * |p.1 / p.2|^(c^2 + loss)) ∧
        let γbar := Gt36.bondiGammabar DB r
        let γbarε := Gt36.bondiGammabar D S.radiusEps
        let chart := Gt36.bondiMap r
        let chartε := Gt36.bondiMap S.radiusEps
        let B := chart '' DB
        let Bε := chartε '' D
        let inv := Function.invFunOn chart DB
        let invε := Function.invFunOn chartε D
        let f := φ ∘ inv
        let fε := S.phiEps ∘ invε
        let g := γ ∘ inv
        let gε := γε ∘ invε
        let h := γbar ∘ inv
        let hε := γbarε ∘ invε
        let N := fun q => BondiConv2.bondiN B (h q) f q
        let Nε := fun q => BondiConv2.bondiN Bε (hε q) fε q
        (∀ a ∈ ({fε, gε, hε} : Set (ℝ × ℝ → ℝ)), ContDiffOn ℝ 3 a Bε) ∧
        (∀ p ∈ D,
          let q := chart p
          let qε := chartε p
          let r := r p
          let u := |p.1|
          let v := |p.2|
          let X := |p.1 / p.2|
          let w := X^(cεSq)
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
        (∀ ρ : ℝ, (uIn, ρ) ∈ Bε → ∀ k : ℕ, k ≤ 3 →
          |((partialV Bε)^[k] fε) (uIn, ρ)| ≤ C_in) ∧
        ∀ ρ : ℝ, (uIn, ρ) ∈ Bε → (uIn, ρ) ∈ B ∧
          ∀ i : ℕ, i ≤ 2 →
            |((partialV Bε)^[i] fε) (uIn, ρ) - ((partialV B)^[i] f) (uIn, ρ)| ≤ C_in * ε

end CriticalCollapse.Skel
