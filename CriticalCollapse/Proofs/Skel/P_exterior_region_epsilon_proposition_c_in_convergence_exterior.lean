module

public import CriticalCollapse.Proofs.NonColl.WholeConeComparison
public import CriticalCollapse.Proofs.NCData.Regions
public import CriticalCollapse.Proofs.Rrx294.ParameterCurve
public import CriticalCollapse.Proofs.RiiEps.BackgroundClosed

@[expose] public section

namespace CriticalCollapse.Skel

open Set B0 B0x287 BnChainA DoubleNull Elem Geom LocRi191 NCData Rrx294

set_option autoImplicit false

/-- Common-radius convergence through order two on the retained exterior radial image. -/
def P_exterior_region_epsilon_proposition_c_in_convergence_exterior : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    ∀ η ∈ Ioc (0 : ℝ) (min (1 / (4 * (n : ℝ))) ((2 - alphaC c) / 4)),
    ∃ U > 0, U ≤ 1 ∧
    ∀ uIn ∈ Ico (-U) 0,
      let x := |uIn|
      ∀ Cbg > (0 : ℝ), ∀ Cext > (0 : ℝ), ∀ CBD > (0 : ℝ),
      ∀ CI > (0 : ℝ), ∀ CS₁ > (0 : ℝ), ∀ CS₂ > (0 : ℝ),
      ∃ C > 0,
      ∀ V₀ ∈ Ioc (0 : ℝ) 1, ∀ VSharp ∈ Ioo (0 : ℝ) V₀,
      ∀ Ωb rb φb : ℝ × ℝ → ℝ,
        let DB := b0P n uIn V₀
        IsDoubleNullSolution 3 Λ DB Ωb rb φb →
        HasCenterData (b0D uIn) (phiCenterLog c)
          (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
        (∀ V ∈ Icc 0 V₀, 0 < partialV DB rb (uIn, V)) →
        let J := Icc 0 (rb (uIn, V₀))
        let f := RiiEps.backgroundConeData n uIn V₀ rb φb
        ContDiffOn ℝ 3 f J →
        f 0 = phiCenterLog c uIn →
        (∀ j : ℕ, j ≤ 3 → ∀ ρ ∈ J, |iteratedDerivWithin j f J ρ| ≤ Cbg) →
        rb (uIn, V₀) ≤ Cbg * x →
        0 < rb (uIn, 0) → rb (uIn, VSharp) < rb (uIn, V₀) →
        ∀ εI > (0 : ℝ), ∀ εS₁ > (0 : ℝ), ∀ εS₂ > (0 : ℝ), ∀ εE > (0 : ℝ),
        let B := Cext * x^(c^2 + 2 - 2 * η)
        let εMargin := (rb (uIn, V₀) - rb (uIn, VSharp)) / (2 * (B + 1))
        let εCone := min (min 1 (eps1 uIn))
          (min (min εI εS₁) (min (min εS₂ εE) εMargin))
        ∀ ε ∈ Ioo 0 εCone,
          let t := uEps ε
          let T := bnTildeV n uIn V₀ Ωb rb ε
          let VCut := Function.invFunOn T (Icc 0 V₀) VSharp
          let a₀ := phiCenterLog (cEps c ε)
          uIn < t → t < 0 → VCut ∈ Ioo 0 V₀ → T VCut = VSharp →
          ∀ (K : ℝ → ℝ) (XL : ℝ → ℝ × ℝ × ℝ),
          EqOn K (GammaCe.inverseOutgoingChart n) (Icc (b0VGamma n t) (b0VC n Λ t)) →
          IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc (b0VGamma n t) V₀))
            (Icc (b0VGamma n t) V₀) (Icc t (K V₀)) →
          ∀ dev : BackwardDevelopment 3 Λ (kM uIn t (K V₀)) (dataM uIn t (K V₀))
            centerLine a₀ (fun p => Real.exp (Gcc258.mixedDatum t a₀ XL p).2.1)
            (fun p => (Gcc258.mixedDatum t a₀ XL p).1) (fun p => (Gcc258.mixedDatum t a₀ XL p).2.2),
          IsMaximalBackwardDevelopment dev →
          let I := Icc uIn (K VCut)
          let R := fun v => dev.radius (uIn, v)
          let Jε := Icc 0 (R (K VCut))
          let fε := fun ρ => dev.scalar (uIn, Function.invFunOn R I ρ)
          (∀ v ∈ I, (uIn, v) ∈ dev.domain) →
          BijOn R I Jε →
          ContDiffOn ℝ 3 fε Jε →
          fε 0 = (1 - ε) * phiCenterLog c uIn →
          let F := fun v : ℝ => if v ≤ t then v else K (b0Vchart n v)
          let ρI := R (F (vCurveEps c Λ ε uIn))
          let ρS := R (K (epsilonVSeam n c Λ ε))
          let ρE := R (K 0)
          let JI := Icc 0 ρI
          let JS₁ := Icc ρI ρS
          let JS₂ := Icc ρS ρE
          let JE := Icc ρE (R (K VCut))
          0 < ρI → ρI < ρS → ρS < ρE → ρE < R (K VCut) →
          let RE := fun V => R (K (Function.invFunOn T (Icc 0 V₀) V))
          BijOn RE (Icc 0 VSharp) JE →
          (∀ V ∈ Icc 0 VSharp, |RE V - rb (uIn, V)| ≤ B * ε) →
          (∀ ρ ∈ JI,
            |derivWithin fε JI ρ - derivWithin f J ρ| ≤ CI * ε) →
          (∀ ρ ∈ JS₁,
            |derivWithin fε JS₁ ρ - derivWithin f J ρ| ≤ CS₁ * ε) →
          (∀ ρ ∈ JS₂,
            |derivWithin fε JS₂ ρ - derivWithin f J ρ| ≤ CS₂ * ε) →
          (∀ V ∈ Icc 0 VSharp, ∀ j ∈ Icc (1 : ℕ) 2,
            |iteratedDerivWithin j fε JE (RE V) -
              (1 - ε) * iteratedDerivWithin j f J (rb (uIn, V))| ≤
                CBD * ε * x^(-(j : ℝ) - 2 * η)) →
          JE ⊆ J ∧ ∀ ρ ∈ JE, ∀ j : ℕ, j ≤ 2 →
            |iteratedDerivWithin j fε JE ρ - iteratedDerivWithin j f J ρ| ≤ C * ε

end CriticalCollapse.Skel
