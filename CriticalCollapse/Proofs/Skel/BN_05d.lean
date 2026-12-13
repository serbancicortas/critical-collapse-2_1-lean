module

public import CriticalCollapse.Proofs.NonColl.WholeConeComparison
public import CriticalCollapse.Proofs.NCData.Regions
public import CriticalCollapse.Proofs.Rrx294.ParameterCurve
public import CriticalCollapse.Proofs.Rrx294.CoordinateBounds
public import CriticalCollapse.Proofs.RiiEps.BackgroundClosed

@[expose] public section

namespace CriticalCollapse.Skel

open Set B0 B0x287 BnChainA DoubleNull Elem Gcc258 Geom LocRi191 NCData Rrx294

set_option autoImplicit false

/-- Uniform radial scalar bounds on the complete fixed incoming cone. -/
def BN_05d : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    ∀ η ∈ Ioc (0 : ℝ) (min (1 / (4 * (n : ℝ))) ((2 - alphaC c) / 4)),
    ∃ U > 0, U ≤ 1 ∧
    ∀ uIn ∈ Ico (-U) 0,
      let x := |uIn|
      ∀ Cbg > (0 : ℝ), ∀ CI > (0 : ℝ), ∀ CS₁ > (0 : ℝ),
      ∀ CS₂ > (0 : ℝ), ∀ CE > (0 : ℝ), ∀ Cext > (0 : ℝ), ∀ c₀ > (0 : ℝ),
      ∃ C > 0,
      ∀ V₀ ∈ Ioc (0 : ℝ) 1, ∀ VSharp ∈ Ioo (0 : ℝ) V₀,
      ∀ Ωb rb φb : ℝ × ℝ → ℝ,
        let DB := b0P n uIn V₀
        IsDoubleNullSolution 3 Λ DB Ωb rb φb →
        HasCenterData (b0D uIn) (phiCenterLog c)
          (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
        (∀ V ∈ Icc 0 V₀, 0 < partialV DB rb (uIn, V)) →
        rb (uIn, V₀) ≤ Cbg * x →
        rb (uIn, VSharp) < rb (uIn, V₀) →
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
            centerLine a₀ (fun p => Real.exp (mixedDatum t a₀ XL p).2.1)
            (fun p => (mixedDatum t a₀ XL p).1) (fun p => (mixedDatum t a₀ XL p).2.2),
          let I := Icc uIn (K VCut)
          let R := fun v => dev.radius (uIn, v)
          let Jε := Icc 0 (R (K VCut))
          let fε := fun ρ => dev.scalar (uIn, Function.invFunOn R I ρ)
          (∀ v ∈ I, (uIn, v) ∈ dev.domain) →
          (∀ v ∈ I, c₀ ≤ derivWithin R I v) →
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
          let Wε := tildeV ε (c^2) |t| (fun V => Gt36.bondiGamma DB Ωb rb (t, V))
            (epsilonVSeam n c Λ ε)
          |Wε| ≤ 1 →
          (∀ j ∈ Icc (1 : ℕ) 3, ∀ ρ ∈ JI,
            |iteratedDerivWithin j fε JI ρ| ≤ CI) →
          (∀ j ∈ Icc (1 : ℕ) 3, ∀ ρ ∈ JS₁,
            |iteratedDerivWithin j fε JS₁ ρ| ≤ CS₁) →
          (∀ j ∈ Icc (1 : ℕ) 3, ∀ ρ ∈ JS₂,
            |iteratedDerivWithin j fε JS₂ ρ| ≤
              CS₂ * (x^(-(j : ℝ)) + |Wε|^(1 / 2 : ℝ) * x^(-20 : ℝ))) →
          (∀ j ∈ Icc (1 : ℕ) 3, ∀ ρ ∈ JE,
            |iteratedDerivWithin j fε JE ρ| ≤ CE * x^(-(j : ℝ))) →
          ∀ j : ℕ, j ≤ 3 → ∀ ρ ∈ Jε, |iteratedDerivWithin j fε Jε ρ| ≤ C

end CriticalCollapse.Skel
