module

public import CriticalCollapse.Proofs.BnChainA.LandedBackgroundContinuity
public import CriticalCollapse.Proofs.Bnc293.Trace
public import CriticalCollapse.Proofs.Bnc181.Main

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainD
open Set Filter Topology Bnc181 DoubleNull B0 B0x287 B0ChainB Elem Gcc258 YClass BnChainA
open scoped ContDiff

/-- The prescribed Def. 6.1 top data in one fixed ingoing chart
. The entries are lapse squared, radius,
and scalar. The quotient is chart invariant; the lapse acquires the
ingoing Jacobian. All background derivatives are within b0P. -/
noncomputable def bnc05TopData (n : ℕ) (uIn V0 : ℝ) (Ω2 r φ : ℝ × ℝ → ℝ)
    (chart : ℝ → ℝ) (I : Set ℝ) (ε ξ : ℝ) : Fin 3 → ℝ :=
  ![(2:ℝ)^(ε*(2-ε)) *
      (Ω2 (Elem.uEps ε,chart ξ) /
        partialV (B0.b0P n uIn V0) r (Elem.uEps ε,chart ξ))^((1-ε)^2) *
      partialV (B0.b0P n uIn V0) r (Elem.uEps ε,chart ξ) *
      derivWithin chart I ξ,
    r (Elem.uEps ε,chart ξ), (1-ε)*φ (Elem.uEps ε,chart ξ)]

/-- Graph node BNC-05#trace.
Instantiate the landed FULL BNC-02 producer on its actual background.
For any route-produced C1-bounded convergent sequence and continuous
extension, derive the moving-edge estimate and its complete closed
top trace, including both endpoints, for all three prescribed fields.
No continuity-of-data or named predecessor hypothesis is assumed.
The chart/domain inclusions express the source coordinate carrier.
All constants from the background precede the cone and route data.
The FULL background and all six BNC-02 clauses are retained on the
SAME witnesses, so downstream constructions can reuse these fields. -/
theorem bnc05_trace_from_landed_background (n : ℕ) (hn : 4 ≤ n)
    (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar κ C C_I : ℝ,
      0 < U ∧ 0 < Vstar ∧ 0 < κ ∧ 0 < C ∧ 0 < C_I ∧
      ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
      ∃ Ω2 r φ : ℝ × ℝ → ℝ,
    (    (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2) ∧
    (∀ p ∈ b0D uIn,
      partialV (b0D uIn) (fun q => r (toUV n q)) p = 1 / 2 + (|Λ| / 2) *
        ∫ u' in p.1..p.2, paperLapse n Ω2 (u',p.2) * r (toUV n (u',p.2)) ∧
      1 / 2 ≤ partialV (b0D uIn) (fun q => r (toUV n q)) p ∧
      (p.2 - p.1) / 2 ≤ r (toUV n p)) ∧
    (∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)) ∧
    ((∀ p ∈ b0P n uIn V0 \ B0x287.gammaP n uIn, 0 < r p) ∧
      ∀ p ∈ regionExt uIn V0,
        r (p.1,0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1,0) ∧ 0 < |p.1| / 2) ∧
    (∀ Vflat ∈ Ioc 0 V0,
      let rIn := gaugeF uIn r Vflat / 2
      let rBg := gaugeF uIn r V0 / 2
      (∀ ρ ∈ Icc 0 rIn, initialScalar n uIn V0 r φ ρ =
        φ (uIn,Function.invFunOn (gaugeF uIn r) (Icc (b0VGamma n uIn) V0) (2 * ρ))) ∧
      ContDiffOn ℝ 3 (initialScalar n uIn V0 r φ) (Icc 0 rIn) ∧
      ContDiffOn ℝ 3 (initialScalar n uIn V0 r φ) (Icc 0 rBg) ∧
      (Vflat < V0 → rIn < rBg) ∧
      derivWithin (initialScalar n uIn V0 r φ) (Icc 0 rIn) 0 = b0c n / |uIn|) ∧
    (0 < C_I ∧ 0 < C ∧ (let D := toUV n '' B0.regionII n Λ uIn
      let uC := fun V => uCurve (b0c n) Λ (b0vOfV n V)
      let dVa := fun p : ℝ × ℝ =>
        (n : ℝ) * |p.2| ^ (2 * n - 1) + (n : ℝ) * (4 : ℝ) ^ (-2 * b0c n ^ (2 : ℕ) - 1 / 2) *
          (|Λ| / (b0c n ^ (2 : ℕ) + 2)) * |p.2| ^ (2 * (n : ℝ) - 1 - 2 * (n : ℝ) * b0c n ^ (2 : ℕ)) *
            |p.1| ^ (b0c n ^ (2 : ℕ) + 2)
      let dU := partialU D
      let dV := partialV D
      let gammaQ := fun p => Ω2 p / dV r p
      let logQ := fun p => Real.log (Ω2 p)
      (∀ p ∈ D,
        -- `C0 estimates II`
        C_I⁻¹ * |p.1| ≤ r p ∧ r p ≤ C_I * |p.1| ∧
        C_I⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ (2 : ℕ)))⁻¹ ≤ gammaQ p ∧
        gammaQ p ≤ C_I * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ (2 : ℕ)))⁻¹ ∧
        C_I⁻¹ * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ dV r p ∧
        dV r p ≤ C_I * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
        C_I⁻¹ * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ≤ Ω2 p ∧ Ω2 p ≤ C_I * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ∧
        -- `du φ leading asymptotic`
        |dU φ p - (b0c n / |p.1|)| ≤ C_I * |p.1| ^ (1 - b0alpha n) ∧
        -- `bound for dV φ II`
        |dV φ p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ (2 : ℕ) + 1)) ∧
        |dU (dV φ) p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ (2 : ℕ))) ∧
        -- `bound for du Omega II`
        |dU logQ p| ≤ C_I * |p.1| ^ (-1 : ℝ) ∧
        -- `bound for dV Omega II`
        |dV logQ p| + |dV logQ (uC p.2, p.2)| ≤
          C_I * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 1) + |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV2 r II`
        |dV (dV r) p| ≤ C_I * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 3) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 2)) ∧
        -- L.1732
        |dU (dU r) p| ≤ C_I * |p.1| ∧
        -- `bound for dV2 φ II`
        |Real.sqrt (r p) * dV (dV φ) p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 5 / 2)) ∧
        |dU (dV (dV φ)) p| ≤
          C_I * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 1)) ∧
        -- `bound for dudV Omega II`
        |dU (dV logQ) p| ≤ C_I * (|p.1| ^ ((b0c n) ^ (2 : ℕ)) + |p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ)) ∧
        -- `bound for dV2 Omega II`
        |dV (dV logQ) p| ≤
          C_I * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for 3 der of r II`
        |dU (dU (dV r)) p| ≤ C_I * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ∧
        |dU (dV (dV r)) p| ≤ C_I * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 2) +
          |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ (2 : ℕ) + 1)) ∧
        -- `bound for dV3 r II`
        |dV (dV (dV r)) p| ≤ C_I * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 4) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 3)) ∧
        -- `bound for dV3 φ II`
        |Real.sqrt (r p) * dV (dV (dV φ)) p| ≤
          C_I * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 7 / 2) + |p.2| ^ ((n : ℝ) - 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ (2 : ℕ) + 3 / 2)) ∧
        -- `bound for dV3 Omega II`
        |dV (dV (dV logQ)) p| ≤ C_I * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV4 r II`
        |dV (dV (dV (dV r))) p| ≤ C_I * (|p.1| ^ (4 * (b0c n) ^ (2 : ℕ) + 5) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3))) ∧
      (∀ p ∈ D,
        |r p+p.1/2| ≤ C_I*|p.1|^((b0c n)^(2 : ℕ)+2) ∧
        |dU r p+1/2| ≤ C_I*|p.1|^(2 : ℕ) ∧
        |dV r p-dVa p| ≤ C_I*|dVa p| *|p.1|^(2-b0alpha n)) ∧
      (let RI := B0.regionI n Λ uIn
       let thetaC := fun v =>
         let p := (uCurve (b0c n) Λ v,v)
         Real.sqrt (r (toUV n p))*partialV RI (φ ∘ toUV n) p /
           partialV RI (r ∘ toUV n) p
       let phiC := fun u => φ (u,b0VC n Λ u)
       let approx := phiA (b0c n) Λ thetaC phiC
       let psi := fun p : ℝ × ℝ => φ p-approx (p.1,b0vOfV n p.2)
       (∀ p ∈ D,
         |approx (p.1,b0vOfV n p.2)+b0c n*Real.log (-p.1)-2*b0c n*Real.log 2| ≤
           C_I*|p.1|^(2-b0alpha n) ∧
         let E := regionIIRect n (b0c n) Λ uIn p.1 p.2
         (∫ W in b0VC n Λ p.1..p.2, (partialV E psi (p.1,W))^2)+
           (∫ u' in p.1..uC p.2, ∫ W in b0VC n Λ u'..p.2,
             |u'|⁻¹*(partialV E psi (u',W))^2) ≤
               |p.1|^(2+(4*(n : ℝ)-1)/(8*(n : ℝ)^2))) ∧
       ∀ u ∈ Ico uIn 0, approx (u,Elem.b0vC n Λ u) = phiC u)) ∧
    (∀ p ∈ regionExt uIn V0,
        C⁻¹ * |Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C * |Real.log (-p.1)| ∧
        C⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V0) φ p| ∧
        |partialU (regionExt uIn V0) φ p| ≤ C * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] φ) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) φ))) p| ≤
              C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ∧
        |partialU (regionExt uIn V0) r p + 1 / 2| ≤
          C * |p.1| ^ (b0c n ^ (2 : ℕ) + 1) ∧
        |partialV (regionExt uIn V0) r p - κ / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| ≤
          C * (|κ / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| * |p.1| ^ (2 - b0alpha n)) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V0))^[i] r) p| ≤
          C * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1) + 1)) ∧
        |partialU (regionExt uIn V0) r p| ≤ C ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V0))^[i - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) r))) p| ≤
              C * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        C⁻¹ * |p.1| ^ (b0c n ^ (2 : ℕ)) ≤ Ω2 p ∧ Ω2 p ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ)) ∧
        |partialU (regionExt uIn V0) Ω2 p| ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ) - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] (fun q => Real.log (Ω2 q))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0)
              (partialV (regionExt uIn V0) (fun q => Real.log (Ω2 q))))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1))))) ∧
    ∃ εStar > 0, ∃ κ₁ > 0, ∃ κ₂ > 0,
    ∀ εFam ∈ Ioc 0 (min 1 (min εStar (eps1 uIn))),
    (∀ εa εb : ℝ, 0 < εa → εa ≤ εb → εb < εFam →
    ContinuousOn uEps (Icc εa εb) ∧
    ((∀ ε u : ℝ, bncCentreDatum (b0c n) ε u =
        (1-ε)*bncCentreDatum (b0c n) 0 u) ∧
      (∀ ε ∈ Icc εa εb, ∀ k : ℕ,
        ContDiffOn ℝ k (bncCentreDatum (b0c n) ε) (Icc uIn (uEps εa))) ∧
      ∀ ε₀ ∈ Icc εa εb, ∀ k : ℕ,
        Tendsto (fun ε => ckNorm k (uEps εa-uIn)
          (fun t => bncCentreDatum (b0c n) ε (uIn+t)-
            bncCentreDatum (b0c n) ε₀ (uIn+t))) (𝓝 ε₀) (𝓝 0)) ∧
    (ContinuousOn (fun p : ℝ × ℝ =>
      ((1-p.1)*φ (uEps p.1,p.2),r (uEps p.1,p.2),
        (2:ℝ)^(p.1*(2-p.1)) *
          (Ω2 (uEps p.1,p.2)/partialV (b0P n uIn V0) r (uEps p.1,p.2))^((1-p.1)^2) *
            partialV (b0P n uIn V0) r (uEps p.1,p.2)))
      {p | p.1 ∈ Icc εa εb ∧ (uEps p.1,p.2) ∈ b0P n uIn V0} ∧
      (∀ (I I' : Set ℝ) (chart inv : ℝ → ℝ),
        IsIncrDiffeoOn 4 chart inv I I' →
    (∀ ε ∈ (Icc εa εb), ∀ ξ ∈ I, (uEps ε,chart ξ) ∈ (b0P n uIn V0) →
      (Ω2 (uEps ε,chart ξ)*derivWithin chart I ξ) /
        (partialV (b0P n uIn V0) r (uEps ε,chart ξ)*derivWithin chart I ξ) =
      Ω2 (uEps ε,chart ξ)/partialV (b0P n uIn V0) r (uEps ε,chart ξ)) ∧
    ContinuousOn (fun p : ℝ × ℝ =>
      ((1-p.1)*φ (uEps p.1,chart p.2),r (uEps p.1,chart p.2),
        (2:ℝ)^(p.1*(2-p.1)) *
          ((Ω2 (uEps p.1,chart p.2)*derivWithin chart I p.2) /
            (partialV (b0P n uIn V0) r (uEps p.1,chart p.2)*derivWithin chart I p.2))^((1-p.1)^2) *
          (partialV (b0P n uIn V0) r (uEps p.1,chart p.2)*derivWithin chart I p.2)))
      {p | p.1 ∈ (Icc εa εb) ∧ p.2 ∈ I ∧ (uEps p.1,chart p.2) ∈ (b0P n uIn V0)} ) ) ∧
    (ContinuousOn (fun p : ℝ × ℝ => bnTildeV n uIn V0 Ω2 r p.1 p.2)
        (Icc εa εb ×ˢ Icc 0 V0) ∧
      (∀ ε ∈ Icc εa εb, ∀ V ∈ Icc 0 V0,
        derivWithin (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) V =
          bnTildeJacobian n uIn V0 Ω2 r ε V ∧
        κ₁ ≤ derivWithin (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) V ∧
        derivWithin (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) V ≤ κ₂) ∧
      (∃ M ≥ (1:ℝ), ∀ ε ∈ Icc εa εb,
        0 < bnTildeV n uIn V0 Ω2 r ε V0 ∧
        ContDiffOn ℝ 4 (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) ∧
        ContDiffOn ℝ 4 (Function.invFunOn (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0))
          (Icc 0 (bnTildeV n uIn V0 Ω2 r ε V0)) ∧
        ckNorm 4 V0 (bnTildeV n uIn V0 Ω2 r ε) +
          ckNorm 4 (bnTildeV n uIn V0 Ω2 r ε V0)
            (Function.invFunOn (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0)) ≤ M) ∧
      ∀ Vsharp ∈ Icc 0 (κ₁*V0/2),
        ContinuousOn (fun ε => Function.invFunOn (bnTildeV n uIn V0 Ω2 r ε)
          (Icc 0 V0) Vsharp) (Icc εa εb)) ∧
    (ContinuousOn (fun ε => vCurve ((1-ε)*b0c n) Λ (uEps ε)) (Icc εa εb) ∧
      ContinuousOn (fun ε => coordV n (vCurve ((1-ε)*b0c n) Λ (uEps ε))) (Icc εa εb)) ∧
    (∀ (I I' : Set ℝ) (chart R R' Φ Φ' : ℝ → ℝ),
      BijOn chart I' I → InjOn R I →
      (∀ x ∈ I', R' x = R (chart x)) →
      (∀ x ∈ I', Φ' x = Φ (chart x)) →
      R' '' I' = R '' I ∧ ∀ ρ ∈ R '' I,
        Φ' (Function.invFunOn R' I' ρ) = Φ (Function.invFunOn R I ρ))) ∧
    ∀ ε₀ ∈ Ioo 0 εFam,
    ∀ X : ℝ → ℝ, uIn < Elem.uEps ε₀ → Elem.uEps ε₀ < X ε₀ →
    ∀ (chart inverse : ℝ → ℝ) (I I' : Set ℝ),
      IsIncrDiffeoOn 4 chart inverse I I' →
      (∀ ε ∈ Icc (ε₀/2) ((ε₀+εFam)/2), Icc (Elem.uEps ε) (X ε) ⊆ I) →
      (∀ ε ∈ Icc (ε₀/2) ((ε₀+εFam)/2), ∀ ξ ∈ Icc (Elem.uEps ε) (X ε),
        (Elem.uEps ε,chart ξ) ∈ B0.b0P n uIn V0) →
    ∀ εn : ℕ → ℝ,
      (∀ k, εn k ∈ Icc (ε₀/2) ((ε₀+εFam)/2)) →
      Tendsto εn atTop (𝓝 ε₀) →
    ∀ (C : ℝ) (fn fn' : ℕ → Fin 3 → ℝ × ℝ → ℝ) (g : Fin 3 → ℝ × ℝ → ℝ),
      (∀ j, ContinuousOn (g j) (bnc04Domain uIn (Elem.uEps ε₀) (X ε₀))) →
      (∀ j, ∀ p ∈ {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < Elem.uEps ε₀ ∧ p.1 ≤ p.2 ∧ p.2 < X ε₀},
        Tendsto (fun k => fn k j p) atTop (𝓝 (g j p))) →
      (∀ j, ∀ ξ ∈ Ioo (Elem.uEps ε₀) (X ε₀), ∀ t ∈ Ico uIn (Elem.uEps ε₀),
        ∀ᶠ k in atTop,
          ξ ∈ Icc (Elem.uEps (εn k)) (X (εn k)) ∧
          ContinuousOn (fun s => fn k j (s,ξ)) (Icc t (Elem.uEps (εn k))) ∧
          (∀ s ∈ Icc t (Elem.uEps (εn k)), HasDerivWithinAt
            (fun s => fn k j (s,ξ)) (fn' k j (s,ξ)) (Icc t (Elem.uEps (εn k))) s) ∧
          (∀ s ∈ Icc t (Elem.uEps (εn k)), |fn' k j (s,ξ)| ≤ C) ∧
          fn k j (Elem.uEps (εn k),ξ) = bnc05TopData n uIn V0 Ω2 r φ chart I (εn k) ξ j) →
      (∀ j, ∀ ξ ∈ Ioo (Elem.uEps ε₀) (X ε₀), ∀ t ∈ Ico uIn (Elem.uEps ε₀),
        ∀ᶠ k in atTop,
          |fn k j (t,ξ)-bnc05TopData n uIn V0 Ω2 r φ chart I (εn k) ξ j| ≤
            C*|Elem.uEps (εn k)-t|) ∧
      ∀ j, ∀ ξ ∈ Icc (Elem.uEps ε₀) (X ε₀),
        g j (Elem.uEps ε₀,ξ) = bnc05TopData n uIn V0 Ω2 r φ chart I ε₀ ξ j := by
  obtain ⟨U,Vstar,κ,Cbg,CI,hU,hVstar,hκ,hCbg,hCI,provide⟩ :=
    BnChainA.bnc02_from_landed_background n hn Λ hΛ
  refine ⟨U,Vstar,κ,Cbg,CI,hU,hVstar,hκ,hCbg,hCI,?_⟩
  intro uIn V0 hu hu0 hV0 hVV
  obtain ⟨Ω2,r,φ,hBG,εStar,hεStar,κ₁,hκ₁,κ₂,hκ₂,hobjects⟩ :=
    provide uIn V0 hu hu0 hV0 hVV
  refine ⟨Ω2,r,φ,hBG,εStar,hεStar,κ₁,hκ₁,κ₂,hκ₂,?_⟩
  intro εFam hFam
  refine ⟨hobjects εFam hFam,?_⟩
  intro ε₀ hε₀ X huX hXX chart inverse I I' hchart hI hmap
    εn hmem hlim C fn fn' g hg hconv hsegments
  have hεJ : ε₀ ∈ Icc (ε₀/2) ((ε₀+εFam)/2) := by
    constructor <;> linarith [hε₀.1,hε₀.2]
  have hob := hobjects εFam hFam (ε₀/2) ((ε₀+εFam)/2)
    (by linarith [hε₀.1]) (by linarith [hε₀.1,hε₀.2]) (by linarith [hε₀.2])
  have hwithin := tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall hmem⟩
  have hlu : Tendsto (fun k => Elem.uEps (εn k)) atTop (𝓝 (Elem.uEps ε₀)) :=
    (hob.1 ε₀ hεJ).tendsto.comp hwithin
  let S : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (ε₀/2) ((ε₀+εFam)/2) ∧
    (Elem.uEps p.1,p.2) ∈ B0.b0P n uIn V0}
  let raw := fun p : ℝ × ℝ =>
    ((1-p.1)*φ (Elem.uEps p.1,p.2),r (Elem.uEps p.1,p.2),
      (2:ℝ)^(p.1*(2-p.1)) *
        (Ω2 (Elem.uEps p.1,p.2)/partialV (B0.b0P n uIn V0) r
          (Elem.uEps p.1,p.2))^((1-p.1)^2) *
          partialV (B0.b0P n uIn V0) r (Elem.uEps p.1,p.2))
  have hraw : ContinuousOn raw S := hob.2.2.1.1
  have hdata (j : Fin 3) (ξ : ℝ) (hξ : ξ ∈ Ioo (Elem.uEps ε₀) (X ε₀)) :
      Tendsto (fun k => bnc05TopData n uIn V0 Ω2 r φ chart I (εn k) ξ j)
        atTop (𝓝 (bnc05TopData n uIn V0 Ω2 r φ chart I ε₀ ξ j)) := by
    have hpath : Tendsto (fun k => (εn k,chart ξ)) atTop (𝓝[S] (ε₀,chart ξ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hlim.prodMk_nhds tendsto_const_nhds,?_⟩
      filter_upwards [hsegments 0 ξ hξ uIn ⟨le_rfl,huX⟩] with k hk
      exact ⟨hmem k,hmap _ (hmem k) ξ hk.1⟩
    have hh := (hraw (ε₀,chart ξ)
      ⟨hεJ,hmap _ hεJ ξ ⟨hξ.1.le,hξ.2.le⟩⟩).tendsto.comp hpath
    fin_cases j
    · simpa [bnc05TopData,raw] using hh.snd_nhds.snd_nhds.mul_const (derivWithin chart I ξ)
    · simpa [bnc05TopData,raw] using hh.snd_nhds.fst_nhds
    · simpa [bnc05TopData,raw] using hh.fst_nhds
  have hedge : ContinuousOn (fun ξ => raw (ε₀,chart ξ)) (Icc (Elem.uEps ε₀) (X ε₀)) :=
    hraw.comp (continuousOn_const.prodMk (hchart.contDiffOn.continuousOn.mono (hI _ hεJ)))
      (fun ξ hξ => ⟨hεJ,hmap _ hεJ ξ hξ⟩)
  have hjac : ContinuousOn (derivWithin chart I) (Icc (Elem.uEps ε₀) (X ε₀)) :=
    (hchart.contDiffOn.continuousOn_derivWithin hchart.uniqueDiffOn (by norm_num)).mono (hI _ hεJ)
  have hd (j : Fin 3) : ContinuousOn
      (fun ξ => bnc05TopData n uIn V0 Ω2 r φ chart I ε₀ ξ j)
      (Icc (Elem.uEps ε₀) (X ε₀)) := by
    fin_cases j
    · apply (hedge.snd.snd.mul hjac).congr
      intro ξ _
      simp [bnc05TopData,raw,Pi.mul_apply]
    · simpa [bnc05TopData,raw] using hedge.snd.fst
    · simpa [bnc05TopData,raw] using hedge.fst
  have hscalar (j : Fin 3) := Bnc293.bnc05Trace_of_inputs huX hXX ⟨hlu,hdata j⟩
    (fun ξ hξ => (hg j).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨ht.1,ht.2,ht.2.trans hξ.1.le,hξ.2.le⟩))
    ((hg j).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun ξ hξ => ⟨huX.le,le_rfl,hξ.1,hξ.2⟩)) (hd j)
    (fun ξ hξ t ht => hconv j (t,ξ) ⟨ht.1,ht.2,ht.2.le.trans hξ.1.le,hξ.2⟩)
    (fun ξ hξ t ht => (hsegments j ξ hξ t ht).mono (fun _ hk => hk.2))
  exact ⟨fun j => (hscalar j).1,fun j => (hscalar j).2⟩

end CriticalCollapse.BnChainD
