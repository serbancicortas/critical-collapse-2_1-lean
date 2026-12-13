module

public import CriticalCollapse.Proofs.FrontierBNC.CompactFamilyBounds
public import CriticalCollapse.Proofs.FrontierBNC.ClosedLimit
public import CriticalCollapse.Proofs.BnChainD.Identification
public import CriticalCollapse.Proofs.BnChainD.UniformIdentification
public import CriticalCollapse.Proofs.BnChainB.SharedBackwardRadius
public import CriticalCollapse.Proofs.BnChainA.LandedBackgroundContinuity
public import CriticalCollapse.Proofs.BnChainE.CanonicalStabilityCutoff
public import CriticalCollapse.Proofs.BnChainE.LandedStabilityChart

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.FrontierBNC

open Set Filter Topology DoubleNull Geom Elem B0 B0x287 B0ChainB Eps290
  BnChainA BnChainB BnChainC BnChainD BnChainE Bnc181 GammaCe Gcc258 P51x289

/-- Graph node BNC-06.
A closed classical limit on the reference polygon equals the reference
backward solution. The uniform bounds of the standing backward family
supply a closed admissible limit on a further subsequence of every
subsequence. Hence the whole sequence converges in C² on compacts of the
reference polygon with its top and right edges removed. -/
theorem bnc06_from_standing_development
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (eta : ℝ)
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ)))
    (C C_I C_H : ℝ) (hC : 0 < C) (hCI : 0 < C_I) (hCH : 1 ≤ C_H) :
    ∃ U > 0, ∃ Vstar > 0,
    ∀ uIn ∈ Ioo (-U) 0, ∀ V0 ∈ Ioc (0 : ℝ) Vstar,
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    ∀ (_hB0Bg :
(IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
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
      (kappaLN n (b0c n) Λ) / 4 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < (kappaLN n (b0c n) Λ) / 4 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)) ∧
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
        |partialV (regionExt uIn V0) r p - (kappaLN n (b0c n) Λ) / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| ≤
          C * (|(kappaLN n (b0c n) Λ) / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| * |p.1| ^ (2 - b0alpha n)) ∧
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
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1))))),
    ∀ (B : ExteriorBackground 3 n Λ (kappaLN n (b0c n) Λ) C_H uIn)
      (F₀ : ExteriorAuxiliaryFamily B V0),
    localCkLimit 3 uIn V0 F₀.lapse Ω2 →
    localCkLimit 4 uIn V0 F₀.radius r →
    localCkLimit 3 uIn V0 F₀.scalar φ →
    ∃ δ > 0,
    let Wret := min (min 1 ((kappaLN n (b0c n) Λ)/(2*C))*(4 : ℝ)^(-(b0c n^2+2))*V0/2) V0
    ∀ (ε₂ : ℝ) (P : ℝ → Prop),
    let εFam := bncFamilyCutoff (eps1 uIn) ε₂ δ P
    ∀ ε₀ ∈ Ioo 0 εFam,
    let J₀ := Icc (ε₀/2) ((ε₀+εFam)/2)
    ∃ vStar ∈ Ioo (uEps (ε₀/2)) 0,
    let H := bnc01CommonCoordinate n vStar
    let Vcut := fun ε => Function.invFunOn (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) Wret
    let X := H ∘ Vcut
    let G := Function.invFunOn H (Icc (b0VGamma n uIn) V0)
    let Pbg := kM uIn (uEps (ε₀/2)) (H V0)
    let Ωbg := paperChartLapse (Icc uIn (H V0)) G Ω2
    let rbg := paperChartField G r
    let φbg := paperChartField G φ
    let D := fun ε => bnc04Domain uIn (uEps ε) (X ε)
    let datum := fun ε u => (1-ε)*phiCenterLog (b0c n) u
    let top := fun ε ξ =>
      let T := bndTopData Pbg Ωbg rbg φbg ε ξ
      ![Real.exp T.2.1, T.1, T.2.2]
    ∃ f : ℝ → Fin 3 → ℝ × ℝ → ℝ,
    (∀ ε ∈ J₀, IsDoubleNullSolution 3 Λ (D ε) (f ε 0) (f ε 1) (f ε 2) ∧
      (∀ p ∈ D ε, 0 < partialV (D ε) (f ε 1) p) ∧
      (∀ p ∈ D ε ∩ centerLine,
        f ε 1 p=0 ∧ partialV (D ε) (f ε 1) p=1/2 ∧ f ε 0 p=1 ∧ f ε 2 p=datum ε p.1) ∧
      ∀ j, ∀ ξ ∈ Icc (uEps ε) (X ε), f ε j (uEps ε,ξ)=top ε ξ j) ∧
    ∀ (εn : ℕ → ℝ), (∀ k, εn k ∈ J₀) → Tendsto εn atTop (𝓝 ε₀) →
    let K₀ := D ε₀
    let K₀minus := bnc05OpenPolygon uIn (uEps ε₀) (X ε₀)
    (∀ g : Fin 3 → ℝ × ℝ → ℝ,
      (∀ j, ContDiffOn ℝ 2 (g j) K₀) →
      (∀ p ∈ K₀, 0 < g 0 p) →
      (∀ p ∈ K₀, Model2.DoubleNullSystemAt Λ K₀ (g 0) (g 1) (g 2) p) →
      (∀ p ∈ K₀, 0 < partialV K₀ (g 1) p) →
      (∀ p ∈ K₀ ∩ centerLine,
        g 1 p=0 ∧ partialV K₀ (g 1) p=1/2 ∧ g 0 p=1 ∧ g 2 p=datum ε₀ p.1) →
      (∀ j, ∀ ξ ∈ Icc (uEps ε₀) (X ε₀), g j (uEps ε₀,ξ)=top ε₀ ξ j) →
      (∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ K₀minus →
        ∀ j, TendstoUniformlyOn (fun k => bnc05Jet (D (εn (σ k))) (f (εn (σ k)) j))
          (bnc05Jet K₀ (g j)) atTop Q) →
      ∀ j, EqOn (g j) (f ε₀ j) K₀) ∧
    (∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ K₀minus → ∀ j,
        TendstoUniformlyOn
          (fun k => bnc05Jet (D (εn (σ (τ k)))) (f (εn (σ (τ k))) j))
          (bnc05Jet K₀ (f ε₀ j)) atTop Q) ∧
    ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ K₀minus →
      (∀ᶠ k in atTop, Q ⊆ D (εn k)) ∧
      ∀ j, TendstoUniformlyOn (fun k => bnc05Jet (D (εn k)) (f (εn k) j))
        (bnc05Jet K₀ (f ε₀ j)) atTop Q := by
  obtain ⟨U,hU,Vstar,hVstar,background⟩ :=
    retainedCompactFamilyBounds n hn Λ hΛ eta heta heta1 C C_I C_H hC hCI hCH
  let κ := kappaLN n (b0c n) Λ
  have hκ : 0 < κ := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
    dsimp [κ,kappaLN]
    positivity
  obtain ⟨UD,hUD,covering⟩ := bndThmp_canonical_cutoff_fits hn κ C hκ hC
  let U' := min U UD
  refine ⟨U',lt_min hU hUD,Vstar,hVstar,?_⟩
  intro uIn hu V0 hV0 Ω2 r φ hBG B F₀ hΩ hR hφ
  have huU : uIn ∈ Ioo (-U) 0 :=
    ⟨(neg_le_neg (min_le_left U UD)).trans_lt hu.1,hu.2⟩
  have huD : |uIn| ≤ UD := by
    rw [abs_of_neg hu.2]
    exact (neg_lt.mp hu.1).le.trans (min_le_right U UD)
  obtain ⟨δ,hδ,members⟩ := background uIn huU V0 hV0 Ω2 r φ hBG B F₀ hΩ hR hφ
  refine ⟨δ,hδ,?_⟩
  intro Wret ε₂ P εFam ε₀ hε₀ J₀
  have ha : ε₀/2 ≤ ε₀ := by linarith [hε₀.1]
  have hb : ε₀ ≤ (ε₀+εFam)/2 := by linarith [hε₀.2]
  have hε₀J : ε₀ ∈ J₀ := ⟨ha,hb⟩
  have hLower : 0 < ε₀/2 := by linarith [hε₀.1]
  have hBounds : ε₀/2 < (ε₀+εFam)/2 := by linarith [hε₀.1,hε₀.2]
  have hRange : J₀ ⊆ Ioo 0 δ := by
    have hCut : εFam ≤ δ := by
      dsimp [εFam, bncFamilyCutoff]
      exact (min_le_left _ _).trans (min_le_right _ _)
    intro e he
    exact ⟨by linarith [he.1,hε₀.1],(show e < εFam by linarith [he.2,hε₀.2]).trans_le hCut⟩
  have hNonempty : J₀.Nonempty := ⟨ε₀,hε₀J⟩
  obtain ⟨εa,hLeast,vStar,hvStar,hSolBG,hBgPositive,Ωε,rε,φε,hMember,Cjet,hCjet,m,hm,hJet⟩ :=
    members J₀ isCompact_Icc hNonempty hRange
  have hea : εa = ε₀/2 := le_antisymm (hLeast.2 ⟨le_rfl,hBounds.le⟩) hLeast.1.1
  subst εa
  refine ⟨vStar,hvStar,?_⟩
  intro H Vcut X G Pbg Ωbg rbg φbg D datum top
  let f : ℝ → Fin 3 → ℝ × ℝ → ℝ := fun ε => ![Ωε ε,rε ε,φε ε]
  have hG (ε : ℝ) (he : ε ∈ J₀) : uIn < uEps ε ∧ uEps ε < X ε :=
    ⟨(hMember ε he).1,(hMember ε he).2.1⟩
  have hSol (ε : ℝ) (he : ε ∈ J₀) :
      IsDoubleNullSolution 3 Λ (D ε) (f ε 0) (f ε 1) (f ε 2) := (hMember ε he).2.2.2.1
  have hPos (ε : ℝ) (he : ε ∈ J₀) (p : ℝ × ℝ) (hp : p ∈ D ε) :
      m ≤ f ε 0 p ∧ m ≤ partialV (D ε) (f ε 1) p := (hJet ε he).2.2.2 p hp
  have hCentre (ε : ℝ) (he : ε ∈ J₀) (u : ℝ) (hu : u ∈ Icc uIn (uEps ε)) :
      f ε 1 (u,u)=0 ∧ partialV (D ε) (f ε 1) (u,u)=1/2 ∧
      f ε 0 (u,u)=1 ∧ f ε 2 (u,u)=datum ε u := by
    obtain ⟨hr,hΩ,hd,hφ⟩ := (hMember ε he).2.2.2.2.1 u hu
    exact ⟨hr,hd,hΩ,hφ⟩
  have hTrace (ε : ℝ) (he : ε ∈ J₀) (j : Fin 3) (ξ : ℝ) (hξ : ξ ∈ Icc (uEps ε) (X ε)) :
      f ε j (uEps ε,ξ) = top ε ξ j := by
    obtain ⟨_,h₁,h₂,h₃⟩ := (hMember ε he).2.2.2.2.2 ξ hξ
    fin_cases j
    · exact h₁
    · exact h₂
    · exact h₃
  have hCentre' (ε : ℝ) (he : ε ∈ J₀) (p : ℝ × ℝ) (hp : p ∈ D ε ∩ centerLine) :
      f ε 1 p=0 ∧ partialV (D ε) (f ε 1) p=1/2 ∧ f ε 0 p=1 ∧ f ε 2 p=datum ε p.1 := by
    rcases p with ⟨u,v⟩
    obtain ⟨hp,heq⟩ := hp
    change u = v at heq
    subst v
    exact hCentre ε he u ⟨hp.1,hp.2.1⟩
  refine ⟨f,fun ε he => ⟨hSol ε he,fun p hp => hm.trans_le (hPos ε he p hp).2,
    hCentre' ε he,hTrace ε he⟩,?_⟩
  intro εn hSeq hLimit K₀ K₀minus
  have hBgSlope := bndData_background_slope hn hu.2 hV0.1 hBG.1.1
    (fun p hp => (hBG.2.1 p hp).2.1)
    (fun p hp => (hBG.2.2.1 p hp).2.trans_le (hBG.2.2.1 p hp).1)
  have hfit (ε : ℝ) (he : ε ∈ J₀) :
      0 ≤ Wret ∧ Wret ≤ bnTildeV n uIn V0 Ω2 r ε V0 := by
    have hCut : εFam ≤ eps1 uIn := by
      dsimp [εFam, bncFamilyCutoff]
      exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hLeOne : ε ≤ 1 := he.2.trans
      (by linarith [hε₀.2, bnc0901S_familyCutoff_le_one (eps1 uIn) ε₂ δ P])
    have hLeEps : ε ≤ eps1 uIn := (show ε ≤ εFam by linarith [he.2,hε₀.2]).trans hCut
    exact covering (Λ := Λ) (C_I := C_I) huD hu.2 hV0.1 Ω2 r φ hBG ε
      ⟨(hRange he).1,le_min hLeOne hLeEps⟩
  obtain ⟨_,_,hXcont,_⟩ := bndStability_fixed_background_chart
    hn hu.2 hV0.1 hBG.1.1 hBgSlope hLower hBounds (fun ε he => (hG ε he).1) hvStar
    (hfit ε₀ hε₀J).1 (fun ε he => (hfit ε he).2)
  have hUc : ContinuousOn uEps J₀ := bn01_continuousOn.mono (fun _ he => (hRange he).1)
  have hWithin := tendsto_nhdsWithin_iff.mpr ⟨hLimit,Eventually.of_forall hSeq⟩
  have hlu : Tendsto (uEps ∘ εn) atTop (𝓝 (uEps ε₀)) := (hUc ε₀ hε₀J).tendsto.comp hWithin
  have hlX : Tendsto (X ∘ εn) atTop (𝓝 (X ε₀)) := (hXcont ε₀ hε₀J).tendsto.comp hWithin
  obtain ⟨hLeft,hWidth⟩ := hG ε₀ hε₀J
  have hneg := uEps_neg hε₀.1
  have hdatum : ContDiffOn ℝ (⊤ : ℕ∞) (datum ε₀) (Icc uIn (uEps ε₀)) :=
    contDiffOn_const.mul (contDiffOn_const.mul
      (contDiffOn_id.neg.log fun t ht => (neg_pos.mpr (ht.2.trans_lt hneg)).ne'))
  have identify (g : Fin 3 → ℝ × ℝ → ℝ)
      (hg : ∀ j, ContDiffOn ℝ 2 (g j) K₀)
      (hgPos : ∀ p ∈ K₀, 0 < g 0 p)
      (hgEq : ∀ p ∈ K₀, Model2.DoubleNullSystemAt Λ K₀ (g 0) (g 1) (g 2) p)
      (hgSlope : ∀ p ∈ K₀, 0 < partialV K₀ (g 1) p)
      (hgCentre : ∀ p ∈ K₀ ∩ centerLine,
        g 1 p=0 ∧ partialV K₀ (g 1) p=1/2 ∧ g 0 p=1 ∧ g 2 p=datum ε₀ p.1)
      (hgTop : ∀ j, ∀ ξ ∈ Icc (uEps ε₀) (X ε₀), g j (uEps ε₀,ξ)=top ε₀ ξ j) :
      ∀ j, EqOn (g j) (f ε₀ j) K₀ := by
    have hgSol := Model2.bnc03_isDoubleNullSolution_two
      (Cext206.bn17_uniqueDiff hLeft hWidth) (Cext206.bn17_mem_closure_interior hLeft hWidth)
      (hg 0) (hg 1) (hg 2) hgPos
      (fun p hp => Model2.doubleNullSystemAt_iff.mp (hgEq p hp))
    obtain ⟨eΩ,er,eφ⟩ := bnc06_limit_identification hΛ hLeft hneg hWidth hdatum
      hgSol (GtMisc.gt19_solution_two (hSol ε₀ hε₀J)) hgSlope
      (fun p hp => hm.trans_le (hPos ε₀ hε₀J p hp).2) hgCentre (hCentre' ε₀ hε₀J)
      (fun ξ hξ => ⟨(hgTop 0 ξ hξ).trans (hTrace ε₀ hε₀J 0 ξ hξ).symm,
        (hgTop 1 ξ hξ).trans (hTrace ε₀ hε₀J 1 ξ hξ).symm,
        (hgTop 2 ξ hξ).trans (hTrace ε₀ hε₀J 2 ξ hξ).symm⟩)
    intro j
    fin_cases j
    · exact eΩ
    · exact er
    · exact eφ
  have hTraceLim (j : Fin 3) (ξ : ℝ) (hξ : ξ ∈ Ioo (uEps ε₀) (X ε₀)) :
      Tendsto (fun k => top (εn k) ξ j) atTop (𝓝 (top ε₀ ξ j)) := by
    have hEdge : ∀ᶠ k in atTop, ξ ∈ Icc (uEps (εn k)) (X (εn k)) := by
      filter_upwards [hlu.eventually (eventually_lt_nhds hξ.1),
        hlX.eventually (eventually_gt_nhds hξ.2)] with k h₁ h₂
      exact ⟨h₁.le,h₂.le⟩
    have hMem : ∀ᶠ k in atTop, (uEps (εn k),ξ) ∈ Pbg :=
      hEdge.mono fun k hk => ((hMember (εn k) (hSeq k)).2.2.2.2.2 ξ hk).1
    have hp : (uEps ε₀,ξ) ∈ Pbg :=
      ((hMember ε₀ hε₀J).2.2.2.2.2 ξ ⟨hξ.1.le,hξ.2.le⟩).1
    have hpLim : Tendsto (fun k => (uEps (εn k),ξ)) atTop (𝓝[Pbg] (uEps ε₀,ξ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlu.prodMk_nhds tendsto_const_nhds,hMem⟩
    have hΩLim := (hSolBG.2.2.1.continuousOn _ hp).tendsto.comp hpLim
    have hrLim := (hSolBG.2.2.2.1.continuousOn _ hp).tendsto.comp hpLim
    have hφLim := (hSolBG.2.2.2.2.1.continuousOn _ hp).tendsto.comp hpLim
    have hvLim := ((Calc.contDiffOn_partialV hSolBG.2.1 hSolBG.2.2.2.1).continuousOn _ hp).tendsto.comp hpLim
    have h₁ := ((hLimit.mul ((tendsto_const_nhds (x := (2 : ℝ))).sub hLimit)).mul
      (tendsto_const_nhds (x := Real.log 2)))
    have hOne := (tendsto_const_nhds (x := (1 : ℝ))).sub hLimit
    have h₂ := (hOne.pow 2).mul
      ((hΩLim.log ((hSolBG.2.2.2.2.2.1 _ hp).ne')).sub
        (hvLim.log ((hBgPositive _ hp).ne')))
    fin_cases j
    · exact ((h₁.add h₂).add (hvLim.log ((hBgPositive _ hp).ne'))).rexp
    · exact hrLim
    · exact hOne.mul hφLim
  have hTrace₀ (j : Fin 3) : ContinuousOn (fun ξ => top ε₀ ξ j) (Icc (uEps ε₀) (X ε₀)) := by
    have hF (j : Fin 3) : ContinuousOn (f ε₀ j) K₀ := by
      have h := hSol ε₀ hε₀J
      fin_cases j
      · exact h.2.2.1.continuousOn
      · exact h.2.2.2.1.continuousOn
      · exact h.2.2.2.2.1.continuousOn
    exact ((hF j).comp (continuousOn_const.prodMk continuousOn_id)
      (fun ξ hξ => ⟨hLeft.le,le_rfl,hξ⟩)).congr (fun ξ hξ => (hTrace ε₀ hε₀J j ξ hξ).symm)
  refine ⟨fun g hreg hpos heq hslope hcentre htop _ =>
    identify g hreg hpos heq hslope hcentre htop,?_⟩
  have further (σ : ℕ → ℕ) (hσ : StrictMono σ) :
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ K₀minus →
        ∀ j, TendstoUniformlyOn
          (fun k => bnc05Jet (D (εn (σ (τ k)))) (f (εn (σ (τ k))) j))
          (bnc05Jet K₀ (f ε₀ j)) atTop Q := by
    have hSeq' (k : ℕ) := hSeq (σ k)
    have hBounds' (k : ℕ) (j : Fin 3) :
        GtCt14.JetDist 3 (D (εn (σ k))) (f (εn (σ k)) j) (fun _ => 0) Cjet := by
      obtain ⟨bΩ,br,bφ,_⟩ := hJet _ (hSeq' k)
      fin_cases j
      · exact bΩ
      · exact br
      · exact bφ
    obtain ⟨τ,g,hτ,hg,hgReg,hconv,hgLower,hgCentre,hgTop⟩ :=
      retainedSequence_hasClosedLimit hLeft hWidth hCjet hm
        (fun k => hG _ (hSeq' k)) (hlu.comp hσ.tendsto_atTop) (hlX.comp hσ.tendsto_atTop)
        (fun k => hSol _ (hSeq' k)) hBounds' (fun k => hPos _ (hSeq' k))
        (dn := fun k => datum (εn (σ k))) (datum := datum ε₀)
        (fun k => hCentre _ (hSeq' k))
        (fun t _ => ((tendsto_const_nhds.sub hLimit).mul tendsto_const_nhds).comp hσ.tendsto_atTop)
        hdatum.continuousOn (fun k => hTrace _ (hSeq' k))
        (fun j ξ hξ => (hTraceLim j ξ hξ).comp hσ.tendsto_atTop) hTrace₀
    have heq := identify g hgReg (fun p hp => hm.trans_le (hgLower p hp).1)
      (fun p hp => Model2.doubleNullSystemAt_iff.mpr (hg.2.2.2.2.2.2 p hp))
      (fun p hp => hm.trans_le (hgLower p hp).2)
      hgCentre hgTop
    refine ⟨τ,hτ,fun Q hQ hSub j => (hconv Q hQ hSub j).congr_right ?_⟩
    intro p hp
    obtain ⟨hu,ht,hv,hx⟩ := hSub hp
    exact bnc05_jet_congr (heq j) ⟨hu,ht.le,hv,hx.le⟩
  refine ⟨further,?_⟩
  intro Q hQ hSub
  refine ⟨bnc05_compact_eventually_in_polygons hlu hlX hQ hSub,?_⟩
  intro j
  apply bnc06_uniform_whole_sequence
  intro σ hσ
  obtain ⟨τ,hτ,hconv⟩ := further σ hσ
  exact ⟨τ,hτ,hconv Q hQ hSub j⟩

end CriticalCollapse.FrontierBNC
