module

public import CriticalCollapse.Proofs.FrontierW80.ClosedJetComparison
public import CriticalCollapse.Proofs.FrontierBNC.CompactFamilyBounds
public import CriticalCollapse.Proofs.FrontierBNC.ClosedLimit
public import CriticalCollapse.Proofs.BnChainD.Identification
public import CriticalCollapse.Proofs.BnChainD.UniformIdentification
public import CriticalCollapse.Proofs.BnChainE.CanonicalStabilityCutoff
public import CriticalCollapse.Proofs.BnChainE.LandedStabilityChart
public import CriticalCollapse.Proofs.BnChainD.SolutionCongruence
public import CriticalCollapse.Proofs.GtCt14e.Main
public import CriticalCollapse.Proofs.FrontierBNC.LeftStrip
public import CriticalCollapse.Proofs.FrontierBNC.CornerIdentification
public import CriticalCollapse.Proofs.B03265.CornerRoot
public import CriticalCollapse.Proofs.AxcC1F.Theorem
public import CriticalCollapse.Proofs.Axc2b174.Root
public import CriticalCollapse.Proofs.Elem.LoopBanach
public import CriticalCollapse.Proofs.BnChainA.LandedBackgroundContinuity

@[expose] public section
namespace CriticalCollapse.FrontierW80

open Set Filter Topology DoubleNull Geom Elem B0 B0x287 B0ChainB Eps290
  BnChainA BnChainB BnChainC BnChainD BnChainE Bnc181 GammaCe Gcc258 P51x289
  FrontierBNC B03265 GtCt14 GGGou2

/-- Graph node BNC09-06. The prescribed backward
members converge in the closed translated corner window through order
two, with radius through order three. The fixed left substrip has the
full source width and the unshifted convergence through order two. -/
theorem bnc0906
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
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
    ∀ (εa εb : ℝ), εa ≤ εb → Icc εa εb ⊆ Ioo 0 εFam →
    let J := Icc εa εb
    ∃ vStar ∈ Ioo (uEps εa) 0,
    let H := bnc01CommonCoordinate n vStar
    let Vcut := fun ε => Function.invFunOn (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) Wret
    let X := H ∘ Vcut
    let G := Function.invFunOn H (Icc (b0VGamma n uIn) V0)
    let Pbg := kM uIn (uEps εa) (H V0)
    let Ωbg := paperChartLapse (Icc uIn (H V0)) G Ω2
    let rbg := paperChartField G r
    let φbg := paperChartField G φ
    let D := fun ε => bnc04Domain uIn (uEps ε) (X ε)
    let datum := fun ε u => (1-ε)*phiCenterLog (b0c n) u
    let top := fun ε ξ =>
      let T := bndTopData Pbg Ωbg rbg φbg ε ξ
      ![Real.exp T.2.1, T.1, T.2.2]
    ∃ f : ℝ → Fin 3 → ℝ × ℝ → ℝ,
    (∀ ε ∈ J, IsDoubleNullSolution 3 Λ (D ε) (f ε 0) (f ε 1) (f ε 2) ∧
      (∀ p ∈ D ε, 0 < partialV (D ε) (f ε 1) p) ∧
      (∀ p ∈ D ε ∩ centerLine,
        f ε 1 p=0 ∧ partialV (D ε) (f ε 1) p=1/2 ∧ f ε 0 p=1 ∧ f ε 2 p=datum ε p.1) ∧
      ∀ j, ∀ ξ ∈ Icc (uEps ε) (X ε), f ε j (uEps ε,ξ)=top ε ξ j) ∧
    let δL := bncLeftWidth (b0c n) Λ uIn εa εb
    ∃ η₃ > 0,
    ∀ d ∈ Ioo 0 (uEps εb-uIn),
    ∀ ε₀ ∈ J, ∀ εn : ℕ → ℝ, (∀ k, εn k ∈ J) → Tendsto εn atTop (𝓝 ε₀) →
    let τ := fun ε => bnc0906Translate (uEps ε)
    let W := {p : ℝ × ℝ | p.2 ≤ 0 ∧ 0 ≤ p.1+p.2 ∧
      p.1+p.2 ≤ min δL η₃ ∧ p.1 ≤ d} ∪ (Icc 0 η₃ ×ˢ Icc 0 η₃)
    let L := leftStrip uIn (uEps ε₀) δL ∩ {p | p.1 ≤ uEps ε₀-d/2}
    UniformJetLimit 3 W (fun k => f (εn k) 1 ∘ τ (εn k)) (f ε₀ 1 ∘ τ ε₀) ∧
    UniformJetLimit 2 W (fun k => f (εn k) 0 ∘ τ (εn k)) (f ε₀ 0 ∘ τ ε₀) ∧
    UniformJetLimit 2 W (fun k => f (εn k) 2 ∘ τ (εn k)) (f ε₀ 2 ∘ τ ε₀) ∧
    UniformJetLimit 2 W (fun k p => Real.log (f (εn k) 0 (τ (εn k) p)))
      (fun p => Real.log (f ε₀ 0 (τ ε₀ p))) ∧
    (∀ j, UniformJetLimit 2 L (fun k => f (εn k) j) (f ε₀ j)) ∧
    UniformJetLimit 2 L (fun k p => Real.log (f (εn k) 0 p))
      (fun p => Real.log (f ε₀ 0 p)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let eta := 1/(4*(n : ℝ))
  have heta : 0 < eta := by dsimp [eta]; positivity
  obtain ⟨U,hU,Vstar,hVstar,background⟩ :=
    retainedCompactFamilyBounds n hn Λ hΛ eta heta le_rfl C C_I C_H hC hCI hCH
  let κ := kappaLN n (b0c n) Λ
  have hκ : 0 < κ := by
    have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
    dsimp [κ,kappaLN]
    positivity
  obtain ⟨UD,hUD,covering⟩ := bndThmp_canonical_cutoff_fits hn κ C hκ hC
  let U' := min U (min UD (1/2))
  refine ⟨U',lt_min hU (lt_min hUD (by norm_num)),Vstar,hVstar,?_⟩
  intro uIn hu V0 hV0 Ω2 r φ hBG B F₀ hΩ hR hφ
  have huU : uIn ∈ Ioo (-U) 0 :=
    ⟨(neg_le_neg (min_le_left U (min UD (1/2)))).trans_lt hu.1,hu.2⟩
  have huD : |uIn| ≤ UD := by
    rw [abs_of_neg hu.2]
    exact (neg_lt.mp hu.1).le.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨δ,hδ,members⟩ := background uIn huU V0 hV0 Ω2 r φ hBG B F₀ hΩ hR hφ
  refine ⟨δ,hδ,?_⟩
  intro Wret ε₂ P εFam εa εb hab hJ J
  have hεa : εa ∈ J := ⟨le_rfl,hab⟩
  have hεb : εb ∈ J := ⟨hab,le_rfl⟩
  have hRange : J ⊆ Ioo 0 δ := fun e he =>
    ⟨(hJ he).1,(hJ he).2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hu1 : |uIn| < 1 := by
    rw [abs_of_neg hu.2]
    have hh := hu.1
    have hs : U' ≤ 1/2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  obtain ⟨a,ha,vStar,hvStar,hSolBG,hBgPositive,Ωε,rε,φε,hMember,Cjet,hCjet,m,hm,hJet⟩ :=
    members J isCompact_Icc ⟨εa,hεa⟩ hRange
  have hea : a = εa := le_antisymm (ha.2 hεa) ha.1.1
  subst a
  refine ⟨vStar,hvStar,?_⟩
  intro H Vcut X G Pbg Ωbg rbg φbg D datum top
  let f : ℝ → Fin 3 → ℝ × ℝ → ℝ := fun ε => ![Ωε ε,rε ε,φε ε]
  have hG (ε : ℝ) (he : ε ∈ J) : uIn < uEps ε ∧ uEps ε < X ε :=
    ⟨(hMember ε he).1,(hMember ε he).2.1⟩
  have hSol (ε : ℝ) (he : ε ∈ J) :
      IsDoubleNullSolution 3 Λ (D ε) (f ε 0) (f ε 1) (f ε 2) := (hMember ε he).2.2.2.1
  have hPos (ε : ℝ) (he : ε ∈ J) (p : ℝ × ℝ) (hp : p ∈ D ε) :
      m ≤ f ε 0 p ∧ m ≤ partialV (D ε) (f ε 1) p := (hJet ε he).2.2.2 p hp
  have hCentre (ε : ℝ) (he : ε ∈ J) (u : ℝ) (hu : u ∈ Icc uIn (uEps ε)) :
      f ε 1 (u,u)=0 ∧ partialV (D ε) (f ε 1) (u,u)=1/2 ∧
      f ε 0 (u,u)=1 ∧ f ε 2 (u,u)=datum ε u := by
    obtain ⟨hr,hΩ,hd,hφ⟩ := (hMember ε he).2.2.2.2.1 u hu
    exact ⟨hr,hd,hΩ,hφ⟩
  have hTrace (ε : ℝ) (he : ε ∈ J) (j : Fin 3) (ξ : ℝ) (hξ : ξ ∈ Icc (uEps ε) (X ε)) :
      f ε j (uEps ε,ξ) = top ε ξ j := by
    obtain ⟨_,h₁,h₂,h₃⟩ := (hMember ε he).2.2.2.2.2 ξ hξ
    fin_cases j
    · exact h₁
    · exact h₂
    · exact h₃
  have hCentre' (ε : ℝ) (he : ε ∈ J) (p : ℝ × ℝ) (hp : p ∈ D ε ∩ centerLine) :
      f ε 1 p=0 ∧ partialV (D ε) (f ε 1) p=1/2 ∧ f ε 0 p=1 ∧ f ε 2 p=datum ε p.1 := by
    rcases p with ⟨u,v⟩
    obtain ⟨hp,heq⟩ := hp
    change u = v at heq
    subst v
    exact hCentre ε he u ⟨hp.1,hp.2.1⟩
  let η₃ := min (bncCornerEta0 (b0c n) Λ uIn εa εb) ((vStar-uEps εa)/2)
  have href ε (he : ε ∈ J) :=
    bnc0903_reference_interval (q := b0c n) hΛ hab hJ hu.2 hu1 he
  have hη₃ : 0 < η₃ := lt_min (href εa hεa).1 (half_pos (sub_pos.mpr hvStar.1))
  have hδL : 0 < bncLeftWidth (b0c n) Λ uIn εa εb := by
    have hh := href εa hεa
    linarith [hh.1,hh.2.2.2]
  have hUpper (e : ℝ) (he : e ∈ J) : uEps e + η₃ ≤ X e := by
    have huanti := bn01_strictAntiOn.antitoneOn (hRange hεa).1 (hRange he).1 he.1
    have hη : η₃ ≤ (vStar-uEps εa)/2 := min_le_right _ _
    have ht : uEps e + η₃ ≤ vStar := by linarith [hvStar.1]
    have hchart : vStar ≤ X e := by
      have ht := (hMember e he).2.2.1.1
      change vStar ≤ H (Vcut e)
      have hEq : H (b0VGamma n vStar) = vStar :=
        bnc01_common_centre (by omega) hvStar.2 le_rfl
      exact hEq ▸ (bnc01_common_smooth (by omega : 1 ≤ n) hvStar.2).2.1.monotone
        ((b0Vchart_neg hvStar.2).le.trans ht.le)
    exact ht.trans hchart
  have hJet' (e : ℝ) (he : e ∈ J) (j : Fin 3) :
      JetDist 3 (D e) (f e j) (fun _ => 0) Cjet := by
    obtain ⟨bΩ,br,bφ,_⟩ := hJet e he
    fin_cases j
    · exact bΩ
    · exact br
    · exact bφ
  refine ⟨f,fun e he => ⟨hSol e he,fun p hp => hm.trans_le (hPos e he p hp).2,
    hCentre' e he,hTrace e he⟩,?_⟩
  intro δL
  refine ⟨η₃,hη₃,?_⟩
  intro d hd ε₀ hε₀ εn hmem hlim τ W L
  let K := D ε₀
  let A := bnc05OpenPolygon uIn (uEps ε₀) (X ε₀)
  have hBgSlope := bndData_background_slope hn hu.2 hV0.1 hBG.1.1
    (fun p hp => (hBG.2.1 p hp).2.1)
    (fun p hp => (hBG.2.2.1 p hp).2.trans_le (hBG.2.2.1 p hp).1)
  have hfit (e : ℝ) (he : e ∈ J) :
      0 ≤ Wret ∧ Wret ≤ bnTildeV n uIn V0 Ω2 r e V0 := by
    have hCut : εFam ≤ eps1 uIn := (min_le_left _ _).trans
      ((min_le_left _ _).trans (min_le_left _ _))
    exact covering (Λ := Λ) (C_I := C_I) huD hu.2 hV0.1 Ω2 r φ hBG e
      ⟨(hRange he).1,le_min ((hJ he).2.le.trans (bnc0901S_familyCutoff_le_one _ _ _ _))
        ((hJ he).2.le.trans hCut)⟩
  have hXcont : ContinuousOn X J := by
    rcases hab.lt_or_eq with hlt | heq
    · exact (bndStability_fixed_background_chart
        hn hu.2 hV0.1 hBG.1.1 hBgSlope (hRange hεa).1 hlt
        (fun e he => (hG e he).1) hvStar (hfit ε₀ hε₀).1
        (fun e he => (hfit e he).2)).2.2.1
    · have hj : J.Subsingleton := by
        dsimp [J]; rw [← heq, Icc_self]; exact subsingleton_singleton
      exact hj.continuousOn X
  have hUc : ContinuousOn uEps J := bn01_continuousOn.mono (fun _ he => (hRange he).1)
  have hWithin := tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall hmem⟩
  have hlu : Tendsto (uEps ∘ εn) atTop (𝓝 (uEps ε₀)) := (hUc ε₀ hε₀).tendsto.comp hWithin
  have hlX : Tendsto (X ∘ εn) atTop (𝓝 (X ε₀)) := (hXcont ε₀ hε₀).tendsto.comp hWithin
  obtain ⟨hLeft,hWidth⟩ := hG ε₀ hε₀
  have hneg := uEps_neg (hRange hε₀).1
  have hdatum : ContDiffOn ℝ (⊤ : ℕ∞) (datum ε₀) (Icc uIn (uEps ε₀)) :=
    contDiffOn_const.mul (contDiffOn_const.mul
      (contDiffOn_id.neg.log fun t ht => (neg_pos.mpr (ht.2.trans_lt hneg)).ne'))
  have identify (g : Fin 3 → ℝ × ℝ → ℝ)
      (hg : ∀ j, ContDiffOn ℝ 2 (g j) K)
      (hgPos : ∀ p ∈ K, 0 < g 0 p)
      (hgEq : ∀ p ∈ K, Model2.DoubleNullSystemAt Λ K (g 0) (g 1) (g 2) p)
      (hgSlope : ∀ p ∈ K, 0 < partialV K (g 1) p)
      (hgCentre : ∀ p ∈ K ∩ centerLine,
        g 1 p=0 ∧ partialV K (g 1) p=1/2 ∧ g 0 p=1 ∧ g 2 p=datum ε₀ p.1)
      (hgTop : ∀ j, ∀ ξ ∈ Icc (uEps ε₀) (X ε₀), g j (uEps ε₀,ξ)=top ε₀ ξ j) :
      ∀ j, EqOn (g j) (f ε₀ j) K := by
    have hgSol := Model2.bnc03_isDoubleNullSolution_two
      (Cext206.bn17_uniqueDiff hLeft hWidth) (Cext206.bn17_mem_closure_interior hLeft hWidth)
      (hg 0) (hg 1) (hg 2) hgPos
      (fun p hp => Model2.doubleNullSystemAt_iff.mp (hgEq p hp))
    obtain ⟨eΩ,er,eφ⟩ := bnc06_limit_identification hΛ hLeft hneg hWidth hdatum
      hgSol (GtMisc.gt19_solution_two (hSol ε₀ hε₀)) hgSlope
      (fun p hp => hm.trans_le (hPos ε₀ hε₀ p hp).2) hgCentre (hCentre' ε₀ hε₀)
      (fun ξ hξ => ⟨(hgTop 0 ξ hξ).trans (hTrace ε₀ hε₀ 0 ξ hξ).symm,
        (hgTop 1 ξ hξ).trans (hTrace ε₀ hε₀ 1 ξ hξ).symm,
        (hgTop 2 ξ hξ).trans (hTrace ε₀ hε₀ 2 ξ hξ).symm⟩)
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
      hEdge.mono fun k hk => ((hMember (εn k) (hmem k)).2.2.2.2.2 ξ hk).1
    have hp : (uEps ε₀,ξ) ∈ Pbg :=
      ((hMember ε₀ hε₀).2.2.2.2.2 ξ ⟨hξ.1.le,hξ.2.le⟩).1
    have hpLim : Tendsto (fun k => (uEps (εn k),ξ)) atTop (𝓝[Pbg] (uEps ε₀,ξ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlu.prodMk_nhds tendsto_const_nhds,hMem⟩
    have hΩLim := (hSolBG.2.2.1.continuousOn _ hp).tendsto.comp hpLim
    have hrLim := (hSolBG.2.2.2.1.continuousOn _ hp).tendsto.comp hpLim
    have hφLim := (hSolBG.2.2.2.2.1.continuousOn _ hp).tendsto.comp hpLim
    have hvLim := ((Calc.contDiffOn_partialV hSolBG.2.1 hSolBG.2.2.2.1).continuousOn _ hp).tendsto.comp hpLim
    have h₁ := ((hlim.mul ((tendsto_const_nhds (x := (2 : ℝ))).sub hlim)).mul
      (tendsto_const_nhds (x := Real.log 2)))
    have hOne := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
    have h₂ := (hOne.pow 2).mul
      ((hΩLim.log ((hSolBG.2.2.2.2.2.1 _ hp).ne')).sub
        (hvLim.log ((hBgPositive _ hp).ne')))
    fin_cases j
    · exact ((h₁.add h₂).add (hvLim.log ((hBgPositive _ hp).ne'))).rexp
    · exact hrLim
    · exact hOne.mul hφLim
  have hTrace₀ (j : Fin 3) : ContinuousOn (fun ξ => top ε₀ ξ j) (Icc (uEps ε₀) (X ε₀)) := by
    have hF (j : Fin 3) : ContinuousOn (f ε₀ j) K := by
      have h := hSol ε₀ hε₀
      fin_cases j
      · exact h.2.2.1.continuousOn
      · exact h.2.2.2.1.continuousOn
      · exact h.2.2.2.2.1.continuousOn
    exact ((hF j).comp (continuousOn_const.prodMk continuousOn_id)
      (fun ξ hξ => ⟨hLeft.le,le_rfl,hξ⟩)).congr (fun ξ hξ => (hTrace ε₀ hε₀ j ξ hξ).symm)
  have further (σ : ℕ → ℕ) (hσ : StrictMono σ) :
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ A →
        ∀ j, TendstoUniformlyOn
          (fun k => bnc05Jet (D (εn (σ (τ k)))) (f (εn (σ (τ k))) j))
          (bnc05Jet K (f ε₀ j)) atTop Q := by
    have hmem' (k : ℕ) := hmem (σ k)
    obtain ⟨τ,g,hτ,hg,hgReg,hconv,hgLower,hgCentre,hgTop⟩ :=
      retainedSequence_hasClosedLimit hLeft hWidth hCjet hm
        (fun k => hG _ (hmem' k)) (hlu.comp hσ.tendsto_atTop) (hlX.comp hσ.tendsto_atTop)
        (fun k => hSol _ (hmem' k)) (fun k => hJet' _ (hmem' k)) (fun k => hPos _ (hmem' k))
        (dn := fun k => datum (εn (σ k))) (datum := datum ε₀)
        (fun k => hCentre _ (hmem' k))
        (fun t _ => ((tendsto_const_nhds.sub hlim).mul tendsto_const_nhds).comp hσ.tendsto_atTop)
        hdatum.continuousOn (fun k => hTrace _ (hmem' k))
        (fun j ξ hξ => (hTraceLim j ξ hξ).comp hσ.tendsto_atTop) hTrace₀
    have heq := identify g hgReg (fun p hp => hm.trans_le (hgLower p hp).1)
      (fun p hp => Model2.doubleNullSystemAt_iff.mpr (hg.2.2.2.2.2.2 p hp))
      (fun p hp => hm.trans_le (hgLower p hp).2)
      hgCentre hgTop
    refine ⟨τ,hτ,fun Q hQ hSub j => (hconv Q hQ hSub j).congr_right ?_⟩
    intro p hp
    obtain ⟨hu,ht,hv,hx⟩ := hSub hp
    exact bnc05_jet_congr (heq j) ⟨hu,ht.le,hv,hx.le⟩
  have hopen (Q : Set (ℝ × ℝ)) (hQ : IsCompact Q) (hSub : Q ⊆ A) (j : Fin 3) :
      TendstoUniformlyOn (fun k => bnc05Jet (D (εn k)) (f (εn k) j))
        (bnc05Jet K (f ε₀ j)) atTop Q := by
    apply bnc06_uniform_whole_sequence
    intro σ hσ
    obtain ⟨s,hs,hsConv⟩ := further σ hσ
    exact ⟨s,hs,hsConv Q hQ hSub j⟩
  have hreg (e : ℝ) (he : e ∈ J) (j : Fin 3) : ContDiffOn ℝ 3 (f e j) (D e) := by
    have hs := hSol e he
    fin_cases j
    · exact hs.2.2.1
    · exact hs.2.2.2.1.of_le (by norm_num)
    · exact hs.2.2.2.2.1
  have hjets (j : Fin 3) := closedJet_pairs
    (g := bnc05Jet K (f ε₀ j))
    (gk := fun k => bnc05Jet (D (εn k)) (f (εn k) j))
    (bnc05_polygon_compact uIn (uEps ε₀) (X ε₀))
    (fun p (hp : p ∈ A) => ⟨hp.1,hp.2.1.le,hp.2.2.1,hp.2.2.2.le⟩)
    (show K ⊆ closure A from (bnc05_polygon_dense hLeft hWidth).2.symm ▸ subset_rfl)
    (show 0 ≤ 2*Cjet by positivity)
    (bnc05_finite_jet_bounds (Cext206.bn17_convex _ _ _) (hSol ε₀ hε₀).2.1 hCjet.le
      (hreg ε₀ hε₀ j) (hJet' ε₀ hε₀ j)).2.2
    (fun k => (bnc05_finite_jet_bounds (Cext206.bn17_convex _ _ _)
      (hSol _ (hmem k)).2.1 hCjet.le (hreg _ (hmem k) j) (hJet' _ (hmem k) j)).2.2)
    (fun p hp => bnc05_compact_eventually_in_polygons hlu hlX isCompact_singleton
      (singleton_subset_iff.mpr hp) |>.mono fun _ hk => hk (mem_singleton p))
    (fun p hp => (hopen {p} isCompact_singleton (singleton_subset_iff.mpr hp) j).tendsto_at
      (mem_singleton p))
  let s := max d η₃
  let S := bnc04Domain (-s) 0 η₃
  have hs : 0 < s := hd.1.trans_le (le_max_left _ _)
  have hS := Cext206.bn17_uniqueDiff (neg_lt_zero.mpr hs) hη₃
  have hScomp := bnc05_polygon_compact (-s) 0 η₃
  have hScl := Cext206.bn17_mem_closure_interior (neg_lt_zero.mpr hs) hη₃
  have hSbound (e : ℝ) (he : e ∈ J) : uIn ≤ uEps e - s := by
    have heB := bn01_strictAntiOn.antitoneOn (hRange he).1 (hRange hεb).1 he.2
    have hη : η₃ ≤ bncCornerEta0 (b0c n) Λ uIn εa εb := min_le_left _ _
    dsimp [s]
    rcases le_total d η₃ with h | h
    · rw [max_eq_right h]; linarith [(href e he).2.1]
    · rw [max_eq_left h]; linarith [hd.2]
  have hsm (e : ℝ) (he : e ∈ J) : MapsTo (GtMisc.shiftPoint (uEps e)) S (D e) := by
    intro p hp
    have h := hSbound e he
    have h' : -s ≤ p.1 ∧ p.1 ≤ 0 ∧ p.1 ≤ p.2 ∧ p.2 ≤ η₃ := hp
    change uIn ≤ uEps e+p.1 ∧ uEps e+p.1 ≤ uEps e ∧
      uEps e+p.1 ≤ uEps e+p.2 ∧ uEps e+p.2 ≤ X e
    exact ⟨by linarith [h'.1],by linarith [h'.2.1],by linarith [h'.2.2.1],
      by linarith [h'.2.2.2,hUpper e he]⟩
  let F (e : ℝ) (j : Fin 3) := f e j ∘ GtMisc.shiftPoint (uEps e)
  have hss (e : ℝ) (he : e ∈ J) :
      IsDoubleNullSolution 3 Λ S (F e 0) (F e 1) (F e 2) := by
    apply shiftedSolution
    apply Model2.isDoubleNullSolution_mono (hSol e he) _
      (Cext206.bn17_uniqueDiff (sub_lt_self _ hs) (lt_add_of_pos_right _ hη₃))
    intro p hp
    exact ⟨(hSbound e he).trans hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans (hUpper e he)⟩
  have hf (e : ℝ) (he : e ∈ J) (j : Fin 3) : ContDiffOn ℝ 3 (F e j) S :=
    (hreg e he j).comp (by unfold GtMisc.shiftPoint; fun_prop) (hsm e he)
  have hTs (j : Fin 3) : UniformJetLimit 2 S (fun k => F (εn k) j) (F ε₀ j) := by
    apply bnc0906_uniformJetLimit_iff_words.mpr
    intro w hw
    obtain ⟨i,hi⟩ := secondWord_coordinate w hw
    have hkw : (w.length : WithTop ℕ∞) ≤ 3 := by exact_mod_cast (hw.trans (by decide : 2 ≤ 3))
    rw [Metric.tendstoUniformlyOn_iff]
    intro ρ hρ
    obtain ⟨δ',hδ',hnear⟩ := hjets j ρ hρ
    filter_upwards [hnear,Metric.tendsto_nhds.mp hlu δ' hδ'] with k hk hclose p hp
    rw [shiftedWords hS (hSol ε₀ hε₀).2.1 (hsm ε₀ hε₀) w ((hreg ε₀ hε₀ j).of_le hkw) hp,
      shiftedWords hS (hSol _ (hmem k)).2.1 (hsm _ (hmem k)) w ((hreg _ (hmem k) j).of_le hkw) hp]
    dsimp only [F]
    rw [hi,hi]
    have hdist : dist (GtMisc.shiftPoint (uEps ε₀) p) (GtMisc.shiftPoint (uEps (εn k)) p) < δ' := by
      simpa [GtMisc.shiftPoint,Prod.dist_eq,Real.dist_eq,dist_comm] using hclose
    exact lt_of_le_of_lt (dist_le_pi_dist _ _ i)
      (hk _ (hsm ε₀ hε₀ hp) _ (hsm _ (hmem k) hp) hdist)
  let ω (e : ℝ) (p : ℝ × ℝ) := Real.log (F e 0 p)
  have hPositive (e : ℝ) (he : e ∈ J) (p : ℝ × ℝ) (hp : p ∈ S) : 0 < F e 0 p :=
    (hss e he).2.2.2.2.2.1 p hp
  have hω := bnc0907_log_lapse_jet_limit hScomp hS
    (fun k => (hf _ (hmem k) 0).of_le (by norm_num)) ((hf _ hε₀ 0).of_le (by norm_num))
    (fun k => hPositive _ (hmem k)) (hPositive _ hε₀) (hTs 0)
  have hss2 (e : ℝ) (he : e ∈ J) : IsDoubleNullSolution 2 Λ S
      (fun p => Real.exp (ω e p)) (F e 1) (F e 2) := by
    exact bnc05_solution_congr (GtMisc.gt19_solution_two (hss e he))
      (fun p hp => Real.exp_log (hPositive e he p hp)) (fun _ _ => rfl) (fun _ _ => rfl)
  have hTr := bnc0906_radius_c3_from_constraints hScomp hScl
    (fun k => hss2 _ (hmem k)) (hss2 _ hε₀) hω (hTs 1) (hTs 2)
  have hW : UniqueDiffOn ℝ W := by
    intro p hp
    exact hp.elim
      (fun h => (leftWindow_uniqueDiff hd.1 (lt_min hδL hη₃) p h).mono subset_union_left)
      (fun h => (((uniqueDiffOn_Icc hη₃).prod (uniqueDiffOn_Icc hη₃)) p h).mono subset_union_right)
  have hReflect : MapsTo (bnc0906Translate 0) W S := by
    intro p hp
    change -s ≤ 0-p.1 ∧ 0-p.1 ≤ 0 ∧ 0-p.1 ≤ 0+p.2 ∧ 0+p.2 ≤ η₃
    rcases hp with h | h
    · exact ⟨by linarith [h.2.2.2,le_max_left d η₃],
        by linarith [h.1,h.2.1],by linarith [h.2.1],by linarith [h.1]⟩
    · exact ⟨by linarith [h.1.2,le_max_right d η₃],
        by linarith [h.1.1],by linarith [h.1.1,h.2.1],by linarith [h.2.2]⟩
  have reflect {l : ℕ} (g : ℝ → ℝ × ℝ → ℝ)
      (hF : ∀ e ∈ J, ContDiffOn ℝ l (g e ∘ GtMisc.shiftPoint (uEps e)) S)
      (hL : UniformJetLimit l S (fun k => g (εn k) ∘ GtMisc.shiftPoint (uEps (εn k)))
        (g ε₀ ∘ GtMisc.shiftPoint (uEps ε₀))) :
      UniformJetLimit l W (fun k => g (εn k) ∘ τ (εn k)) (g ε₀ ∘ τ ε₀) := by
    have hEq (e : ℝ) :
        (g e ∘ GtMisc.shiftPoint (uEps e)) ∘ bnc0906Translate 0 = g e ∘ τ e := by
      ext p
      simp [τ,Function.comp_def,GtMisc.shiftPoint,bnc0906Translate,sub_eq_add_neg]
    simp only [← hEq]
    apply (bnc0906_translated_jet_limit_iff hW hS (fun _ => hS) hReflect
      (fun _ => hReflect) (fun k => hF _ (hmem k)) (hF _ hε₀)).mpr
    intro w hw
    exact ((bnc0906_uniformJetLimit_iff_words.mp hL w hw).comp
      (bnc0906Translate 0)).mono hReflect
  have hωreg (e : ℝ) (he : e ∈ J) : ContDiffOn ℝ 2 (ω e) S :=
    ((hf e he 0).of_le (by norm_num)).log (fun p hp => (hPositive e he p hp).ne')
  refine ⟨reflect (fun e => f e 1) (fun e he => hf e he 1) hTr,
    reflect (fun e => f e 0) (fun e he => (hf e he 0).of_le (by norm_num)) (hTs 0),
    reflect (fun e => f e 2) (fun e he => (hf e he 2).of_le (by norm_num)) (hTs 2),
    reflect (fun e p => Real.log (f e 0 p)) hωreg hω,?_⟩
  have hleft : uIn < uEps ε₀-d/2 := by
    have hanti := bn01_strictAntiOn.antitoneOn (hRange hε₀).1 (hRange hεb).1 hε₀.2
    linarith [hd.1,hd.2]
  obtain ⟨hLcomp,hL⟩ := fixedLeft_geometry hd.1 hleft hδL
  have hL₀ : L ⊆ K := fun _ hp => ⟨hp.1.1.1,hp.1.1.2.1.trans hp.1.1.2.2,
    hp.1.1.2.1,hp.1.1.2.2.trans hWidth.le⟩
  have hLk : ∀ᶠ k in atTop, L ⊆ D (εn k) := by
    have hclear : uEps ε₀-d/2 < uEps ε₀ := by linarith [hd.1]
    filter_upwards [hlu.eventually (lt_mem_nhds hclear),
      hlX.eventually (lt_mem_nhds hWidth)] with k hk hXk p hp
    exact ⟨hp.1.1.1,hp.2.trans hk.le,hp.1.1.2.1,hp.1.1.2.2.trans hXk.le⟩
  have hTleft (j : Fin 3) : UniformJetLimit 2 L (fun k => f (εn k) j) (f ε₀ j) := by
    apply bnc0906_uniformJetLimit_iff_words.mpr
    intro w hw
    obtain ⟨i,hi⟩ := secondWord_coordinate w hw
    have hkw : (w.length : WithTop ℕ∞) ≤ 3 := by exact_mod_cast (hw.trans (by decide : 2 ≤ 3))
    rw [Metric.tendstoUniformlyOn_iff]
    intro ρ hρ
    obtain ⟨δ',hδ',hnear⟩ := hjets j ρ hρ
    filter_upwards [hnear,hLk] with k hk hkL p hp
    rw [GtCore148.gt22_words_subset hL₀ hL (hSol ε₀ hε₀).2.1 w
      ((hreg ε₀ hε₀ j).of_le hkw) hp,
      GtCore148.gt22_words_subset hkL hL (hSol _ (hmem k)).2.1 w
        ((hreg _ (hmem k) j).of_le hkw) hp,hi,hi]
    exact lt_of_le_of_lt (dist_le_pi_dist _ _ i) (hk p (hL₀ hp) p (hkL hp) (by simpa using hδ'))
  refine ⟨hTleft,eventuallyLogJets hLcomp hL
    (((hreg ε₀ hε₀ 0).of_le (by norm_num)).mono hL₀)
    (fun p hp => (hSol ε₀ hε₀).2.2.2.2.2.1 p (hL₀ hp)) ?_ (hTleft 0)⟩
  filter_upwards [hLk] with k hk
  exact ⟨((hreg _ (hmem k) 0).of_le (by norm_num)).mono hk,
    fun p hp => (hSol _ (hmem k)).2.2.2.2.2.1 p (hk hp)⟩

end CriticalCollapse.FrontierW80
