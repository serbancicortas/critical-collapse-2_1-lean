module

public import CriticalCollapse.Proofs.FrontierW80.CornerConvergence
public import CriticalCollapse.Proofs.FrontierBNC.LeftStrip
public import CriticalCollapse.Proofs.GtCt14e.Main
public import CriticalCollapse.Proofs.SmallSet2.Uniqueness
public import CriticalCollapse.Proofs.FrontierBNC.Extension
public import CriticalCollapse.Proofs.BnChainA.LandedBackgroundCharts
public import CriticalCollapse.Proofs.Bnc181.Main
public import CriticalCollapse.Proofs.BnChainE.SolutionExtension
public import CriticalCollapse.Proofs.BnChainE.SourceWindows
public import CriticalCollapse.Proofs.FrontierW83.CornerRestriction
public import CriticalCollapse.Proofs.FrontierW83.MovingJetLimit

@[expose] public section
namespace CriticalCollapse.FrontierW83

open Set Filter Topology DoubleNull Geom Elem B0 B0x287 B0ChainB
  BnChainA BnChainB BnChainC BnChainD BnChainE Bnc181 Gcc258 P51x289
  B03265 GtCt14 GGGou2 CentreExt

/-- Graph node BND-NC. For the prescribed
backward family in the common source chart, the supremum of the complete
order-two null jet error tends to zero on the moving near-centre strip.
The width and the extension of the reference member are fixed before
the approximating sequence. -/
theorem bndNc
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
    let Wret := min (min 1 ((kappaLN n (b0c n) Λ)/(2*C))*(4 : ℝ)^(-(b0c n^2+2) : ℝ)*V0/2) V0
    ∀ (ε₂ : ℝ) (P : ℝ → Prop),
    let εFam := bncFamilyCutoff (eps1 uIn) ε₂ δ P
    ∀ ε₀ ∈ Ioo 0 εFam,
    let εa := ε₀/2
    let εb := (ε₀+εFam)/2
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
    let c := uEps ε₀
    let d := (uEps εb-uIn)/2
    let δL := bncLeftWidth (b0c n) Λ uIn εa εb
    ∃ σ ∈ Ioo (0 : ℝ) 1, ∃ Ωe re φe : ℝ × ℝ → ℝ,
      let De := bnc04Domain (uIn-σ) c (X ε₀)
      IsDoubleNullSolution 3 Λ De Ωe re φe ∧
      (EqOn Ωe (f ε₀ 0) (D ε₀) ∧ EqOn re (f ε₀ 1) (D ε₀) ∧ EqOn φe (f ε₀ 2) (D ε₀)) ∧
      ∃ η₃ > 0,
      let Ileft := uIn-2*σ
      let Itop := c-d/4
      let A := fC2Norm Ileft (Itop-Ileft) (datum ε₀)+1
      let δT := min (delta14 (4*(1+|Λ|+A^2))) (min δL (d/2))
      let δN := min (min δL η₃) δT
      0 < δN ∧
      ∀ εn : ℕ → ℝ, (∀ k, εn k ∈ J) → Tendsto εn atTop (𝓝 ε₀) →
      Tendsto (fun k =>
        let s := uEps (εn k)-c
        let Dk := bnc04Domain (uIn-s) c (X (εn k)-s)
        let N := {p : ℝ × ℝ | uIn-s ≤ p.1 ∧ p.1 ≤ c ∧ p.1 ≤ p.2 ∧ p.2 ≤ p.1+δN}
        sSup ((fun p =>
          ‖bnc05Jet Dk (fun q => f (εn k) 1 (q.1+s,q.2+s)) p-bnc05Jet De re p‖ +
          ‖bnc05Jet Dk (fun q => Real.log (f (εn k) 0 (q.1+s,q.2+s))) p -
            bnc05Jet De (fun q => Real.log (Ωe q)) p‖ +
          ‖bnc05Jet Dk (fun q => f (εn k) 2 (q.1+s,q.2+s)) p-bnc05Jet De φe p‖) '' N))
        atTop (𝓝 0) := by
  obtain ⟨U,hU,Vstar,hVstar,corner⟩ := FrontierW80.bnc0906 n hn Λ hΛ C C_I C_H hC hCI hCH
  let κ := kappaLN n (b0c n) Λ
  have hκ : 0 < κ := by
    dsimp [κ,kappaLN]
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hΛR : 0 < |Λ| := abs_pos.mpr hΛ.ne
    positivity
  obtain ⟨UC,hUC,cover⟩ := bndThmp_canonical_cutoff_fits hn κ C hκ hC
  let U' := min U (min UC (1/2))
  refine ⟨U',lt_min hU (lt_min hUC (by norm_num)),Vstar,hVstar,?_⟩
  intro uIn hu V₀ hV₀ Ω r φ hBG B F₀ hΩ hr hφ
  have huU : uIn ∈ Ioo (-U) 0 :=
    ⟨(neg_le_neg (min_le_left U (min UC (1/2)))).trans_lt hu.1,hu.2⟩
  have huAbs : |uIn| < U' := by
    rw [abs_of_neg hu.2]
    exact neg_lt.mp hu.1
  have huUC : |uIn| ≤ UC :=
    huAbs.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hu1 : |uIn| < 1 :=
    huAbs.trans ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num)))
  obtain ⟨δ,hδ,members⟩ := corner uIn huU V₀ hV₀ Ω r φ hBG B F₀ hΩ hr hφ
  refine ⟨δ,hδ,?_⟩
  intro Wret ε₂ P εFam ε₀ hε₀ εa εb J
  have ha : 0 < εa := half_pos hε₀.1
  have hab : εa ≤ εb := by dsimp [εa,εb]; linarith only [hε₀.1,hε₀.2]
  have hJ : Icc εa εb ⊆ Ioo 0 εFam := by
    intro e he
    refine ⟨ha.trans_le he.1,he.2.trans_lt ?_⟩
    dsimp [εb]
    linarith only [hε₀.2]
  have hmem₀ : ε₀ ∈ Icc εa εb := by
    dsimp [εa,εb]
    exact ⟨by linarith only [hε₀.1],by linarith only [hε₀.2]⟩
  have hmemB : εb ∈ Icc εa εb := ⟨hab,le_rfl⟩
  have hcut : εFam ≤ eps1 uIn := by
    dsimp [εFam,bncFamilyCutoff]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hFam1 : εFam ≤ 1 := bnc0901S_familyCutoff_le_one _ _ _ _
  have hUE (e : ℝ) (he : e ∈ Icc εa εb) : uIn < uEps e :=
    ((bn01_between_iff hu.2 (by linarith only [neg_abs_le uIn,hu1]) (hJ he).1).mpr
      ((hJ he).2.trans_le hcut)).1
  obtain ⟨vStar,hvStar,Hfamily⟩ := members ε₂ P εa εb hab hJ
  refine ⟨vStar,hvStar,?_⟩
  intro H Vcut X G Pbg Ωbg rbg φbg D datum top
  obtain ⟨f,hf,η,hη,hcorn⟩ := Hfamily
  refine ⟨f,hf,?_⟩
  intro c d δL
  have hd : 0 < d := half_pos (sub_pos.mpr (hUE εb hmemB))
  have hdlt : d < uEps εb-uIn := by dsimp [d]; linarith only [hUE εb hmemB]
  have hδL : 0 < δL := by
    have h := bnc0903_reference_interval (q := b0c n) hΛ hab hJ hu.2 hu1 hmem₀
    exact h.1.trans_le (by linarith only [h.1,h.2.2.2])
  let η₃ := min η (min d ((vStar-uEps εa)/2))
  have hη₃ : 0 < η₃ := lt_min hη (lt_min hd (half_pos (sub_pos.mpr hvStar.1)))
  have hηle : η₃ ≤ η := min_le_left _ _
  have hηd : η₃ ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hηsplice : uEps εa+η₃ ≤ vStar := by
    have hηs : η₃ ≤ (vStar-uEps εa)/2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [hηs,hvStar.1]
  have hleft : uIn+max d η₃ ≤ uEps εb := by
    rw [max_eq_left hηd]
    linarith only [hdlt]
  have hext : regionExt uIn V₀ ⊆ b0P n uIn V₀ := fun p hp =>
    ⟨hp.1,hp.2.1,(b0Vchart_neg (n := n) hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  have hcover (e : ℝ) (he : e ∈ J) :
      0 ≤ Wret ∧ Wret ≤ bnTildeV n uIn V₀ Ω r e V₀ :=
    cover huUC hu.2 hV₀.1 Ω r φ hBG e
      ⟨(hJ he).1,le_min ((hJ he).2.le.trans hFam1) ((hJ he).2.le.trans hcut)⟩
  have hgeom : ∀ e ∈ J, uIn ≤ uEps e-max d η₃ ∧ uEps e+η₃ ≤ X e :=
    bndStability_source_window_geometry hn hV₀.1
    (hBG.1.1.2.2.1.mono hext) (hBG.1.1.2.2.2.1.mono hext)
    (fun p hp => hBG.1.1.2.2.2.2.2.1 p (hext hp))
    (fun p hp => ((hBG.2.2.1 p hp).2).trans_le (hBG.2.2.1 p hp).1)
    ha hUE hvStar.2 (hcover ε₀ hmem₀).1 (fun e he => (hcover e he).2) hleft hηsplice
  clear corner cover members hBG hΩ hr hφ
  have hcX : c < X ε₀ := (lt_add_of_pos_right c hη₃).trans_le (hgeom ε₀ hmem₀).2
  have hcneg : c < 0 := uEps_neg hε₀.1
  have hlog : ContDiffOn ℝ 4 (fun w : ℝ => Real.log (-w)) (Icc (uIn-1) c) :=
    contDiffOn_id.neg.log (fun w hw => (neg_pos.mpr (hw.2.trans_lt hcneg)).ne')
  have hdatum : ContDiffOn ℝ 4 (datum ε₀) (Icc (uIn-1) c) :=
    contDiffOn_const.mul (contDiffOn_const.mul hlog)
  obtain ⟨σ,hσ,hσ1,Ωe,re,φe,hsolE,hagree,hcentreE,hre,_⟩ :=
    bndExt_from_solution hΛ (hUE ε₀ hmem₀) hcX hdatum
      (hf ε₀ hmem₀).1 (hf ε₀ hmem₀).2.2.1 (hf ε₀ hmem₀).2.1
  let S := bndNcWindow d (min δL η₃) η₃
  let T := bndNcWindow d (min δL η) η
  have hST : S ⊆ T := by
    intro p hp
    rcases hp with hp | hp
    · exact Or.inl ⟨hp.1,hp.2.1,hp.2.2.1.trans (min_le_min le_rfl hηle),hp.2.2.2⟩
    · exact Or.inr ⟨⟨hp.1.1,hp.1.2.trans hηle⟩,⟨hp.2.1,hp.2.2.trans hηle⟩⟩
  have hS : UniqueDiffOn ℝ S := (bndNc_window_calculus hd (lt_min hδL hη₃) hη₃).2
  have hSdense : S ⊆ closure (interior S) := nearCorner_denseInterior hd (lt_min hδL hη₃) hη₃
  have hMap (e : ℝ) (he : e ∈ J) : MapsTo (bnc0906Translate (uEps e)) S (D e) :=
    bndNc_window_maps (hgeom e he).1 (hgeom e he).2 hη₃.le
  have hSmooth (e : ℝ) (he : e ∈ J) (j : Fin 3) :
      ContDiffOn ℝ 3 (f e j ∘ bnc0906Translate (uEps e)) S := by
    have hτ : ContDiffOn ℝ 3 (bnc0906Translate (uEps e)) S := by
      unfold bnc0906Translate
      fun_prop
    apply ContDiffOn.comp _ hτ (hMap e he)
    fin_cases j
    · exact (hf e he).1.2.2.1
    · exact (hf e he).1.2.2.2.1.of_le (by norm_num)
    · exact (hf e he).1.2.2.2.2.1
  have hrpos (e : ℝ) (he : e ∈ J) (p : ℝ × ℝ) (hp : p ∈ D e)
      (ho : p ∉ centerLine) : 0 < f e 1 p := by
    have hseg : ∀ v ∈ Icc p.1 p.2, (p.1,v) ∈ D e :=
      fun _ hv => ⟨hp.1,hp.2.1,hv.1,hv.2.trans hp.2.2.2⟩
    exact bnc04_pos_of_partialV_pos ((hf e he).1.2.2.2.1.of_le (by norm_num))
      (lt_of_le_of_ne hp.2.2.1 ho) hseg
      ((hf e he).2.2.1 _ ⟨hseg _ ⟨le_rfl,hp.2.2.1⟩,rfl⟩).1
      (fun v hv => (hf e he).2.1 _ (hseg v hv))
  have hall (εn : ℕ → ℝ) (hm : ∀ k, εn k ∈ J) (hl : Tendsto εn atTop (𝓝 ε₀)) := by
    obtain ⟨hR,hO,hP,_,hL,_⟩ := hcorn d ⟨hd,hdlt⟩ ε₀ hmem₀ εn hm hl
    have hrestrict (j : Fin 3) (k : ℕ) (hk : (k : WithTop ℕ∞) ≤ 3)
        (h : UniformJetLimit k T
          (fun m => f (εn m) j ∘ bnc0906Translate (uEps (εn m)))
          (f ε₀ j ∘ bnc0906Translate c)) :=
      nearCorner_restrictJets hST hS hSdense
        (fun m => (hSmooth _ (hm m) j).of_le hk) ((hSmooth _ hmem₀ j).of_le hk) h
    have hconst := nearCentre_fullJetSupremum (q := b0c n) hΛ hσ hd hδL hη₃ hε₀.1
      rfl (fun _ => rfl) hl (hgeom _ hmem₀).1 (hgeom _ hmem₀).2
      (fun m => (hgeom _ (hm m)).1) (fun m => (hgeom _ (hm m)).2)
      (fun m => (hf _ (hm m)).1) (fun m => hrpos _ (hm m))
      (fun m t ht => (hf _ (hm m)).2.2.1 (t,t) ⟨ht,rfl⟩)
      (hf _ hmem₀).1 hsolE hre
      (fun t ht => hcentreE (t,t) ⟨ht,rfl⟩)
      ⟨hagree.1.symm,hagree.2.1.symm,hagree.2.2.symm⟩
      ⟨⟨hrestrict 0 2 (by norm_num) hO,hrestrict 1 3 le_rfl hR,
          hrestrict 2 2 (by norm_num) hP⟩,by
          have hEq : (leftStrip uIn c δL ∩ {p | p.1 ≤ c-d/2}) =
              {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ c ∧
                p.2-p.1 ≤ δL ∧ p.1 ≤ c-d/2} := by
            ext p
            exact ⟨fun h => ⟨h.1.1.1,h.1.1.2.1,h.1.1.2.2,h.1.2,h.2⟩,
              fun h => ⟨⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2.1⟩,h.2.2.2.2⟩⟩
          rw [← hEq]
          exact ⟨hL 0,hL 1,hL 2⟩⟩
    exact hconst
  have hpositive := (hall (fun _ => ε₀) (fun _ => hmem₀) tendsto_const_nhds).1
  refine ⟨σ,⟨hσ,hσ1⟩,Ωe,re,φe,hsolE,hagree,η₃,hη₃,?_⟩
  exact ⟨hpositive,fun εn hm hl => (hall εn hm hl).2.2.2.2⟩

end CriticalCollapse.FrontierW83
