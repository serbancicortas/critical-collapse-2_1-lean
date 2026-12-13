module

public import CriticalCollapse.Proofs.NonColl.UniformExteriorBootstrap
public import CriticalCollapse.Proofs.NonColl.PhysicalInterfaceJets
public import CriticalCollapse.Proofs.NonColl.WholeConeRegionGeometry
public import CriticalCollapse.Proofs.RrChainD.SourceSeamInWholeCone
public import CriticalCollapse.Proofs.P66ExtA.PrescribedNormalizedFamily
public import CriticalCollapse.Proofs.P66ExtA.BondiFromPrintedSize
public import CriticalCollapse.Proofs.P66ExtA.IdentifiedRectangleSize
public import CriticalCollapse.Proofs.Riid288.Main
public import CriticalCollapse.Proofs.RiiOwnerB.DuPhiSource
public import CriticalCollapse.Proofs.B0ChainA.InteriorSelected
public import CriticalCollapse.Proofs.B0ChainA.FrozenRegions
public import CriticalCollapse.Proofs.NonColl.LandedBackgroundJetCompatibility

@[expose] public section

namespace CriticalCollapse.P66ExtA
open Set B0 B0x287 B0ChainB DoubleNull Elem Eps290 GammaCe Gcc258 Geom LocRi191 NCData Rrx294 RrChainA BnChainA C3xCont212
open scoped ContDiff

set_option autoImplicit false

/-- Graph node P:main-noncollapsing-proposition#existence-single-solution
(BNASM-CLOSE §6.1). Choose one positive epsilon cutoff before the
Sections 3–5 background fields. The prescribed maximal backward
development covers the four physical regions through old V₀ and its
within-domain jets match at both strip interfaces. -/
theorem mainNoncollapsingProposition_fullWidthBeforeBackground
    (n : ℕ) (hn : 4 ≤ n) {Λ eta : ℝ}
    (hΛ : Λ < 0) (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ)))
    : ∃ εCut : ℝ → ℝ → ℝ,
    ∀ (C₀ C_I : ℝ), 0 < C₀ →
    ∃ U C CB : ℝ, 0 < U ∧ U ≤ 1 ∧ 0 < C ∧ 0 < CB ∧
    ∀ (a V₀ : ℝ),
    a < 0 → |a| ≤ U → 0 < V₀ → V₀ ≤ min 1 (128 * (max (max (max (max C₀ (C₀*(kappaLN n (b0c n) Λ/2))) 1) (4/(kappaLN n (b0c n) Λ))) 1)^2)⁻¹ →
    0 < εCut a V₀ ∧ ∀ (Ω r φ : ℝ × ℝ → ℝ),
    ((IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω) (b0D a) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D a) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D a)) ∧
      ∀ u ∈ Ico a 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n a V₀) Ω r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n a V₀) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2) ∧
    (∀ p ∈ b0D a,
      partialV (b0D a) (fun p => r (toUV n p)) p = 1 / 2 + (|Λ| / 2) *
        ∫ u' in p.1..p.2, paperLapse n Ω (u',p.2) * r (toUV n (u',p.2)) ∧
      1 / 2 ≤ partialV (b0D a) (fun p => r (toUV n p)) p ∧
      (p.2 - p.1) / 2 ≤ r (toUV n p)) ∧
    (∀ p ∈ regionExt a V₀,
      (kappaLN n (b0c n) Λ) / 4 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ≤ partialV (regionExt a V₀) r p ∧
      0 < (kappaLN n (b0c n) Λ) / 4 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)) ∧
    ((∀ p ∈ b0P n a V₀ \ B0x287.gammaP n a, 0 < r p) ∧
      ∀ p ∈ regionExt a V₀,
        r (p.1,0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1,0) ∧ 0 < |p.1| / 2) ∧
    (∀ Vflat ∈ Ioc 0 V₀,
      let rIn := gaugeF a r Vflat / 2
      let rBg := gaugeF a r V₀ / 2
      (∀ ρ ∈ Icc 0 rIn, initialScalar n a V₀ r φ ρ =
        φ (a,Function.invFunOn (gaugeF a r) (Icc (b0VGamma n a) V₀) (2 * ρ))) ∧
      ContDiffOn ℝ 3 (initialScalar n a V₀ r φ) (Icc 0 rIn) ∧
      ContDiffOn ℝ 3 (initialScalar n a V₀ r φ) (Icc 0 rBg) ∧
      (Vflat < V₀ → rIn < rBg) ∧
      derivWithin (initialScalar n a V₀ r φ) (Icc 0 rIn) 0 = b0c n / |a|) ∧
    (0 < C_I ∧ 0 < C₀ ∧ (let D := toUV n '' B0.regionII n Λ a
      let uC := fun V => uCurve (b0c n) Λ (b0vOfV n V)
      let dVa := fun p : ℝ × ℝ =>
        (n : ℝ) * |p.2| ^ (2 * n - 1) + (n : ℝ) * (4 : ℝ) ^ (-2 * b0c n ^ (2 : ℕ) - 1 / 2) *
          (|Λ| / (b0c n ^ (2 : ℕ) + 2)) * |p.2| ^ (2 * (n : ℝ) - 1 - 2 * (n : ℝ) * b0c n ^ (2 : ℕ)) *
            |p.1| ^ (b0c n ^ (2 : ℕ) + 2)
      let dU := partialU D
      let dV := partialV D
      let gammaQ := fun p => Ω p / dV r p
      let logQ := fun p => Real.log (Ω p)
      (∀ p ∈ D,
        -- `C0 estimates II`
        C_I⁻¹ * |p.1| ≤ r p ∧ r p ≤ C_I * |p.1| ∧
        C_I⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ (2 : ℕ)))⁻¹ ≤ gammaQ p ∧
        gammaQ p ≤ C_I * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ (2 : ℕ)))⁻¹ ∧
        C_I⁻¹ * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ dV r p ∧
        dV r p ≤ C_I * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
        C_I⁻¹ * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ≤ Ω p ∧ Ω p ≤ C_I * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ∧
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
      (let RI := B0.regionI n Λ a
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
         let E := regionIIRect n (b0c n) Λ a p.1 p.2
         (∫ W in b0VC n Λ p.1..p.2, (partialV E psi (p.1,W))^2)+
           (∫ u' in p.1..uC p.2, ∫ W in b0VC n Λ u'..p.2,
             |u'|⁻¹*(partialV E psi (u',W))^2) ≤
               |p.1|^(2+(4*(n : ℝ)-1)/(8*(n : ℝ)^2))) ∧
       ∀ u ∈ Ico a 0, approx (u,Elem.b0vC n Λ u) = phiC u)) ∧
    (∀ p ∈ regionExt a V₀,
        C₀⁻¹ * |Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C₀ * |Real.log (-p.1)| ∧
        C₀⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt a V₀) φ p| ∧
        |partialU (regionExt a V₀) φ p| ≤ C₀ * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt a V₀))^[j] φ) p| ≤
            C₀ * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt a V₀))^[j - 1]
            (partialU (regionExt a V₀) (partialV (regionExt a V₀) φ))) p| ≤
              C₀ * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ C₀ * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ∧
        |partialU (regionExt a V₀) r p + 1 / 2| ≤
          C₀ * |p.1| ^ (b0c n ^ (2 : ℕ) + 1) ∧
        |partialV (regionExt a V₀) r p - (kappaLN n (b0c n) Λ) / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| ≤
          C₀ * (|(kappaLN n (b0c n) Λ) / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| * |p.1| ^ (2 - b0alpha n)) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt a V₀))^[i] r) p| ≤
          C₀ * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1) + 1)) ∧
        |partialU (regionExt a V₀) r p| ≤ C₀ ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt a V₀))^[i - 1]
            (partialU (regionExt a V₀) (partialV (regionExt a V₀) r))) p| ≤
              C₀ * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        C₀⁻¹ * |p.1| ^ (b0c n ^ (2 : ℕ)) ≤ Ω p ∧ Ω p ≤ C₀ * |p.1| ^ (b0c n ^ (2 : ℕ)) ∧
        |partialU (regionExt a V₀) Ω p| ≤ C₀ * |p.1| ^ (b0c n ^ (2 : ℕ) - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt a V₀))^[j] (fun p => Real.log (Ω p))) p| ≤
            C₀ * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt a V₀))^[j - 1]
            (partialU (regionExt a V₀)
              (partialV (regionExt a V₀) (fun p => Real.log (Ω p))))) p| ≤
            C₀ * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1))))) →
    ∀ eps : ℝ, eps ∈ Ioo 0 (εCut a V₀) →
    let t : ℝ := uEps eps
    let S : ℝ := epsilonVSeam n (b0c n) Λ eps
    let L : ℝ := b0VGamma n t
    let center : ℝ → ℝ := phiCenterLog (cEps (b0c n) eps)
    let F : ℝ → ℝ := tildeV eps (b0c n ^ (2 : ℕ)) |t| (fun z => Ω (t,z)/partialV (b0P n a V₀) r (t,z))
    let W : ℝ := F V₀
    let Q : Set (ℝ × ℝ) := exteriorRectangle a t W
    ∃ K J O G : ℝ → ℝ, ∃ XL : ℝ → ℝ × ℝ × ℝ,
    let H : ℝ → ℝ := K ∘ Function.invFunOn F (Icc S V₀)
    let Ωdata : ℝ × ℝ → ℝ := fun p => Real.exp (Gcc258.mixedDatum t center XL p).2.1
    let rdata : ℝ × ℝ → ℝ := fun p => (Gcc258.mixedDatum t center XL p).1
    let φdata : ℝ × ℝ → ℝ := fun p => (Gcc258.mixedDatum t center XL p).2.2
    ∃ d : BackwardDevelopment 3 Λ (kM a t (K V₀)) (dataM a t (K V₀)) centerLine center
      Ωdata rdata φdata,
    IsMaximalBackwardDevelopment d ∧
    (∀ V : ℝ, HasDerivAt K (J V) V ∧ 0 < J V) ∧
    EqOn K (GammaCe.inverseOutgoingChart n) (Icc L (b0VC n Λ t)) ∧
    IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc L V₀)) (Icc L V₀) (Icc t (K V₀)) ∧
    (∀ V : ℝ, V ∈ Icc L V₀ →
      d.radius (t,K V) = r (t,V) ∧ d.lapse (t,K V)*J V = G V ∧
      d.scalar (t,K V) = (1-eps)*φ (t,V)) ∧
    (∀ V : ℝ, V ∈ Ico L 0 →
      G V = 2*(n:ℝ)*|V|^((2*n-1:ℕ):ℝ)*O (GammaCe.inverseOutgoingChart n V)) ∧
    ContDiffOn ℝ ∞ O (Ico t 0) ∧ (∀ x : ℝ, x ∈ Ico t 0 → 0 < O x) ∧ O t = 1 ∧
    (∀ x : ℝ, x ∈ Ico t 0 → HasDerivWithinAt (fun s => Real.log (O s))
      (interiorLapseCoefficient t eps (fun s => r (t,b0Vchart n s))
        (fun s => φ (t,b0Vchart n s)) x) (Ico t 0) x) ∧
    a < t ∧ t < K S ∧ S < 0 ∧ F S < 0 ∧ 0 < W ∧
    IsIncrDiffeoOn 4 F (Function.invFunOn F (Icc S V₀)) (Icc S V₀) (Icc (F S) W) ∧
    IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc S V₀)) (Icc S V₀) (Icc (K S) (K V₀)) ∧
    (∀ w : ℝ, w ∈ Icc (F S) W →
      let z := Function.invFunOn F (Icc S V₀) w
      (outgoingChartField H d.radius (t,w),
        Real.log (outgoingChartLapse (Icc (F S) W) H d.lapse (t,w)),
        outgoingChartField H d.scalar (t,w)) =
      (r (t,z),-eps*(b0c n ^ (2 : ℕ))*(2-eps)*Real.log |t|+Real.log (Ω (t,z)),(1-eps)*φ (t,z))) ∧
    d.domain = kM a t (K V₀) ∧
    IsDoubleNullSolution 3 Λ d.domain d.lapse d.radius d.scalar ∧
    (let Fp := fun v : ℝ => if v ≤ t then v else K (b0Vchart n v)
     let cut := vCurveEps (b0c n) Λ eps t
     let L := (fun p : ℝ × ℝ => (p.1,Fp p.2)) ''
       (regionIIEps a t (b0c n) Λ eps ∩ {p | p.2 ≤ cut})
     let M := (fun p : ℝ × ℝ => (p.1,Fp p.2)) ''
       (regionIIEps a t (b0c n) Λ eps ∩ {p | cut ≤ p.2})
     let R := (fun p : ℝ × ℝ => (p.1,K p.2)) '' regionExtEps a t V₀
     d.domain = (fun p : ℝ × ℝ => (p.1,Fp p.2)) '' regionIEps a t (b0c n) Λ eps ∪ L ∪ M ∪ R ∧
     (∀ i j, i+j ≤ 3 → ∀ u ∈ Icc a t,
       ((partialU L)^[i] ((partialV L)^[j] d.lapse)) (u,Fp cut) =
         ((partialU M)^[i] ((partialV M)^[j] d.lapse)) (u,Fp cut) ∧
       ((partialU M)^[i] ((partialV M)^[j] d.lapse)) (u,K 0) =
         ((partialU R)^[i] ((partialV R)^[j] d.lapse)) (u,K 0)) ∧
     (∀ i j, i+j ≤ 4 → ∀ u ∈ Icc a t,
       ((partialU L)^[i] ((partialV L)^[j] d.radius)) (u,Fp cut) =
         ((partialU M)^[i] ((partialV M)^[j] d.radius)) (u,Fp cut) ∧
       ((partialU M)^[i] ((partialV M)^[j] d.radius)) (u,K 0) =
         ((partialU R)^[i] ((partialV R)^[j] d.radius)) (u,K 0)) ∧
     (∀ i j, i+j ≤ 3 → ∀ u ∈ Icc a t,
       ((partialU L)^[i] ((partialV L)^[j] d.scalar)) (u,Fp cut) =
         ((partialU M)^[i] ((partialV M)^[j] d.scalar)) (u,Fp cut) ∧
       ((partialU M)^[i] ((partialV M)^[j] d.scalar)) (u,K 0) =
         ((partialU R)^[i] ((partialV R)^[j] d.scalar)) (u,K 0))) ∧
    outgoingChartDomain (Icc a t) (Icc 0 W) H d.domain = Q ∧
    ∃ Ωw rOut φw : ℝ × ℝ → ℝ,
    EqOn Ωw (outgoingChartLapse (Icc 0 W) H d.lapse) Q ∧
    EqOn rOut (outgoingChartField H d.radius) Q ∧
    EqOn φw (outgoingChartField H d.scalar) Q ∧
    IsDoubleNullSolution 2 Λ Q Ωw rOut φw ∧
    IsDoubleNullSolution 3 Λ Q Ωw rOut φw ∧
      (∀ p : ℝ × ℝ, p ∈ Q →
        |rOut p + p.1/2| ≤ C * |p.1| ^ ((b0c n ^ (2 : ℕ))+2) ∧
        |partialU Q rOut p + 1/2| ≤ C * |p.1| ^ ((b0c n ^ (2 : ℕ))+1) ∧
        C⁻¹ * |p.1| ^ ((b0c n ^ (2 : ℕ))+2) ≤ partialV Q rOut p ∧
        partialV Q rOut p ≤ C * |p.1| ^ ((b0c n ^ (2 : ℕ))+2) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV Q)^[i] rOut) p| ≤
          C * |p.1| ^ ((i : ℝ)*((b0c n ^ (2 : ℕ))+1)+1)) ∧
        C⁻¹ * |p.1| ^ (b0c n ^ (2 : ℕ)) ≤ Ωw p ∧ Ωw p ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ)) ∧
        (∀ j : ℕ, j ∈ Icc (1 : ℕ) 3 →
          |((partialV Q)^[j] (fun p => Real.log (Ωw p))) p| ≤
            C * |p.1| ^ ((j : ℝ)*((b0c n ^ (2 : ℕ))+1))) ∧
        (∀ j : ℕ, j ∈ Icc (1 : ℕ) 3 →
          |((partialV Q)^[j] φw) p| ≤
            C * |p.1| ^ ((j : ℝ)*((b0c n ^ (2 : ℕ))+1))) ∧
        |partialU Q φw p| ≤ C * |p.1| ^ (-1 : ℝ)) ∧
    (∀ u ∈ Icc a t,
      let I := Icc (0 : ℝ) W
      let R := fun v => rOut (u,v)
      let J := Icc (R 0) (R W)
      let V := Function.invFunOn R I
      let γ := fun ρ => Gt36.bondiGamma Q Ωw rOut (u,V ρ)
      let g := fun ρ => Gt36.bondiGammabar Q rOut (u,V ρ)
      let Φ := fun ρ => φw (u,V ρ)
      let N := fun ρ => partialU Q φw (u,V ρ)
      ContDiffOn ℝ 3 γ J ∧ ContDiffOn ℝ 3 g J ∧
      ContDiffOn ℝ 3 Φ J ∧ ContDiffOn ℝ 3 N J ∧
      ∀ v ∈ I,
        CB⁻¹/|u|^2 ≤ γ (R v) ∧ γ (R v) ≤ CB/|u|^2 ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |iteratedDerivWithin j γ J (R v)| ≤ CB/|u|^(j+2)) ∧
        |g (R v)| ≤ CB ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |iteratedDerivWithin j g J (R v)| ≤ CB/|u|^j) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |iteratedDerivWithin j Φ J (R v)| ≤ CB/|u|^j) ∧
        |N (R v)| ≤ CB/|u| ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |iteratedDerivWithin j N J (R v)| ≤ CB/|u|^(j+1))) := by
  let c := b0c n
  let q : ℝ := c^2
  let κ := kappaLN n c Λ
  have hκ : 0 < κ := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hΛabs : 0 < |Λ| := abs_pos.mpr hΛ.ne
    dsimp [κ]
    unfold kappaLN
    positivity
  have hq : 0 ≤ q := sq_nonneg _
  have hc := (b0Par_c_sq_mem n hn).2 (b0Par_c_sq_mem n hn).1
  obtain ⟨UI,hUI,Adata,hAdata,HI⟩ :=
    Riid288.mainPropositionRegionII_dataOnCurveC_of_solution Λ hΛ c hc.1 hc.2
  obtain ⟨UG,hUG,_,HG⟩ := B0ChainA.b0_source_cutoff n Λ hΛ
  obtain ⟨US,hUS,_,epsB,hEpsB,hEpsB16,CG,hCG,_,_,_,_,A₀,hA₀,K_W,hKW,hFamily⟩ :=
    exteriorStrip_prescribedFullChart hn hΛ heta heta1 Adata hAdata
  obtain ⟨USeam,hUSeam,eSeam,heSeam,_,hSeam⟩ := RrChainD.strip2G_sourceSeamBetween n hn hΛ
  let Wgeom := (curveCoeffEps c Λ 0)^(-(1/(c^2+1)))
  have hWgeom : 0 < Wgeom := Real.rpow_pos_of_pos (rrP_curveCoefficient_pos hΛ) _
  classical
  let εGeom := fun a : ℝ => if h : |a| < Wgeom then
    (exists_smallEps_orderCutoff hΛ (b0Par_c_pos n hn).ne' h).choose else 1
  let εCut := fun a V₀ => min (min (min epsB (eps1 a)) (p66ChartEpsilonCutoff n hn Λ hΛ a V₀))
    (min (εGeom a) eSeam)
  refine ⟨εCut,?_⟩
  intro C₀ C_I hC₀
  obtain ⟨UB,C,hUB,hUB1,hC,hBootstrap⟩ :=
    exteriorRegionEpsilonProposition_bootstrap_before_matched_trace
      (κ := κ) (C₀ := C₀) (C_I := C_I) (q := q) (δ₁ := 1/4) (δ₂ := 1/2)
      n hn rfl hΛ hκ hC₀ hCG hA₀.le (zero_le_one.trans hKW)
      (by norm_num) (by norm_num) (by linarith)
  let U := min US (min (1/2) UB)
  let Ufinal := min (min UI UG) (min U (min USeam (Wgeom/2)))
  have hU1 : U ≤ 1 := ((min_le_right _ _).trans (min_le_right _ _)).trans hUB1
  obtain ⟨UBondi,CB,hUBondi,hCB,hBondi⟩ := exteriorBondiC3_from_printed_size hΛ.le hC
  have hUfinal : 0 < Ufinal := lt_min (lt_min hUI hUG)
    (lt_min (lt_min hUS (lt_min (by norm_num) hUB)) (lt_min hUSeam (half_pos hWgeom)))
  refine ⟨min Ufinal UBondi,C,CB,lt_min hUfinal hUBondi,
    (min_le_left _ _).trans (((min_le_right _ _).trans (min_le_left _ _)).trans hU1),
    hC,hCB,?_⟩
  intro a V₀ ha haAll hV₀ hV₀small
  have haFinal := haAll.trans (min_le_left _ _)
  have haU : |a| ≤ U := haFinal.trans ((min_le_right _ _).trans (min_le_left _ _))
  have haSeam : |a| ≤ USeam := haFinal.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have haGeom : |a| < Wgeom := (haFinal.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))).trans_lt (half_lt_self hWgeom)
  have hGeomCap : εGeom a =
      (exists_smallEps_orderCutoff hΛ (b0Par_c_pos n hn).ne' haGeom).choose :=
    dite_eq_left haGeom
  obtain ⟨heGeom,hGeometry⟩ :=
    (exists_smallEps_orderCutoff hΛ (b0Par_c_pos n hn).ne' haGeom).choose_spec
  rw [← hGeomCap] at heGeom hGeometry
  have haI : a ∈ Ico (-UI) 0 :=
    ⟨neg_le_of_abs_le (haFinal.trans ((min_le_left _ _).trans (min_le_left _ _))),ha⟩
  have hGap := HG a (haFinal.trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨hRegI,_,_⟩ := B0ChainA.glue_physical_domains hΛ ha hGap
  have hRI := B0in286.b0RegionI_eq_regionI hn Λ a
  have hSub : CriticalCollapse.regionI c Λ a ⊆ b0D a := by
    change CriticalCollapse.regionI (b0c n) Λ a ⊆ b0D a
    rw [← hRI,← B0.regionI_union_regionII hΛ (B0ChainA.glue_curve_gap hΛ ha hGap)]
    exact subset_union_left
  have hDiff : UniqueDiffOn ℝ (CriticalCollapse.regionI c Λ a) := hRI ▸ hRegI.unique
  let e := min epsB (eps1 a)
  have hhalf : |a| ≤ 1/2 := haU.trans ((min_le_right US _).trans (min_le_left _ _))
  have hLog : 0 < Real.logb 2 (1/|a|) := by
    apply Real.logb_pos (by norm_num)
    rw [lt_div_iff₀ (abs_pos.mpr ha.ne)]
    linarith
  have hepos : 0 < e := lt_min hEpsB (one_div_pos.mpr hLog)
  have he1 : e ≤ 1 := (min_le_left _ _).trans (hEpsB16.trans (by norm_num))
  obtain ⟨e₁,he₁,hCap,hBootstrap⟩ := hBootstrap a V₀ e ha
    (haU.trans ((min_le_right US _).trans (min_le_right _ _)))
    hV₀ (hV₀small.trans (min_le_right _ _)) ⟨hepos,he1⟩
  have hδ : εCut a V₀ = min e₁ (min (εGeom a) eSeam) := by
    change min (min e (p66ChartEpsilonCutoff n hn Λ hΛ a V₀)) (min (εGeom a) eSeam) = _
    rw [← hCap]
  refine ⟨hδ.symm ▸ lt_min he₁.1 (lt_min heGeom heSeam),?_⟩
  intro Ω r φ hStanding
  obtain ⟨hPaper,hCenter⟩ := NonColl.nonCollapsingDataDefinition_smoothPaperBackground
    hn hΛ ha hV₀ hStanding.1
  have hTwo := hPaper 2 le_rfl
  have hCurve := HI a haI (paperLapse n Ω) (r ∘ toUV n) (φ ∘ toUV n)
    (Model2.isDoubleNullSolution_mono hTwo hSub hDiff)
    (RiiOwnerB.centerData_restrict hTwo hDiff hSub hCenter)
  have haS : a ∈ Ico (-US) 0 := by
    refine ⟨?_,ha⟩
    have h := haU.trans (min_le_left US (min (1/2) UB))
    rw [abs_of_neg ha] at h
    linarith only [h]
  classical
  let b := fun eps => uEps eps
  let S := fun eps => epsilonVSeam n c Λ eps
  let v := fun eps => epsilonSeam c Λ eps
  let F := fun eps => tildeV eps q |b eps|
    (fun z => Ω (b eps,z)/partialV (b0P n a V₀) r (b eps,z))
  let W := fun eps => F eps V₀
  let lo := fun eps => F eps (S eps)
  let V := fun eps => Function.invFunOn (F eps) (Icc (S eps) V₀)
  have fam (eps : ℝ) (he : eps ∈ Ioo 0 e) :=
    hFamily a haS V₀ ⟨hV₀,hV₀small.trans (min_le_left _ _)⟩ Ω r φ hStanding.1
      hStanding.2.2.1 hCurve eps he.1
      (he.2.trans_le (min_le_left _ _)) (he.2.trans_le (min_le_right _ _))
  choose K J O G XL d h using fam
  let χ := fun eps he => K eps he ∘ V eps
  let Ωs : ℝ → ℝ × ℝ → ℝ := fun eps =>
    if he : eps ∈ Ioo 0 e then outgoingChartLapse (Icc (lo eps) (W eps)) (χ eps he) (d eps he).lapse
    else fun _ => 0
  let rs : ℝ → ℝ × ℝ → ℝ := fun eps =>
    if he : eps ∈ Ioo 0 e then outgoingChartField (χ eps he) (d eps he).radius else fun _ => 0
  let φs : ℝ → ℝ × ℝ → ℝ := fun eps =>
    if he : eps ∈ Ioo 0 e then outgoingChartField (χ eps he) (d eps he).scalar else fun _ => 0
  let rBelow : ℝ → ℝ → ℝ := fun eps =>
    if he : eps ∈ Ioo 0 e then fun s => (d eps he).radius (s,v eps) else fun _ => 0
  have carrier (eps : ℝ) (he : eps ∈ Ioo 0 e) :=
    (h eps he).2.2.2.2.2.2.2.2.2.2.2
  choose I E hCarrier using carrier
  have hStrip (eps : ℝ) (he : eps ∈ Ioo 0 e) := (hCarrier eps he).2.2.2.2
  have hRect := hBootstrap Ω r φ Ωs rs φs rBelow hStanding
    (fun eps he => by
      obtain ⟨hu,_,_,hl,_,hl1,hlK,_⟩ := hStrip eps he
      exact ⟨hu,hl,hl1,hlK⟩)
    (fun eps he u hu => by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hLower,_⟩ := hStrip eps he
      simpa only [rs,rBelow,χ,V,F,b,q,c,S,lo,v,dite_eq_left he,
        tildeV,epsilonVSeam,epsilonSeam,b0Vchart,Gt36.bondiGamma] using hLower u hu)
    (fun eps he z hz => by
      obtain ⟨_,_,_,hl,hW,_,_,_,_,_,_,_,hOut,_⟩ := hStrip eps he
      let Y := fun w => (r (b eps,V eps w),
        -eps*q*(2-eps)*Real.log |b eps|+Real.log (Ω (b eps,V eps w)),(1-eps)*φ (b eps,V eps w))
      change (rs eps (b eps,z),Real.log (Ωs eps (b eps,z)),φs eps (b eps,z)) = Y z
      simp only [rs,Ωs,φs,dite_eq_left he]
      exact hOut z (show z ∈ Icc (lo eps) (W eps) from ⟨hz.1,hz.2.trans hW.le⟩))
    (fun eps he => by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,hs,_,_,⟨hP,hL,hR,hRows⟩,_,_⟩ := hStrip eps he
      simp only [Ωs,rs,φs,dite_eq_left he]
      refine ⟨hs,?_,hP,hL,hR,?_,?_⟩
      · intro p hp
        have h := hRows p hp
        exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,
          h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1,
          h.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.1,
          h.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      · intro p hp
        have h := hRows p hp
        exact ⟨h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.1⟩
      · intro p hp
        exact (hRows p hp).2.2.2.2.2.2.2.2.2.2.2.2.2)
  intro eps heδ
  rw [hδ] at heδ
  have he : eps ∈ Ioo (0:ℝ) e₁ := ⟨heδ.1,heδ.2.trans_le (min_le_left _ _)⟩
  have heGeom' := heδ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have heSeam' := heδ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  dsimp only
  have heB : eps ∈ Ioo 0 e := ⟨he.1,he.2.trans_le he₁.2⟩
  obtain ⟨dR,hDomain,_,hC2,hC3,hRows⟩ := hRect eps he
  obtain ⟨hMax,hJ,hK,hChart,_,hTrace,hNeg,hO,hOpos,hO0,hORay,_⟩ := h eps heB
  obtain ⟨hu,hbK,hS,hlo,hW,_,_,hF,hKFull,hCover,_,_,hOut,_⟩ := hStrip eps heB
  let X := fun w => (r (b eps,V eps w),
    -eps*q*(2-eps)*Real.log |b eps|+Real.log (Ω (b eps,V eps w)),(1-eps)*φ (b eps,V eps w))
  let XB := fun u => (rs eps (u,0),Real.log (Ωs eps (u,0)),φs eps (u,0))
  have hX (z : ℝ) (hz : z ∈ Icc 0 (W eps)) :
      X z = (outgoingChartField (χ eps heB) (d eps heB).radius (b eps,z),
        Real.log (outgoingChartLapse (Icc (lo eps) (W eps)) (χ eps heB) (d eps heB).lapse (b eps,z)),
        outgoingChartField (χ eps heB) (d eps heB).scalar (b eps,z)) :=
    (hOut z (show z ∈ Icc (lo eps) (W eps) from ⟨hlo.le.trans hz.1,hz.2⟩)).symm
  have hIncoming : (fun u =>
      (outgoingChartField (χ eps heB) (d eps heB).radius (u,0),
       Real.log (outgoingChartLapse (Icc (lo eps) (W eps)) (χ eps heB) (d eps heB).lapse (u,0)),
       outgoingChartField (χ eps heB) (d eps heB).scalar (u,0))) = XB := by
    simp only [XB,rs,Ωs,φs,dite_eq_left heB]
  have glue := exteriorStrip_glue_normalized_rectangle hu hW hlo hV₀ hΛ hF rfl rfl hS hbK hKFull
      (d eps heB) hMax hCover hX
  rw [hIncoming] at glue
  obtain ⟨hNative,hChartDomain,hEq⟩ := glue dR hDomain hC3
  have hΩ : EqOn dR.lapse (outgoingChartLapse (Icc 0 (W eps)) (χ eps heB) (d eps heB).lapse)
      (exteriorRectangle a (b eps) (W eps)) := fun p hp => (hEq p hp).1
  have hr : EqOn dR.radius (outgoingChartField (χ eps heB) (d eps heB).radius)
      (exteriorRectangle a (b eps) (W eps)) := fun p hp => (hEq p hp).2.1
  have hφ : EqOn dR.scalar (outgoingChartField (χ eps heB) (d eps heB).scalar)
      (exteriorRectangle a (b eps) (W eps)) := fun p hp => (hEq p hp).2.2
  have ht := uEps_neg he.1
  have ⟨hce,hSmall⟩ := hGeometry eps he.1 heGeom'
  obtain ⟨_,_,_,hLV,hVC⟩ := hSeam a ha haSeam eps he.1 heSeam'.le hu
  have hLVC := hLV.trans hVC
  have hn₁ : 1 ≤ n := by omega
  have hKt : K eps heB (b0Vchart n (b eps)) = b eps :=
    (hK ⟨le_rfl,hLVC.le⟩).trans (bnc01_power_inverse hn₁ ht)
  have hUnion := NonColl.mainNoncollapsingProposition_wholeConeRegionGeometry hn₁ hu.le ht
    hV₀.le hΛ hce hSmall hChart.contDiffOn.continuousOn hChart.strictMonoOn.monotoneOn hKt
  have hSol : IsDoubleNullSolution 3 Λ (kM a (b eps) (K eps heB V₀))
      (d eps heB).lapse (d eps heB).radius (d eps heB).scalar :=
    Eq.mp (congrArg (fun P : Set (ℝ × ℝ) => IsDoubleNullSolution 3 Λ P
      (d eps heB).lapse (d eps heB).radius (d eps heB).scalar) hNative) (d eps heB).solution
  have hLapseJets := NonColl.mainNoncollapsingProposition_wholeConeInterfaceJets hn₁
    hu ht hV₀ hΛ hce hSmall hLVC hJ hK hSol.2.2.1
  have hRadiusJets := NonColl.mainNoncollapsingProposition_wholeConeInterfaceJets hn₁
    hu ht hV₀ hΛ hce hSmall hLVC hJ hK hSol.2.2.2.1
  have hScalarJets := NonColl.mainNoncollapsingProposition_wholeConeInterfaceJets hn₁
    hu ht hV₀ hΛ hce hSmall hLVC hJ hK hSol.2.2.2.2.1
  exact ⟨K eps heB,J eps heB,O eps heB,G eps heB,XL eps heB,d eps heB,
    hMax,hJ,hK,hChart,hTrace,hNeg,hO,hOpos,hO0,hORay,hu,hbK,hS,hlo,hW,hF,hKFull,hOut,
    hNative,(d eps heB).solution,⟨hNative.trans hUnion,hLapseJets,hRadiusJets,hScalarJets⟩,hChartDomain,
    dR.lapse,dR.radius,dR.scalar,hΩ,hr,hφ,hC2,hC3,hRows,
    hBondi a (b eps) (W eps) q (haAll.trans (min_le_right _ _))
      hu ht hW hq dR.lapse dR.radius dR.scalar hC3 hRows⟩

end CriticalCollapse.P66ExtA
