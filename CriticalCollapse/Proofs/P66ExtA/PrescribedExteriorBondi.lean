module

public import CriticalCollapse.Proofs.P66ExtA.PrescribedExteriorBootstrap
public import CriticalCollapse.Proofs.P66ExtA.BondiFromPrintedSize
public import CriticalCollapse.Proofs.P66ExtA.FullIntegralCutoff

@[expose] public section

namespace CriticalCollapse.P66ExtA
open Set B0 B0x287 B0ChainB DoubleNull Elem Eps290 GammaCe Gcc258 Geom LocRi191 NCData Rrx294 RrChainA
open scoped ContDiff

set_option autoImplicit false

/-- Graph node #bondi-c3-exterior (TeX L.2809–2814). Construct the full
exterior development of the prescribed native data and prove the Bondi
C3 bounds on its full closed radial images, uniformly in the perturbation.
The same development covers the fixed D6 comparison rectangle. -/
theorem exteriorRegionEpsilonProposition_bondiC3_prescribedFamily
    (n : ℕ) (hn : 4 ≤ n) {Λ eta C₀ C_I : ℝ}
    (hΛ : Λ < 0) (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ)))
    (hC₀ : 0 < C₀) :
    ∃ U C K_B : ℝ, 0 < U ∧ 0 < C ∧ 0 < K_B ∧
    ∀ (a V₀ : ℝ) (Ω r φ : ℝ × ℝ → ℝ),
    a < 0 → |a| ≤ U → 0 < V₀ → V₀ ≤ min 1 (128 * (max (max (max (max C₀ (C₀*(kappaLN n (b0c n) Λ/2))) 1) (4/(kappaLN n (b0c n) Λ))) 1)^2)⁻¹ →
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
    let κ := kappaLN n (b0c n) Λ
    let CE := max (max C₀ (C₀*(κ/2))) 1
    let T := min 1 (κ/(2*CE))*(4 : ℝ)^(-(b0c n^2+2))*V₀/2
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ eps : ℝ, eps ∈ Ioo 0 ε₁ →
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
    outgoingChartDomain (Icc a t) (Icc 0 W) H d.domain = Q ∧
    0 < T ∧ T < V₀ ∧ 2*T ≤ W ∧ T < W ∧
    kR a t 0 T ⊆ b0P n a V₀ ∩ outgoingChartDomain (Icc a t) (Icc 0 W) H d.domain ∧
    MapsTo (Function.invFunOn F (Icc S V₀)) (Icc 0 T) (Icc 0 (V₀/2)) ∧
    RightInvOn (Function.invFunOn F (Icc S V₀)) F (Icc 0 T) ∧
    (∀ z : ℝ, z ∈ Icc 0 T → ∃! v, v ∈ Icc 0 V₀ ∧ F v = z) ∧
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
    let I := Icc (0 : ℝ) W
    ∀ u ∈ Icc a t,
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
        K_B⁻¹/|u|^2 ≤ γ (R v) ∧ γ (R v) ≤ K_B/|u|^2 ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |iteratedDerivWithin j γ J (R v)| ≤ K_B/|u|^(j+2)) ∧
        |g (R v)| ≤ K_B ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |iteratedDerivWithin j g J (R v)| ≤ K_B/|u|^j) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |iteratedDerivWithin j Φ J (R v)| ≤ K_B/|u|^j) ∧
        |N (R v)| ≤ K_B/|u| ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |iteratedDerivWithin j N J (R v)| ≤ K_B/|u|^(j+1)) := by
  obtain ⟨U,C,hU,_,hC,hBoot⟩ :=
    exteriorRegionEpsilonProposition_bootstrap_prescribedFamily n hn hΛ heta heta1 hC₀
  obtain ⟨UB,K_B,hUB,hKB,hBondi⟩ := exteriorBondiC3_from_printed_size hΛ.le hC
  let κ := kappaLN n (b0c n) Λ
  let CE := max (max C₀ (C₀*(κ/2))) 1
  have hκ : 0 < κ := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hΛabs := abs_pos.mpr hΛ.ne
    dsimp [κ,kappaLN]
    positivity
  have hCE1 : 1 ≤ CE := le_max_right _ _
  have hCE : 0 < CE := one_pos.trans_le hCE1
  let Uκ := min (1/2) ((κ/(4*CE))^(1/(2-b0alpha n)))
  have hUκ : 0 < Uκ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨min U (min UB Uκ),C,K_B,lt_min hU (lt_min hUB hUκ),hC,hKB,?_⟩
  intro a V₀ Ω r φ ha haU hV₀ hV₀small hStanding
  obtain ⟨δ,hδ,hNative⟩ :=
    hBoot a V₀ Ω r φ ha (haU.trans (min_le_left _ _)) hV₀ hV₀small hStanding
  refine ⟨min δ 1,lt_min hδ one_pos,?_⟩
  intro eps he
  have heδ : eps ∈ Ioo 0 δ := ⟨he.1,he.2.trans_le (min_le_left _ _)⟩
  have he1 : eps ∈ Ioc 0 1 := ⟨he.1,he.2.le.trans (min_le_right _ _)⟩
  obtain ⟨K,J,O,G,XL,d,hMax,hJ,hK,hChart,hTrace,hNeg,hO,hOpos,hO0,hORay,
    hab,hbK,hSeam,hLo,hW,hF,hKFull,hX,hDom,hChartDom,Ωw,rOut,φw,hΩ,hr,hφ,hC2,hC3,hRows⟩ := hNative eps heδ
  have hB := hBondi a (uEps eps) _ (b0c n^2) (haU.trans ((min_le_right _ _).trans (min_le_left _ _)))
    hab (uEps_neg he.1) hW (sq_nonneg _) Ωw rOut φw hC3 hRows
  have hSub : regionExt a V₀ ⊆ b0P n a V₀ := fun p hp =>
    ⟨hp.1,hp.2.1,(b0Vchart_neg hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  have hClo : C₀ ≤ CE := (le_max_left _ _).trans (le_max_left _ _)
  have hLapse (p : ℝ × ℝ) (hp : p ∈ regionExt a V₀) :
      CE⁻¹ * |p.1|^(b0c n^2) ≤ Ω p ∧ Ω p ≤ CE * |p.1|^(b0c n^2) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hLo,hHi,_⟩ := hStanding.2.2.2.2.2.2.2.2 p hp
    exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ hC₀ hClo) (by positivity)).trans hLo,
      hHi.trans (mul_le_mul_of_nonneg_right hClo (by positivity))⟩
  have hAsym (p : ℝ × ℝ) (hp : p ∈ regionExt a V₀) :
      |partialV (regionExt a V₀) r p - κ/2*|p.1|^(b0c n^2+2)| ≤
        CE*|p.1|^(b0c n^2+2)*|p.1|^(2-b0alpha n) := by
    obtain ⟨_,_,_,_,_,_,_,_,hAsym,_⟩ := hStanding.2.2.2.2.2.2.2.2 p hp
    rw [abs_of_nonneg (show 0 ≤ κ/2*|p.1|^(b0c n^2+2) by positivity)] at hAsym
    have hC : C₀*(κ/2) ≤ CE := (le_max_right _ _).trans (le_max_left _ _)
    calc
      _ ≤ C₀*(κ/2*|p.1|^(b0c n^2+2)*|p.1|^(2-b0alpha n)) := hAsym
      _ = (C₀*(κ/2))*|p.1|^(b0c n^2+2)*|p.1|^(2-b0alpha n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity))
        (by positivity)
  have hBg := hStanding.1.1
  obtain ⟨hT,hTV,hTwo,hTW,hCommon,hMap,hRight,hUnique⟩ :=
    exteriorCommonRectangle_fullIntegral hn hV₀ he1 hκ hCE
      ⟨hab.le,uEps_neg he.1⟩ hSeam.le (haU.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (hBg.2.2.1.mono hSub) hBg.2.2.2.1 hLapse hAsym hF hChartDom
  exact ⟨K,J,O,G,XL,d,hMax,hJ,hK,hChart,hTrace,hNeg,hO,hOpos,hO0,hORay,
    hab,hbK,hSeam,hLo,hW,hF,hKFull,hX,hDom,hChartDom,hT,hTV,hTwo,hTW,hCommon,hMap,hRight,hUnique,
    Ωw,rOut,φw,hΩ,hr,hφ,hC2,hC3,hRows,hB⟩

end CriticalCollapse.P66ExtA
