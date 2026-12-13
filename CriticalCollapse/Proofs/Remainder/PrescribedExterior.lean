module

public import CriticalCollapse.Proofs.P66ExtA.StandingBootstrapFromTrace
public import CriticalCollapse.Proofs.P66ExtA.PrescribedNormalizedFamily
public import CriticalCollapse.Proofs.P66ExtA.IdentifiedRectangleSize

@[expose] public section

namespace CriticalCollapse.P66ExtA
open Set B0 B0x287 B0ChainB DoubleNull Elem Eps290 GammaCe Gcc258 Geom LocRi191 NCData Rrx294 RrChainA BnChainA C3xCont212
open scoped ContDiff

set_option autoImplicit false

/-- Graph nodes #generalized-aux-bootstrap and #extra-commutation-c3
(Proposition 6.6 L.2795–2808). Apply the landed exterior continuation to
the prescribed strip and identify the entire full-width rectangle with
the prescribed native mixed development. -/
theorem exteriorRegionEpsilonProposition_bootstrap_on_prescribed_source
    (n : ℕ) (hn : 4 ≤ n) {Λ eta Adata C₀ C_I : ℝ}
    (hΛ : Λ < 0) (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ)))
    (hAdata : 0 < Adata) (hC₀ : 0 < C₀) :
    ∃ U C : ℝ, 0 < U ∧ U ≤ 1 ∧ 0 < C ∧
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
    HasCurveCData (b0c n) Λ a (CriticalCollapse.regionI (b0c n) Λ a) Adata (paperLapse n Ω) (r ∘ toUV n) (φ ∘ toUV n) →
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
    (∀ V, HasDerivAt K (J V) V ∧ 0 < J V) ∧
    EqOn K (GammaCe.inverseOutgoingChart n) (Icc L (b0VC n Λ t)) ∧
    IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc L V₀)) (Icc L V₀) (Icc t (K V₀)) ∧
    (∀ V ∈ Icc L V₀,
      d.radius (t,K V) = r (t,V) ∧ d.lapse (t,K V)*J V = G V ∧
      d.scalar (t,K V) = (1-eps)*φ (t,V)) ∧
    (∀ V ∈ Ico L 0,
      G V = 2*(n:ℝ)*|V|^((2*n-1:ℕ):ℝ)*O (GammaCe.inverseOutgoingChart n V)) ∧
    ContDiffOn ℝ ∞ O (Ico t 0) ∧ (∀ x ∈ Ico t 0, 0 < O x) ∧ O t = 1 ∧
    (∀ x ∈ Ico t 0, HasDerivWithinAt (fun s => Real.log (O s))
      (interiorLapseCoefficient t eps (fun s => r (t,b0Vchart n s))
        (fun s => φ (t,b0Vchart n s)) x) (Ico t 0) x) ∧
    0 < W ∧ d.domain = kM a t (K V₀) ∧
    outgoingChartDomain (Icc a t) (Icc 0 W) H d.domain = Q ∧
    let Ωw : ℝ × ℝ → ℝ := outgoingChartLapse (Icc 0 W) H d.lapse
    let rw : ℝ × ℝ → ℝ := outgoingChartField H d.radius
    let φw : ℝ × ℝ → ℝ := outgoingChartField H d.scalar
    IsDoubleNullSolution 2 Λ Q Ωw rw φw ∧
    IsDoubleNullSolution 3 Λ Q Ωw rw φw ∧
      (∀ p ∈ Q,
        |rw p + p.1/2| ≤ C * |p.1| ^ ((b0c n ^ (2 : ℕ))+2) ∧
        |partialU Q rw p + 1/2| ≤ C * |p.1| ^ ((b0c n ^ (2 : ℕ))+1) ∧
        C⁻¹ * |p.1| ^ ((b0c n ^ (2 : ℕ))+2) ≤ partialV Q rw p ∧
        partialV Q rw p ≤ C * |p.1| ^ ((b0c n ^ (2 : ℕ))+2) ∧
        (∀ i ≤ 4, |((partialV Q)^[i] rw) p| ≤
          C * |p.1| ^ ((i : ℝ)*((b0c n ^ (2 : ℕ))+1)+1)) ∧
        C⁻¹ * |p.1| ^ (b0c n ^ (2 : ℕ)) ≤ Ωw p ∧ Ωw p ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ)) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |((partialV Q)^[j] (fun p => Real.log (Ωw p))) p| ≤
            C * |p.1| ^ ((j : ℝ)*((b0c n ^ (2 : ℕ))+1))) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |((partialV Q)^[j] φw) p| ≤
            C * |p.1| ^ ((j : ℝ)*((b0c n ^ (2 : ℕ))+1))) ∧
        |partialU Q φw p| ≤ C * |p.1| ^ (-1 : ℝ)) := by
  let c := b0c n
  let q : ℝ := c^2
  let κ := kappaLN n c Λ
  let CE := max (max C₀ (C₀*(κ/2))) 1
  let A := max (max CE (4/κ)) 1
  let κJ : ℝ := 128*A^2
  have hκ : 0 < κ := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hΛabs : 0 < |Λ| := abs_pos.mpr hΛ.ne
    dsimp [κ]
    unfold kappaLN
    positivity
  have hq : 0 ≤ q := sq_nonneg _
  obtain ⟨US,hUS,_,epsB,hEpsB,hEpsB16,CG,hCG,_,_,_,_,A₀,hA₀,K_W,hKW,hFamily⟩ :=
    exteriorStrip_prescribedFullChart hn hΛ heta heta1 Adata hAdata
  obtain ⟨UB,C,hUB,hUB1,hC,hBootstrap⟩ :=
    exteriorRegionEpsilonProposition_bootstrap_from_matched_trace
      (κ := κ) (C₀ := C₀) (C_I := C_I) (q := q) (δ₁ := 1/4) (δ₂ := 1/2)
      n hn rfl hΛ hκ hC₀ hCG hA₀.le (zero_le_one.trans hKW)
      (by norm_num) (by norm_num) (by linarith)
  let U := min US (min (1/2) UB)
  refine ⟨U,C,lt_min hUS (lt_min (by norm_num) hUB),
    ((min_le_right _ _).trans (min_le_right _ _)).trans hUB1,hC,?_⟩
  intro a V₀ Ω r φ ha haU hV₀ hV₀small hStanding hCurve
  let e := min epsB (eps1 a)
  have hau1 : -1 < a := by
    have ht := haU.trans ((min_le_right US _).trans (min_le_left (1/2) UB))
    rw [abs_of_neg ha] at ht
    linarith only [ht]
  have hhalf : |a| ≤ 1/2 := haU.trans ((min_le_right US _).trans (min_le_left _ _))
  have hLog : 0 < Real.logb 2 (1/|a|) := by
    apply Real.logb_pos (by norm_num)
    rw [lt_div_iff₀ (abs_pos.mpr ha.ne)]
    linarith
  have hepos : 0 < e := lt_min hEpsB (one_div_pos.mpr hLog)
  have he1 : e ≤ 1 := (min_le_left _ _).trans (hEpsB16.trans (by norm_num))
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
  have stripFields (eps : ℝ) (he : eps ∈ Ioo 0 e) :
      Ωs eps = outgoingChartLapse (Icc (lo eps) (W eps)) (χ eps he) (d eps he).lapse ∧
      rs eps = outgoingChartField (χ eps he) (d eps he).radius ∧
      φs eps = outgoingChartField (χ eps he) (d eps he).scalar := by
    exact ⟨dite_eq_left he,dite_eq_left he,dite_eq_left he⟩
  let rBelow : ℝ → ℝ → ℝ := fun eps =>
    if he : eps ∈ Ioo 0 e then fun s => (d eps he).radius (s,v eps) else fun _ => 0
  have carrier (eps : ℝ) (he : eps ∈ Ioo 0 e) :=
    (h eps he).2.2.2.2.2.2.2.2.2.2.2
  choose I E hCarrier using carrier
  have hStrip (eps : ℝ) (he : eps ∈ Ioo 0 e) := (hCarrier eps he).2.2.2.2
  obtain ⟨e₁,he₁,hRect⟩ := hBootstrap a V₀ e Ω r φ Ωs rs φs rBelow
    ha (haU.trans ((min_le_right US _).trans (min_le_right _ _)))
    hV₀ (hV₀small.trans (min_le_right _ _)) ⟨hepos,he1⟩ hStanding
    (fun eps he => by
      obtain ⟨hu,_,_,hl,_,hl1,hlK,_⟩ := hStrip eps he
      exact ⟨hu,hl,hl1,hlK⟩)
    (fun eps he u hu => by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hLower,_⟩ := hStrip eps he
      simpa only [rs,rBelow,χ,V,F,b,q,c,S,lo,W,v,dite_eq_left he,
        tildeV,epsilonVSeam,epsilonSeam,b0Vchart,Gt36.bondiGamma] using hLower u hu)
    (fun eps he z hz => by
      obtain ⟨_,_,_,hl,hW,_,_,_,_,_,_,_,hOut,_⟩ := hStrip eps he
      obtain ⟨eΩ,er,eφ⟩ := stripFields eps he
      rw [eΩ,er,eφ]
      have hw : z ∈ Icc (lo eps) (W eps) := ⟨hz.1,hz.2.trans hW.le⟩
      exact hOut z hw)
    (fun eps he => by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,hs,_,_,⟨hP,hL,hR,hRows⟩,_,_⟩ := hStrip eps he
      obtain ⟨eΩ,er,eφ⟩ := stripFields eps he
      rw [eΩ,er,eφ]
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
  refine ⟨e₁,he₁.1,?_⟩
  intro eps he
  dsimp only
  have heB : eps ∈ Ioo 0 e := ⟨he.1,he.2.trans_le he₁.2⟩
  let Q := exteriorRectangle a (b eps) (W eps)
  let X := fun z => (r (b eps,V eps z),
    -eps*q*(2-eps)*Real.log |b eps|+Real.log (Ω (b eps,V eps z)),(1-eps)*φ (b eps,V eps z))
  have hRectAt (Ω' r' φ' : ℝ × ℝ → ℝ)
      (hΩ' : Ωs eps = Ω') (hr' : rs eps = r') (hφ' : φs eps = φ') :
      let XB := fun u => (r' (u,0),Real.log (Ω' (u,0)),φ' (u,0))
      let datum := rectangleDatum (b eps) XB X
      ∃ dR : BackwardDevelopment 2 Λ Q (dataR a (b eps) 0 (W eps)) ∅ (fun _ => 0)
        (fun p => Real.exp (datum p).2.1) (fun p => (datum p).1) (fun p => (datum p).2.2),
        dR.domain = Q ∧ IsMaximalBackwardDevelopment dR ∧
        IsDoubleNullSolution 2 Λ Q dR.lapse dR.radius dR.scalar ∧
        IsDoubleNullSolution 3 Λ Q dR.lapse dR.radius dR.scalar ∧
        ∀ p ∈ Q,
          |dR.radius p+p.1/2| ≤ C*|p.1|^(q+2) ∧
          |partialU Q dR.radius p+1/2| ≤ C*|p.1|^(q+1) ∧
          C⁻¹*|p.1|^(q+2) ≤ partialV Q dR.radius p ∧
          partialV Q dR.radius p ≤ C*|p.1|^(q+2) ∧
          (∀ i : ℕ, i ≤ 4 → |((partialV Q)^[i] dR.radius) p| ≤ C*|p.1|^((i:ℝ)*(q+1)+1)) ∧
          C⁻¹*|p.1|^q ≤ dR.lapse p ∧ dR.lapse p ≤ C*|p.1|^q ∧
          (∀ j ∈ Icc (1:ℕ) 3, |((partialV Q)^[j] (fun x => Real.log (dR.lapse x))) p| ≤
            C*|p.1|^((j:ℝ)*(q+1))) ∧
          (∀ j ∈ Icc (1:ℕ) 3, |((partialV Q)^[j] dR.scalar) p| ≤ C*|p.1|^((j:ℝ)*(q+1))) ∧
          |partialU Q dR.scalar p| ≤ C*|p.1|^(-1:ℝ) := by
    subst Ω'
    subst r'
    subst φ'
    exact hRect eps he
  obtain ⟨eΩ,er,eφ⟩ := stripFields eps heB
  obtain ⟨dR,hDomain,_,hC2,hC3,hRows⟩ := hRectAt _ _ _ eΩ er eφ
  obtain ⟨hMax,hJ,hK,hChart,hData,hTrace,hNeg,hO,hOpos,hO0,hORay,_⟩ := h eps heB
  obtain ⟨hu,hbK,hS,hlo,hW,_,_,hF,hKFull,hCover,_,_,hOut,_⟩ := hStrip eps heB
  have hX (z : ℝ) (hz : z ∈ Icc 0 (W eps)) :=
    (hOut z (show z ∈ Icc (lo eps) (W eps) from ⟨hlo.le.trans hz.1,hz.2⟩)).symm
  have glue := exteriorStrip_glue_normalized_rectangle hu hW hlo hV₀ hΛ hF rfl rfl hS hbK hKFull
      (d eps heB) hMax hCover (X := X) hX
  obtain ⟨hNative,hChartDomain,hEq⟩ := glue dR hDomain hC3
  have hΩ : EqOn dR.lapse (outgoingChartLapse (Icc 0 (W eps)) (χ eps heB) (d eps heB).lapse)
      (exteriorRectangle a (b eps) (W eps)) := fun p hp => (hEq p hp).1
  have hr : EqOn dR.radius (outgoingChartField (χ eps heB) (d eps heB).radius)
      (exteriorRectangle a (b eps) (W eps)) := fun p hp => (hEq p hp).2.1
  have hφ : EqOn dR.scalar (outgoingChartField (χ eps heB) (d eps heB).scalar)
      (exteriorRectangle a (b eps) (W eps)) := fun p hp => (hEq p hp).2.2
  refine ⟨K eps heB,J eps heB,O eps heB,G eps heB,XL eps heB,d eps heB,hMax,hJ,hK,hChart,
    hTrace,hNeg,hO,hOpos,hO0,hORay,hW,hNative,hChartDomain,
    exteriorSolution_of_fieldIdentification hC2 hΩ hr hφ,
    exteriorSolution_of_fieldIdentification hC3 hΩ hr hφ,?_⟩
  intro p hp
  obtain ⟨hRad,hDu,hVLo,hVHi,hRadJ,hLLo,hLHi,hLJ,hPJ,hPu⟩ := hRows p hp
  have jets {f g : ℝ × ℝ → ℝ} (eq : EqOn f g (exteriorRectangle a (b eps) (W eps))) (j : ℕ) :
      EqOn ((partialV (exteriorRectangle a (b eps) (W eps)))^[j] f)
        ((partialV (exteriorRectangle a (b eps) (W eps)))^[j] g)
        (exteriorRectangle a (b eps) (W eps)) := by
    induction j with
    | zero => exact eq
    | succ j ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact fun _ h => partialV_congr ih h
  exact ⟨hr hp ▸ hRad,partialU_congr hr hp ▸ hDu,partialV_congr hr hp ▸ hVLo,
    partialV_congr hr hp ▸ hVHi,fun i hi => jets hr i hp ▸ hRadJ i hi,
    hΩ hp ▸ hLLo,hΩ hp ▸ hLHi,
    fun j hj => jets (fun _ h => congrArg Real.log (hΩ h)) j hp ▸ hLJ j hj,
    fun j hj => jets hφ j hp ▸ hPJ j hj,partialU_congr hφ hp ▸ hPu⟩

end CriticalCollapse.P66ExtA
