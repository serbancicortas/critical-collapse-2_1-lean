module

public import CriticalCollapse.Proofs.P66ExtA.PrescribedC2Pointwise
public import CriticalCollapse.Proofs.RrChainD.FiniteBackground
public import CriticalCollapse.Proofs.P66ExtA.Definition62ExteriorFields

@[expose] public section

namespace CriticalCollapse.P66ExtA

open Set B0 B0x287 B0ChainB DoubleNull Elem Eps290 GammaCe Gcc258 Geom LocRi191 NCData Rrx294 RrChainA BnChainA C3xCont212
open scoped ContDiff

set_option autoImplicit false

/-- Graph nodes P:exterior-region-epsilon-proposition#generalized-aux-bootstrap
and #extra-commutation-c3 (TeX L.2795–2808, P66-BOOTSTRAP §2). Every maximal Definition 6.2
development of the prescribed cone and centre data in the constructed native
chart has the full natural-width exterior, with its C2 and C3 size rows on
the fields of that development, including the radius and mixed-derivative
increment estimates in the reviewed C2 conclusion. -/
theorem exteriorRegionEpsilonProposition_bootstrap_definition62_with_pointwise_rows
    (n : ℕ) (hn : 4 ≤ n) {Λ eta C₀ C_I : ℝ}
    (hΛ : Λ < 0) (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ)))
    (hC₀ : 0 < C₀) :
    ∃ U C CH CP : ℝ, 0 < U ∧ U ≤ 1 ∧ 0 < C ∧ 1 ≤ CH ∧ 0 < CP ∧
    ∀ (a V₀ : ℝ) (Ω r φ : ℝ × ℝ → ℝ),
    a < 0 → |a| ≤ U → 0 < V₀ → V₀ ≤ min 1 (128 * (max (max (max (max C₀ (C₀*(kappaLN n (b0c n) Λ/2))) 1) (4/(kappaLN n (b0c n) Λ))) 1)^2)⁻¹ →
    ((IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ ∧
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
    ∀ (Ωdata rdata φdata : ℝ × ℝ → ℝ)
      (actual : BackwardDevelopment 3 Λ (kM a t (K V₀)) (dataM a t (K V₀)) centerLine center
        Ωdata rdata φdata),
    IsMaximalBackwardDevelopment actual →
    (∀ v ∈ Icc L V₀,
      actual.radius (t,K v) = r (t,v) ∧ actual.scalar (t,K v) = (1-eps)*φ (t,v)) →
    let Ωw := outgoingChartLapse (Icc 0 W) H actual.lapse
    let rOut := outgoingChartField H actual.radius
    let φw := outgoingChartField H actual.scalar
    outgoingChartDomain (Icc a t) (Icc 0 W) H actual.domain = Q ∧
    (∀ w ∈ Icc 0 W,
      let z := Function.invFunOn F (Icc S V₀) w
      (rOut (t,w),Real.log (Ωw (t,w)),φw (t,w)) =
        (r (t,z),-eps*(b0c n^2)*(2-eps)*Real.log |t|+Real.log (Ω (t,z)),(1-eps)*φ (t,z))) ∧
    IsDoubleNullSolution 2 Λ Q Ωw rOut φw ∧
    IsDoubleNullSolution 3 Λ Q Ωw rOut φw ∧
    (let q := b0c n ^ (2 : ℕ);
      ∀ p ∈ Q,
        ((2*CH)⁻¹*|p.1|^(q+1+1) ≤ partialV Q rOut p ∧
          partialV Q rOut p ≤ 2*CH*|p.1|^(q+1+1)) ∧
        ((2*CH)⁻¹*|p.1| ≤ rOut p ∧ rOut p ≤ 2*CH*|p.1|) ∧
        ((2*CH)⁻¹ ≤ -partialU Q rOut p ∧ -partialU Q rOut p ≤ 2*CH) ∧
        (∀ m : ℕ, 1 ≤ m → m ≤ 3 → |((partialV Q)^[m] rOut) p| ≤ CP*|p.1|^((m:ℝ)*(q+1)+1)) ∧
        (∀ i ≤ 1, |((partialV Q)^[i] rOut) p-((partialV Q)^[i] rOut) (p.1,0)| ≤
          CP*p.2*|p.1|^(((i:ℝ)+1)*(q+1)+1)) ∧
        ((2*CH)⁻¹*|p.1|^((q+1)-1) ≤ Ωw p ∧ Ωw p ≤ 2*CH*|p.1|^((q+1)-1)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
          |((partialV Q)^[j] (fun z => Real.log (Ωw z))) p| ≤ CP*|p.1|^((j:ℝ)*(q+1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
          |((partialV Q)^[j] φw) p| ≤ CP*|p.1|^((j:ℝ)*(q+1))) ∧
        |partialU Q φw p| ≤ CP*|p.1|⁻¹ ∧
        (∀ i ≤ 1, |partialU Q ((partialV Q)^[i] φw) p-
          partialU Q ((partialV Q)^[i] φw) (p.1,0)| ≤ CP*p.2*|p.1|^(((i:ℝ)+1)*(q+1)-1)) ∧
        (∀ i ≤ 1, |partialU Q ((partialV Q)^[i] rOut) p-
          partialU Q ((partialV Q)^[i] rOut) (p.1,0)| ≤ CP*p.2*|p.1|^(((i:ℝ)+1)*(q+1)))) ∧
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
        |partialU Q φw p| ≤ C * |p.1| ^ (-1 : ℝ)) := by
  obtain ⟨U,C,CH,CP,hU,hU1,hC,hCH,hCP,hBootstrap⟩ :=
    exterior_bootstrap_pointwise_prescribed_family
      n hn (C_I := C_I) hΛ heta heta1 hC₀
  refine ⟨U,C,CH,CP,hU,hU1,hC,hCH,hCP,?_⟩
  intro a V₀ Ω r φ ha haU hV₀ hSmall hBg
  have hPaper := RrChainD.strip2_finiteBackgroundPaperJets hn hΛ ha hV₀
    hBg.1.1 hBg.1.2
  obtain ⟨δ,hδ,hApply⟩ :=
    hBootstrap a V₀ Ω r φ ha haU hV₀ hSmall ⟨⟨hBg.1.1,hPaper,hBg.1.2⟩,hBg.2⟩
  refine ⟨δ,hδ,?_⟩
  intro eps he t S L center F W Q
  obtain ⟨K,J,O,G,XL,d,hMax,hJ,hPrefix,hK,hTrace,hNeg,hO,hOpos,hO0,hRay,
    hat,htKS,hS,hLo,hW,hF,hKS,hOut,hDom,hExt,Ωw,rOut,φw,hΩ,hr,hφ,hC2,hC3,hPoint,hRows⟩ :=
    hApply eps he
  refine ⟨K,J,O,G,XL,d,hMax,hJ,hPrefix,hK,hTrace,hNeg,hO,hOpos,hO0,hRay,
    hat,htKS,hS,hLo,hW,hF,hKS,hOut,hDom,hExt,?_⟩
  intro Ωdata rdata φdata actual hActual hActualTrace
  have ht := uEps_neg he.1
  have hSt := hS.trans hV₀
  have htTop : t < K V₀ := htKS.trans
    (hKS.strictMonoOn ⟨le_rfl,hSt.le⟩ ⟨hSt.le,le_rfl⟩ hSt)
  have hPos := hBg.2.2.1 (t,V₀)
    (show (t,V₀) ∈ regionExt a V₀ from ⟨hat.le,ht,hV₀.le,le_rfl⟩)
  obtain ⟨hActualDom,hActualΩ,hActualR,hActualφ⟩ :=
    exteriorDefinition62_of_background_slope hΛ hat ht hV₀ hBg.1.1
      (hPos.2.trans_le hPos.1) htTop hK (hJ V₀).1 (hJ V₀).2 d hDom
      (fun v hv => ⟨(hTrace v hv).1,(hTrace v hv).2.2⟩)
      Ωdata rdata φdata actual hActual hActualTrace
  obtain ⟨hActualExt,hEqΩ,hEqR,hEqφ⟩ :=
    exteriorDefinition62_pullback_agreement d actual hActualDom hActualΩ hActualR hActualφ hExt
  have hLapse := hΩ.trans hEqΩ
  have hRadius := hr.trans hEqR
  have hScalar := hφ.trans hEqφ
  refine ⟨hActualExt,?_,
    exteriorSolution_of_fieldIdentification hC2 hLapse hRadius hScalar,
    exteriorSolution_of_fieldIdentification hC3 hLapse hRadius hScalar,?_⟩
  · intro w hw
    have hp : (t,w) ∈ Q := ⟨⟨hat.le,le_rfl⟩,hw⟩
    have hSub : Icc (0 : ℝ) W ⊆ Icc (F S) W := Icc_subset_Icc_left hLo.le
    have hSmooth := hKS.contDiffOn.comp hF.contDiffOn_inv hF.mapsTo_inv
    have hDer := (hSmooth.differentiableOn (by norm_num) w (hSub hw)).hasDerivWithinAt
    have hEqDer : derivWithin (K ∘ Function.invFunOn F (Icc S V₀)) (Icc 0 W) w =
        derivWithin (K ∘ Function.invFunOn F (Icc S V₀)) (Icc (F S) W) w :=
      (hDer.mono hSub).derivWithin (uniqueDiffOn_Icc hW w hw)
    have hWide := hOut w (hSub hw)
    change (outgoingChartField (K ∘ Function.invFunOn F (Icc S V₀)) actual.radius (t,w),
      Real.log (outgoingChartLapse (Icc 0 W) (K ∘ Function.invFunOn F (Icc S V₀)) actual.lapse (t,w)),
      outgoingChartField (K ∘ Function.invFunOn F (Icc S V₀)) actual.scalar (t,w)) = _
    rw [← hEqR hp,← hEqΩ hp,← hEqφ hp]
    unfold outgoingChartLapse
    rw [hEqDer]
    exact hWide
  exact exteriorSize_on_identified_rectangle (β := b0c n^2+1)
    hW.le hLapse hRadius hScalar ⟨hPoint,hRows⟩

end CriticalCollapse.P66ExtA
