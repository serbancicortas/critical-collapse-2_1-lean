module

public import CriticalCollapse.Proofs.P66ExtA.RootFromExteriorComparisons
public import CriticalCollapse.Proofs.P66ExtA.Definition62Identification

@[expose] public section
namespace CriticalCollapse.P66ExtA

open Set B0 B0x287 B0ChainB DoubleNull Elem Eps290 GammaCe Gcc258 Geom LocRi191 NCData Rrx294 RrChainA BnChainA C3xCont212
open scoped ContDiff

set_option autoImplicit false

/-- Graph node P:exterior-region-epsilon-proposition (Proposition 6.6).
Use the original D6 cutoffs of the finite B0 background, and identify
any maximal Definition 6.2 development in the prescribed native chart.
The exterior and equal-radius estimates use the complete EXT-C1 and
EXT-BD2 conclusions on that same family at the fixed D6 width. -/
theorem exteriorRegionEpsilonProposition_definition62_of_exterior_comparisons
    (n : ℕ) (hn : 4 ≤ n) {Λ eta C₀ C_I : ℝ}
    (hΛ : Λ < 0) (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ)))
    (hC₀ : 0 < C₀) :
    ∃ U C K_B : ℝ, 0 < U ∧ 0 < C ∧ 0 < K_B ∧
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
    let κ := kappaLN n (b0c n) Λ
    let CE := max (max C₀ (C₀*(κ/2))) 1
    let κ₁ := min 1 (κ/(2*CE))*(4 : ℝ)^(-(b0c n^2+2))
    let V₆ := V₀
    let T := κ₁*V₀/2
    let VSharp := min T V₆
    let VFlat := VSharp/2
    let r₀ := r (a,VFlat)
    let rIn := fun a' => r (a',VFlat)
    V₆ = V₀ ∧ VSharp = T ∧ VFlat ∈ Ioo 0 V₀ ∧ 0 < r₀ ∧
    (∀ a' ∈ Ico a 0, rIn a' = r (a',VFlat)) ∧
    ∃ δ : ℝ, 0 < δ ∧
    let E := {eps : ℝ // eps ∈ Ioo 0 δ}
    let q := b0c n ^ (2 : ℕ)
    let α := b0alpha n
    let η := eta
    let b := fun e : E => uEps (e : ℝ)
    let S := fun e : E => epsilonVSeam n (b0c n) Λ (e : ℝ)
    let F := fun e : E => tildeV (e : ℝ) q |b e| (fun z => Ω (b e,z)/partialV (b0P n a V₀) r (b e,z))
    let W := fun e : E => F e V₀
    let QE := fun e : E => exteriorRectangle a (b e) (W e)
    let Dbg := b0P n a V₀
    ∃ K J O G : E → ℝ → ℝ, ∃ XL : E → ℝ → ℝ × ℝ × ℝ,
    ∃ dE : ∀ e : E,
      let center := phiCenterLog (cEps (b0c n) (e : ℝ))
      BackwardDevelopment 3 Λ (kM a (b e) (K e V₀)) (dataM a (b e) (K e V₀)) centerLine center
        (fun p => Real.exp (mixedDatum (b e) center (XL e) p).2.1)
        (fun p => (mixedDatum (b e) center (XL e) p).1)
        (fun p => (mixedDatum (b e) center (XL e) p).2.2),
    ∃ ΩE rE φE : E → ℝ × ℝ → ℝ,
    (∀ e : E,
      let eps := (e : ℝ)
      let t := b e
      let S := S e
      let F := F e
      let W := W e
      let Q := QE e
      let L := b0VGamma n t
      let K := K e
      let J := J e
      let O := O e
      let G := G e
      let d := dE e
      let H := K ∘ Function.invFunOn F (Icc S V₀)
    (∀ (Ωdata rdata φdata : ℝ × ℝ → ℝ)
      (actual : BackwardDevelopment 3 Λ (kM a t (K V₀)) (dataM a t (K V₀)) centerLine
        (phiCenterLog (cEps (b0c n) eps)) Ωdata rdata φdata),
      IsMaximalBackwardDevelopment actual →
      (∀ v ∈ Icc L V₀,
        actual.radius (t,K v) = r (t,v) ∧ actual.scalar (t,K v) = (1-eps)*φ (t,v)) →
      actual.domain = d.domain ∧ EqOn actual.lapse d.lapse d.domain ∧
        EqOn actual.radius d.radius d.domain ∧ EqOn actual.scalar d.scalar d.domain) ∧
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
    let Ωw := ΩE e
    let rOut := rE e
    let φw := φE e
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
          |iteratedDerivWithin j N J (R v)| ≤ K_B/|u|^(j+1))) ∧
    ∀ (hExtC1 : ∃ e₁ C_D : ℝ, 0 < e₁ ∧ 0 < C_D ∧
      ∀ e : E, (e : ℝ) < e₁ →
      ∀ loss : ℝ, loss = η ∨ loss = 2*η → ∀ p : ℝ × ℝ, p ∈ exteriorRectangle a (b e) T →
        |rE e p-r p| ≤ C_D*(e : ℝ)*|p.1|^(q+2-loss) ∧
        |partialU (QE e) (rE e) p-partialU Dbg r p| ≤
          C_D*(e : ℝ)*(|p.1|^(2-loss)+p.2*|p.1|^(q+1-loss)) ∧
        |partialU (QE e) (φE e) p-(1-(e : ℝ))*partialU Dbg φ p| ≤ C_D*(e : ℝ)*|p.1|^(1-α-loss) ∧
        |partialV (QE e) (φE e) p-(1-(e : ℝ))*partialV Dbg φ p| ≤ C_D*(e : ℝ)*|p.1|^(q+1-loss))
      (hExtBD2 : ∃ e₂ C_D : ℝ, 0 < e₂ ∧ 0 < C_D ∧
      ∀ e : E, (e : ℝ) < e₂ →
      ∀ loss : ℝ, loss = η ∨ loss = 2*η →
      let Q := QE e
      let Γ := Gt36.bondiGamma Q (ΩE e) (rE e)
      let Γ₀ := Gt36.bondiGamma Dbg Ω r
      let G := Gt36.bondiGammabar Q (rE e)
      let G₀ := Gt36.bondiGammabar Dbg r
      let N := partialU Q (φE e)
      let N₀ := partialU Dbg φ
      ∀ p : ℝ × ℝ, p ∈ exteriorRectangle a (b e) T →
        (∀ i : ℕ, i ≤ 2 →
          |exteriorBondiRadialAt Q (rE e) Γ i p.1 (rE e p)-
            exteriorBondiRadialAt Dbg r Γ₀ i p.1 (r p)| ≤ C_D*(e : ℝ)*|p.1|^(-2-(i : ℝ)-loss)) ∧
        |G p-G₀ p| ≤ C_D*(e : ℝ)*(|p.1|^(2-loss)+p.2*|p.1|^(q+1-loss)) ∧
        (∀ j : ℕ, j ∈ Icc (1 : ℕ) 2 →
          |exteriorBondiRadialAt Q (rE e) G j p.1 (rE e p)-
            exteriorBondiRadialAt Dbg r G₀ j p.1 (r p)| ≤ C_D*(e : ℝ)*|p.1|^(-(j : ℝ)-loss)) ∧
        (∀ j : ℕ, j ∈ Icc (1 : ℕ) 2 →
          |exteriorBondiRadialAt Q (rE e) (φE e) j p.1 (rE e p)-
            (1-(e : ℝ))*exteriorBondiRadialAt Dbg r φ j p.1 (r p)| ≤ C_D*(e : ℝ)*|p.1|^(-(j : ℝ)-loss)) ∧
        |N p-(1-(e : ℝ))*N₀ p| ≤ C_D*(e : ℝ)*|p.1|^(1-α-loss) ∧
        |exteriorBondiRadialAt Q (rE e) N 1 p.1 (rE e p)-
          (1-(e : ℝ))*exteriorBondiRadialAt Dbg r N₀ 1 p.1 (r p)| ≤ C_D*(e : ℝ)*|p.1|^(-2-loss)),
    ∃ e' C_D C_in : ℝ, 0 < e' ∧ e' ≤ δ ∧ 0 < C_D ∧ 0 < C_in ∧
    ∀ e : E, (e : ℝ) < e' →
      (∀ p : ℝ × ℝ, p ∈ exteriorRectangle a (b e) T →
        |rE e p-r p| ≤ C_D*(e : ℝ)*|p.1|^(q+2-2*η) ∧
        |partialU (QE e) (rE e) p-partialU Dbg r p| ≤
          C_D*(e : ℝ)*(|p.1|^(2-2*η)+p.2*|p.1|^(q+1-2*η)) ∧
        |partialU (QE e) (φE e) p-(1-(e : ℝ))*partialU Dbg φ p| ≤ C_D*(e : ℝ)*|p.1|^(1-α-2*η) ∧
        |partialV (QE e) (φE e) p-(1-(e : ℝ))*partialV Dbg φ p| ≤ C_D*(e : ℝ)*|p.1|^(q+1-2*η)) ∧
      (let Q := QE e
      let Γ := Gt36.bondiGamma Q (ΩE e) (rE e)
      let Γ₀ := Gt36.bondiGamma Dbg Ω r
      let G := Gt36.bondiGammabar Q (rE e)
      let G₀ := Gt36.bondiGammabar Dbg r
      let N := partialU Q (φE e)
      let N₀ := partialU Dbg φ
      ∀ p : ℝ × ℝ, p ∈ exteriorRectangle a (b e) T →
        (∀ i : ℕ, i ≤ 2 →
          |exteriorBondiRadialAt Q (rE e) Γ i p.1 (rE e p)-
            exteriorBondiRadialAt Dbg r Γ₀ i p.1 (r p)| ≤ C_D*(e : ℝ)*|p.1|^(-2-(i : ℝ)-2*η)) ∧
        |G p-G₀ p| ≤ C_D*(e : ℝ)*(|p.1|^(2-2*η)+p.2*|p.1|^(q+1-2*η)) ∧
        (∀ j : ℕ, j ∈ Icc (1 : ℕ) 2 →
          |exteriorBondiRadialAt Q (rE e) G j p.1 (rE e p)-
            exteriorBondiRadialAt Dbg r G₀ j p.1 (r p)| ≤ C_D*(e : ℝ)*|p.1|^(-(j : ℝ)-2*η)) ∧
        (∀ j : ℕ, j ∈ Icc (1 : ℕ) 2 →
          |exteriorBondiRadialAt Q (rE e) (φE e) j p.1 (rE e p)-
            (1-(e : ℝ))*exteriorBondiRadialAt Dbg r φ j p.1 (r p)| ≤ C_D*(e : ℝ)*|p.1|^(-(j : ℝ)-2*η)) ∧
        |N p-(1-(e : ℝ))*N₀ p| ≤ C_D*(e : ℝ)*|p.1|^(1-α-2*η) ∧
        |exteriorBondiRadialAt Q (rE e) N 1 p.1 (rE e p)-
          (1-(e : ℝ))*exteriorBondiRadialAt Dbg r N₀ 1 p.1 (r p)| ≤ C_D*(e : ℝ)*|p.1|^(-2-2*η)) ∧
      ((∀ w ∈ Icc 0 T, ∃ v, (a,v) ∈ Dbg ∧ rE e (a,w) = r (a,v)) ∧
      (∀ w v, w ∈ Icc 0 T → (a,v) ∈ Dbg → rE e (a,w) = r (a,v) →
        ∀ i : ℕ, i ≤ 2 →
          |exteriorBondiRadialAt (QE e) (rE e) (φE e) i a (rE e (a,w))-
            exteriorBondiRadialAt Dbg r φ i a (rE e (a,w))| ≤ C_in*(e : ℝ))) := by
  obtain ⟨U,C,CB,hU,hC,hCB,hRoot⟩ :=
    exteriorRegionEpsilonProposition_prescribedFamily_of_exterior_comparisons n hn (C_I := C_I)
      hΛ heta heta1 hC₀
  refine ⟨U,C,CB,hU,hC,hCB,?_⟩
  intro a V₀ Ω r φ ha haU hV₀ hWidth hBg κ CE κ₁ V₆ T VSharp VFlat r₀ rIn
  have hκ : 0 < κ := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hΛabs := abs_pos.mpr hΛ.ne
    dsimp [κ,kappaLN]
    positivity
  have hCE : 0 < CE := zero_lt_one.trans_le (le_max_right _ _)
  have hk : 0 < κ₁ := by dsimp [κ₁]; positivity
  have hk1 : κ₁ ≤ 1 := by
    have hpow : (4 : ℝ)^(-(b0c n^2+2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (by nlinarith [sq_nonneg (b0c n)])
    exact (mul_le_mul (min_le_left _ _) hpow (by positivity) zero_le_one).trans_eq (by ring)
  have hTV : T < V₀ := by
    change κ₁*V₀/2 < V₀
    linarith only [mul_le_of_le_one_left hV₀.le hk1, hV₀]
  have hSharp : VSharp = T := min_eq_left hTV.le
  have hFlat : VFlat ∈ Ioo 0 V₀ := by
    change VSharp/2 ∈ Ioo 0 V₀
    rw [hSharp]
    exact ⟨by positivity,by linarith only [hTV,hV₀]⟩
  have hr0 : 0 < r₀ := by
    have hh := hBg.2.2.2.1.2 (a,VFlat) ⟨le_rfl,ha,hFlat.1.le,hFlat.2.le⟩
    exact hh.2.2.trans_le (hh.2.1.trans hh.1)
  refine ⟨rfl,hSharp,hFlat,hr0,fun _ _ => rfl,?_⟩
  obtain ⟨δ,hδ,K,J,O,G,XL,dE,ΩE,rE,φE,hRows,hCompare⟩ :=
    hRoot a V₀ Ω r φ ha haU hV₀ hWidth hBg
  refine ⟨δ,hδ,K,J,O,G,XL,dE,ΩE,rE,φE,?_,hCompare⟩
  intro e
  refine ⟨?_,hRows e⟩
  intro Ωdata rdata φdata actual hMax hTraceActual
  obtain ⟨_,hJ,_,hK,hTrace,_,_,_,_,_,hab,hbK,hS,_,_,_,hKS,_,hDom,_⟩ := hRows e
  let b := uEps (e : ℝ)
  let L := b0VGamma n b
  let S := epsilonVSeam n (b0c n) Λ (e : ℝ)
  have hb := uEps_neg e.property.1
  have hL : L < V₀ := (b0Vchart_neg hb).trans hV₀
  have hbTop : b < K e V₀ := hbK.trans
    (hKS.strictMonoOn ⟨le_rfl,(hS.trans hV₀).le⟩ ⟨(hS.trans hV₀).le,le_rfl⟩ (hS.trans hV₀))
  have hCone (v : ℝ) (hv : v ∈ Icc L V₀) : (b,v) ∈ b0P n a V₀ :=
    ⟨hab.le,hb,hv.1,hv.2⟩
  have hTop := hCone V₀ (right_mem_Icc.mpr hL.le)
  have hTraceR := GammaCe.trace_hasDerivWithinAt hCone
    (hBg.1.1.2.2.2.1.differentiableOn (by norm_num) (b,V₀) hTop)
  have hP : (b,V₀) ∈ regionExt a V₀ := ⟨hab.le,hb,hV₀.le,le_rfl⟩
  have hSub : regionExt a V₀ ⊆ b0P n a V₀ := fun p hp =>
    ⟨hp.1,hp.2.1,(b0Vchart_neg hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  have hSlope : 0 < partialV (b0P n a V₀) r (b,V₀) := by
    rw [← Model2.partialV_subset hSub (CovRootA.uniqueDiffOn_regionExt hV₀) hP
      (hBg.1.1.2.2.2.1.differentiableOn (by norm_num) (b,V₀) hTop)]
    exact (hBg.2.2.1 _ hP).2.trans_le (hBg.2.2.1 _ hP).1
  exact exteriorDefinition62_identification_in_prescribedChart hΛ hL hbTop hK
    (hJ V₀).1 (hJ V₀).2 hTraceR hSlope (dE e) hDom
    (fun v hv => ⟨(hTrace v hv).1,(hTrace v hv).2.2⟩)
    Ωdata rdata φdata actual hMax hTraceActual

end CriticalCollapse.P66ExtA
