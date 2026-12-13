module

public import CriticalCollapse.Proofs.RrChainD.FiniteBackground
public import CriticalCollapse.Proofs.P66ExtA.PrescribedExteriorBondi
public import CriticalCollapse.Proofs.P66ExtA.SourceFamilyRoot
public import CriticalCollapse.Proofs.P66ExtA.IncomingComparisonEstimate

@[expose] public section
namespace CriticalCollapse.P66ExtA

open Set B0 B0x287 B0ChainB DoubleNull Elem Eps290 GammaCe Gcc258 Geom LocRi191 NCData Rrx294 RrChainA BnChainA C3xCont212
open scoped ContDiff

set_option autoImplicit false

/-- Graph node P:exterior-region-epsilon-proposition (Proposition 6.6).
The prescribed finite-background family and the complete exterior
comparisons give the incoming orders zero through two. The scalar value
is transported from the prescribed outgoing corner, and the radial jets
are compared on the full background incoming slice. -/
theorem exteriorRegionEpsilonProposition_prescribedFamily_of_exterior_comparisons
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
    let T := min 1 (κ/(2*CE))*(4 : ℝ)^(-(b0c n^2+2))*V₀/2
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
  obtain ⟨U,C,CB,hU,hC,hCB,hBoot⟩ :=
    exteriorRegionEpsilonProposition_bondiC3_prescribedFamily n hn hΛ heta heta1 hC₀
  let radiusCut := min 1 (1/(4*C))
  have hCut : 0 < radiusCut := lt_min one_pos (by positivity)
  refine ⟨min U radiusCut,C,CB,lt_min hU hCut,hC,hCB,?_⟩
  intro a V₀ Ω r φ ha haU hV₀ hSmall hBg
  have hPaper := RrChainD.strip2_finiteBackgroundPaperJets hn hΛ ha hV₀
    hBg.1.1 hBg.1.2
  dsimp only
  obtain ⟨δ,hδ,hNative⟩ := hBoot a V₀ Ω r φ ha (haU.trans (min_le_left _ _)) hV₀ hSmall
    ⟨⟨hBg.1.1,hPaper,hBg.1.2⟩,hBg.2⟩
  let E := {eps : ℝ // eps ∈ Ioo 0 δ}
  have H (e : E) := hNative e.val e.property
  classical
  choose K J O G XL d h using H
  have witnesses (e : E) := (h e).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  choose ΩE rE φE rows using witnesses
  refine ⟨δ,hδ,K,J,O,G,XL,d,ΩE,rE,φE,?_,?_⟩
  · intro e
    obtain ⟨hMax,hJ,hK,hChart,hTrace,hNeg,hO,hOpos,hO0,hORay,hab,hbK,hS,hLo,hW,hF,hKF,hX,
      hDom,hChartDom,hT,hTV,hTwo,hTW,hCommon,hMap,hRight,hUnique,_⟩ := h e
    obtain ⟨hΩ,hr,hφ,hC2,hC3,hRows,hB⟩ := rows e
    exact ⟨hMax,hJ,hK,hChart,hTrace,hNeg,hO,hOpos,hO0,hORay,hab,hbK,hS,hLo,hW,hF,hKF,hX,
      hDom,hChartDom,hT,hTV,hTwo,hTW,hCommon,hMap,hRight,hUnique,hΩ,hr,hφ,hC2,hC3,hRows,hB⟩
  · intro hExtC1 hExtBD2
    obtain ⟨e₁,C₁,he₁,hC₁,hFirst⟩ := hExtC1
    obtain ⟨e₂,C₂,he₂,hC₂,hBondi⟩ := hExtBD2
    let q := b0c n ^ (2 : ℕ)
    let κ := kappaLN n (b0c n) Λ
    let CE := max (max C₀ (C₀*(κ/2))) 1
    let T := min 1 (κ/(2*CE))*(4 : ℝ)^(-(q+2))*V₀/2
    let R : ℝ → ℝ := fun v => r (a,v)
    let g := b0VGamma n a
    have hg : g < 0 := b0Vchart_neg ha
    have hMap : MapsTo (fun v : ℝ => (a,v)) (Icc g V₀) (b0P n a V₀) :=
      fun _ hv => ⟨le_rfl,ha,hv.1,hv.2⟩
    have hRcont : ContinuousOn R (Icc g V₀) :=
      hBg.1.1.2.2.2.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hMap
    have hRzero : R g = 0 := (hBg.1.2 a ⟨le_rfl,ha⟩).1
    have hT : 0 < T := by
      have hκ : 0 < κ := by
        have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
        dsimp [κ,kappaLN]
        positivity
      exact div_pos (mul_pos (mul_pos (lt_min one_pos (by positivity))
        (Real.rpow_pos_of_pos (by norm_num) _)) hV₀) two_pos
    have hTtop : T < V₀ := by
      have hPow : (4 : ℝ)^(-(q+2)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by dsimp [q]; nlinarith [sq_nonneg (b0c n)])
      have hProduct : min 1 (κ/(2*CE))*(4:ℝ)^(-(q+2)) ≤ 1 :=
        (mul_le_mul (min_le_left _ _) hPow (by positivity) zero_le_one).trans_eq (by ring)
      change min 1 (κ/(2*CE))*(4:ℝ)^(-(q+2))*V₀/2 < V₀
      nlinarith only [mul_le_of_le_one_left hV₀.le hProduct,hV₀]
    have hExtMap : MapsTo (fun v : ℝ => (a,v)) (Icc 0 V₀) (regionExt a V₀) :=
      fun _ hv => ⟨le_rfl,ha,hv.1,hv.2⟩
    have hSub : regionExt a V₀ ⊆ b0P n a V₀ :=
      fun _ hp => ⟨hp.1,hp.2.1,(b0Vchart_neg hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
    have hJet := sourceSlice_partialV_jets (CovRootA.uniqueDiffOn_regionExt hV₀)
      (uniqueDiffOn_Icc hV₀) hExtMap (hBg.1.1.2.2.2.1.mono hSub) 1 (by norm_num)
    have hMono : StrictMonoOn R (Icc 0 V₀) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 V₀)
        (hRcont.mono (Icc_subset_Icc hg.le le_rfl))
      intro v hv
      rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hv)]
      have hj := hJet v (interior_subset hv)
      simp only [iteratedDerivWithin_one,Function.iterate_one] at hj
      change 0 < derivWithin (fun x => r (a,x)) (Icc 0 V₀) v
      rw [hj]
      obtain ⟨hSlope,hPositive⟩ := hBg.2.2.1 (a,v) (hExtMap (interior_subset hv))
      exact hPositive.trans_le hSlope
    have hGap : 0 < R V₀-R T := sub_pos.mpr
      (hMono ⟨hT.le,hTtop.le⟩ ⟨hV₀.le,le_rfl⟩ hTtop)
    let B := C₁*|a|^(q+2-eta)
    have hB : 0 < B := mul_pos hC₁ (Real.rpow_pos_of_pos (abs_pos.mpr ha.ne) _)
    let e₄ := (R V₀-R T)/B
    have he₄ : 0 < e₄ := div_pos hGap hB
    let D := b0P n a V₀
    have hSlice : BondiConv2.fixedUSlice D a = Icc g V₀ := by
      ext v
      change (a ≤ a ∧ a < 0 ∧ g ≤ v ∧ v ≤ V₀) ↔ (g ≤ v ∧ v ≤ V₀)
      simp [ha]
    have hTopSlope : 0 < partialV D r (a,V₀) := by
      have hp := hExtMap (right_mem_Icc.mpr hV₀.le)
      have hs := (hBg.2.2.1 (a,V₀) hp).2.trans_le (hBg.2.2.1 (a,V₀) hp).1
      rw [Model2.partialV_subset hSub (CovRootA.uniqueDiffOn_regionExt hV₀) hp
        (hBg.1.1.2.2.2.1.differentiableOn (by norm_num) _ (hSub hp))] at hs
      exact hs
    have hBgSlope := exteriorIncomingSlope_of_terminal (hg.le.trans hV₀.le) hBg.1.1 hMap
      (fun v hv => by
        rcases hv.1.eq_or_lt with he | hlt
        · simpa [← he] using hRzero.ge
        · apply (hBg.2.2.2.1.1 (a,v) ⟨hMap hv,?_⟩).le
          intro hm
          exact hlt.ne hm.2.2.symm) hTopSlope
    obtain ⟨hRlt,hRimage,hf,hTrace⟩ :=
      exteriorIncomingScalar_radialProfile (hg.trans hV₀) hBg.1.1 hSlice hBgSlope
    obtain ⟨M,hM,hShift⟩ := exteriorIncoming_equalRadius hRlt hf
    let β := 2-b0alpha n-eta
    have hβ : 0 < β := by
      have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
      have hnP : (0 : ℝ) < n := by positivity
      have heq : 1/(4*(n : ℝ)) = (n : ℝ)/(4*(n : ℝ)^2) := by field_simp
      have hlt : (n : ℝ)/(4*(n : ℝ)^2) < (6*(n : ℝ)-1)/(4*(n : ℝ)^2) :=
        div_lt_div_of_pos_right (by linarith) (by positivity)
      dsimp [β]
      rw [(b0Par_two_sub_alpha n hn).1]
      exact sub_pos.mpr (heta1.trans_lt (heq ▸ hlt))
    let A₀ := (C₁/β)*|a|^β + C₁*|a|^(q+1-eta)*T
    let A₂ := C₂ * max (|a|^(-1-eta)) (|a|^(-2-eta))
    let A := max A₀ A₂
    let C_in := A+M*B+M
    have hA : 0 ≤ A := le_trans (by positivity : 0 ≤ A₀) (le_max_left _ _)
    have hCin : 0 < C_in := by dsimp [C_in]; positivity
    let e' := min (min δ 1) (min e₁ (min e₂ e₄))
    let C_D := max C₁ C₂
    have hCD : 0 < C_D := hC₁.trans_le (le_max_left _ _)
    refine ⟨e',C_D,C_in,lt_min (lt_min hδ one_pos) (lt_min he₁ (lt_min he₂ he₄)),
      (min_le_left _ _).trans (min_le_left _ _),hCD,hCin,?_⟩
    intro e he
    have heOne : (e : ℝ) ≤ 1 := he.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have heFirst := he.trans_le ((min_le_right _ _).trans (min_le_left e₁ _))
    have heBondi := he.trans_le ((min_le_right _ _).trans ((min_le_right e₁ _).trans (min_le_left e₂ _)))
    have heMargin := he.trans_le ((min_le_right _ _).trans
      ((min_le_right e₁ _).trans (min_le_right e₂ e₄)))
    have hepos := e.property.1
    have hb := uEps_neg hepos
    have haCut := haU.trans (min_le_right U radiusCut)
    have haAbs1 : |a| ≤ 1 := haCut.trans (min_le_left _ _)
    have ha1 : -1 ≤ a := neg_le_of_abs_le haAbs1
    have scale (p : ℝ × ℝ) (hp : -1 ≤ p.1) (hp0 : p.1 < 0) (s : ℝ) {CB : ℝ}
        (hCB : 0 ≤ CB) (hCD' : CB ≤ C_D) :
        CB*(e : ℝ)*|p.1|^(s-eta) ≤ C_D*(e : ℝ)*|p.1|^(s-2*eta) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hCD' hepos.le)
        (loss_weaken hp0 hp heta.le) (by positivity) (by positivity)
    have hRange (w : ℝ) (hw : w ∈ Icc 0 T) : rE e (a,w) ∈ Icc (R g) (R V₀) := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,hab,_,_,_,_,_,_,_,_,_,_,_,_,hTW,_,_,_,_,_⟩ := h e
      obtain ⟨_,_,_,_,_,hSize,_⟩ := rows e
      have hp := show (a,w) ∈ exteriorRectangle a (uEps (e : ℝ))
          (tildeV (e : ℝ) q |uEps (e : ℝ)|
            (fun z => Ω (uEps (e : ℝ),z)/partialV (b0P n a V₀) r (uEps (e : ℝ),z)) V₀) from
        ⟨⟨le_rfl,hab.le⟩,hw.1,hw.2.trans hTW.le⟩
      have hLower : -(C*|a|^(q+2)) ≤ rE e (a,w)+a/2 :=
        (abs_le.mp (hSize (a,w) hp).1).1
      have hPower : |a|^(q+2) ≤ |a|^(2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr ha.ne) haAbs1
          (by dsimp [q]; nlinarith [sq_nonneg (b0c n)])
      have hCoeff : C*|a| ≤ 1/4 := by
        have hSmallA := haCut.trans (min_le_right 1 (1/(4*C)))
        have hh := (le_div_iff₀ (show 0 < 4*C by positivity)).1 hSmallA
        nlinarith only [hh]
      have hWeighted : C * |a| ^ (q+2) ≤ |a|/4 := by
        calc
          _ ≤ C*|a|^(2 : ℝ) := mul_le_mul_of_nonneg_left hPower hC.le
          _ = (C*|a|)*|a| := by rw [Real.rpow_two]; ring
          _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hCoeff (abs_nonneg a)]
      have hNonneg : 0 ≤ rE e (a,w) := by
        linarith only [hWeighted,hLower,abs_of_neg ha,ha]
      have hPair : (a,w) ∈ exteriorRectangle a (uEps (e : ℝ)) T :=
        ⟨⟨le_rfl,hab.le⟩,hw⟩
      have hMon := hMono.monotoneOn ⟨hw.1,hw.2.trans hTtop.le⟩ ⟨hT.le,hTtop.le⟩ hw.2
      have hErr : rE e (a,w)-R w ≤ C₁*(e : ℝ)*|a|^(q+2-eta) :=
        (abs_le.mp (hFirst e heFirst eta (Or.inl rfl) (a,w) hPair).1).2
      have hProd : C₁*(e : ℝ)*|a|^(q+2-eta) < R V₀-R T := by
        calc
          _ = (e : ℝ)*B := by dsimp only [B]; ring
          _ < _ := (lt_div_iff₀ hB).1 heMargin
      have hUpper : rE e (a,w) ≤ R V₀ := by linarith only [hMon,hErr,hProd]
      have hRange : rE e (a,w) ∈ Icc (R g) (R V₀) := by
        rw [hRzero]
        exact ⟨hNonneg,hUpper⟩
      exact hRange
    let S := fun e : E => epsilonVSeam n (b0c n) Λ (e : ℝ)
    let F := fun e : E => tildeV (e : ℝ) q |uEps (e : ℝ)|
      (fun z => Ω (uEps (e : ℝ),z)/partialV D r (uEps (e : ℝ),z))
    let QE := fun e : E => exteriorRectangle a (uEps (e : ℝ)) (F e V₀)
    have hIncoming (w : ℝ) (hw : w ∈ Icc 0 T) : ∀ i : ℕ, i ≤ 2 →
        |exteriorBondiRadialAt (QE e) (rE e) (φE e) i a (rE e (a,w)) -
          exteriorBondiRadialAt D r φ i a (rE e (a,w))| ≤ C_in*(e : ℝ) := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,hab,_,hS,hLo,hW,hF,_,hData,_,_,_,_,_,hTW,hCommon,_,_,_,_⟩ := h e
      obtain ⟨_,_,hφNative,_,hSol,hSize,_⟩ := rows e
      let Q := QE e
      let t := uEps (e : ℝ)
      let W := (F e) V₀
      let RE := fun v => rE e (a,v)
      have hEPos (v : ℝ) (hv : v ∈ Icc 0 W) : 0 < partialV Q (rE e) (a,v) :=
        (mul_pos (inv_pos.mpr hC) (Real.rpow_pos_of_pos (abs_pos.mpr ha.ne) _)).trans_le
          (hSize (a,v) ⟨⟨le_rfl,hab.le⟩,hv⟩).2.2.1
      have hESlice : BondiConv2.fixedUSlice Q a = Icc 0 W := by
        ext v
        change (a ≤ a ∧ a ≤ t) ∧ (0 ≤ v ∧ v ≤ W) ↔ 0 ≤ v ∧ v ≤ W
        simp [show a ≤ t from hab.le]
      obtain ⟨_,_,_,hETrace⟩ := exteriorIncomingScalar_radialProfile hW hSol hESlice hEPos
      have hZero : F e 0 = 0 := by simp [F,tildeV]
      have hInvZero : Function.invFunOn (F e) (Icc (S e) V₀) 0 = 0 := by
        calc
          _ = Function.invFunOn (F e) (Icc (S e) V₀) (F e 0) := congrArg _ hZero.symm
          _ = 0 := hF.leftInvOn ⟨hS.le,hV₀.le⟩
      have hCorner : φE e (t,0) = (1-(e : ℝ))*φ (t,0) := by
        have hx := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) (hData 0 ⟨hLo.le,hW.le⟩)
        have hy := @hφNative (t,0) ⟨⟨hab.le,le_rfl⟩,le_rfl,hW.le⟩
        dsimp only [F,S,q,D] at hInvZero
        dsimp only at hx
        rw [hInvZero] at hx
        exact hy.trans hx
      have hU (u : ℝ) (hu : u ∈ Icc a t) :
          |partialU Q (φE e) (u,0)-(1-(e : ℝ))*partialU D φ (u,0)| ≤
            C₁*(e : ℝ)*|u|^(β-1) := by
        have hRow := (hFirst e heFirst eta (Or.inl rfl) (u,0) ⟨hu,le_rfl,hT.le⟩).2.2.1
        change _ ≤ C₁*(e : ℝ)*|u|^(1-b0alpha n-eta) at hRow
        exact (show β-1 = 1-b0alpha n-eta by dsimp [β]; ring) ▸ hRow
      have hVal := exteriorScalar_sameLabel_of_corner hab hb hT hTW.le hβ hC₁.le hepos.le
        (fun _ hp => (hCommon hp).1)
        (hBg.1.1.2.2.2.2.1.differentiableOn (by norm_num)) (hSol.2.2.2.2.1.differentiableOn (by norm_num))
        hCorner hU (fun v hv => (hFirst e heFirst eta (Or.inl rfl) (a,v) ⟨⟨le_rfl,hab.le⟩,hv⟩).2.2.2)
      let f := fun ρ => φ (a,Function.invFunOn R (Icc g V₀) ρ)
      let fE := fun ρ => φE e (a,Function.invFunOn RE (Icc 0 W) ρ)
      let IE := RE '' Icc 0 W
      have hEAt (j : ℕ) (ρ : ℝ) :
          exteriorBondiRadialAt Q (rE e) (φE e) j a ρ = iteratedDerivWithin j fE IE ρ := by
        let I := BondiConv2.fixedUSlice Q a
        change iteratedDerivWithin j
          (fun x => φE e (a,Function.invFunOn RE I x)) (RE '' I) ρ = _
        dsimp only [I]
        rw [hESlice]
      have hBgAt (j : ℕ) (ρ : ℝ) :
          exteriorBondiRadialAt D r φ j a ρ = iteratedDerivWithin j f (Icc (R g) (R V₀)) ρ := by
        let I := BondiConv2.fixedUSlice D a
        change iteratedDerivWithin j
          (fun x => φ (a,Function.invFunOn R I x)) (R '' I) ρ = _
        dsimp only [I]
        rw [hSlice,hRimage]
      have hPair (z : ℝ) (hz : z ∈ Icc 0 T) (j : ℕ) (hj : j ≤ 2) :
          |iteratedDerivWithin j fE IE (RE z)-(1-(e : ℝ))*
            iteratedDerivWithin j f (Icc (R g) (R V₀)) (R z)| ≤ A*(e : ℝ) := by
        have hzBg : z ∈ Icc g V₀ := ⟨hg.le.trans hz.1,hz.2.trans hTtop.le⟩
        have hzE : z ∈ Icc 0 W := ⟨hz.1,hz.2.trans hTW.le⟩
        by_cases hj0 : j = 0
        · subst j
          simp only [iteratedDerivWithin_zero]
          change |(fE ∘ RE) z-(1-(e : ℝ))*(f ∘ R) z| ≤ _
          rw [hETrace hzE,hTrace hzBg]
          exact (hVal z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hepos.le)
        · have hRow := (hBondi e heBondi eta (Or.inl rfl) (a,z) ⟨⟨le_rfl,hab.le⟩,hz⟩).2.2.2.1 j
            ⟨by omega,hj⟩
          change |exteriorBondiRadialAt Q (rE e) (φE e) j a (RE z) -
            (1-(e : ℝ))*exteriorBondiRadialAt D r φ j a (R z)| ≤
              C₂*(e : ℝ)*|a|^(-(j : ℝ)-eta) at hRow
          rw [hEAt,hBgAt] at hRow
          refine hRow.trans ?_
          have hjPow : |a|^(-(j : ℝ)-eta) ≤ max (|a|^(-1-eta)) (|a|^(-2-eta)) := by
            have he : j = 1 ∨ j = 2 := by omega
            rcases he with rfl | rfl
            · simpa using (le_max_left (|a|^(-1-eta)) (|a|^(-2-eta)))
            · simpa using (le_max_right (|a|^(-1-eta)) (|a|^(-2-eta)))
          calc
            _ ≤ A₂*(e : ℝ) := by
              dsimp [A₂]
              rw [mul_right_comm C₂]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hjPow hC₂.le) hepos.le
            _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hepos.le
      have hRel (z : ℝ) (hz : z ∈ Icc 0 T) : |RE z-R z| ≤ B*(e : ℝ) := by
        simpa only [B,mul_right_comm C₁] using
          (hFirst e heFirst eta (Or.inl rfl) (a,z) ⟨⟨le_rfl,hab.le⟩,hz⟩).1
      have hBoth (z : ℝ) (hz : z ∈ Icc 0 T) : R z ∈ Icc (R g) (R V₀) ∧ RE z ∈ Icc (R g) (R V₀) :=
        ⟨hRimage ▸ mem_image_of_mem R ⟨hg.le.trans hz.1,hz.2.trans hTtop.le⟩,hRange z hz⟩
      intro i hi
      have hEst := hShift hepos.le heOne hRel hBoth hPair w hw i hi
      change |exteriorBondiRadialAt Q (rE e) (φE e) i a (RE w) -
        exteriorBondiRadialAt D r φ i a (RE w)| ≤ _
      rw [hEAt,hBgAt]
      exact hEst
    refine ⟨?_,?_,?_,?_⟩
    · intro p hp
      have hp0 := hp.1.2.trans_lt hb
      have hp1 := ha1.trans hp.1.1
      obtain ⟨hr,hru,hfu,hfv⟩ := hFirst e heFirst eta (Or.inl rfl) p hp
      refine ⟨hr.trans (scale p hp1 hp0 _ hC₁.le (le_max_left _ _)),?_,
        hfu.trans (scale p hp1 hp0 _ hC₁.le (le_max_left _ _)),
        hfv.trans (scale p hp1 hp0 _ hC₁.le (le_max_left _ _))⟩
      have hLoss := add_le_add (loss_weaken (s := 2) hp0 hp1 heta.le)
        (mul_le_mul_of_nonneg_left (loss_weaken (s := b0c n^2+1) hp0 hp1 heta.le) hp.2.1)
      exact hru.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hepos.le)
        hLoss (add_nonneg (by positivity) (mul_nonneg hp.2.1 (by positivity)))
        (mul_nonneg hCD.le hepos.le))
    · intro p hp
      have hp0 := hp.1.2.trans_lt hb
      have hp1 := ha1.trans hp.1.1
      obtain ⟨hΓ,hG,hGr,hφr,hNφ,hNr⟩ := hBondi e heBondi eta (Or.inl rfl) p hp
      refine ⟨?_,?_,?_,?_,hNφ.trans (scale p hp1 hp0 _ hC₂.le (le_max_right _ _)),
        hNr.trans (scale p hp1 hp0 _ hC₂.le (le_max_right _ _))⟩
      · intro i hi
        exact (hΓ i hi).trans (scale p hp1 hp0 _ hC₂.le (le_max_right _ _))
      · have hLoss := add_le_add (loss_weaken (s := 2) hp0 hp1 heta.le)
          (mul_le_mul_of_nonneg_left (loss_weaken (s := b0c n^2+1) hp0 hp1 heta.le) hp.2.1)
        exact hG.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hepos.le)
          hLoss (add_nonneg (by positivity) (mul_nonneg hp.2.1 (by positivity)))
          (mul_nonneg hCD.le hepos.le))
      · intro j hj
        exact (hGr j hj).trans (scale p hp1 hp0 _ hC₂.le (le_max_right _ _))
      · intro j hj
        exact (hφr j hj).trans (scale p hp1 hp0 _ hC₂.le (le_max_right _ _))

    · intro w hw
      obtain ⟨v,hv,hvEq⟩ := intermediate_value_Icc (hg.le.trans hV₀.le) hRcont (hRange w hw)
      exact ⟨v,hMap hv,hvEq.symm⟩
    · intro w v hw _ _
      exact hIncoming w hw

end CriticalCollapse.P66ExtA
