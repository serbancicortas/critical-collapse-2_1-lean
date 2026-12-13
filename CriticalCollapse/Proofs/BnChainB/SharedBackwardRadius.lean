module

public import CriticalCollapse.Proofs.BnChainB.BackgroundExteriorWitness
public import CriticalCollapse.Proofs.BnChainB.FixedCommonCentre
public import CriticalCollapse.Proofs.BnChainB.FixedCompactRadiusPropagation
public import CriticalCollapse.Proofs.BnChainB.PrescribedBackwardAtD6
public import CriticalCollapse.Proofs.Prio9.NullJets
public import CriticalCollapse.Proofs.Trans.H4Commuted

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set B0 B0x287 B0ChainB BnChainA DoubleNull Elem Eps290 GammaCe Gcc258
  Geom LocRi191 NCData P51x289 RrChainC RrChainD Rrx294
open scoped ContDiff

/-- Graph nodes BN-05 (BRANCH-NEGATIVE L.154–167) and BNCD-R (BNCD-CLOSE
L.105–117). Construct the shared source background with its approximants,
and apply the compact radius bound to the same mixed member furnished by
BN-05. The compact chart fields are explicit pullbacks of that member. -/
theorem bn05_bncdR_on_shared_development
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (eta : ℝ)
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ))) :
    ∃ C C_I U Vstar : ℝ, 0 < C ∧ 0 < C_I ∧ 0 < U ∧ 0 < Vstar ∧
    let κ := kappaLN n (b0c n) Λ
    let c := b0c n
    ∀ uIn ∈ Ioo (-U) 0, ∃ c₀ > 0, ∀ V0 ∈ Ioc (0 : ℝ) Vstar,
    ∃ Ω2 r φ : ℝ × ℝ → ℝ,
    ((IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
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
    ∃ δ > 0,
    let Wret := min (min 1 ((kappaLN n (b0c n) Λ)/(2*C))*(4 : ℝ)^(-(b0c n^2+2))*V0/2) V0
    ∀ E : Set ℝ, IsCompact E → E.Nonempty → E ⊆ Ioo 0 δ →
    ∃ εa, IsLeast E εa ∧ ∃ s₂ ∈ Ioo (uEps εa) 0,
    ∃ m > (0 : ℝ), ∀ eps ∈ E,
    let t := uEps eps
    let L := b0VGamma n t
    let a := phiCenterLog (cEps c eps)
    ∃ vStar ∈ Ioo t 0,
    let H := bnc01CommonCoordinate n vStar
    let Aold := b0VGamma n uIn
    let Jold := Icc Aold V0
    let JH := Icc uIn (H V0)
    let FH := Function.invFunOn H Jold
    ∃ K O G : ℝ → ℝ, ∃ XL : ℝ → ℝ × ℝ × ℝ,
    let X := K V0
    let Q := kM uIn t X
    ∃ d : BackwardDevelopment 3 Λ Q (dataM uIn t X) centerLine a
      (fun p => Real.exp (mixedDatum t a XL p).2.1)
      (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2),
    IsMaximalBackwardDevelopment d ∧ d.domain = Q ∧
    (∃ η > 0, MixedData 3 Λ uIn t X η a XL d.lapse d.radius d.scalar) ∧
    ∃ Γ : ℝ → ℝ, EqOn Γ K (Icc L V0) ∧
    let χ := Γ ∘ FH
    let ΩH := paperChartLapse JH χ d.lapse
    let rH := paperChartField χ d.radius
    let φH := paperChartField χ d.scalar
    let ΩV := paperChartLapse Jold Γ d.lapse
    let rV := paperChartField Γ d.radius
    let φV := paperChartField Γ d.scalar
    O t = 1 ∧
    (∀ x ∈ Ico L 0, G x = 2*(n:ℝ)*|x|^((2*n-1:ℕ):ℝ)*O (inverseOutgoingChart n x)) ∧
    (∀ x ∈ Ico t 0, HasDerivWithinAt (fun y => Real.log (O y))
      (interiorLapseCoefficient t eps (fun y => r (t,b0Vchart n y))
        (fun y => φ (t,b0Vchart n y)) x) (Ico t 0) x) ∧
    let B' := Function.invFunOn (bnTildeV n uIn V0 Ω2 r eps) (Icc 0 V0) Wret
    B' ∈ Icc 0 V0 ∧
      let D := kM uIn t (H B')
      let P := bndRetainedOldV n uIn t B'
      IsDoubleNullSolution 3 Λ D ΩH rH φH ∧
      IsDoubleNullSolution 3 Λ P ΩV rV φV ∧
      (∀ x ∈ Icc L B', rV (t,x) = r (t,x) ∧ ΩV (t,x) = G x ∧
        φV (t,x) = (1-eps)*φ (t,x)) ∧
      ContDiffOn ℝ 3 G (Icc L B') ∧
      (∀ x ∈ Icc L B', 0 < G x) ∧
      (∀ x ∈ Icc L B',
        let I := Icc L B'
        let R := fun y => r (t,y)
        let Pε := fun y => (1-eps)*φ (t,y)
        derivWithin (fun y => Real.log (G y)) I x * derivWithin R I x =
          iteratedDerivWithin 2 R I x + R x * (derivWithin Pε I x)^2) ∧
      (∀ u ∈ Icc uIn t, rH (u,u) = 0 ∧ ΩH (u,u) = 1 ∧ partialV D rH (u,u) = 1/2 ∧
        hawkingMass Λ D ΩH rH (u,u) = 0 ∧ φH (u,u) = (1-eps)*phiCenterLog c u) ∧
      (∀ p ∈ D, 0 < partialV D rH p) ∧
      (∀ p ∈ D, p ∉ centerLine → 0 < rH p) ∧
      (∀ ξ ∈ Icc uIn (H B'), c₀ ≤ partialV D rH (uIn,ξ)) ∧
      (∀ x ∈ Icc Aold B', c₀ ≤ partialV P rV (uIn,x)) ∧
      let vn := b0Vchart n (vCurveEps c Λ eps t)
      let S := Icc vn V0
      let γ := fun x => Ω2 (t,x)/derivWithin (fun y => r (t,y)) S x
      let W := fun x => ∫ z in (0 : ℝ)..x, (2*|t|^(c^2)/γ z)^(eps*(2-eps))
      let Jw := Icc (W vn) (W V0)
      let χw := K ∘ Function.invFunOn W S
      IsDoubleNullSolution 3 Λ (kR uIn t (W vn) (W B'))
        (paperChartLapse Jw χw d.lapse) (paperChartField χw d.radius)
        (paperChartField χw d.scalar) ∧
    let H₂ := bnc01CommonCoordinate n s₂
    let Q₂ := kM uIn t (H₂ B')
    let χ₂ := H ∘ Function.invFunOn H₂ (Icc Aold B')
    let Ωε := paperChartLapse (Icc uIn (H₂ B')) χ₂ ΩH
    let rε := paperChartField χ₂ rH
    let φε := paperChartField χ₂ φH
    IsDoubleNullSolution 3 Λ Q₂ Ωε rε φε ∧
    (∀ u ∈ Icc uIn t, rε (u,u) = 0 ∧ Ωε (u,u) = 1 ∧ partialV Q₂ rε (u,u) = 1/2 ∧
      hawkingMass Λ Q₂ Ωε rε (u,u) = 0 ∧ φε (u,u) = (1-eps)*phiCenterLog c u) ∧
    (∀ x ∈ Icc (b0VGamma n t) B',
      rε (t,H₂ x) = r (t,x) ∧ φε (t,H₂ x) = (1-eps)*φ (t,x)) ∧
    ∀ p ∈ Q₂, m ≤ partialV Q₂ rε p ∧ m*(p.2-p.1) ≤ rε p ∧
      ∀ d > 0, d ≤ p.2-p.1 → m*d ≤ rε p := by
  obtain ⟨UB, VB, C, C_I, C_H, hUB, hVB, hC, hCI, hCH, hSource⟩ :=
    b0Bg_source_with_exterior_limits n hn Λ hΛ
  obtain ⟨UD, hUD, VD, hVD, hD6⟩ :=
    bn05_at_d6_on_prescribed_background n hn Λ hΛ eta heta heta1 C C_I C_H hC hCI hCH
  let U := min UB (min UD (1/2))
  refine ⟨C, C_I, U, min VB VD, hC, hCI,
    lt_min hUB (lt_min hUD (by norm_num)), lt_min hVB hVD, ?_⟩
  intro κ c uIn hu
  have huB : |uIn| ≤ UB := by
    have h : -uIn ≤ U := by
      have hLower := hu.1
      linarith
    rw [abs_of_neg hu.2]
    exact h.trans (min_le_left _ _)
  have huD : uIn ∈ Ioo (-UD) 0 :=
    ⟨(neg_le_neg ((min_le_right UB _).trans (min_le_left UD _))).trans_lt hu.1,hu.2⟩
  have hu₁ : -1 < uIn := by
    have h := (neg_le_neg ((min_le_right UB _).trans (min_le_right UD (1/2)))).trans_lt hu.1
    linarith
  obtain ⟨c₀, hc₀, hFamily⟩ := hD6 uIn huD
  refine ⟨c₀, hc₀, ?_⟩
  intro V0 hV0
  obtain ⟨Ω2, r, φ, B, F, hLapse, hR, hScalar, hBG⟩ :=
    hSource uIn V0 huB hu.2 hV0.1 (hV0.2.trans (min_le_left _ _))
  have hV : V0 ∈ Ioc 0 VD := ⟨hV0.1, hV0.2.trans (min_le_right _ _)⟩
  obtain ⟨δ,hδ,hMembers⟩ := hFamily V0 hV Ω2 r φ hBG B F hLapse hR hScalar
  have hCap : 0 < eps1 uIn := by
    unfold eps1
    have hAbs : |uIn| < 1 := by rw [abs_of_neg hu.2]; linarith
    exact one_div_pos.mpr (Real.logb_pos (by norm_num)
      ((lt_div_iff₀ (abs_pos.mpr hu.2.ne)).mpr (by simpa using hAbs)))
  refine ⟨Ω2, r, φ, hBG, min δ (eps1 uIn), lt_min hδ hCap, ?_⟩
  intro Wret E hE hNonempty hRangeE
  obtain ⟨εa, hLeast⟩ := hE.exists_isLeast hNonempty
  obtain ⟨εb, hGreatest⟩ := hE.exists_isGreatest hNonempty
  have hab : εa ≤ εb := hLeast.2 hGreatest.1
  have hRange : Icc εa εb ⊆ Ioo 0 (min δ (eps1 uIn)) := by
    intro ε hε
    exact ⟨(hRangeE hLeast.1).1.trans_le hε.1, hε.2.trans_lt (hRangeE hGreatest.1).2⟩
  have ha : 0 < εa := (hRange ⟨le_rfl,hab⟩).1
  have hb : 0 < εb := ha.trans_le hab
  have hTime (ε : ℝ) (hε : ε ∈ Icc εa εb) : uIn < uEps ε :=
    ((bn01_between_iff hu.2 hu₁ (hRange hε).1).mpr
      ((hRange hε).2.trans_le (min_le_right _ _))).1
  have htOrder (ε : ℝ) (hε : ε ∈ Icc εa εb) : uEps ε ∈ Icc (uEps εb) (uEps εa) :=
    ⟨bn01_strictAntiOn.antitoneOn (ha.trans_le hε.1) hb hε.2,
      bn01_strictAntiOn.antitoneOn ha (ha.trans_le hε.1) hε.1⟩
  let vStar := uEps εa / 2
  have hStar : vStar ∈ Ioo (uEps εa) 0 := by
    have hneg := uEps_neg ha
    constructor <;> dsimp [vStar] <;> linarith
  have hn₁ : 1 ≤ n := by omega
  have hSol := hBG.1.1
  have hPos : ∀ p ∈ b0P n uIn V0, 0 < partialV (b0P n uIn V0) r p := by
    obtain ⟨_, hPaper, _⟩ := Prio9.bn06_backgroundChart hn hu.2 hV0.1 hSol
    intro p hp
    by_cases hpneg : p.2 < 0
    · have hi : p ∈ toUV n '' b0D uIn := by
        rw [toUV_image_b0D hn₁]
        exact ⟨hp.1,hp.2.1,hp.2.2.1,hpneg⟩
      obtain ⟨q,hq,rfl⟩ := hi
      have hJac := (CovRootA.centreChartJacobian hn hq.2.2).1
      have h := (by norm_num : (0:ℝ) < 1/2).trans_le (hBG.2.1 q hq).2.1
      rw [hPaper q hq] at h
      exact (div_pos_iff_of_pos_right hJac).mp h
    · have he : p ∈ regionExt uIn V0 := ⟨hp.1,hp.2.1,le_of_not_gt hpneg,hp.2.2.2⟩
      have hsub : regionExt uIn V0 ⊆ b0P n uIn V0 := fun q hq =>
        ⟨hq.1,hq.2.1,(b0Vchart_neg (n := n) hq.2.1).le.trans hq.2.2.1,hq.2.2.2⟩
      rw [← Model2.partialV_subset hsub (CovRootA.uniqueDiffOn_regionExt hV0.1) he
        (hSol.2.2.2.1.differentiableOn (by norm_num) p hp)]
      exact (hBG.2.2.1 p he).2.trans_le (hBG.2.2.1 p he).1
  obtain ⟨m,hm,hPropagate⟩ := bncdR_propagate_across_compact_common_cones hn₁ hΛ
    (hTime εb ⟨hab,le_rfl⟩) (htOrder εb ⟨hab,le_rfl⟩).2 hStar.1.le hStar.2
    hV0.1.le hSol.2.2.2.1 hSol.2.1 hPos
  refine ⟨εa, hLeast, vStar, hStar, m, hm, ?_⟩
  intro ε hεE t L a₁
  have hε : ε ∈ Icc εa εb := ⟨hLeast.2 hεE,hGreatest.2 hεE⟩
  have he : ε ∈ Ioo 0 δ :=
    ⟨(hRange hε).1,(hRange hε).2.trans_le (min_le_left _ _)⟩
  obtain ⟨s,hs,K,O,G,XL,d,hMax,hDom,hMixed,Γ,hΓK,hO,hG,hRay,hCut,hFields⟩ :=
    hMembers ε he
  obtain ⟨hOldSol,hPaperSol,hData,hCentre,hPositive,hRpositive,hXi,hV,hW⟩ := hFields
  let Vcut := Function.invFunOn (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) Wret
  let H₁ := bnc01CommonCoordinate n s
  let H₂ := bnc01CommonCoordinate n vStar
  let J := Icc (b0VGamma n uIn) V0
  let F₁ := Function.invFunOn H₁ J
  let χ := Γ ∘ F₁
  let Ω₁ := paperChartLapse (Icc uIn (H₁ V0)) χ d.lapse
  let r₁ := paperChartField χ d.radius
  let φ₁ := paperChartField χ d.scalar
  let a := fun u => (1-ε)*phiCenterLog c u
  have hHt : t ≤ vStar := (htOrder ε hε).2.trans hStar.1.le
  obtain ⟨hSol₂,hCentre₂,hChartTrace⟩ := bn05_change_common_chart_at_centre hn₁
    (hTime ε hε) hs.1.le hHt hs.2 hStar.2 hCut.1 Ω₁ r₁ φ₁ a hOldSol hCentre
  let F := Function.invFunOn H₂ (Icc (b0VGamma n uIn) Vcut)
  let χ₂ := H₁ ∘ F
  let Ωε := paperChartLapse (Icc uIn (H₂ Vcut)) χ₂ Ω₁
  let rε := paperChartField χ₂ r₁
  let φε := paperChartField χ₂ φ₁
  have hTrace (x : ℝ) (hx : x ∈ Icc (b0VGamma n t) Vcut) :
      rε (t,H₂ x) = r (t,x) ∧ φε (t,H₂ x) = (1-ε)*φ (t,x) := by
    have hNeg := (hRange hε).1
    have hΓle : b0VGamma n uIn ≤ b0VGamma n t :=
      (b0Vchart_le_iff hn₁ hu.2 (uEps_neg hNeg)).2 (hTime ε hε).le
    have hxJ : x ∈ Icc (b0VGamma n uIn) Vcut := ⟨hΓle.trans hx.1,hx.2⟩
    have hx₀ : x ∈ J := Icc_subset_Icc_right hCut.2 hxJ
    have hInv := ((bnc01_common_compact_charts hn₁ hs.2
      ((b0Vchart_neg hu.2).trans hV0.1)).1.leftInvOn hx₀)
    obtain ⟨hr,hφ⟩ := hChartTrace x hxJ t
    refine ⟨hr.trans ?_,hφ.trans ?_⟩
    · change d.radius (t,Γ (F₁ (H₁ x))) = r (t,x)
      have hInv' : F₁ (H₁ x) = x := hInv
      rw [hInv']
      exact (hData x hx).1
    · change d.scalar (t,Γ (F₁ (H₁ x))) = (1-ε)*φ (t,x)
      have hInv' : F₁ (H₁ x) = x := hInv
      rw [hInv']
      exact (hData x hx).2.2
  let I := Icc L Vcut
  have hToCone : MapsTo (fun x => (t,x)) I (bndRetainedOldV n uIn t Vcut) :=
    fun _ hx => ⟨(hTime ε hε).le, le_rfl, hx.1, hx.2⟩
  have hI : UniqueDiffOn ℝ I :=
    uniqueDiffOn_Icc ((b0Vchart_neg (n := n) (uEps_neg he.1)).trans_le hCut.1)
  have hLapseEq : EqOn (fun x => paperChartLapse J Γ d.lapse (t,x)) G I :=
    fun x hx => (hData x hx).2.1
  have hRadiusEq : EqOn (fun x => d.radius (t,Γ x)) (fun x => r (t,x)) I :=
    fun x hx => (hData x hx).1
  have hScalarEq : EqOn (fun x => d.scalar (t,Γ x)) (fun x => (1-ε)*φ (t,x)) I :=
    fun x hx => (hData x hx).2.2
  have hGRegular : ContDiffOn ℝ 3 G I :=
    (hPaperSol.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hToCone).congr
      hLapseEq.symm
  have hGPos (x : ℝ) (hx : x ∈ I) : 0 < G x :=
    (hPaperSol.2.2.2.2.2.1 _ (hToCone hx)).trans_eq (hLapseEq hx)
  have hRayG (x : ℝ) (hx : x ∈ I) :
      derivWithin (fun y => Real.log (G y)) I x * derivWithin (fun y => r (t,y)) I x =
        iteratedDerivWithin 2 (fun y => r (t,y)) I x +
          r (t,x) * (derivWithin (fun y => (1-ε)*φ (t,y)) I x)^2 := by
    have h := Prio9.bn06_cone_ray_unshifted (Trans.isDoubleNullSolution_of_le hPaperSol (by norm_num) (by norm_num))
      hI hToCone x hx
    have hLogEq : EqOn (fun x => Real.log (paperChartLapse J Γ d.lapse (t,x)))
        (fun x => Real.log (G x)) I := fun y hy => congrArg Real.log (hLapseEq hy)
    change derivWithin (fun y => Real.log (paperChartLapse J Γ d.lapse (t,y))) I x *
        derivWithin (fun y => d.radius (t,Γ y)) I x =
      iteratedDerivWithin 2 (fun y => d.radius (t,Γ y)) I x +
        d.radius (t,Γ x) * (derivWithin (fun y => d.scalar (t,Γ y)) I x *
          derivWithin (fun y => d.scalar (t,Γ y)) I x) at h
    have hRadiusValue : d.radius (t,Γ x) = r (t,x) := hRadiusEq hx
    rw [derivWithin_congr hLogEq (hLogEq hx), derivWithin_congr hRadiusEq (hRadiusEq hx),
      iteratedDerivWithin_congr hRadiusEq hx, hRadiusValue,
      derivWithin_congr hScalarEq (hScalarEq hx), ← pow_two] at h
    exact h
  refine ⟨s, hs, K, O, G, XL, d, hMax, hDom, hMixed, Γ, hΓK,
    hO, hG, hRay, hCut, hOldSol, hPaperSol, hData, hGRegular, hGPos, hRayG, hCentre,
    hPositive, hRpositive, hXi, hV, hW, hSol₂, hCentre₂, hTrace, ?_⟩
  apply hPropagate t (htOrder ε hε) Vcut hCut Ωε rε φε a hSol₂
  · intro u hu'
    obtain ⟨hr,hΩ,hv,_,hφ⟩ := hCentre₂ u hu'
    exact ⟨hr,hv,hΩ,hφ⟩
  · exact fun x hx => (hTrace x hx).1

end CriticalCollapse.BnChainB
