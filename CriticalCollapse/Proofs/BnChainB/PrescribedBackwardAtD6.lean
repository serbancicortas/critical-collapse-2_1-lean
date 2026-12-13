module

public import CriticalCollapse.Proofs.BnChainB.PrescribedBackwardFamily
public import CriticalCollapse.Proofs.BnChainB.CoveringClosedRadial
public import CriticalCollapse.Proofs.BnChainB.CommonChartRadius
public import CriticalCollapse.Proofs.RiiOwnerC.ActualCurveData

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set B0 B0x287 B0ChainB BnChainA DoubleNull Elem Eps290 GammaCe Gcc258
  Geom LocRi191 NCData P51x289 RrChainC RrChainD Rrx294
open scoped ContDiff

/-- Graph node BN-05 (BRANCH-NEGATIVE L.154–167
§§2–3), on a normalized prescribed background. Apply the complete
standing background and its exterior approximants to the actual
retained width, and derive the curve-data bound from the background
centre solution. All closed chart and initial-cone bounds refer to
one mixed development at that retained width. -/
theorem bn05_at_d6_on_prescribed_background
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (eta : ℝ)
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ)))
    (C C_I C_H : ℝ) (hC : 0 < C) (_hCI : 0 < C_I) (hCH : 1 ≤ C_H) :
    ∃ U > 0, ∃ Vstar > 0,
    ∀ uIn ∈ Ioo (-U) 0, ∃ c₀ > 0, ∀ V0 ∈ Ioc (0 : ℝ) Vstar,
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    ∀ (hB0Bg :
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
    let c := b0c n
    ∀ (B : ExteriorBackground 3 n Λ (kappaLN n (b0c n) Λ) C_H uIn)
      (F₀ : ExteriorAuxiliaryFamily B V0),
    localCkLimit 3 uIn V0 F₀.lapse Ω2 →
    localCkLimit 4 uIn V0 F₀.radius r →
    localCkLimit 3 uIn V0 F₀.scalar φ →
    ∃ δ > 0,
    let Wret := min (min 1 ((kappaLN n (b0c n) Λ)/(2*C))*(4 : ℝ)^(-(b0c n^2+2))*V0/2) V0
    ∀ eps ∈ Ioo 0 δ,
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
        (paperChartField χw d.scalar) := by
  let κ := kappaLN n (b0c n) Λ
  have hκ : 0 < κ := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
    dsimp [κ,kappaLN]
    positivity
  obtain ⟨A,hA,UA,hUA,hCurve⟩ := RiiOwnerC.actualSource_curveData n hn Λ hΛ
  obtain ⟨UB,hUB,Vstar,hVstar,hBackward⟩ :=
    bn05_on_prescribed_retained_cone hn hΛ heta heta1 A hA C_H hCH
  obtain ⟨UC,hUC,hCover⟩ := bn10_covering_closed_range hn κ C hκ hC
  let U := min UB (min UA (min UC (1/2)))
  refine ⟨U,lt_min hUB (lt_min hUA (lt_min hUC (by norm_num))),Vstar,hVstar,?_⟩
  intro uIn hu
  have hU₁ : U ≤ UB := min_le_left _ _
  have hU₂ : U ≤ UA := (min_le_right _ _).trans (min_le_left _ _)
  have hU₃ : U ≤ UC :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUs : U ≤ 1/2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have valid {u : ℝ} (h : U ≤ u) : uIn ∈ Ioo (-u) 0 :=
    ⟨(neg_le_neg h).trans_lt hu.1,hu.2⟩
  obtain ⟨c₀,hc₀,hFam⟩ := hBackward uIn (valid hU₁)
  refine ⟨c₀,hc₀,?_⟩
  intro V0 hV0 Ω2 r φ hBG c B F₀ hΩlim hRlim hφlim
  have huC : |uIn| ≤ UC := by
    rw [abs_of_neg hu.2]
    exact (neg_lt.mp (valid hU₃).1).le
  have huA : uIn ∈ Ico (-UA) 0 := ⟨(valid hU₂).1.le,hu.2⟩
  have hu₁ : -1 < uIn := by linarith [(valid hUs).1]
  obtain ⟨hPaper,hCentre⟩ :=
    NonColl.nonCollapsingDataDefinition_smoothPaperBackground hn hΛ hu.2 hV0.1 hBG.1
  have hData := hCurve c (b0c_sq_eq n hn) uIn huA (paperLapse n Ω2)
    (r ∘ toUV n) (φ ∘ toUV n) (hPaper 2 le_rfl) hCentre
  obtain ⟨δ,hδ,hMembers⟩ :=
    hFam V0 hV0 Ω2 r φ hBG.1 hBG.2.2.1 hData B F₀ hΩlim hRlim hφlim
  have hCap : 0 < eps1 uIn := by
    unfold eps1
    have hAbs : |uIn| < 1 := by rw [abs_of_neg hu.2]; linarith
    exact one_div_pos.mpr (Real.logb_pos (by norm_num)
      ((lt_div_iff₀ (abs_pos.mpr hu.2.ne)).mpr (by simpa using hAbs)))
  refine ⟨min δ (min 1 (eps1 uIn)),lt_min hδ (lt_min one_pos hCap),?_⟩
  intro Wret eps he t L a
  have heδ : eps ∈ Ioo 0 δ := ⟨he.1,he.2.trans_le (min_le_left _ _)⟩
  have heCap : eps ∈ Ioc 0 (min 1 (eps1 uIn)) :=
    ⟨he.1,he.2.le.trans (min_le_right _ _)⟩
  have huE : uEps eps ∈ Ico uIn 0 :=
    ⟨((bn01_between_iff hu.2 hu₁ he.1).mpr
        (he.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).1.le,
      uEps_neg he.1⟩
  have hret : 0 ≤ Wret := by
    have h := bn10_canonical_width (n := n) hκ hC hV0.1
    exact h.1.le.trans h.2.1.le
  have hWidth₂ := (hCover huC hu.2 hV0.1 Ω2 r φ hBG eps heCap).2
  have hWidth : Wret ≤ bnTildeV n uIn V0 Ω2 r eps V0 := by
    change 2 * Wret ≤ _ at hWidth₂
    linarith only [hWidth₂,hret]
  have hExt : ∀ p ∈ regionExt uIn V0, 0 < partialV (regionExt uIn V0) r p :=
    fun p hp => (hBG.2.2.1 p hp).2.trans_le (hBG.2.2.1 p hp).1
  have hTimeAt (e : ℝ) (he' : e ∈ Icc eps eps) : uEps e ∈ Ico uIn 0 := by
    have heq : e = eps := le_antisymm he'.2 he'.1
    subst e
    exact huE
  have hWidthAt (e : ℝ) (he' : e ∈ Icc eps eps) : Wret ≤ bnTildeV n uIn V0 Ω2 r e V0 := by
    have heq : e = eps := le_antisymm he'.2 he'.1
    subst e
    exact hWidth
  let Bcut := Function.invFunOn (bnTildeV n uIn V0 Ω2 r eps) (Icc 0 V0) Wret
  have hCut : Bcut ∈ Icc (0 : ℝ) V0 := by
    obtain ⟨hMap,_⟩ := bncdR_actual_cutoff_continuous
      (εa := eps) (εb := eps) le_rfl he.1 hV0.1 hret hTimeAt hBG.1.1 hExt hWidthAt
    exact hMap (show eps ∈ Icc eps eps from ⟨le_rfl,le_rfl⟩)
  obtain ⟨vStar,hStar,K,O,G,XL,d,hMax,hDom,hMixed,Γ,hΓK,hO,hG,hRay,hCutFields⟩ := hMembers eps heδ
  exact ⟨vStar,hStar,K,O,G,XL,d,hMax,hDom,hMixed,Γ,hΓK,hO,hG,hRay,hCut,
    hCutFields Bcut hCut⟩

end CriticalCollapse.BnChainB
