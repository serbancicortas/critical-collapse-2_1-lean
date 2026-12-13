module

public import CriticalCollapse.Proofs.BnChainB.StandingBackwardRadius
public import CriticalCollapse.Proofs.BnChainC.PrescribedCornerChart
public import CriticalCollapse.Proofs.BnChainC.OneSidedCornerSeam

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set Function B0 B0x287 B0ChainB BnChainA BnChainB DoubleNull Elem Eps290 GammaCe Gcc258 Loc4
  Geom LocRi191 NCData P51x289 RrChainC RrChainD Rrx294 B03265 Bnc181 CentreExt GGGou2
  SmallSet2.Unique
open scoped ContDiff

/-- Graph nodes BNC09-01B, BNC09-Rp-ID, BNC09-THM and BNC09-10
.
On the prescribed backward development at the physical D6 cutoff,
identify the actual compact-family members with the local solution.
The radius, scalar and lapse traces are transported to that same
common chart before using the local uniqueness theorem. -/
theorem bnc09_on_prescribed_d6_development
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (eta : ℝ)
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ)))
    (C C_I C_H : ℝ) (hC : 0 < C) (hCI : 0 < C_I) (hCH : 1 ≤ C_H) :
    ∃ U > 0, ∃ Vstar > 0,
    ∀ uIn ∈ Ioo (-U) 0, ∀ V0 ∈ Ioc (0 : ℝ) Vstar,
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    ∀ (_hBG :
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
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1)))))),
    ∀ (B : ExteriorBackground 3 n Λ (kappaLN n (b0c n) Λ) C_H uIn)
      (F : ExteriorAuxiliaryFamily B V0),
    localCkLimit 3 uIn V0 F.lapse Ω2 →
    localCkLimit 4 uIn V0 F.radius r →
    localCkLimit 3 uIn V0 F.scalar φ →
    ∃ εStar > 0,
    let Wret := min (min 1 ((kappaLN n (b0c n) Λ)/(2*C))*
      (4 : ℝ)^(-(b0c n^2+2))*V0/2) V0
    ∀ {εa εb ε₂ : ℝ} {P : ℝ → Prop},
    εa ≤ εb →
    Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 uIn) ε₂ εStar P) →
    ∃ Ccorner ≥ 0, ∃ δ > 0, δ ≤ bncCornerEta0 (b0c n) Λ uIn εa εb ∧
    let δL := bncLeftWidth (b0c n) Λ uIn εa εb
    let δJ := min δL δ
    let KL := max (bncKL3 (bncFamilyRadius (b0c n) Λ εa)
      (bncA2 (b0c n) εa) (bncA3 (b0c n) εa)) (4*(1+bncA2 (b0c n) εa))
    let CQ := (δJ+2)*Ccorner
    let H := bnc01CommonCoordinate n (uEps εa/4)
    ∀ ε ∈ Icc εa εb,
    let t := uEps ε
    let Vcut := invFunOn (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) Wret
    let D := kM uIn t (H Vcut)
    let X := bncCornerSigma (b0c n) Λ uIn εa εb ε
    let K := bnc04Domain (t-δ) t (t+δ)
    let slope := partialV (b0D uIn) (fun p => r (toUV n p))
    ∃ s ∈ Ioo t 0, ∃ ΩH rH φH : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (kM uIn t (bnc01CommonCoordinate n s Vcut)) ΩH rH φH ∧
      let χ := bnc01CommonCoordinate n s ∘ invFunOn H (Icc (b0VGamma n uIn) Vcut)
      let ΩB := paperChartLapse (Icc uIn (H Vcut)) χ ΩH
      let rB := paperChartField χ rH
      let φB := paperChartField χ φH
      IsDoubleNullSolution 3 Λ D ΩB rB φB ∧
      (∀ a d : ℝ, 0 < d → d ≤ δL → uIn ≤ a → a+d ≤ t →
        let S := bncSigma Λ (bncCentreDatum (b0c n) ε) a d
        EqOn ΩB (fun p => Real.exp (toNullField S.2.1 p)) (centreTriangle a (a+d)) ∧
        EqOn rB (toNullField S.1) (centreTriangle a (a+d)) ∧
        EqOn φB (toNullField S.2.2) (centreTriangle a (a+d)) ∧
        ContDiffOn ℝ 3 φB (centreTriangle a (a+d)) ∧
        ContDiffOn ℝ 3 (fun p => Real.log (ΩB p)) (centreTriangle a (a+d)) ∧
        ContDiffOn ℝ 4 rB (centreTriangle a (a+d))) ∧
      (∀ p ∈ leftStrip uIn t δL,
        (|partialU D (partialU D φB) p|+
          |partialU D (partialU D (partialV D φB)) p|+
          |partialU D (partialU D (partialU D φB)) p| ≤ 8*KL) ∧
        (∀ w : List Bool, w.length=3 →
          |wordPartial D w φB p|+|wordPartial D w (fun z => Real.log (ΩB z)) p| ≤ 8*KL) ∧
        (∀ w : List Bool, w.length=4 → |wordPartial D w rB p| ≤ 8*KL)) ∧
      (ContDiffOn ℝ 3 φB D ∧ ContDiffOn ℝ 3 (fun p => Real.log (ΩB p)) D ∧
        ContDiffOn ℝ 4 rB D) ∧
      (∃ R W F : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 Λ K (fun p => Real.exp (W p)) R F ∧
        ContDiffOn ℝ 3 W K ∧
        EqOn R (toNullField X.1) (centreTriangle (t-δ) t) ∧
        EqOn W (toNullField X.2.1) (centreTriangle (t-δ) t) ∧
        EqOn F (toNullField X.2.2) (centreTriangle (t-δ) t) ∧
        (∀ v ∈ Icc t (t+δ),
          R (t,v) = r (toUV n (t,v)) ∧
          W (t,v) = (1-ε)^2 * Real.log (paperLapse n Ω2 (t,v)/slope (t,v)) +
            Real.log (slope (t,v)) + ε*(2-ε)*Real.log 2 ∧
          F (t,v) = (1-ε)*φ (toUV n (t,v))) ∧
        EqOn rB R K ∧ EqOn (fun p => Real.log (ΩB p)) W K ∧ EqOn φB F K) ∧
      (0 < δJ ∧ Ccorner ≤ CQ ∧
      ∀ p ∈ nearCentre uIn t (H Vcut) δJ,
        (|partialU D (partialU D φB) p|+
          |partialU D (partialU D (partialV D φB)) p|+
          |partialU D (partialU D (partialU D φB)) p| ≤ 8*KL+CQ) ∧
        (∀ w : List Bool, w.length=3 →
          |wordPartial D w φB p|+|wordPartial D w (fun z => Real.log (ΩB z)) p| ≤ 8*KL+CQ) ∧
        (∀ w : List Bool, w.length=4 → |wordPartial D w rB p| ≤ 8*KL+CQ)) := by
  obtain ⟨U,hU,Vstar,hVstar,hBackward⟩ :=
    bn05_bncdR_on_standing_development n hn Λ hΛ eta heta heta1 C C_I C_H hC hCI hCH
  refine ⟨min U (1/2),lt_min hU (by norm_num),Vstar,hVstar,?_⟩
  intro uIn hu V0 hV0 Ω2 r φ hBG B exterior hΩlim hRlim hφlim
  have hu1 : |uIn| < 1 := by
    rw [abs_of_neg hu.2]
    have h := (neg_le_neg (min_le_right U (1/2))).trans_lt hu.1
    linarith
  obtain ⟨_,_,hFamily⟩ := hBackward uIn
    ⟨(neg_le_neg (min_le_left U (1/2))).trans_lt hu.1,hu.2⟩
  obtain ⟨εStar,hεStar,hMembers⟩ :=
    hFamily V0 hV0 Ω2 r φ hBG B exterior hΩlim hRlim hφlim
  refine ⟨εStar,hεStar,?_⟩
  intro Wret εa εb ε₂ P hab hJ
  have hExpanded : Icc εa εb ⊆ Ioo 0 εStar := fun e he =>
    ⟨(hJ he).1,(hJ he).2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  obtain ⟨_,_,_,_,_,_,hMember⟩ :=
    hMembers (Icc εa εb) isCompact_Icc ⟨εa,le_rfl,hab⟩ hExpanded
  obtain ⟨KC,hKC,hCone⟩ := bnc09_compact_source_cone_norm hn hΛ hab hJ hu.2 hu1 hV0.1 hBG.1
  obtain ⟨CC,hCC,H0,hH0,hHη,_,δ,hδ,hδH,assemble⟩ :=
    bnc0910_from_landed_corner_of_one_sided_bn05 n hn Λ hΛ hu.2 hu1 hV0.1 hBG.1 hab hJ hKC
  refine ⟨CC,hCC,δ,hδ,hδH.trans hHη,?_⟩
  intro δL δJ KL CQ H ε hε t Vcut D X K slope
  let rC := fun e y => r (toUV n (uEps e,uEps e+y))
  let φC := fun e y => (1-e)*φ (toUV n (uEps e,uEps e+y))
  let ωC := fun e y =>
    (1-e)^2 * Real.log (paperLapse n Ω2 (uEps e,uEps e+y)/slope (uEps e,uEps e+y)) +
      Real.log (slope (uEps e,uEps e+y)) + e*(2-e)*Real.log 2
  have hshift (v : ℝ) : uEps ε + (v-uEps ε) = v := by ring
  have data := hCone H0 hH0 hHη
  obtain ⟨R,W,F,hLoc,hw,_,hJets,hrS,hwS,hfS,hLocCone,_,_,hUnique,_⟩ :=
    assemble rC ωC φC (fun e he => (data e he).1) (fun e he => (data e he).2.2.1)
      (fun e he => (data e he).2.1) (fun e he => (data e he).2.2.2.1)
      (fun e he => (data e he).2.2.2.2.1) (fun e he => (data e he).2.2.2.2.2.2)
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun e he => (data e he).2.2.2.2.2.1)
      ε hε
  obtain ⟨s,hs,Kold,O,G,XL,d,_,_,_,Γ,_,hO,hG,hRay,hVcut,hOld,_,hData,_,hGpos,_,hCentre,_,hRpositive,_,_,_⟩ :=
    hMember ε hε
  let H₁ := bnc01CommonCoordinate n s
  let χ₁ := Γ ∘ invFunOn H₁ (Icc (b0VGamma n uIn) V0)
  let ΩH := paperChartLapse (Icc uIn (H₁ V0)) χ₁ d.lapse
  let rH := paperChartField χ₁ d.radius
  let φH := paperChartField χ₁ d.scalar
  let F₂ := invFunOn H (Icc (b0VGamma n uIn) Vcut)
  let χ₂ := H₁ ∘ F₂
  let ΩB := paperChartLapse (Icc uIn (H Vcut)) χ₂ ΩH
  let rB := paperChartField χ₂ rH
  let φB := paperChartField χ₂ φH
  have hεPos := (hJ hε).1
  have hTime : uIn < t := ((bn01_between_iff hu.2 (by linarith [neg_abs_le uIn]) hεPos).mpr
    ((hJ hε).2.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))).1
  have hεa : 0 < εa := (hJ ⟨le_rfl,hab⟩).1
  have hStar : uEps εa/4 < 0 := by linarith [uEps_neg hεa]
  have htStar : t < uEps εa/4 := by
    have h := bn01_strictAntiOn.antitoneOn hεa hεPos hε.1
    dsimp [t]
    linarith [uEps_neg hεa]
  have hn₁ : 1 ≤ n := by omega
  obtain ⟨hSol,hCen,_⟩ := bn05_change_common_chart_at_centre hn₁ hTime hs.1.le
    htStar.le hs.2 hStar hVcut.1 ΩH rH φH (fun u => (1-ε)*phiCenterLog (b0c n) u)
    hOld hCentre
  refine ⟨s,hs,ΩH,rH,φH,hOld,hSol,?_⟩
  have hTop := (bnc09_prescribed_corner_chart (q := b0c n) hn₁ hΛ hab hu.2 hu1 hJ).2.2
    ε hε δ (hδH.trans hHη) Vcut hVcut.1
  have htTop : t+δ < H Vcut := hTop.1
  have htLeft : uIn ≤ t-δ :=
    (bnc0903_reference_interval (q := b0c n) hΛ hab hJ hu.2 hu1 hε).2.1.trans
      (by linarith [hδH.trans hHη])
  have hKsub : K ⊆ D := fun _ hp =>
    ⟨htLeft.trans hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans htTop.le⟩
  have hTsub : centreTriangle uIn t ⊆ D := fun _ hp =>
    ⟨hp.1,hp.2.1.trans hp.2.2,hp.2.1,hp.2.2.trans (by linarith)⟩
  have hΩP : ∀ p ∈ D, 0 < ΩB p := hSol.2.2.2.2.2.1
  have hChart := (bndO1_source_chart hn₁ hTime htStar.le hStar hVcut.1).2
  have hHright : ∀ v ∈ Icc uIn (H Vcut), H (F₂ v) = v := hChart.hg.rightInvOn
  have hConeTrace (v : ℝ) (hv : v ∈ Icc t (t+δ)) :
      rB (t,v) = rC ε (v-t) ∧ Real.log (ΩB (t,v)) = ωC ε (v-t) ∧
      φB (t,v) = φC ε (v-t) := by
    have hvStar : v ∈ Icc t (uEps εa/4) := ⟨hv.1,by
      obtain ⟨_,_,ht,_⟩ := bnc0903_reference_interval (q := b0c n) hΛ hab hJ hu.2 hu1 hε
      dsimp [t] at *
      linarith [hv.2,hδH.trans hHη,uEps_neg hεa,
        bn01_strictAntiOn.antitoneOn hεa hεPos hε.1]⟩
    have hOpos (v' : ℝ) (hv' : v' ∈ Ico t 0) : 0 < O v' := by
      have hv'Neg := b0Vchart_neg (n := n) hv'.2
      have hLeft := (b0Vchart_le_iff hn₁ (uEps_neg hεPos) hv'.2).mpr hv'.1
      have hg := hGpos (b0Vchart n v') ⟨hLeft,hv'Neg.le.trans hVcut.1⟩
      rw [hG _ ⟨hLeft,hv'Neg⟩,bnc01_power_inverse hn₁ hv'.2] at hg
      exact pos_of_mul_pos_right hg (by positivity)
    have hFormula := bnc09_prescribed_lapse_trace hn hΛ hu.2 hV0.1
      ⟨hTime.le,uEps_neg hεPos⟩ hBG.1 hOpos hO hRay
    have hNegativeTrace (w : ℝ) (hw : w ∈ Icc t (uEps εa/4)) :
        r (t,b0Vchart n w) = r (toUV n (t,w)) ∧
        G (b0Vchart n w) =
          (2*(n:ℝ)*|b0Vchart n w|^(2*(n:ℝ)-1))*Real.exp (ωC ε (w-t)) ∧
        (1-ε)*φ (t,b0Vchart n w) = (1-ε)*φ (toUV n (t,w)) := by
      have hw0 := hw.2.trans_lt hStar
      have hL := (b0Vchart_le_iff hn₁ (uEps_neg hεPos) hw0).mpr hw.1
      refine ⟨rfl,?_,rfl⟩
      rw [hG _ ⟨hL,b0Vchart_neg hw0⟩,bnc01_power_inverse hn₁ hw0,hFormula w ⟨hw.1,hw0⟩]
      have heq : ((2*n-1:ℕ):ℝ) = 2*(n:ℝ)-1 := by
        rw [Nat.cast_sub (by omega),Nat.cast_mul]
        norm_num
      rw [heq]
      simp only [ωC,show uEps ε+(w-t)=w by dsimp [t]; ring]
      rfl
    have hNeg := bndO1_common_cone_negative_trace hn htStar hStar hVcut.1
      (r := fun x => r (t,x)) (Ω := G) (φ := fun x => (1-ε)*φ (t,x))
      (R := fun w => r (toUV n (t,w))) (O := fun w => Real.exp (ωC ε (w-t)))
      (P := fun w => (1-ε)*φ (toUV n (t,w))) hNegativeTrace v hvStar
    have hvFull : v ∈ Icc t (H Vcut) := ⟨hv.1,hv.2.trans htTop.le⟩
    have hvS : v ∈ Icc uIn (H Vcut) := ⟨hTime.le.trans hv.1,hvFull.2⟩
    have hV : F₂ v ∈ Icc (b0VGamma n t) Vcut := by
      have hx := hChart.hg.mapsTo_inv hvS
      refine ⟨(bnc01_common_smooth hn₁ hStar).2.1.le_iff_le.mp ?_,hx.2⟩
      change H (b0VGamma n t) ≤ H (F₂ v)
      rw [show H (b0VGamma n t)=t from bnc01_common_centre hn₁ hStar htStar.le,
        hHright v hvS]
      exact hv.1
    have hInvEq : EqOn (invFunOn H (Icc (b0VGamma n t) Vcut)) F₂ (Icc t (H Vcut)) := by
      intro w hw
      have hsw : w ∈ Icc uIn (H Vcut) := ⟨hTime.le.trans hw.1,hw.2⟩
      have hV_w := hChart.hg.mapsTo_inv hsw
      have hLow : b0VGamma n t ≤ F₂ w := by
        apply (bnc01_common_smooth hn₁ hStar).2.1.le_iff_le.mp
        change H (b0VGamma n t) ≤ H (F₂ w)
        rw [show H (b0VGamma n t)=t from bnc01_common_centre hn₁ hStar htStar.le,
          hHright w hsw]
        exact hw.1
      have hInj : InjOn H (Icc (b0VGamma n t) Vcut) :=
        (bnc01_common_smooth hn₁ hStar).2.1.injective.injOn
      have hEq := hInj.leftInvOn_invFunOn
        (show F₂ w ∈ Icc (b0VGamma n t) Vcut from ⟨hLow,hV_w.2⟩)
      rwa [hHright w hsw] at hEq
    have hEqInv := hInvEq hvFull
    have hDataPos (x : ℝ) (hx : x ∈ Icc (b0VGamma n t) Vcut) :
        0 < paperChartLapse (Icc (b0VGamma n uIn) V0) Γ d.lapse (t,x) := by
      rw [(hData x hx).2.1]
      exact hGpos x hx
    obtain ⟨hLapseEq,hRadiusEq,hScalarEq⟩ :=
      bnc09_prescribed_rechart_trace hn₁ hTime hs.2 hs.1.le hStar htStar.le
        hVcut.1 hVcut.2 hDataPos v hvFull
    obtain ⟨hR,hW,hF⟩ := hNeg
    let Fc := invFunOn H (Icc (b0VGamma n t) Vcut)
    change r (t,Fc v) = r (toUV n (t,v)) at hR
    change Real.log (derivWithin Fc (Icc t (H Vcut)) v * G (Fc v)) =
      Real.log (Real.exp (ωC ε (v-t))) at hW
    change (1-ε)*φ (t,Fc v) = (1-ε)*φ (toUV n (t,v)) at hF
    dsimp only [Fc] at hR hW hF
    rw [derivWithin_congr hInvEq hEqInv,hEqInv,Real.log_exp] at hW
    rw [hEqInv] at hR hF
    change ΩB (t,v) = derivWithin F₂ (Icc t (H Vcut)) v *
      paperChartLapse (Icc (b0VGamma n uIn) V0) Γ d.lapse (t,F₂ v) at hLapseEq
    rw [hLapseEq,(hData _ hV).2.1]
    refine ⟨hRadiusEq.trans ((hData _ hV).1.trans ?_),hW,
      hScalarEq.trans ((hData _ hV).2.2.trans ?_)⟩
    · simpa only [rC,t,hshift] using hR
    · simpa only [φC,t,hshift] using hF
  let ωB := fun p => Real.log (ΩB p)
  have hSolExp : IsDoubleNullSolution 3 Λ D (fun p => Real.exp (ωB p)) rB φB :=
    GarfProv.solution_congr (fun p hp => Real.exp_log (hΩP p hp))
      (fun _ _ => rfl) (fun _ _ => rfl) hSol
  have hSolK := Model2.isDoubleNullSolution_mono hSolExp hKsub
    (Cext206.bn17_uniqueDiff (show t-δ<t by linarith) (show t<t+δ by linarith))
  have hRpos (p : ℝ × ℝ) (hp : p ∈ D) (hp' : p.1 < p.2) : 0 < rB p :=
    by
      have hc : H (b0VGamma n p.1) = p.1 :=
        bnc01_common_centre hn₁ hStar (hp.2.1.trans htStar.le)
      have hsC : H₁ (b0VGamma n p.1) = p.1 :=
        bnc01_common_centre hn₁ hs.2 (hp.2.1.trans hs.1.le)
      have hpOld := (hChart.mem hp).1
      have hps : p.2 ∈ Icc uIn (H Vcut) := ⟨hp.1.trans hp.2.2.1,hp.2.2.2⟩
      have hgt : b0VGamma n p.1 < F₂ p.2 := by
        apply (bnc01_common_smooth hn₁ hStar).2.1.lt_iff_lt.mp
        change H (b0VGamma n p.1) < H (F₂ p.2)
        rw [hc,hHright p.2 hps]
        exact hp'
      have hChartOld := (bndO1_source_chart hn₁ hTime hs.1.le hs.2 hVcut.1).2
      have hpMapped := (hChartOld.mem_image hpOld).1
      apply hRpositive (p.1,H₁ (F₂ p.2)) hpMapped
      change p.1 ≠ H₁ (F₂ p.2)
      rw [← hsC]
      exact ((bnc01_common_smooth hn₁ hs.2).2.1 hgt).ne
  have hNormal (u : ℝ) (hu' : u ∈ Icc uIn t) :
      rB (u,u)=0 ∧ partialV D rB (u,u)=1/2 ∧ ΩB (u,u)=1 ∧
      φB (u,u)=bncCentreDatum (b0c n) ε u := by
    obtain ⟨hr,hω,hrv,_,hf⟩ := hCen u hu'
    refine ⟨hr,hrv,hω,?_⟩
    change φB (u,u) = (1-ε)*phiCenterLog (b0c n) u at hf
    rw [hf]
    unfold phiCenterLog bncCentreDatum
    ring
  have hWidth : 0 < δL := by
    obtain ⟨hη,_,_,h⟩ := bnc0903_reference_interval (q := b0c n) hΛ hab hJ hu.2 hu1 hε
    change 0 < bncLeftWidth (b0c n) Λ uIn εa εb
    linarith
  refine ⟨?_,bnc0901B_logarithmic_left_strip (b0Par_c_pos n hn).le hΛ hε hJ
    hu1 hWidth le_rfl (show t ≤ H Vcut by linarith)
    hSol (fun p hp hp' => hRpos p (hTsub hp) hp') hNormal,
    ⟨hSol.2.2.2.2.1,hSol.2.2.1.log (fun p hp => (hΩP p hp).ne'),hSol.2.2.2.1⟩,?_⟩
  · intro a d' hd hdWidth ha hdEnd
    have hUD := uniqueDiffOn_centreTriangle hTime
    have hSolT := GtMisc.gt19_solution_two (Model2.isDoubleNullSolution_mono hSol hTsub hUD)
    have hCentreT (u : ℝ) (hu' : u ∈ Icc uIn t) :
        rB (u,u)=0 ∧ partialV (centreTriangle uIn t) rB (u,u)=1/2 ∧
        ΩB (u,u)=1 ∧ φB (u,u)=bncCentreDatum (b0c n) ε u := by
      obtain ⟨hr,hv,hΩ,hφ⟩ := hNormal u hu'
      have hp : (u,u) ∈ centreTriangle uIn t := ⟨hu'.1,le_rfl,hu'.2⟩
      rw [Model2.partialV_subset hTsub hUD hp
        (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hTsub hp))]
      exact ⟨hr,hv,hΩ,hφ⟩
    obtain ⟨hF,hNorm,_⟩ := bnc0901S_datumBounds (b0Par_c_pos n hn).le hε hJ
      hu1 hd ha (show a+d' ≤ uEps ε/2 by linarith [uEps_neg hεPos])
    exact bnc0901B_triangle hΛ hd ha hdEnd (hdWidth.trans (min_le_left _ _))
      hF hNorm hSolT (fun p hp hp' => hRpos p (hTsub hp) hp') hCentreT
  have hCentreK (u : ℝ) (hu' : u ∈ Icc (t-δ) t) :
      rB (u,u)=0 ∧ partialV (centreTriangle (t-δ) t) rB (u,u)=1/2 ∧ ωB (u,u)=0 ∧
        φB (u,u)=bncCentreDatum (b0c n) ε u := by
    obtain ⟨hr,hv,hO,hF⟩ := hNormal u ⟨htLeft.trans hu'.1,hu'.2⟩
    have hT : centreTriangle (t-δ) t ⊆ D :=
      fun _ hp => hTsub ⟨htLeft.trans hp.1,hp.2⟩
    have hp : (u,u) ∈ centreTriangle (t-δ) t := ⟨hu'.1,le_rfl,hu'.2⟩
    have hv' := Model2.partialV_subset hT (uniqueDiffOn_centreTriangle (by linarith))
      hp (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hT hp))
    exact ⟨hr,hv'.trans hv,by simp only [ωB,hO,Real.log_one],hF⟩
  have hPackage := And.intro hδ (And.intro hLoc (And.intro hw
    (And.intro hJets (And.intro hrS (And.intro hwS (And.intro hfS (And.intro hLocCone hUnique)))))))
  have hID := bnc09RpId_from_solution hPackage (GtMisc.gt19_solution_two hSolK)
    (fun p hp hp' => hRpos p (hKsub hp) hp') hCentreK hConeTrace
  refine ⟨⟨R,W,F,hLoc,hw,hrS,hwS,hfS,?_,hID⟩,?_⟩
  · intro v hv
    simpa only [rC,φC,ωC,t,hshift] using hLocCone v hv
  apply bnc09Thm_of_identified_corner hPackage (b0Par_c_pos n hn).le hΛ hu1 rfl hε hJ
    hWidth le_rfl hSolExp (fun p hp hp' => hRpos p (hTsub hp) hp') ?_ hKsub hID
  intro u hu'
  obtain ⟨hr,hv,hΩ,hF⟩ := hNormal u hu'
  exact ⟨hr,hv,(Real.exp_log (hΩP (u,u) (hTsub ⟨hu'.1,le_rfl,hu'.2⟩))).trans hΩ,hF⟩

end CriticalCollapse.BnChainC
