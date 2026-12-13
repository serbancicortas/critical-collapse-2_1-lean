module

public import CriticalCollapse.Proofs.BnChainC.PrescribedD6Corner
public import CriticalCollapse.Proofs.GtCt14e.Main
public import CriticalCollapse.Proofs.Gcc258.BncRoot
public import CriticalCollapse.Proofs.BnChainB.SharedBackwardRadius

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.FrontierBNC

open BnChainC Set Function B0 B0x287 B0ChainB BnChainA BnChainB DoubleNull Elem Eps290 GammaCe Gcc258 Loc4
  Geom LocRi191 NCData P51x289 RrChainC RrChainD Rrx294 B03265 Bnc181 CentreExt GGGou2
  SmallSet2.Unique
open scoped ContDiff

/-- Graph node BNC09-01B.
On every positive-width subtriangle of the source left strip, the actual
backward member equals the centre solution and inherits its regularity.
The source strip estimates hold up to the closed edges. -/
theorem bnc0901B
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
    let δL := bncLeftWidth (b0c n) Λ uIn εa εb
    let KL := max (bncKL3 (bncFamilyRadius (b0c n) Λ εa)
      (bncA2 (b0c n) εa) (bncA3 (b0c n) εa)) (4*(1+bncA2 (b0c n) εa))
    0 < δL ∧
    let H := bnc01CommonCoordinate n (uEps εa/4)
    ∀ ε ∈ Icc εa εb,
    let t := uEps ε
    let Vcut := invFunOn (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) Wret
    let D := kM uIn t (H Vcut)
    ∃ s ∈ Ioo t 0, ∃ ΩH rH φH : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (kM uIn t (bnc01CommonCoordinate n s Vcut)) ΩH rH φH ∧
      let χ := bnc01CommonCoordinate n s ∘ invFunOn H (Icc (b0VGamma n uIn) Vcut)
      let ΩB := paperChartLapse (Icc uIn (H Vcut)) χ ΩH
      let rB := paperChartField χ rH
      let φB := paperChartField χ φH
      IsDoubleNullSolution 3 Λ D ΩB rB φB ∧
      (∀ a d : ℝ, 0 < d → centreTriangle a (a+d) ⊆ leftStrip uIn t δL →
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
        (∀ w : List Bool, w.length=4 → |wordPartial D w rB p| ≤ 8*KL)) := by
  obtain ⟨U,hU,Vstar,hVstar,background⟩ :=
    bnc09_on_prescribed_d6_development n hn Λ hΛ eta heta heta1 C C_I C_H hC hCI hCH
  refine ⟨min U (1/2),lt_min hU (by norm_num),Vstar,hVstar,?_⟩
  intro uIn hu V0 hV0 Ω2 r φ hBG B F hΩ hR hφ
  have huU : uIn ∈ Ioo (-U) 0 :=
    ⟨(neg_le_neg (min_le_left U (1/2))).trans_lt hu.1,hu.2⟩
  have huAbs : |uIn| < 1 := by
    rw [abs_of_neg hu.2]
    have := (neg_le_neg (min_le_right U (1/2))).trans_lt hu.1
    linarith
  obtain ⟨εStar,hεStar,members⟩ := background uIn huU V0 hV0 Ω2 r φ hBG B F hΩ hR hφ
  refine ⟨εStar,hεStar,?_⟩
  intro Wret εa εb ε₂ P hab hJ δL KL
  have hWidth : 0 < δL := bnc0901B_source_width hab hu.2 huAbs hJ
  obtain ⟨_,_,_,_,_,member⟩ := members hab hJ
  refine ⟨hWidth,?_⟩
  intro H ε hε t Vcut D
  obtain ⟨s,hs,ΩH,rH,φH,hNative,hSolution,hTriangles,hEstimates,_⟩ := member ε hε
  refine ⟨s,hs,ΩH,rH,φH,hNative,hSolution,?_,hEstimates⟩
  intro a d hd hSub
  have hEdge := hSub (show (a,a+d) ∈ centreTriangle a (a+d) from
    ⟨le_rfl,le_add_of_nonneg_right hd.le,le_rfl⟩)
  have hGap : a+d-a ≤ δL := hEdge.2
  have hWidth' : d ≤ δL := by linarith
  exact hTriangles a d hd hWidth' hEdge.1.1 hEdge.1.2.2

/-- Graph node BNC09-01B, zero-width obstruction.
On a singleton triangle the within-domain radial derivative is zero, so
the centre solution class with prescribed radial derivative one is empty. -/
theorem bnc0901B_singleton_obstruction (Λ a : ℝ) (F : ℝ → ℝ) :
    ¬ ∃ S, S ∈ classUJ Λ F a 0 := by
  rintro ⟨S,hS⟩
  have hp : ((0,a) : ℝ × ℝ) ∈ deltaJ a 0 ∩ centreGamma := by
    simp [deltaJ, centreGamma]
  have hpoint : deltaJ a 0 = ({(0,a)} : Set (ℝ × ℝ)) := by
    ext ⟨ρ,t⟩
    simp only [deltaJ, mem_ofPred_eq, zero_div, mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hρ,hρ',ht,ht'⟩
      have he : ρ = 0 := le_antisymm hρ' hρ
      subst ρ
      exact ⟨rfl,by linarith⟩
    · rintro ⟨rfl,rfl⟩
      simp
  have hnorm := (hS.2.2.2.2.2.2.2 (0,a) hp).2.1
  have hacc : ¬ AccPt ((0,a) : ℝ × ℝ) (Filter.principal {((0,a) : ℝ × ℝ)}) := by
    rw [accPt_iff_nhds]
    intro h
    simpa using h Set.univ Filter.univ_mem
  rw [partialU,hpoint,fderivWithin_zero_of_not_accPt hacc] at hnorm
  simp at hnorm

/-- Graph node BNC09-01B, literal triangle range.
A singleton triangle belongs to the left strip at every centre point of that
strip, yet it cannot carry the required GT-CT-14 centre solution. -/
theorem bnc0901B_literal_triangle_obstruction
    {lo hi δ : ℝ} (hlo : lo ≤ hi) (hδ : 0 ≤ δ) (Λ : ℝ) (F : ℝ → ℝ) :
    ¬ ∀ a d : ℝ, centreTriangle a (a+d) ⊆ leftStrip lo hi δ →
      ∃ S, S ∈ classUJ Λ F a d := by
  intro literal
  apply bnc0901B_singleton_obstruction Λ lo F
  apply literal lo 0
  rintro ⟨u,v⟩ ⟨hu,huv,hv⟩
  have hvu : v ≤ lo := by simpa using hv
  refine ⟨⟨hu,huv,hvu.trans hlo⟩,?_⟩
  change v-u ≤ δ
  linarith

end CriticalCollapse.FrontierBNC
