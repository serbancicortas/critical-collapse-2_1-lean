module

public import CriticalCollapse.Proofs.BnChainB.StandingBackwardRadius
public import CriticalCollapse.Proofs.BnChainB.StandingSecondStripRows
public import CriticalCollapse.Proofs.BnChainB.EarlyRadiusFromStrip

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set B0 B0x287 B0ChainB BnChainA DoubleNull Elem Eps290 GammaCe Gcc258
  Geom LocRi191 NCData P51x289 RrChainC RrChainD Rrx294

/-- Graph nodes BN-05, BNCD-R, BNCD-Z and BNCD-W (BNCD-CLOSE §§3.1–3.3).
On the standing background with its exterior approximants, the
retained inverse D6 cutoff has a single compact-parameter family
with both the radius lower bounds and the H5 second-strip rows.
The same H5 constant also bounds the radius on the earlier pieces. -/
theorem bncdZ_second_strip_on_standing_development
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
    ∃ δ > 0,
    ∀ E : Set ℝ, IsCompact E → E.Nonempty → E ⊆ Ioo 0 δ →
    ∃ εa, IsLeast E εa ∧ ∃ vStar ∈ Ioo (uEps εa) 0,
    let H := bnc01CommonCoordinate n vStar
    let W := min (min 1 ((kappaLN n (b0c n) Λ)/(2*C))*(4 : ℝ)^(-(b0c n^2+2))*V0/2) V0
    let cut := fun ε => Function.invFunOn (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) W
    let X := H ∘ cut
    let D := fun ε => kM uIn (uEps ε) (X ε)
    ∃ Ωε rε φε : ℝ → ℝ × ℝ → ℝ,
    (∀ ε ∈ E,
      IsDoubleNullSolution 3 Λ (D ε) (Ωε ε) (rε ε) (φε ε) ∧
      (∀ u ∈ Icc uIn (uEps ε), rε ε (u,u) = 0 ∧ Ωε ε (u,u) = 1 ∧
        partialV (D ε) (rε ε) (u,u) = 1/2 ∧
        hawkingMass Λ (D ε) (Ωε ε) (rε ε) (u,u) = 0 ∧
        φε ε (u,u) = (1-ε)*phiCenterLog (b0c n) u) ∧
      (∀ x ∈ Icc (b0VGamma n (uEps ε)) (cut ε),
        rε ε (uEps ε,H x) = r (uEps ε,x) ∧ φε ε (uEps ε,H x) = (1-ε)*φ (uEps ε,x))) ∧
    ∃ m > 0, ∃ M ≥ (1 : ℝ), ∀ ε ∈ E,
      (∀ p ∈ D ε, m ≤ partialV (D ε) (rε ε) p ∧ m*(p.2-p.1) ≤ rε ε p ∧
        ∀ d > 0, d ≤ p.2-p.1 → m*d ≤ rε ε p) ∧
      (∀ p ∈ Icc uIn (uEps ε) ×ˢ Icc (H (epsilonVSeam n (b0c n) Λ ε)) (H 0),
        M⁻¹ ≤ Ωε ε p ∧ Ωε ε p ≤ M ∧ 0 ≤ rε ε p ∧ rε ε p ≤ M ∧
        |partialV (D ε) (rε ε) p| + |partialV (D ε) (φε ε) p| +
          |partialV (D ε) (fun q => Real.log (Ωε ε q)) p| ≤ M) ∧
      ∀ p ∈ regionIEps uIn (uEps ε) (b0c n) Λ ε ∪ firstStrip (b0c n) Λ uIn ε,
        rε ε (p.1,H (b0Vchart n p.2)) ≤ M := by
  classical
  obtain ⟨UB,hUB,VB,hVB,hSource⟩ :=
    bn05_bncdR_on_standing_development n hn Λ hΛ eta heta heta1 C C_I C_H hC hCI hCH
  obtain ⟨UH,hUH,_,eH,heH,heH16,CG,hCG,hH5⟩ := bncdZ_H5_on_prescribed_retained_family hn hΛ heta heta1
  obtain ⟨UE,hUE,hEarlyRadius⟩ := bncdW_early_radius_from_second_strip hn hΛ
  let U := min (1/2) (min UB (min UH UE))
  let Vstar := min VB 1
  refine ⟨U,lt_min (by norm_num) (lt_min hUB (lt_min hUH hUE)),Vstar,lt_min hVB one_pos,?_⟩
  intro uIn hu
  have hUB' : U ≤ UB := (min_le_right _ _).trans (min_le_left _ _)
  have hLate : U ≤ min UH UE := (min_le_right _ _).trans (min_le_right _ _)
  have hUH' : U ≤ UH := hLate.trans (min_le_left _ _)
  have hUE' : U ≤ UE := hLate.trans (min_le_right _ _)
  have huB : uIn ∈ Ioo (-UB) 0 := ⟨(neg_le_neg hUB').trans_lt hu.1,hu.2⟩
  have huH : uIn ∈ Ico (-UH) 0 := ⟨(neg_le_neg hUH').trans hu.1.le,hu.2⟩
  have huE : uIn ∈ Ico (-UE) 0 := ⟨(neg_le_neg hUE').trans hu.1.le,hu.2⟩
  have huOne : -1 < uIn := by
    have hUhalf : U ≤ 1/2 := min_le_left _ _
    linarith [hu.1]
  obtain ⟨_,_,hFamily⟩ := hSource uIn huB
  intro V0 hV0 Ω2 r φ hBG B F hΩ hR hφ
  obtain ⟨δ,hδ,hMembers⟩ := hFamily V0 ⟨hV0.1,hV0.2.trans (min_le_left _ _)⟩ Ω2 r φ hBG B F hΩ hR hφ
  have hCap : 0 < eps1 uIn := by
    unfold eps1
    have hAbs : |uIn| < 1 := by rw [abs_of_neg hu.2]; linarith
    exact one_div_pos.mpr (Real.logb_pos (by norm_num)
      ((lt_div_iff₀ (abs_pos.mpr hu.2.ne)).mpr (by simpa using hAbs)))
  let εfam := min eH (eps1 uIn)
  refine ⟨min δ εfam,lt_min hδ (lt_min heH hCap),?_⟩
  intro E hE hNe hRange
  have hRange' : E ⊆ Ioo 0 δ := fun ε hε =>
    ⟨(hRange hε).1,(hRange hε).2.trans_le (min_le_left _ _)⟩
  obtain ⟨εa,hLeast,vStar,hStar,m,hm,hEach⟩ := hMembers E hE hNe hRange'
  obtain ⟨εb,hGreatest⟩ := hE.exists_isGreatest hNe
  have ha : 0 < εa := (hRange hLeast.1).1
  have hb : εb < εfam := (hRange hGreatest.1).2.trans_le (min_le_right _ _)
  obtain ⟨K,hK,B₁,hB₁,hM,hRows⟩ := hH5 uIn huH V0 ⟨hV0.1,hV0.2.trans (min_le_right _ _)⟩
    Ω2 r φ hBG.1 hBG.2.2.1 vStar hStar.2 εa εb εfam ha hb le_rfl
  refine ⟨εa,hLeast,vStar,hStar,?_⟩
  intro H W cut X D
  have hPick (ε : ℝ) : ∃ Ωε rε φε : ℝ × ℝ → ℝ, ε ∈ E →
      cut ε ∈ Icc 0 V0 ∧
      IsDoubleNullSolution 3 Λ (D ε) Ωε rε φε ∧
      (∀ u ∈ Icc uIn (uEps ε), rε (u,u) = 0 ∧ Ωε (u,u) = 1 ∧
        partialV (D ε) rε (u,u) = 1/2 ∧ hawkingMass Λ (D ε) Ωε rε (u,u) = 0 ∧
        φε (u,u) = (1-ε)*phiCenterLog (b0c n) u) ∧
      (∀ x ∈ Icc (b0VGamma n (uEps ε)) (cut ε),
        rε (uEps ε,H x) = r (uEps ε,x) ∧ φε (uEps ε,H x) = (1-ε)*φ (uEps ε,x)) ∧
      (∀ p ∈ D ε, m ≤ partialV (D ε) rε p ∧ m*(p.2-p.1) ≤ rε p ∧
        ∀ d > 0, d ≤ p.2-p.1 → m*d ≤ rε p) := by
    by_cases he : ε ∈ E
    · obtain ⟨s,hs,K,O,G,XL,d,_,_,_,Γ,hΓ,_,_,_,hcut,_,_,_,_,_,_,_,_,_,_,_,_,hS,hC,hT,hB⟩ :=
        hEach ε he
      exact ⟨_,_,_,fun _ => ⟨hcut,hS,hC,hT,hB⟩⟩
    · exact ⟨0,0,0,fun h => (he h).elim⟩
  choose Ωε rε φε hChosen using hPick
  refine ⟨Ωε,rε,φε,fun ε he => ⟨(hChosen ε he).2.1,(hChosen ε he).2.2.1,
    (hChosen ε he).2.2.2.1⟩,m,hm,_,hM,?_⟩
  intro ε he
  obtain ⟨hCut,hSol,hCentre,hTrace,hRadius⟩ := hChosen ε he
  have hEarly : uEps ε ≤ vStar :=
    (bn01_strictAntiOn.antitoneOn ha (hRange he).1 (hLeast.2 he)).trans hStar.1.le
  have hPos (p : ℝ × ℝ) (hp : p ∈ D ε) (hpC : p ∉ centerLine) : 0 < rε ε p := by
    exact (mul_pos hm (sub_pos.mpr (lt_of_le_of_ne hp.2.2.1 hpC))).trans_le (hRadius p hp).2.1
  have hCentre' (p : ℝ × ℝ) (hp : p ∈ D ε ∩ centerLine) :
      rε ε p = 0 ∧ partialV (D ε) (rε ε) p = 1/2 ∧ Ωε ε p = 1 ∧
        φε ε p = phiCenterLog (cEps (b0c n) ε) p.1 := by
    have hEq : p.1 = p.2 := hp.2
    have h := hCentre p.1 ⟨hp.1.1,hp.1.2.1⟩
    have hpEq : (p.1,p.1) = p := Prod.ext rfl hEq
    rw [hpEq] at h
    refine ⟨h.1,h.2.2.1,h.2.1,?_⟩
    rw [h.2.2.2.2]
    unfold phiCenterLog cEps
    ring
  have hSlope (y : ℝ) (hy : y ∈ Icc (uEps ε) (X ε)) : 0 < partialV (D ε) (rε ε) (uEps ε,y) := by
    exact hm.trans_le (hRadius (uEps ε,y) ⟨
      ((bn01_between_iff hu.2 huOne (hRange he).1).mpr
        ((hRange he).2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).1.le,
      le_rfl,hy.1,hy.2⟩).1
  have hStrip := hRows ε ⟨hLeast.2 he,hGreatest.2 he⟩ hEarly (cut ε) hCut _ _ _
    hSol hPos hCentre' hSlope hTrace
  have he16 : ε ≤ (1:ℝ)/16 := (hRange he).2.le.trans
    (((min_le_right _ _).trans (min_le_left _ _)).trans heH16)
  refine ⟨hRadius,hStrip,hEarlyRadius huE hStar.2 (hRange he).1 he16 hEarly hCut.1
    (hSol.2.2.2.1.differentiableOn (by norm_num)) (fun p hp => hm.trans_le (hRadius p hp).1)
    (fun p hp => (hStrip p hp).2.2.2.1)⟩

end CriticalCollapse.BnChainB
