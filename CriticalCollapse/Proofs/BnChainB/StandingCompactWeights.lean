module

public import CriticalCollapse.Proofs.BnChainB.RetainedSecondStripFamily
public import CriticalCollapse.Proofs.BnChainB.CompactAnomalyTrace
public import CriticalCollapse.Proofs.BnChainB.EarlyRadiusWeights
public import CriticalCollapse.Proofs.BnChainB.CoveringClosedRadial

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set B0 B0x287 B0ChainB BnChainA DoubleNull Elem Eps290 GammaCe Gcc258
  Geom LocRi191 NCData P51x289 RrChainC RrChainD Rrx294

/-- Graph node BNCD-W (BNCD-CLOSE §3.1 W1–W4). The compact weight
bounds hold on the actual early closed pieces of one prescribed
backward family at the inverse D6 cutoff. The anomaly bounds include
the three literal majorants and the actual one-sided log-slope jets.
The fixed-epsilon factors are bounded on the entire retained polygon. -/
theorem bncdW_on_standing_development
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
    ∃ εfam > 0,
    ∀ εa εb : ℝ, εa ≤ εb → Icc εa εb ⊆ Ioo 0 εfam →
    ∃ vStar ∈ Ioo (uEps εa) 0,
    let H := bnc01CommonCoordinate n vStar
    let W := min (min 1 ((kappaLN n (b0c n) Λ)/(2*C))*(4 : ℝ)^(-(b0c n^2+2))*V0/2) V0
    let cut := fun ε => Function.invFunOn (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) W
    let D := fun ε => kM uIn (uEps ε) (H (cut ε))
    let F := fun p : ℝ × ℝ => (p.1,H (b0Vchart n p.2))
    let RI := fun ε => regionIEps uIn (uEps ε) (b0c n) Λ ε
    let S1 := fun ε => firstStrip (b0c n) Λ uIn ε
    ∃ Ωε rε φε : ℝ → ℝ × ℝ → ℝ,
    (∀ ε ∈ Icc εa εb,
      IsDoubleNullSolution 3 Λ (D ε) (Ωε ε) (rε ε) (φε ε) ∧
      (∀ u ∈ Icc uIn (uEps ε), rε ε (u,u) = 0 ∧ Ωε ε (u,u) = 1 ∧
        partialV (D ε) (rε ε) (u,u) = 1/2 ∧
        hawkingMass Λ (D ε) (Ωε ε) (rε ε) (u,u) = 0 ∧
        φε ε (u,u) = (1-ε)*phiCenterLog (b0c n) u) ∧
      (∀ x ∈ Icc (b0VGamma n (uEps ε)) (cut ε),
        rε ε (uEps ε,H x) = r (uEps ε,x) ∧ φε ε (uEps ε,H x) = (1-ε)*φ (uEps ε,x))) ∧
    ∃ m > 0,
      (∀ ε ∈ Icc εa εb, ∀ p ∈ D ε, m ≤ partialV (D ε) (rε ε) p ∧
        m*(p.2-p.1) ≤ rε ε p ∧ ∀ δ > 0, δ ≤ p.2-p.1 → m*δ ≤ rε ε p) ∧
      (∀ a b c d e : ℝ, ∃ K > 0, ∀ ε ∈ Icc εa εb, ∀ p ∈ RI ε ∪ S1 ε,
        let w := |p.1|^a * |p.2|^b * |coordV n p.2|^c *
          |inverseEpsilonCurve (b0c n) Λ ε p.2|^d * (rε ε (F p))^e
        (0 ≤ e → w ≤ K) ∧
        (e < 0 → ∀ δ > 0, δ ≤ (F p).2-p.1 → w ≤ K*(m*δ)^e)) ∧
      (∃ A > 0, ∀ ε ∈ Icc εa εb,
        (∀ p ∈ RI ε,
          let c2 := b0c n ^ (2 : ℕ)
          let ρ := rε ε (F p)
          ε*ρ*(|uEps ε|/|p.2|)^(c2+1) ≤ A ∧
          ε*(|uEps ε|^(c2+2)*|p.2|^(-c2-2)+ρ^2*(|uEps ε|/|p.2|)^(2*c2+2)) ≤ A ∧
          ε*|uEps ε|^(c2+2)*|p.2|^(-c2-3) ≤ A) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          ∀ v ∈ Icc (uEps ε) (epsilonSeam (b0c n) Λ ε),
          |iteratedDerivWithin j (fun v' => ε*(2-ε) *
            Real.log (2 * partialV (b0D uIn) (fun q => r (toUV n q)) (uEps ε,v')))
            (Icc (uEps ε) (epsilonSeam (b0c n) Λ ε)) v| ≤ A)) ∧
      ∀ ε ∈ Icc εa εb, ∀ p ∈ D ε,
        |uEps ε|^(-20 : ℝ) ≤ (2 : ℝ)^(20/εa) ∧
        |p.1|^(-(1/2 : ℝ)) ≤ (2 : ℝ)^(1/(2*εa)) := by
  obtain ⟨UR,hUR,Vstar,hVstar,hRetained⟩ :=
    bncdZ_second_strip_on_standing_development n hn Λ hΛ eta heta heta1 C C_I C_H hC hCI hCH
  obtain ⟨UG,hUG,hGeometry⟩ := bncdW_early_pieces_in_common_polygon hn hΛ
  obtain ⟨UA,hUA,eA,heA,he16,hAnomaly⟩ := bncdW_compact_anomaly_trace hn hΛ
  let κ := kappaLN n (b0c n) Λ
  have hκ : 0 < κ := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
    dsimp [κ,kappaLN]
    positivity
  obtain ⟨UC,hUC,hCover⟩ := bn10_covering_closed_range hn κ C hκ hC
  let U := min (1/2) (min (min UR UG) (min UA UC))
  refine ⟨U,lt_min (by norm_num) (lt_min (lt_min hUR hUG) (lt_min hUA hUC)),Vstar,hVstar,?_⟩
  intro uIn hu V0 hV0 Ω2 r φ hBG B Approximants hΩ hR hφ
  have hU₁ : U ≤ 1/2 := min_le_left _ _
  have hU₂ : U ≤ min UR UG := (min_le_right _ _).trans (min_le_left _ _)
  have hU₃ : U ≤ min UA UC := (min_le_right _ _).trans (min_le_right _ _)
  have huR : uIn ∈ Ioo (-UR) 0 := ⟨(neg_le_neg (hU₂.trans (min_le_left _ _))).trans_lt hu.1,hu.2⟩
  have huG : uIn ∈ Ico (-UG) 0 := ⟨(neg_le_neg (hU₂.trans (min_le_right _ _))).trans hu.1.le,hu.2⟩
  have huA : uIn ∈ Ico (-UA) 0 := ⟨(neg_le_neg (hU₃.trans (min_le_left _ _))).trans hu.1.le,hu.2⟩
  have huC : |uIn| ≤ UC := by
    rw [abs_of_neg hu.2]
    exact (neg_le.mp hu.1.le).trans (hU₃.trans (min_le_right _ _))
  have huOne : -1 < uIn := by linarith [hu.1]
  have hCap : 0 < eps1 uIn := by
    unfold eps1
    have hAbs : |uIn| < 1 := by rw [abs_of_neg hu.2]; linarith
    exact one_div_pos.mpr (Real.logb_pos (by norm_num)
      ((lt_div_iff₀ (abs_pos.mpr hu.2.ne)).mpr (by simpa using hAbs)))
  obtain ⟨δ,hδ,hMembers⟩ :=
    hRetained uIn huR V0 hV0 Ω2 r φ hBG B Approximants hΩ hR hφ
  let εfam := min δ (min eA (eps1 uIn))
  refine ⟨εfam,lt_min hδ (lt_min heA hCap),?_⟩
  intro εa εb hab hRange
  have ha : 0 < εa := (hRange (show εa ∈ Icc εa εb from ⟨le_rfl,hab⟩)).1
  have hb : εb ≤ eA := (hRange (show εb ∈ Icc εa εb from ⟨hab,le_rfl⟩)).2.le.trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hab16 : εb ≤ 1/16 := hb.trans he16
  have hbOne : εb < 1 := hab16.trans_lt (by norm_num)
  have hRangeδ : Icc εa εb ⊆ Ioo 0 δ :=
    fun ε hε => ⟨(hRange hε).1,(hRange hε).2.trans_le (min_le_left _ _)⟩
  have hRangeTime : Icc εa εb ⊆ Ioo 0 (eps1 uIn) :=
    fun ε hε => ⟨(hRange hε).1,(hRange hε).2.trans_le
      ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨a,haLeast,vStar,hStar,hBounds⟩ :=
    hMembers (Icc εa εb) isCompact_Icc ⟨εa,le_rfl,hab⟩ hRangeδ
  have haEq : a = εa := le_antisymm (haLeast.2 ⟨le_rfl,hab⟩) haLeast.1.1
  subst a
  refine ⟨vStar,hStar,?_⟩
  intro H W cut D F RI S1
  obtain ⟨Ωε,rε,φε,hFamily,m,hm,M,hM,hRows⟩ := hBounds
  have hRadius (ε : ℝ) (hε : ε ∈ Icc εa εb) := (hRows ε hε).1
  have hExt : ∀ p ∈ regionExt uIn V0, 0 < partialV (regionExt uIn V0) r p :=
    fun p hp => (hBG.2.2.1 p hp).2.trans_le (hBG.2.2.1 p hp).1
  have hTime (ε : ℝ) (hε : ε ∈ Icc εa εb) : uEps ε ∈ Ico uIn 0 := by
    obtain ⟨h₁,h₂⟩ := (bn01_between_iff hu.2 huOne (hRangeTime hε).1).mpr (hRangeTime hε).2
    exact ⟨h₁.le,h₂⟩
  have hW : 0 ≤ W := (bn10_canonical_width (n := n) hκ hC hV0.1).1.le.trans
    (bn10_canonical_width (n := n) hκ hC hV0.1).2.1.le
  have hWidth (ε : ℝ) (hε : ε ∈ Icc εa εb) : W ≤ bnTildeV n uIn V0 Ω2 r ε V0 := by
    have hSmall : ε ∈ Ioc 0 (min 1 (eps1 uIn)) :=
      ⟨(hRangeTime hε).1,le_min (by linarith [hε.2]) (hRangeTime hε).2.le⟩
    have hDouble := (hCover huC hu.2 hV0.1 Ω2 r φ hBG ε hSmall).2
    change 2*W ≤ _ at hDouble
    linarith
  obtain ⟨hCut,_⟩ := bncdR_actual_cutoff_continuous hab ha hV0.1 hW
    hTime hBG.1.1 hExt hWidth
  have hInside (ε : ℝ) (hε : ε ∈ Icc εa εb) : MapsTo F (RI ε ∪ S1 ε) (D ε) :=
    hGeometry huG hStar.2 (hRangeTime hε).1 (hε.2.trans hab16)
      ((bn01_strictAntiOn.antitoneOn ha (hRangeTime hε).1 hε.1).trans hStar.1.le) (hCut hε).1
  have hNonneg (ε : ℝ) (hε : ε ∈ Icc εa εb) (p : ℝ × ℝ) (hp : p ∈ RI ε ∪ S1 ε) :
      0 ≤ rε ε (F p) :=
    (mul_nonneg hm.le (sub_nonneg.mpr (hInside ε hε hp).2.2.1)).trans
      (hRadius ε hε (F p) (hInside ε hε hp)).2.1
  have hUpper (ε : ℝ) (hε : ε ∈ Icc εa εb) (p : ℝ × ℝ) (hp : p ∈ RI ε ∪ S1 ε) :
      rε ε (F p) ≤ M := (hRows ε hε).2.2 p hp
  refine ⟨Ωε,rε,φε,hFamily,m,hm,hRadius,?_,?_,?_⟩
  · intro a b c d e
    obtain ⟨K,hK,hCoordinate⟩ := bncdW_early_coordinate_monomials (n := n) (uIn := uIn)
      hΛ (b0Par_c_pos n hn).ne' ha hbOne a b c d
    refine ⟨max K (K*M^e),hK.trans_le (le_max_left _ _),?_⟩
    intro ε hε p hp w
    have hB := hCoordinate ε hε p hp
    constructor
    · intro he
      exact (mul_le_mul hB (Real.rpow_le_rpow (hNonneg ε hε p hp) (hUpper ε hε p hp) he)
        (Real.rpow_nonneg (hNonneg ε hε p hp) _) hK.le).trans (le_max_right _ _)
    · intro he δ hδ hGap
      exact mul_le_mul (hB.trans (le_max_left _ _))
        (Real.rpow_le_rpow_of_nonpos (mul_pos hm hδ)
          ((hRadius ε hε (F p) (hInside ε hε hp)).2.2 δ hδ hGap) he.le)
        (Real.rpow_nonneg (hNonneg ε hε p hp) _) (hK.le.trans (le_max_left _ _))
  · obtain ⟨A,hA,hJet⟩ := hAnomaly uIn huA (hBG.1.2.1 4).2.1
      (fun p hp => (by norm_num : (0 : ℝ) < 1/2).trans_le (hBG.2.1 p hp).2.1)
      εa εb ha hb hRangeTime huOne
    obtain ⟨b,hb0,hBand⟩ := bncdW_early_coordinate_bands (n := n) (uIn := uIn)
      hΛ (b0Par_c_pos n hn).ne' ha hbOne
    let c2 := b0c n ^ (2 : ℕ)
    obtain ⟨L,_,hL⟩ := bncdW_anomaly_majorants εa εb |uIn| b |uIn| M c2 c2 ha hb0
    refine ⟨max A L,hA.trans_le (le_max_left _ _),?_⟩
    intro ε hε
    constructor
    · intro p hp
      have hAbs : |uEps ε| ≤ |uIn| := by
        rw [abs_of_neg (hTime ε hε).2,abs_of_neg hu.2]
        exact neg_le_neg (hTime ε hε).1
      obtain ⟨h₁,h₂,h₃⟩ := hL ε hε |uEps ε| ⟨le_rfl,hAbs⟩ |p.2|
        ((hBand ε hε).1 p hp).2.1 (rε ε (F p))
        ⟨hNonneg ε hε p (Or.inl hp),hUpper ε hε p (Or.inl hp)⟩ c2 ⟨le_rfl,le_rfl⟩
      exact ⟨h₁.trans (le_max_right _ _),h₂.trans (le_max_right _ _),h₃.trans (le_max_right _ _)⟩
    · intro j hj₁ hj₃ v hv
      exact (hJet ε hε j hj₁ hj₃ v hv).trans (le_max_left _ _)
  · intro ε hε p hp
    have huNeg := hp.2.1.trans_lt (hTime ε hε).2
    exact bncdW_fixed_epsilon ha hε (by
      rw [abs_of_neg (hTime ε hε).2,abs_of_neg huNeg]
      exact neg_le_neg hp.2.1)

end CriticalCollapse.BnChainB
