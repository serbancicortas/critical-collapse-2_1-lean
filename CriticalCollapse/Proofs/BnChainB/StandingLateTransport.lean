module

public import CriticalCollapse.Proofs.BnChainB.StandingZeroth
public import CriticalCollapse.Proofs.BnChainB.ActualPolygon
public import CriticalCollapse.Proofs.BnChainB.CompactConeBackground
public import CriticalCollapse.Proofs.BnChainB.CommonConeJetBounds
public import CriticalCollapse.Proofs.BnChainB.AmbientClosure
public import CriticalCollapse.Proofs.BnChainB.StandingNearCentreJets
public import CriticalCollapse.Proofs.BnChainC.EarlyStripInitialJets
public import CriticalCollapse.Proofs.BnChainC.EarlyStripTransport
public import CriticalCollapse.Proofs.Prio18.ConeContinuity

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set Function B0 B0x287 B0ChainB BnChainA DoubleNull Elem Eps290 GammaCe Gcc258
  Geom LocRi191 NCData P51x289 RrChainC RrChainD Rrx294

/-- Graph nodes BNCD-TU and BNCD-ALG (BNCD-CLOSE §§3.6–3.7).
Transport the actual prescribed cone jets on the second strip and
exterior. On the early pieces the identified centre strip supplies
the complementary initial data. The mixed field equations then give
the bounds on each closed piece away from the centre neighbourhood. -/
theorem bncdTU_on_standing_development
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
    let z := fun ε => H (epsilonVSeam n (b0c n) Λ ε)
    ∃ Ωε rε φε : ℝ → ℝ × ℝ → ℝ,
    (∀ ε ∈ E,
      IsDoubleNullSolution 3 Λ (D ε) (Ωε ε) (rε ε) (φε ε) ∧
      (∀ u ∈ Icc uIn (uEps ε), rε ε (u,u) = 0 ∧ Ωε ε (u,u) = 1 ∧
        partialV (D ε) (rε ε) (u,u) = 1/2 ∧
        hawkingMass Λ (D ε) (Ωε ε) (rε ε) (u,u) = 0 ∧
        φε ε (u,u) = (1-ε)*phiCenterLog (b0c n) u) ∧
      (∀ x ∈ Icc (b0VGamma n (uEps ε)) (cut ε),
        rε ε (uEps ε,H x) = r (uEps ε,x) ∧ φε ε (uEps ε,H x) = (1-ε)*φ (uEps ε,x))) ∧
    (∀ d > 0, ∃ Cmix > 0, ∀ ε ∈ E, ∀ Q : Set (ℝ × ℝ),
      Q ⊆ D ε → UniqueDiffOn ℝ Q → ∀ p ∈ Q, d ≤ p.2-p.1 →
      ∀ j : ℕ, j ≤ 2 →
        |partialU Q ((partialV Q)^[j] (rε ε)) p| ≤ Cmix ∧
        |partialU Q ((partialV Q)^[j] (φε ε)) p| ≤ Cmix ∧
        |partialU Q ((partialV Q)^[j] (fun q => Real.log (Ωε ε q))) p| ≤ Cmix ∧
        |partialU Q ((partialV Q)^[j] (Ωε ε)) p| ≤ Cmix) ∧
    (∃ K > 0, ∀ ε ∈ E, ∀ a b : ℝ,
      ((a = z ε ∧ b = H 0) ∨ (a = H 0 ∧ b = X ε) ∨ (a = z ε ∧ b = X ε)) →
      let Q := Icc uIn (uEps ε) ×ˢ Icc a b
      ∀ p ∈ Q,
      (∀ j : ℕ, j ≤ 3 →
        (|((partialV Q)^[j] (rε ε)) p|+
          |((partialV Q)^[j] (φε ε)) p|+
          |((partialV Q)^[j] (fun q => Real.log (Ωε ε q))) p| ≤ K) ∧
        |((partialV Q)^[j] (Ωε ε)) p| ≤ K) ∧
      (∀ j : ℕ, j ≤ 2 →
        |partialU Q ((partialV Q)^[j] (rε ε)) p| ≤ K ∧
        |partialU Q ((partialV Q)^[j] (φε ε)) p| ≤ K ∧
        |partialU Q ((partialV Q)^[j] (fun q => Real.log (Ωε ε q))) p| ≤ K ∧
        |partialU Q ((partialV Q)^[j] (Ωε ε)) p| ≤ K)) := by
  obtain ⟨UZ,hUZ,Vstar,hVstar,hZ⟩ :=
    bncdZ_on_standing_development n hn Λ hΛ eta heta heta1 C C_I C_H hC hCI hCH
  obtain ⟨US,hUS,eS,heS,heS16,hLate⟩ := bncdTU_retained_late_clearance hn hΛ
  let U := min UZ (min US (1/2))
  refine ⟨U,lt_min hUZ (lt_min hUS (by norm_num)),Vstar,hVstar,?_⟩
  intro uIn hu V0 hV0 Ω2 r φ hBG B F hΩ hR hφ
  have huZ : uIn ∈ Ioo (-UZ) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans_lt hu.1,hu.2⟩
  have huS : uIn ∈ Ico (-US) 0 :=
    ⟨((neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans_lt hu.1).le,hu.2⟩
  have hu1 : -1 < uIn := by
    have h := (neg_le_neg ((min_le_right _ _).trans (min_le_right _ _))).trans_lt hu.1
    linarith
  have hCap : 0 < eps1 uIn := by
    unfold eps1
    have hAbs : |uIn| < 1 := by rw [abs_of_neg hu.2]; linarith
    exact one_div_pos.mpr (Real.logb_pos (by norm_num)
      ((lt_div_iff₀ (abs_pos.mpr hu.2.ne)).mpr (by simpa using hAbs)))
  obtain ⟨δ,hδ,hFamily⟩ := hZ uIn huZ V0 hV0 Ω2 r φ hBG B F hΩ hR hφ
  refine ⟨min δ (min eS (eps1 uIn)),lt_min hδ (lt_min heS hCap),?_⟩
  intro E hE hNonempty hRange
  have hE' : E ⊆ Ioo 0 δ := fun e he =>
    ⟨(hRange he).1,(hRange he).2.trans_le (min_le_left _ _)⟩
  obtain ⟨εa,hLeast,vStar,hStar,Ωε,rε,φε,hMember,hCut,hRadius, M,hM,hBounds⟩ :=
    hFamily E hE hNonempty hE'
  obtain ⟨εb,hGreatest⟩ := hE.exists_isGreatest hNonempty
  refine ⟨εa,hLeast,vStar,hStar,?_⟩
  intro H W cut X D z
  have hn₁ : 1 ≤ n := by omega
  have hMono : StrictMono H := (bnc01_common_smooth hn₁ hStar.2).2.1
  have ha : 0 < εa := (hRange hLeast.1).1
  have hb : εb ≤ eS :=
    (hRange hGreatest.1).2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεcap (ε : ℝ) (hε : ε ∈ E) : ε < eps1 uIn :=
    (hRange hε).2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hJ (ε : ℝ) (hε : ε ∈ E) : ε ∈ Icc εa εb :=
    ⟨hLeast.2 hε,hGreatest.2 hε⟩
  have hTime : ∀ ε ∈ Icc εa εb, uIn < uEps ε := by
    intro ε he
    exact ((bn01_between_iff hu.2 hu1 (ha.trans_le he.1)).mpr
      (he.2.trans_lt (hεcap εb hGreatest.1))).1
  classical
  -- Outside E the cutoff has no role in the estimates.
  let cutJ := fun ε => if ε ∈ E then cut ε else 0
  have hcutJ : ∀ ε ∈ Icc εa εb, 0 ≤ cutJ ε := by
    intro ε _
    by_cases he : ε ∈ E
    · simpa only [cutJ,ite_eq_left he] using (hCut ε he).1.le
    · simp [cutJ,he]
  obtain ⟨d,hd,hGap,_⟩ := hLate uIn huS εa εb (hLeast.2 hGreatest.1) ha hb
    hTime vStar hStar cutJ hcutJ
  have hWidths (ε : ℝ) (he : ε ∈ E) :
      uEps ε < z ε ∧ z ε < X ε ∧ d ≤ z ε-uEps ε := by
    have h := hGap ε (hJ ε he)
    change _ ∧ z ε < H (cutJ ε) ∧ _ at h
    rw [show cutJ ε = cut ε from ite_eq_left he] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  have hEarly (ε : ℝ) (he : ε ∈ E) : uEps ε ≤ uEps εa :=
    bn01_strictAntiOn.antitoneOn ha (hRange he).1 (hLeast.2 he)
  have hX (ε : ℝ) (he : ε ∈ E) : uEps ε < X ε :=
    (hWidths ε he).1.trans (hWidths ε he).2.1
  have hCutTop (ε : ℝ) (he : ε ∈ E) : X ε ≤ H V0 := hMono.monotone (hCut ε he).2
  have hSub (ε : ℝ) (he : ε ∈ E) :
      Icc uIn (uEps ε) ×ˢ Icc (z ε) (X ε) ⊆ D ε :=
    fun _ hp => ⟨hp.1.1,hp.1.2,hp.1.2.trans ((hWidths ε he).1.le.trans hp.2.1),hp.2.2⟩
  have hBgSlope := Prio18.bnc02_background_slope hn hu.2 hV0.1 hBG.1.1
    (fun p hp => (hBG.2.1 p hp).2.1)
    (fun p hp => (hBG.2.2.1 p hp).2.trans_le (hBG.2.2.1 p hp).1)
  have hPaperCentre :=
    (NonColl.nonCollapsingDataDefinition_smoothPaperBackground hn hΛ hu.2 hV0.1 hBG.1).2
  let P := kM uIn (uEps εa) (H V0)
  let G := invFunOn H (Icc (b0VGamma n uIn) V0)
  obtain ⟨hBg,hPositive,hCentre⟩ := bncdTU_background_on_common_polygon hn₁
    (hTime εa (hJ εa hLeast.1)) hStar.1 hStar.2 hV0.1 hBG.1.1 hBgSlope
    (fun u hu => by
      have hu₀ := hu.2.trans_lt (hStar.1.trans hStar.2)
      exact ⟨(hPaperCentre.2 (u,u) ⟨hu.1,le_rfl,hu₀⟩ rfl).2.2.2.2.1,
        (hBG.1.2.2 u ⟨hu.1,hu₀⟩).2.2.2⟩)
  have hChart := (bndO1_source_chart hn₁ (hTime εa (hJ εa hLeast.1))
    hStar.1.le hStar.2 hV0.1.le).2
  have hSol (ε : ℝ) (he : ε ∈ E) := (hMember ε he).1
  have hCone (ε : ℝ) (he : ε ∈ E) (x : ℝ) (hx : x ∈ Icc (uEps ε) (X ε)) :
      (uEps ε,x) ∈ P ∩ D ε :=
    ⟨⟨(hTime ε (hJ ε he)).le,hEarly ε he,hx.1,hx.2.trans (hCutTop ε he)⟩,
      ⟨(hTime ε (hJ ε he)).le,le_rfl,hx.1,hx.2⟩⟩
  obtain ⟨A,hA,hJets⟩ := bncdTU_common_cone_jet_bounds
    (P := P) (v := uEps) (z := uEps) (X := X) (D := D)
    hE (isCompact_kM _ _ _) hBg hPositive
    (fun ε he => ⟨le_rfl,hX ε he⟩) hSol hCone
    (fun ε he x hx => by
      have hix : x ∈ Icc uIn (H V0) :=
        ⟨(hTime ε (hJ ε he)).le.trans hx.1,hx.2.trans (hCutTop ε he)⟩
      have hInv : H (G x) = x := hChart.hg.rightInvOn hix
      have hV : G x ∈ Icc (b0VGamma n (uEps ε)) (cut ε) := by
        refine ⟨hMono.le_iff_le.mp ?_,hMono.le_iff_le.mp ?_⟩
        · change H (b0VGamma n (uEps ε)) ≤ H (G x)
          rw [show H (b0VGamma n (uEps ε)) = uEps ε from
            bnc01_common_centre hn₁ hStar.2 ((hEarly ε he).trans hStar.1.le),hInv]
          exact hx.1
        · rw [hInv]
          exact hx.2
      have h := (hMember ε he).2.2 (G x) hV
      change rε ε (uEps ε,H (G x)) = r (uEps ε,G x) ∧
        φε ε (uEps ε,H (G x)) = (1-ε)*φ (uEps ε,G x) at h
      rw [hInv] at h
      exact h)
    (fun ε he => by
      have ht : uEps ε ∈ Icc uIn (uEps εa) := ⟨(hTime ε (hJ ε he)).le,hEarly ε he⟩
      exact ⟨(hCentre _ ht).1,
        ((hMember ε he).2.1 _ ⟨ht.1,le_rfl⟩).2.1,(hCentre _ ht).2⟩)
  obtain ⟨m,hm,hLower⟩ := hRadius
  let L := max 0 (H V0-uIn)
  have hL : 0 ≤ L := le_max_left _ _
  obtain ⟨U₁,hU₁,hU1⟩ := bncdU1_of_bounds Λ m M L hm hM hL
  have hUBound (ε : ℝ) (he : ε ∈ E) (p : ℝ × ℝ) (hp : p ∈ D ε) :
      |partialU (D ε) (rε ε) p| + |partialU (D ε) (φε ε) p| +
        |partialU (D ε) (fun q => Real.log (Ωε ε q)) p| ≤ U₁ := by
    have ht := hTime ε (hJ ε he)
    have hGeom := bncdU1_polygon_geometry ht (hX ε he)
    have hCen := (hMember ε he).2.1
    have hReg := bncdU1_polygon_centre ht (hX ε he) (hSol ε he)
      (fun u hu => (hCen u ⟨hu.1,hu.2.1⟩).1)
      (fun u hu => (hCen u ⟨hu.1,hu.2.1⟩).2.2.2.1)
      (fun p hp => (hBounds ε he p hp).2.2.1)
    apply hU1 (X ε) (D ε) (Ωε ε) (rε ε) (φε ε) (hSol ε he) hGeom.1 hReg
      (fun u hu => (hCen u ⟨hu.1,hu.2.1⟩).2.1) ?_ (hLower ε he) (hBounds ε he) p hp
    intro q hq
    obtain ⟨hl,hr,hLen,hRay⟩ := hGeom.2.2 q hq
    exact ⟨hl,hr,hLen.trans ((sub_le_sub_right (hCutTop ε he) _).trans
      (le_max_right _ _)),hRay⟩
  let N := M+U₁+1
  have hN : 1 ≤ N := by dsimp [N]; linarith
  have hFirst (ε : ℝ) (he : ε ∈ E) (p : ℝ × ℝ) (hp : p ∈ D ε) :
      |rε ε p| ≤ N ∧ |Ωε ε p| ≤ N ∧ |partialU (D ε) (rε ε) p| ≤ N ∧
      |partialU (D ε) (φε ε) p| ≤ N ∧
      |partialU (D ε) (fun q => Real.log (Ωε ε q)) p| ≤ N ∧
      |partialV (D ε) (rε ε) p| ≤ N ∧ |partialV (D ε) (φε ε) p| ≤ N ∧
      |partialV (D ε) (fun q => Real.log (Ωε ε q)) p| ≤ N := by
    have hz := hBounds ε he p hp
    have hu := hUBound ε he p hp
    have hΩ := (hSol ε he).2.2.2.2.2.1 p hp
    rw [abs_of_nonneg hz.2.2.1,abs_of_pos hΩ]
    dsimp [N]
    refine ⟨by linarith [hz.2.2.2.1],by linarith [hz.2.1],?_,?_,?_,?_,?_,?_⟩
    all_goals linarith [hz.2.2.2.2,
      abs_nonneg (partialU (D ε) (rε ε) p),
      abs_nonneg (partialU (D ε) (φε ε) p),
      abs_nonneg (partialU (D ε) (fun q => Real.log (Ωε ε q)) p),
      abs_nonneg (partialV (D ε) (rε ε) p),
      abs_nonneg (partialV (D ε) (φε ε) p),
      abs_nonneg (partialV (D ε) (fun q => Real.log (Ωε ε q)) p),
      abs_nonneg (φε ε p)]
  obtain ⟨K,hK,hTransport⟩ := bncdALG_ambient_rectangle Λ (m*d) N A (-uIn)
    (mul_pos hm hd) hN hA.le
  have hAmbient : ∀ ε ∈ E, ∀ p ∈ Icc uIn (uEps ε) ×ˢ Icc (z ε) (X ε),
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        (|((partialV (D ε))^[j] (rε ε)) p|+
          |((partialV (D ε))^[j] (φε ε)) p|+
          |((partialV (D ε))^[j] (fun q => Real.log (Ωε ε q))) p| ≤ K) ∧
        |((partialV (D ε))^[j] (Ωε ε)) p| ≤ K) ∧
      (∀ j : ℕ, j ≤ 2 →
        |partialU (D ε) ((partialV (D ε))^[j] (rε ε)) p| ≤ K ∧
        |partialU (D ε) ((partialV (D ε))^[j] (φε ε)) p| ≤ K ∧
        |partialU (D ε) ((partialV (D ε))^[j] (fun q => Real.log (Ωε ε q))) p| ≤ K ∧
        |partialU (D ε) ((partialV (D ε))^[j] (Ωε ε)) p| ≤ K) := by
    intro ε he
    apply hTransport uIn (uEps ε) (z ε) (X ε) (D ε) (Ωε ε) (rε ε) (φε ε)
      (hTime ε (hJ ε he)) (hWidths ε he).2.1
      (by linarith [uEps_neg (hRange he).1]) (hSol ε he) (hSub ε he)
    · intro p hp
      have hGap' : d ≤ p.2-p.1 :=
        (hWidths ε he).2.2.trans (sub_le_sub hp.2.1 hp.1.2)
      exact (hLower ε he p (hSub ε he hp)).2.2 d hd hGap'
    · intro p hp
      obtain ⟨hr,hΩ,hUr,hUφ,_,hVr,hVφ,hVω⟩ := hFirst ε he p (hSub ε he hp)
      exact ⟨hr,hΩ,hUr,hUφ,hVr,hVφ,hVω⟩
    · intro p hp
      exact (hFirst ε he p (hSub ε he hp)).2.2.2.2.1
    · intro x hx j _ hj
      exact hJets ε he x ⟨(hWidths ε he).1.le.trans hx.1,hx.2⟩ j hj

  have hεb1 : εb < 1 := hb.trans_lt (heS16.trans_lt (by norm_num))
  have hMG : bncMassGapCutoff (fun _ => True) = 1 :=
    le_antisymm (bnc0901S_massGapCutoff_le_one _) ((bnc0901S_massGapCutoff_spec _).2 1
      le_rfl (fun _ _ => trivial))
  have hCornerRange : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 uIn) 1 1 (fun _ => True)) := by
    intro ε he
    simp only [bncFamilyCutoff,hMG, min_assoc, min_self]
    exact ⟨ha.trans_le he.1,lt_min (he.2.trans_lt (hεcap εb hGreatest.1))
      (he.2.trans_lt hεb1)⟩
  have huAbs : |uIn| < 1 := by rw [abs_of_neg hu.2]; linarith
  have hStarTop (ε : ℝ) (he : ε ∈ E) : vStar ≤ X ε := by
    rw [← bnc01_common_centre hn₁ hStar.2 (show vStar ≤ vStar from le_rfl)]
    exact hMono.monotone ((b0Vchart_neg hStar.2).le.trans (hCut ε he).1.le)
  obtain ⟨dNear,hdNear,Cnear,hCnear,hNear⟩ := BnChainB.bncdALG_near_centre_initial_jets
    hn hΛ hu.2 huAbs hV0.1 (hLeast.2 hGreatest.1) hCornerRange hStar hBG.1
    (fun ε he => hJ ε he) (X := X) (Ω := Ωε) (r := rε) (φ := φε) hStarTop hSol
    (fun ε he p hp hlt => (mul_pos hm (sub_pos.mpr hlt)).trans_le (hLower ε he p hp).2.1)
    (fun ε he u hu => by
      obtain ⟨hr,hO,hV,_,hφ⟩ := (hMember ε he).2.1 u hu
      exact ⟨hr,hO,hV,hφ⟩)
    (fun ε he v hv => by
      have hv₀ := hv.2.trans_lt hStar.2
      have hV : b0VGamma n v ∈ Icc (b0VGamma n (uEps ε)) (cut ε) :=
        ⟨(b0Vchart_le_iff hn₁ (uEps_neg (hRange he).1) hv₀).2 hv.1,
          (b0Vchart_neg hv₀).le.trans (hCut ε he).1.le⟩
      have hh := (hMember ε he).2.2 (b0VGamma n v) hV
      change rε ε (uEps ε,H (b0VGamma n v)) = r (uEps ε,b0VGamma n v) ∧
        φε ε (uEps ε,H (b0VGamma n v)) = (1-ε)*φ (uEps ε,b0VGamma n v) at hh
      rw [show H (b0VGamma n v) = v from bnc01_common_centre hn₁ hStar.2 hv.2] at hh
      exact hh)
  let width := min dNear d
  have hwidth : 0 < width := lt_min hdNear hd
  let Early := fun ε => kM uIn (uEps ε) (z ε)
  have hED (ε : ℝ) (he : ε ∈ E) : Early ε ⊆ D ε :=
    fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans (hWidths ε he).2.1.le⟩
  have hWidthsE (ε : ℝ) (he : ε ∈ E) : uIn < uEps ε ∧
      uEps ε+width ≤ z ε ∧ z ε ≤ X ε := by
    refine ⟨hTime ε (hJ ε he),?_,(hWidths ε he).2.1.le⟩
    linarith [(hWidths ε he).2.2,show width ≤ d from min_le_right _ _]
  have hN₂ : 1 ≤ 2*N := by linarith
  have hEarlyFirst (ε : ℝ) (he : ε ∈ E) (p : ℝ × ℝ) (hp : p ∈ Early ε) :
      |rε ε p| ≤ 2*N ∧ |Ωε ε p| ≤ 2*N ∧
      ∀ f ∈ [rε ε,φε ε,(fun q => Real.log (Ωε ε q))],
        |partialU (D ε) f p| + |partialV (D ε) f p| ≤ 2*N := by
    obtain ⟨hr,hΩ,hUr,hUφ,hUω,hVr,hVφ,hVω⟩ := hFirst ε he p (hED ε he hp)
    refine ⟨by linarith,by linarith,?_⟩
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl <;> linarith
  obtain ⟨I,hI,hInitial⟩ := BnChainC.bncdThm_early_initial_jets_from_near_centre
    (c := uEps) (s := z) (X := X) hwidth (zero_le_one.trans hN₂) hCnear
    hWidthsE hSol hEarlyFirst
    (fun ε he p hp hp' => hNear ε he p (hED ε he hp) (hp'.trans (min_le_left _ _)))
  obtain ⟨Kearly,hKearly,hEarly⟩ := BnChainC.bncdThm_transport_from_near_centre_and_cone
    (c := uEps) (s := z) (X := X) (δ := width/2) (A := max A I) (L := -uIn)
    hm (by linarith) hN₂ (hA.le.trans (le_max_left _ _))
    (fun ε he => ⟨(hWidthsE ε he).1,(hWidths ε he).1.le,(hWidthsE ε he).2.2,
      by linarith [uEps_neg (hRange he).1]⟩)
    hSol (fun ε he p hp => (hLower ε he p (hED ε he hp)).2.1) hEarlyFirst
    (fun ε he p hp hEdge j hj hj' => by
      rcases hEdge with hTop | hSome
      · rcases p with ⟨u,v⟩
        change u = uEps ε at hTop
        subst u
        exact (hJets ε he v ⟨hp.2.2.1,(hED ε he hp).2.2.2⟩ j hj').trans (le_max_left _ _)
      · exact (hInitial ε he p hp hSome j hj hj').trans (le_max_right _ _))
  let B := max N (max I (max Kearly K))
  have hNB : N ≤ B := le_max_left _ _
  have hB : 0 ≤ B := (zero_le_one.trans hN).trans hNB
  have hPure (ε : ℝ) (he : ε ∈ E) (p : ℝ × ℝ) (hp : p ∈ D ε) :
      |partialV (D ε) (partialV (D ε) (rε ε)) p| +
      |partialV (D ε) (partialV (D ε) (φε ε)) p| +
      |partialV (D ε) (partialV (D ε) (fun q => Real.log (Ωε ε q))) p| ≤ B := by
    have hSum : |((partialV (D ε))^[2] (rε ε)) p|+
        |((partialV (D ε))^[2] (φε ε)) p|+
        |((partialV (D ε))^[2] (fun q => Real.log (Ωε ε q))) p| ≤ B := by
      rcases le_total p.2 (z ε) with hz | hz
      · have hE : p ∈ Early ε := ⟨hp.1,hp.2.1,hp.2.2.1,hz⟩
        rcases le_total (p.2-p.1) (width/2) with hNear | hFar
        · exact (hInitial ε he p hE hNear 2 le_rfl (by norm_num)).trans
            ((le_max_left _ _).trans (le_max_right _ _))
        · exact ((hEarly ε he p hE hFar).1 2 (by norm_num) (by norm_num)).1.trans
            ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      · exact ((hAmbient ε he p ⟨⟨hp.1,hp.2.1⟩,hz,hp.2.2.2⟩).1 2
            (by norm_num) (by norm_num)).1.trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    simpa only [show 2=1+1 from rfl,Function.iterate_succ_apply',Function.iterate_zero_apply]
      using hSum

  let T := max 1 M
  have hT : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
  have hMT : M ≤ T := le_max_right _ _
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (le_max_left _ _)
  let K' := K+2*T+Real.log T
  have hKK : K ≤ K' := by dsimp [K']; linarith [hT.le]
  refine ⟨Ωε,rε,φε,hMember,?_,K',hK.trans_le hKK,?_⟩
  · intro δ hδ
    obtain ⟨Cmix,hCmix,hMix⟩ := bncdALG_from_jet_bounds Λ (m*δ) B
      (mul_pos hm hδ) hB
    refine ⟨Cmix,hCmix,?_⟩
    intro ε he Q hQD hQ p hp hδp j hj
    let S := {q ∈ D ε | δ ≤ q.2-q.1}
    have hSD : S ⊆ D ε := fun _ hq => hq.1
    have hs := hSol ε he
    have hCl := (bncdU1_polygon_geometry (hTime ε (hJ ε he)) (hX ε he)).1
    have h := hMix (D ε) S (Ωε ε) (rε ε) (φε ε) hs hCl hSD
      (fun q hq => (hLower ε he q hq.1).2.2 δ hδ hq.2)
      (fun q hq => by
        obtain ⟨hr,hΩ,hUr,hUφ,hUω,hVr,hVφ,hVω⟩ := hFirst ε he q hq.1
        have hh := hPure ε he q hq.1
        refine ⟨hr.trans hNB,hΩ.trans hNB,hUr.trans hNB,hUφ.trans hNB,hUω.trans hNB,
          hVr.trans hNB,hVφ.trans hNB,hVω.trans hNB,?_,?_,?_⟩
        all_goals linarith [abs_nonneg (partialV (D ε) (partialV (D ε) (rε ε)) q),
          abs_nonneg (partialV (D ε) (partialV (D ε) (φε ε)) q),
          abs_nonneg (partialV (D ε) (partialV (D ε) (fun t => Real.log (Ωε ε t))) q)])
      p ⟨hQD hp,hδp⟩ j hj
    have hTransfer {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (D ε)) :
        partialU Q ((partialV Q)^[j] f) p =
          partialU (D ε) ((partialV (D ε))^[j] f) p :=
      P51x289.mixed_subset hQD hQ hs.2.1 j
        (hf.of_le (by exact_mod_cast (show j+1 ≤ 3 by omega))) hp
    have hr : ContDiffOn ℝ 3 (rε ε) (D ε) := hs.2.2.2.1.of_le (by norm_num)
    have hω := hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
    rw [hTransfer hr,hTransfer hs.2.2.2.2.1,hTransfer hω,hTransfer hs.2.2.1]
    exact h
  · intro ε he a b hSide Q p hp
    have hε1 : ε < 1 := (hJ ε he).2.trans_lt
      ((hb.trans heS16).trans_lt (by norm_num))
    have hcε : cEps (b0c n) ε ≠ 0 := by
      unfold cEps
      exact mul_ne_zero (sub_pos.mpr hε1).ne' (b0Par_c_pos n hn).ne'
    have hSeam0 : epsilonVSeam n (b0c n) Λ ε < 0 := by
      have h := vCurveEps_neg (b0c n) Λ ε (uEps ε) hΛ hcε (uEps_neg (hRange he).1)
      exact neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr h.ne) _)
    have hz0 : z ε < H 0 := hMono hSeam0
    have h0X : H 0 < X ε := hMono (hCut ε he).1
    have hDepth : z ε ≤ a ∧ a < b ∧ b ≤ X ε := by
      rcases hSide with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨le_rfl,hz0,h0X.le⟩
      · exact ⟨hz0.le,h0X,le_rfl⟩
      · exact ⟨le_rfl,hz0.trans h0X,le_rfl⟩
    have hQlate : Q ⊆ Icc uIn (uEps ε) ×ˢ Icc (z ε) (X ε) :=
      fun _ hq => ⟨hq.1,hDepth.1.trans hq.2.1,hq.2.2.trans hDepth.2.2⟩
    have hQD : Q ⊆ D ε := hQlate.trans (hSub ε he)
    have ht := hTime ε (hJ ε he)
    have hQ : UniqueDiffOn ℝ Q := (Ode4.bn08_rectangle_calculus ordConnected_Icc ordConnected_Icc
      (show (Icc uIn (uEps ε)).Nontrivial from
        ⟨uIn,⟨le_rfl,ht.le⟩,uEps ε,⟨ht.le,le_rfl⟩,ht.ne⟩)
      (show (Icc a b).Nontrivial from
        ⟨a,⟨le_rfl,hDepth.2.1.le⟩,b,⟨hDepth.2.1.le,le_rfl⟩,hDepth.2.1.ne⟩)).1
    have hs := hSol ε he
    have hω := hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
    have hRV : ContDiffOn ℝ 3 (rε ε) (D ε) := hs.2.2.2.1.of_le (by norm_num)
    have hV {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (D ε)) (j : ℕ) (hj : j ≤ 3) :
        ((partialV Q)^[j] f) p = ((partialV (D ε))^[j] f) p :=
      P51x289.normal_subset hQD hQ hs.2.1 j (hf.of_le (by exact_mod_cast hj)) hp
    have hUV {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (D ε)) (j : ℕ) (hj : j ≤ 2) :
        partialU Q ((partialV Q)^[j] f) p =
          partialU (D ε) ((partialV (D ε))^[j] f) p :=
      P51x289.mixed_subset hQD hQ hs.2.1 j (hf.of_le (by exact_mod_cast (show j+1 ≤ 3 by omega))) hp
    have hA := hAmbient ε he p (hQlate hp)
    constructor
    · intro j hj
      rw [hV hRV j hj,hV hs.2.2.2.2.1 j hj,hV hω j hj,hV hs.2.2.1 j hj]
      by_cases hj0 : j = 0
      · subst j
        simp only [Function.iterate_zero,id_eq]
        have hZ := hBounds ε he p (hQD hp)
        have hO := hs.2.2.2.2.2.1 p (hQD hp)
        have hLog : |Real.log (Ωε ε p)| ≤ Real.log T := by
          apply abs_le.mpr
          rw [← Real.log_inv]
          exact ⟨Real.log_le_log (inv_pos.mpr hT) ((inv_anti₀ hM hMT).trans hZ.1),
            Real.log_le_log hO (hZ.2.1.trans hMT)⟩
        rw [abs_of_nonneg hZ.2.2.1,abs_of_pos hO]
        refine ⟨?_,?_⟩
        · dsimp [K']
          linarith [hZ.2.2.2.1,hZ.2.2.2.2,
            abs_nonneg (partialV (D ε) (rε ε) p),
            abs_nonneg (partialV (D ε) (φε ε) p),
            abs_nonneg (partialV (D ε) (fun q => Real.log (Ωε ε q)) p)]
        · dsimp [K']
          linarith [hZ.2.1,hT.le]
      · obtain ⟨h₁,h₂⟩ := hA.1 j (by omega) hj
        exact ⟨h₁.trans hKK,h₂.trans hKK⟩
    · intro j hj
      rw [hUV hRV j hj,hUV hs.2.2.2.2.1 j hj,hUV hω j hj,hUV hs.2.2.1 j hj]
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hA.2 j hj
      exact ⟨h₁.trans hKK,h₂.trans hKK,h₃.trans hKK,h₄.trans hKK⟩

end CriticalCollapse.BnChainB
