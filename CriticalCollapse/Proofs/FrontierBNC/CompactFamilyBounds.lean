module

public import CriticalCollapse.Proofs.BnChainB.StandingZeroth
public import CriticalCollapse.Proofs.FrontierBNC.NearCentreBounds
public import CriticalCollapse.Proofs.BnChainC.SourceXiPatch
public import CriticalCollapse.Proofs.BnChainC.FullJets
public import CriticalCollapse.Proofs.GtCore148.HigherWords
public import CriticalCollapse.Proofs.BnChainE.TopData
public import CriticalCollapse.Proofs.BnChainB.ActualPolygon
public import CriticalCollapse.Proofs.BnChainB.CompactConeBackground
public import CriticalCollapse.Proofs.BnChainB.CommonConeJetBounds
public import CriticalCollapse.Proofs.BnChainB.AmbientClosure
public import CriticalCollapse.Proofs.BnChainB.StandingNearCentreJets
public import CriticalCollapse.Proofs.BnChainC.EarlyStripInitialJets
public import CriticalCollapse.Proofs.BnChainC.EarlyStripTransport
public import CriticalCollapse.Proofs.Prio18.ConeContinuity

@[expose] public section
namespace CriticalCollapse.FrontierBNC

open Set BnChainB BnChainC BnChainE GtCt14 Bnc181 GGGou2 Function B0 B0x287 B0ChainB BnChainA DoubleNull Elem Eps290 GammaCe Gcc258
  Geom LocRi191 NCData P51x289 RrChainC RrChainD Rrx294 CentreExt

/-- Graph node BNC-06.
The standing backward family has uniformly bounded third jets on each compact
parameter set, with positive uniform lapse and outgoing slope. The top trace
is the Def. 6.1 trace of the given background in the same common chart. -/
theorem retainedCompactFamilyBounds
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
    let P := kM uIn (uEps εa) (H V0)
    let G := Function.invFunOn H (Icc (b0VGamma n uIn) V0)
    let O := paperChartLapse (Icc uIn (H V0)) G Ω2
    let R := paperChartField G r
    let Fbg := paperChartField G φ
    IsDoubleNullSolution 3 Λ P O R Fbg ∧
    (∀ p ∈ P, 0 < partialV P R p) ∧
    ∃ Ωε rε φε : ℝ → ℝ × ℝ → ℝ,
    (∀ ε ∈ E,
      uIn < uEps ε ∧ uEps ε < X ε ∧ cut ε ∈ Ioc 0 V0 ∧
      IsDoubleNullSolution 3 Λ (D ε) (Ωε ε) (rε ε) (φε ε) ∧
      (∀ u ∈ Icc uIn (uEps ε), rε ε (u,u) = 0 ∧ Ωε ε (u,u) = 1 ∧
        partialV (D ε) (rε ε) (u,u) = 1/2 ∧
        φε ε (u,u) = (1-ε)*phiCenterLog (b0c n) u) ∧
      ∀ x ∈ Icc (uEps ε) (X ε), (uEps ε,x) ∈ P ∧
        let T := bndTopData P O R Fbg ε x
        Ωε ε (uEps ε,x) = Real.exp T.2.1 ∧
        rε ε (uEps ε,x) = T.1 ∧ φε ε (uEps ε,x) = T.2.2) ∧
    ∃ Cjet > 0, ∃ m > 0, ∀ ε ∈ E,
      JetDist 3 (D ε) (Ωε ε) (fun _ => 0) Cjet ∧
      JetDist 3 (D ε) (rε ε) (fun _ => 0) Cjet ∧
      JetDist 3 (D ε) (φε ε) (fun _ => 0) Cjet ∧
      ∀ p ∈ D ε, m ≤ Ωε ε p ∧ m ≤ partialV (D ε) (rε ε) p := by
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
  intro H W cut X D P G O R Fbg
  let z := fun ε => H (epsilonVSeam n (b0c n) Λ ε)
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
  have hTrace (ε : ℝ) (he : ε ∈ E) (x : ℝ) (hx : x ∈ Icc (uEps ε) (X ε)) :
      rε ε (uEps ε,x) = R (uEps ε,x) ∧ φε ε (uEps ε,x) = (1-ε)*Fbg (uEps ε,x) := by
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
      exact h
  have hVertex (ε : ℝ) (he : ε ∈ E) :
      O (uEps ε,uEps ε) = 1 ∧ Ωε ε (uEps ε,uEps ε) = 1 ∧
        partialV P R (uEps ε,uEps ε) = 1/2 := by
    have ht : uEps ε ∈ Icc uIn (uEps εa) := ⟨(hTime ε (hJ ε he)).le,hEarly ε he⟩
    exact ⟨(hCentre _ ht).1,
      ((hMember ε he).2.1 _ ⟨ht.1,le_rfl⟩).2.1,(hCentre _ ht).2⟩
  obtain ⟨A,hA,hJets⟩ := bncdTU_common_cone_jet_bounds
    (P := P) (v := uEps) (z := uEps) (X := X) (D := D)
    hE (isCompact_kM _ _ _) hBg hPositive
    (fun ε he => ⟨le_rfl,hX ε he⟩) hSol hCone hTrace hVertex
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
  obtain ⟨dNear,hdNear,Cnear,hCnear,hNear⟩ := retainedNearCentreBounds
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
    (fun ε he p hp hp' => by
      have hThird := (hNear ε he p (hED ε he hp) (hp'.trans (min_le_left _ _))).2
        [false,false,false] rfl
      simpa only [wordPartial,Function.iterate_succ_apply',Function.iterate_zero_apply]
        using hThird)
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
  let B := max (N+M+Real.log M) (max Kearly K)
  have hM₁ : 1 ≤ M := by
    have he := hLeast.1
    have hv := hTime εa (hJ εa he)
    have hp : (uIn,uIn) ∈ D εa := ⟨le_rfl,hv.le,le_rfl,hv.le.trans (hX εa he).le⟩
    have h := (hBounds εa he (uIn,uIn) hp).2.1
    rw [((hMember εa he).2.1 uIn ⟨le_rfl,hv.le⟩).2.1] at h
    exact h
  have hNB : N ≤ B := (by linarith [Real.log_nonneg hM₁] : N ≤ N+M+Real.log M).trans
    (le_max_left _ _)
  have hMB : M ≤ B := (by linarith [Real.log_nonneg hM₁] : M ≤ N+M+Real.log M).trans
    (le_max_left _ _)
  have hlogB : Real.log M ≤ B := (by linarith : Real.log M ≤ N+M+Real.log M).trans
    (le_max_left _ _)
  have hFirst' (ε : ℝ) (he : ε ∈ E) (p : ℝ × ℝ) (hp : p ∈ D ε) :
      ∀ f ∈ [rε ε,φε ε,(fun q => Real.log (Ωε ε q))],
        |f p| ≤ B ∧ |partialU (D ε) f p| ≤ B ∧ |partialV (D ε) f p| ≤ B := by
    obtain ⟨hr,hΩ,hUr,hUφ,hUω,hVr,hVφ,hVω⟩ := hFirst ε he p hp
    obtain ⟨hLo,hHi,_,_,hSum⟩ := hBounds ε he p hp
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨hr.trans hNB,hUr.trans hNB,hVr.trans hNB⟩
    · have hValue : |φε ε p| ≤ M := by
        linarith [abs_nonneg (partialV (D ε) (rε ε) p),abs_nonneg (partialV (D ε) (φε ε) p),
          abs_nonneg (partialV (D ε) (fun q => Real.log (Ωε ε q)) p)]
      exact ⟨hValue.trans hMB,hUφ.trans hNB,hVφ.trans hNB⟩
    · refine ⟨(abs_le.mpr ⟨?_,?_⟩).trans hlogB,hUω.trans hNB,hVω.trans hNB⟩
      · rw [← Real.log_inv]
        exact Real.log_le_log (inv_pos.mpr hM) hLo
      · exact Real.log_le_log ((hSol ε he).2.2.2.2.2.1 p hp) hHi
  have hAway (ε : ℝ) (he : ε ∈ E) (p : ℝ × ℝ) (hp : p ∈ D ε)
      (hoff : width/2 ≤ p.2-p.1) :
      ∀ f ∈ [φε ε,(fun q => Real.log (Ωε ε q))],
        ∀ i ≤ 1, ∀ j, i+j ≤ 3 →
          |((partialU (D ε))^[i] ((partialV (D ε))^[j] f)) p| ≤ B := by
    let ω := fun q => Real.log (Ωε ε q)
    have bound (T : ℝ) (hTB : T ≤ B)
        (hPure : ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (D ε))^[j] (rε ε)) p| +
            |((partialV (D ε))^[j] (φε ε)) p| + |((partialV (D ε))^[j] ω) p| ≤ T)
        (hMix : ∀ j : ℕ, j ≤ 2 →
          |partialU (D ε) ((partialV (D ε))^[j] (φε ε)) p| ≤ T ∧
          |partialU (D ε) ((partialV (D ε))^[j] ω) p| ≤ T) :
        ∀ f ∈ [φε ε,ω], ∀ i ≤ 1, ∀ j, i+j ≤ 3 →
          |((partialU (D ε))^[i] ((partialV (D ε))^[j] f)) p| ≤ B := by
      intro f hf i hi j hj
      interval_cases i
      · by_cases hz : j = 0
        · subst j
          exact (hFirst' ε he p hp f (List.mem_cons_of_mem _ hf)).1
        · have h := hPure j (by omega) (by omega)
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
          simp only [Function.iterate_zero,id_eq]
          rcases hf with rfl | rfl
          · exact (le_of_add_le_of_nonneg_right
              (le_of_add_le_of_nonneg_left h (abs_nonneg _)) (abs_nonneg _)).trans hTB
          · have hLog : |((partialV (D ε))^[j] ω) p| ≤ T := by
              linarith only [h,abs_nonneg (((partialV (D ε))^[j] (rε ε)) p),
                abs_nonneg (((partialV (D ε))^[j] (φε ε)) p)]
            exact hLog.trans hTB
      · have h := hMix j (by omega)
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
        simp only [Function.iterate_one]
        rcases hf with rfl | rfl
        · exact h.1.trans hTB
        · exact h.2.trans hTB
    rcases le_total p.2 (z ε) with hz | hz
    · have H := hEarly ε he p ⟨hp.1,hp.2.1,hp.2.2.1,hz⟩ hoff
      exact bound Kearly ((le_max_left _ _).trans (le_max_right _ _))
        (fun j hj hj' => (H.1 j hj hj').1) (fun j hj => ⟨(H.2 j hj).2.1,(H.2 j hj).2.2.1⟩)
    · have H := hAmbient ε he p ⟨⟨hp.1,hp.2.1⟩,hz,hp.2.2.2⟩
      exact bound K ((le_max_right _ _).trans (le_max_right _ _))
        (fun j hj hj' => (H.1 j hj hj').1) (fun j hj => ⟨(H.2 j hj).2.1,(H.2 j hj).2.2.1⟩)
  have hLeft (ε : ℝ) (he : ε ∈ E) := hTime ε (hJ ε he)
  have hWidth (ε : ℝ) (he : ε ∈ E) : uEps ε+width ≤ X ε :=
    (hWidthsE ε he).2.1.trans (hWidthsE ε he).2.2
  have hNear' (ε : ℝ) (he : ε ∈ E) (p : ℝ × ℝ) (hp : p ∈ D ε)
      (hnp : p.2-p.1 ≤ width) :=
    hNear ε he p hp (hnp.trans (min_le_left _ _))
  have hNearWords (ε : ℝ) (he : ε ∈ E) (p : ℝ × ℝ) (hp : p ∈ D ε)
      (hnp : p.2-p.1 ≤ width) (w : List Bool) (hw : w.length = 3) :
      |wordPartial (D ε) w (φε ε) p| ≤ Cnear ∧
      |wordPartial (D ε) w (fun q => Real.log (Ωε ε q)) p| ≤ Cnear := by
    let v := wordPartial (D ε) w (φε ε) p
    let l := wordPartial (D ε) w (fun q => Real.log (Ωε ε q)) p
    have h : |v| + |l| ≤ Cnear := (hNear' ε he p hp hnp).2 w hw
    change |v| ≤ Cnear ∧ |l| ≤ Cnear
    exact ⟨by linarith only [h,abs_nonneg l],by linarith only [h,abs_nonneg v]⟩
  have hLapseBound (ε : ℝ) (he : ε ∈ E) (p : ℝ × ℝ) (hp : p ∈ D ε) :=
    (hFirst ε he p hp).2.1.trans hNB
  have hNorm (ε : ℝ) (he : ε ∈ E) :
      Model2.IsCenterNormalized (centreTriangle uIn (uEps ε)) (rε ε) := by
    have hSub : centreTriangle uIn (uEps ε) ⊆ D ε := fun p hp =>
      ⟨hp.1,hp.2.1.trans hp.2.2,hp.2.1,hp.2.2.trans (hX ε he).le⟩
    constructor
    · ext p
      constructor
      · rintro ⟨hp,hzero⟩
        refine ⟨hp,?_⟩
        change p.1 = p.2
        by_contra hne
        have hgap := sub_pos.mpr (lt_of_le_of_ne hp.2.1 hne)
        exact (ne_of_gt ((mul_pos hm hgap).trans_le (hLower ε he p (hSub hp)).2.1)) hzero
      · rintro ⟨hp,hdiag⟩
        rcases p with ⟨u,v⟩
        change u = v at hdiag
        subst v
        exact ⟨hp,((hMember ε he).2.1 u ⟨hp.1,hp.2.2⟩).1⟩
    · intro u hu
      rw [Model2.partialV_subset hSub (uniqueDiffOn_centreTriangle (hLeft ε he)) hu
        ((hSol ε he).2.2.2.1.differentiableOn (by norm_num) _ (hSub hu))]
      exact ((hMember ε he).2.1 u ⟨hu.1,hu.2.2⟩).2.2.1
  obtain ⟨Cxi,hCxi,hXi⟩ := bn05f_xi_rows_from_source hwidth
    ((zero_le_one.trans hN).trans hNB) hCnear hLeft hWidth hSol hLapseBound hFirst' hAway
    hNearWords
  obtain ⟨Cjet,hCjet,hWords⟩ := bn05f_all_jets_on_polygon hwidth hm hCxi.le hCnear hL
    hLeft hX (fun ε he => (sub_le_sub_right (hCutTop ε he) _).trans (le_max_right _ _)) hSol
    hNorm
    (fun ε he u hu => ((hMember ε he).2.1 u hu).2.1)
    (fun ε he p hp => (hLower ε he p hp).2.1) hXi
    (fun ε he p hp hn => ⟨(hNear' ε he p hp hn).1,hNearWords ε he p hp hn⟩)
  refine ⟨hBg,hPositive,Ωε,rε,φε,?_,Cjet,hCjet,min M⁻¹ m,
    lt_min (inv_pos.mpr hM) hm,?_⟩
  · intro ε he
    refine ⟨hLeft ε he,hX ε he,hCut ε he,hSol ε he,?_,?_⟩
    · intro u hu
      obtain ⟨hr,hΩ,hd,_,hφ⟩ := (hMember ε he).2.1 u hu
      exact ⟨hr,hΩ,hd,hφ⟩
    · intro x hx
      obtain ⟨hr,hφ⟩ := hTrace ε he x hx
      have hLog : Real.log (Ωε ε (uEps ε,x)) =
          ε*(2-ε)*Real.log 2 + (1-ε)^2*Real.log (O (uEps ε,x)/partialV P R (uEps ε,x)) +
            Real.log (partialV P R (uEps ε,x)) :=
        bncdTU_retained_cone_log_lapse (hX ε he) hBg (hSol ε he)
        (fun v hv => (hCone ε he v hv).1) (fun v hv => (hCone ε he v hv).2)
        (fun v hv => (hTrace ε he v hv).1) (fun v hv => (hTrace ε he v hv).2)
        (fun v hv => hPositive _ (hCone ε he v hv).1) (hVertex ε he) x hx
      refine ⟨(hCone ε he x hx).1,?_,hr,hφ⟩
      have hp := hCone ε he x hx
      have hOP : 0 < O (uEps ε,x) := hBg.2.2.2.2.2.1 _ hp.1
      have hRP : 0 < partialV P R (uEps ε,x) := hPositive _ hp.1
      change Ωε ε (uEps ε,x) = Real.exp (ε*(2-ε)*Real.log 2 +
        (1-ε)^2*(Real.log (O (uEps ε,x))-Real.log (partialV P R (uEps ε,x))) +
          Real.log (partialV P R (uEps ε,x)))
      rw [← Real.exp_log ((hSol ε he).2.2.2.2.2.1 _ hp.2),
        hLog,Real.log_div hOP.ne' hRP.ne']
  · intro ε he
    exact ⟨GtCore148.gt22_jetDist_of_words 3 (fun w hw p hp => (hWords ε he w hw p hp).1),
      GtCore148.gt22_jetDist_of_words 3 (fun w hw p hp => (hWords ε he w hw p hp).2.1),
      GtCore148.gt22_jetDist_of_words 3 (fun w hw p hp => (hWords ε he w hw p hp).2.2),
      fun p hp => ⟨(min_le_left _ _).trans (hBounds ε he p hp).1,
        (min_le_right _ _).trans (hLower ε he p hp).1⟩⟩

end CriticalCollapse.FrontierBNC
