module

public import CriticalCollapse.Proofs.BnChainB.StandingRegionIRows
public import CriticalCollapse.Proofs.BnChainB.FirstStripRowsOnCommonChart
public import CriticalCollapse.Proofs.BnChainB.RetainedPieceCover
public import CriticalCollapse.Proofs.BnChainB.Zeroth

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set Function B0 B0x287 B0ChainB BnChainA DoubleNull Elem Eps290 GammaCe Gcc258
  Geom LocRi191 NCData P51x289 RrChainC RrChainD Rrx294

/-- Graph node BNCD-Z (BNCD-CLOSE §3.3). All six closed pieces of the
prescribed D6 family have the same compact-parameter first-order
bound. Integrating along the full ray from the normalized centre
gives the scalar value bound. -/
theorem bncdZ_on_standing_development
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
    (∀ ε ∈ E, cut ε ∈ Ioc 0 V0) ∧
    (∃ m > 0, ∀ ε ∈ E, ∀ p ∈ D ε, m ≤ partialV (D ε) (rε ε) p ∧
      m*(p.2-p.1) ≤ rε ε p ∧ ∀ d > 0, d ≤ p.2-p.1 → m*d ≤ rε ε p) ∧
    ∃ M > 0, ∀ ε ∈ E, ∀ p ∈ D ε,
      M⁻¹ ≤ Ωε ε p ∧ Ωε ε p ≤ M ∧ 0 ≤ rε ε p ∧ rε ε p ≤ M ∧
      |partialV (D ε) (rε ε) p| + |partialV (D ε) (φε ε) p| +
        |partialV (D ε) (fun z => Real.log (Ωε ε z)) p| + |φε ε p| ≤ M := by
  let κ := kappaLN n (b0c n) Λ
  have hκ : 0 < κ := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hΛabs : 0 < |Λ| := abs_pos.mpr hΛ.ne
    dsimp [κ,kappaLN]
    positivity
  obtain ⟨UR,hUR,Vstar,hVstar,hRegion⟩ :=
    bncdZ_regionI_and_late_rows_on_standing_development n hn Λ hΛ eta heta heta1 C C_I C_H hC hCI hCH
  obtain ⟨US,hUS,eS,heS,_,hStrip⟩ := bncdZ_first_strip_rows_on_retained_development hn hΛ
  obtain ⟨UG,hUG,eG,heG,_,hPieces⟩ := bncd_retained_six_piece_cover hn hΛ
  obtain ⟨UC,hUC,hCover⟩ := bn10_covering_closed_range hn κ C hκ hC
  let U := min UR (min US (min UG (min UC (1/2))))
  refine ⟨U,lt_min hUR (lt_min hUS (lt_min hUG (lt_min hUC (by norm_num)))),Vstar,hVstar,?_⟩
  intro uIn hu V0 hV0 Ω2 r φ hBG B F hΩ hR hφ
  have huR : uIn ∈ Ioo (-UR) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans_lt hu.1,hu.2⟩
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; exact (neg_lt.mp hu.1).le
  have ⟨huS,huG,huC,hu1⟩ : |uIn| ≤ US ∧ |uIn| ≤ UG ∧ |uIn| ≤ UC ∧ |uIn| ≤ 1/2 := by
    simpa only [le_min_iff] using huAbs.trans (min_le_right UR (min US (min UG (min UC (1/2)))))
  have huBand {Q : ℝ} (hq : |uIn| ≤ Q) : uIn ∈ Ico (-Q) 0 := by
    rw [abs_of_neg hu.2] at hq
    exact ⟨neg_le.mp hq,hu.2⟩
  have huSmall : -1 < uIn := by rw [abs_of_neg hu.2] at hu1; linarith
  obtain ⟨hPaper,hCentre⟩ :=
    NonColl.nonCollapsingDataDefinition_smoothPaperBackground hn hΛ hu.2 hV0.1 hBG.1
  obtain ⟨δR,hδR,hFamily⟩ := hRegion uIn huR V0 hV0 Ω2 r φ hBG B F hΩ hR hφ
  have hCap : 0 < eps1 uIn := by
    unfold eps1
    have hAbs : |uIn| < 1 := by rw [abs_of_neg hu.2]; linarith
    exact one_div_pos.mpr (Real.logb_pos (by norm_num)
      ((lt_div_iff₀ (abs_pos.mpr hu.2.ne)).mpr (by simpa using hAbs)))
  let δ := min δR (min eS (min eG (min 1 (eps1 uIn))))
  refine ⟨δ,lt_min hδR (lt_min heS (lt_min heG (lt_min one_pos hCap))),?_⟩
  intro E hE hNonempty hRange
  have hER : E ⊆ Ioo 0 δR :=
    fun ε hε => ⟨(hRange hε).1,(hRange hε).2.trans_le (min_le_left _ _)⟩
  obtain ⟨εa,hLeast,vStar,hStar,Ωε,rε,φε,hMember,m,hm,MR,hMR,hRowsR⟩ :=
    hFamily E hE hNonempty hER
  obtain ⟨εb,hGreatest⟩ := hE.exists_isGreatest hNonempty
  have ha := (hRange hLeast.1).1
  have hb : εb < eS :=
    (hRange hGreatest.1).2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨MS,hMS,hRowsS⟩ := hStrip uIn (huBand huS) ha hb hStar.2
  refine ⟨εa,hLeast,vStar,hStar,?_⟩
  intro H W cut X D
  let M := max MR MS
  have hM : 1 ≤ M := hMR.trans (le_max_left _ _)
  have hIncrease {N O R S : ℝ} (hN : 1 ≤ N) (hNM : N ≤ M)
      (h : N⁻¹ ≤ O ∧ O ≤ N ∧ 0 ≤ R ∧ R ≤ N ∧ S ≤ N) :
      M⁻¹ ≤ O ∧ O ≤ M ∧ 0 ≤ R ∧ R ≤ M ∧ S ≤ M :=
    ⟨(inv_anti₀ (zero_lt_one.trans_le hN) hNM).trans h.1,
      h.2.1.trans hNM,h.2.2.1,h.2.2.2.1.trans hNM,h.2.2.2.2.trans hNM⟩
  have hCapE (ε : ℝ) (hε : ε ∈ E) : ε < min 1 (eps1 uIn) :=
    (hRange hε).2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hTime (ε : ℝ) (hε : ε ∈ E) : uEps ε ∈ Ioo uIn 0 :=
    (bn01_between_iff hu.2 huSmall (hRange hε).1).2
      ((hCapE ε hε).trans_le (min_le_right _ _))
  have hEarly (ε : ℝ) (hε : ε ∈ E) : uEps ε < vStar :=
    (bn01_strictAntiOn.antitoneOn ha (hRange hε).1 (hLeast.2 hε)).trans_lt hStar.1
  have hRetained (ε : ℝ) (hε : ε ∈ E) : cut ε ∈ Ioc 0 V0 := by
    let k := min 1 (κ/(2*C))*(4 : ℝ)^(-(b0c n^2+2))
    have hk : 0 < k := mul_pos (lt_min one_pos (by positivity))
      (Real.rpow_pos_of_pos (by norm_num) _)
    have hW := bn10_canonical_width (n := n) hκ hC hV0.1
    have hT := (hCover huC hu.2 hV0.1 Ω2 r φ hBG ε ⟨(hRange hε).1,(hCapE ε hε).le⟩).1
    have ht := hTime ε hε
    obtain ⟨hFull,_,hF,_,_,_⟩ := bncdCH_full_outgoing_integral hn hΛ hu.2 hV0.1
      hBG.1 hBG.2.2.1 (show uEps ε ∈ Ico uIn 0 from ⟨ht.1.le,ht.2⟩)
    have hCT : ContDiffOn ℝ 1 (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) :=
      ((hFull.contDiffOn.mono (Icc_subset_Icc_left (b0Vchart_neg (n := n) ht.2).le)).of_le
        (by norm_num)).congr hF.symm
    have hCut' := bn04_cutoff_geometry hV0.1 hk (hW.1.trans hW.2.1)
      hW.2.2.2.le hCT (by simp [bnTildeV]) (fun V hV => (hT V hV).1) (R := id)
      (contDiffOn_id) (by simp)
      (fun y hy => by rw [(hasDerivWithinAt_id y (Icc 0 V0)).derivWithin
        (uniqueDiffOn_Icc hV0.1 y hy)]; exact one_pos)
    exact ⟨hCut'.1.1,hCut'.1.2.le⟩
  refine ⟨Ωε,rε,φε,hMember,hRetained,⟨m,hm,fun ε hε => (hRowsR ε hε).1⟩,?_⟩
  have hFirst : ∀ ε ∈ E, ∀ p ∈ D ε, M⁻¹ ≤ Ωε ε p ∧ Ωε ε p ≤ M ∧
      0 ≤ rε ε p ∧ rε ε p ≤ M ∧
      |partialV (D ε) (rε ε) p| + |partialV (D ε) (φε ε) p| +
        |partialV (D ε) (fun z => Real.log (Ωε ε z)) p| ≤ M := by
    intro ε hε p hp
    have ht := hTime ε hε
    have hεJ : ε ∈ Icc εa εb := ⟨hLeast.2 hε,hGreatest.2 hε⟩
    have heG' : ε ≤ eG :=
      (hRange hε).2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    obtain ⟨hSol,hCen,hTrace⟩ := hMember ε hε
    obtain ⟨hRadius,hRegionI,hSecond,hExterior,_⟩ := hRowsR ε hε
    have hPos (q : ℝ × ℝ) (hq : q ∈ D ε) (hc : q ∉ centerLine) : 0 < rε ε q :=
      (mul_pos hm (sub_pos.mpr (lt_of_le_of_ne hq.2.2.1 hc))).trans_le (hRadius q hq).2.1
    have hCentre' (q : ℝ × ℝ) (hq : q ∈ D ε ∩ centerLine) :
        rε ε q = 0 ∧ partialV (D ε) (rε ε) q = 1/2 ∧ Ωε ε q = 1 ∧
          φε ε q = phiCenterLog (cEps (b0c n) ε) q.1 := by
      have h := hCen q.1 ⟨hq.1.1,hq.1.2.1⟩
      have hEq : (q.1,q.1) = q := Prod.ext rfl hq.2
      rw [hEq] at h
      refine ⟨h.1,h.2.2.1,h.2.1,?_⟩
      rw [h.2.2.2.2]
      unfold phiCenterLog cEps
      ring
    have hSlope (y : ℝ) (hy : y ∈ Icc (uEps ε) (X ε)) :
        0 < partialV (D ε) (rε ε) (uEps ε,y) :=
      hm.trans_le (hRadius _ ⟨ht.1.le,le_rfl,hy.1,hy.2⟩).1
    have hFirstStrip := hRowsS V0 hV0.1 Ω2 r φ hBG.1.1 hCentre ε hεJ
      ((hCapE ε hε).trans_le (min_le_right _ _)) ht.1 (hEarly ε hε).le
      (hRetained ε hε).1.le _ _ _ hSol hPos hCentre' hSlope hTrace
    have hPartition := (hPieces uIn (huBand huG) ε ⟨(hRange hε).1,heG'⟩ ht.1
      vStar ⟨hEarly ε hε,hStar.2⟩ (cut ε) (hRetained ε hε).1.le).2.2
    change p ∈ kM uIn (uEps ε) (bnc01CommonCoordinate n vStar (cut ε)) at hp
    have hin := hPartition.symm ▸ hp
    rcases hin with (⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩) | (⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩) | hq | hq
    · exact hIncrease hMR (le_max_left _ _) (hRegionI q hq.1).2
    · exact hIncrease hMR (le_max_left _ _) (hRegionI q hq.1).2
    · exact hIncrease hMS (le_max_right _ _) (hFirstStrip q hq.1).2
    · exact hIncrease hMS (le_max_right _ _) (hFirstStrip q hq.1).2
    · exact hIncrease hMR (le_max_left _ _) (hSecond p hq)
    · exact hIncrease hMR (le_max_left _ _) (hExterior p hq)
  let L := max 0 (H V0-uIn)
  have hL : 0 ≤ L := le_max_left _ _
  let I := Icc uIn (uEps εa)
  have htA := (hTime εa hLeast.1).2
  have hc : ContinuousOn (fun u => phiCenterLog (b0c n) u) I := by
    unfold phiCenterLog
    exact continuousOn_const.mul (continuousOn_id.neg.log (fun u hu' =>
      neg_ne_zero.mpr (hu'.2.trans_lt htA).ne))
  obtain ⟨A,hA⟩ := isCompact_Icc.bddAbove_image hc.abs
  let M₀ := max 0 A
  have hM₀ : 0 ≤ M₀ := le_max_left _ _
  have hCentreBound (ε : ℝ) (hε : ε ∈ E) (p : ℝ × ℝ) (hp : p ∈ D ε) :
      |φε ε (p.1,p.1)| ≤ M₀ := by
    have hTimeA := bn01_strictAntiOn.antitoneOn ha (hRange hε).1 (hLeast.2 hε)
    have hε1 := (hCapE ε hε).trans_le (min_le_left _ _)
    rw [((hMember ε hε).2.1 p.1 ⟨hp.1,hp.2.1⟩).2.2.2.2,abs_mul,abs_of_nonneg (by linarith : 0 ≤ 1-ε)]
    have hDatum := hA (mem_image_of_mem _ (show p.1 ∈ I from ⟨hp.1,hp.2.1.trans hTimeA⟩))
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hRange hε).1])).trans
      (hDatum.trans (le_max_right _ _))
  apply bncdZ_from_first_order (zero_lt_one.trans_le hM) hM₀ hL
    (fun ε hε => (hMember ε hε).1) ?_ hCentreBound hFirst
  intro ε hε p hp
  have hMono := (bnc01_common_smooth (by omega : 1 ≤ n) hStar.2).2.1
  have hUpper : p.2 ≤ H V0 := hp.2.2.2.trans (hMono.monotone (hRetained ε hε).2)
  exact ⟨hp.2.2.1,(sub_le_sub hUpper hp.1).trans (le_max_right _ _),
    fun s hs => ⟨hp.1,hp.2.1,hs.1,hs.2.trans hp.2.2.2⟩⟩

end CriticalCollapse.BnChainB
