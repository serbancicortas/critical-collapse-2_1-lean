module

public import CriticalCollapse.Proofs.FrontierBNC.NearCentreBounds
public import CriticalCollapse.Proofs.BnChainA.ContinuationExport
public import CriticalCollapse.Proofs.BnChainB.AmbientClosure
public import CriticalCollapse.Proofs.BnChainB.FullOutgoingIntegral
public import CriticalCollapse.Proofs.BnChainB.ForwardCutoff
public import CriticalCollapse.Proofs.BnChainB.SourceTransport
public import CriticalCollapse.Proofs.BnChainB.CoveringClosedRange
public import CriticalCollapse.Proofs.BnChainB.CoveringClosedRadial
public import CriticalCollapse.Proofs.BnChainE.TopData
public import CriticalCollapse.Proofs.Prio18.ConeContinuity
public import CriticalCollapse.Proofs.BnChainB.CommonChartRadius
public import CriticalCollapse.Proofs.BnChainB.CompactConeBackground
public import CriticalCollapse.Proofs.BnChainB.CommonConeJetBounds
public import CriticalCollapse.Proofs.BnChainB.FirstStripRowsOnCommonChart
public import CriticalCollapse.Proofs.BnChainB.RetainedPieceCover
public import CriticalCollapse.Proofs.BnChainB.Zeroth
public import CriticalCollapse.Proofs.BnChainC.CanonicalEarlyFirstRows
public import CriticalCollapse.Proofs.BnChainC.EarlyStripInitialJets
public import CriticalCollapse.Proofs.BnChainC.EarlyStripTransport
public import CriticalCollapse.Proofs.BnChainC.CanonicalEarlyPieces
public import CriticalCollapse.Proofs.BnChainC.CanonicalLatePieces
public import CriticalCollapse.Proofs.BnChainC.ReviewedCurveOrder
public import CriticalCollapse.Proofs.BnChainC.QualifiedPieceBounds
public import CriticalCollapse.Proofs.BnChainD.LeftSeamTransfer
public import CriticalCollapse.Proofs.FrontierSEG1.Main
public import CriticalCollapse.Proofs.FrontierSEG3.RegionI

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.FrontierORPH

open Set Function B0 B0x287 B0ChainB Elem P51x289 BnChainA BnChainB BnChainC Bnc181 Gcc258
  DoubleNull B03265 GGGou2 Geom GtCt14 GtCore148 NCData Loc4b Rrx294 RrChainA RrChainC

private theorem singleton_partials {p : ℝ × ℝ} (f : ℝ × ℝ → ℝ) :
    partialU {p} f p = 0 ∧ partialV {p} f p = 0 := by
  have he : EqOn f (Function.const (ℝ × ℝ) (f p)) {p} := by
    intro q hq
    rw [mem_singleton_iff.mp hq]
    rfl
  have hd := fderivWithin_congr' (𝕜 := ℝ) he (mem_singleton p)
  rw [fderivWithin_const] at hd
  simp [partialU,partialV,hd]

/-- BNCD-THM on the six literal closed pieces of the prescribed retained
family on the standing BN-05 background. H5 and H6 are the compact first-order
packages on strip 2 and the exterior, respectively. One width is used for both
the early and global rows. -/
theorem bncdThm (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (C C_I : ℝ) (hC : 0 < C) :
    ∃ U > 0, ∃ Vstar > 0,
    ∀ uIn ∈ Ioo (-U) 0, ∀ V0 ∈ Ioc (0 : ℝ) Vstar,
    ∀ Ωbg rbg φbg : ℝ × ℝ → ℝ,
    ∀ (_hBG :
    ((IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωbg rbg φbg ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ωbg) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => rbg (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φbg (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        rbg (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ωbg rbg (u, b0VGamma n u) = 0 ∧
        φbg (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) rbg (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2) ∧
    (∀ p ∈ b0D uIn,
      partialV (b0D uIn) (fun q => rbg (toUV n q)) p = 1 / 2 + (|Λ| / 2) *
        ∫ u' in p.1..p.2, paperLapse n Ωbg (u',p.2) * rbg (toUV n (u',p.2)) ∧
      1 / 2 ≤ partialV (b0D uIn) (fun q => rbg (toUV n q)) p ∧
      (p.2 - p.1) / 2 ≤ rbg (toUV n p)) ∧
    (∀ p ∈ regionExt uIn V0,
      (kappaLN n (b0c n) Λ) / 4 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ≤ partialV (regionExt uIn V0) rbg p ∧
      0 < (kappaLN n (b0c n) Λ) / 4 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)) ∧
    ((∀ p ∈ b0P n uIn V0 \ B0x287.gammaP n uIn, 0 < rbg p) ∧
      ∀ p ∈ regionExt uIn V0,
        rbg (p.1,0) ≤ rbg p ∧ |p.1| / 2 ≤ rbg (p.1,0) ∧ 0 < |p.1| / 2) ∧
    (∀ Vflat ∈ Ioc 0 V0,
      let rIn := gaugeF uIn rbg Vflat / 2
      let rBg := gaugeF uIn rbg V0 / 2
      (∀ ρ ∈ Icc 0 rIn, initialScalar n uIn V0 rbg φbg ρ =
        φbg (uIn,Function.invFunOn (gaugeF uIn rbg) (Icc (b0VGamma n uIn) V0) (2 * ρ))) ∧
      ContDiffOn ℝ 3 (initialScalar n uIn V0 rbg φbg) (Icc 0 rIn) ∧
      ContDiffOn ℝ 3 (initialScalar n uIn V0 rbg φbg) (Icc 0 rBg) ∧
      (Vflat < V0 → rIn < rBg) ∧
      derivWithin (initialScalar n uIn V0 rbg φbg) (Icc 0 rIn) 0 = b0c n / |uIn|) ∧
    (0 < C_I ∧ 0 < C ∧ (let D := toUV n '' B0.regionII n Λ uIn
      let uC := fun V => uCurve (b0c n) Λ (b0vOfV n V)
      let dVa := fun p : ℝ × ℝ =>
        (n : ℝ) * |p.2| ^ (2 * n - 1) + (n : ℝ) * (4 : ℝ) ^ (-2 * b0c n ^ (2 : ℕ) - 1 / 2) *
          (|Λ| / (b0c n ^ (2 : ℕ) + 2)) * |p.2| ^ (2 * (n : ℝ) - 1 - 2 * (n : ℝ) * b0c n ^ (2 : ℕ)) *
            |p.1| ^ (b0c n ^ (2 : ℕ) + 2)
      let dU := partialU D
      let dV := partialV D
      let gammaQ := fun p => Ωbg p / dV rbg p
      let logQ := fun p => Real.log (Ωbg p)
      (∀ p ∈ D,
        -- `C0 estimates II`
        C_I⁻¹ * |p.1| ≤ rbg p ∧ rbg p ≤ C_I * |p.1| ∧
        C_I⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ (2 : ℕ)))⁻¹ ≤ gammaQ p ∧
        gammaQ p ≤ C_I * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ (2 : ℕ)))⁻¹ ∧
        C_I⁻¹ * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ dV rbg p ∧
        dV rbg p ≤ C_I * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
        C_I⁻¹ * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ≤ Ωbg p ∧ Ωbg p ≤ C_I * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ∧
        -- `du φbg leading asymptotic`
        |dU φbg p - (b0c n / |p.1|)| ≤ C_I * |p.1| ^ (1 - b0alpha n) ∧
        -- `bound for dV φbg II`
        |dV φbg p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ (2 : ℕ) + 1)) ∧
        |dU (dV φbg) p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ (2 : ℕ))) ∧
        -- `bound for du Omega II`
        |dU logQ p| ≤ C_I * |p.1| ^ (-1 : ℝ) ∧
        -- `bound for dV Omega II`
        |dV logQ p| + |dV logQ (uC p.2, p.2)| ≤
          C_I * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 1) + |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV2 rbg II`
        |dV (dV rbg) p| ≤ C_I * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 3) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 2)) ∧
        -- L.1732
        |dU (dU rbg) p| ≤ C_I * |p.1| ∧
        -- `bound for dV2 φbg II`
        |Real.sqrt (rbg p) * dV (dV φbg) p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 5 / 2)) ∧
        |dU (dV (dV φbg)) p| ≤
          C_I * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 1)) ∧
        -- `bound for dudV Omega II`
        |dU (dV logQ) p| ≤ C_I * (|p.1| ^ ((b0c n) ^ (2 : ℕ)) + |p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ)) ∧
        -- `bound for dV2 Omega II`
        |dV (dV logQ) p| ≤
          C_I * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for 3 der of rbg II`
        |dU (dU (dV rbg)) p| ≤ C_I * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ∧
        |dU (dV (dV rbg)) p| ≤ C_I * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 2) +
          |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ (2 : ℕ) + 1)) ∧
        -- `bound for dV3 rbg II`
        |dV (dV (dV rbg)) p| ≤ C_I * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 4) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 3)) ∧
        -- `bound for dV3 φbg II`
        |Real.sqrt (rbg p) * dV (dV (dV φbg)) p| ≤
          C_I * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 7 / 2) + |p.2| ^ ((n : ℝ) - 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ (2 : ℕ) + 3 / 2)) ∧
        -- `bound for dV3 Omega II`
        |dV (dV (dV logQ)) p| ≤ C_I * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV4 rbg II`
        |dV (dV (dV (dV rbg))) p| ≤ C_I * (|p.1| ^ (4 * (b0c n) ^ (2 : ℕ) + 5) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3))) ∧
      (∀ p ∈ D,
        |rbg p+p.1/2| ≤ C_I*|p.1|^((b0c n)^(2 : ℕ)+2) ∧
        |dU rbg p+1/2| ≤ C_I*|p.1|^(2 : ℕ) ∧
        |dV rbg p-dVa p| ≤ C_I*|dVa p| *|p.1|^(2-b0alpha n)) ∧
      (let RI := B0.regionI n Λ uIn
       let thetaC := fun v =>
         let p := (uCurve (b0c n) Λ v,v)
         Real.sqrt (rbg (toUV n p))*partialV RI (φbg ∘ toUV n) p /
           partialV RI (rbg ∘ toUV n) p
       let phiC := fun u => φbg (u,b0VC n Λ u)
       let approx := phiA (b0c n) Λ thetaC phiC
       let psi := fun p : ℝ × ℝ => φbg p-approx (p.1,b0vOfV n p.2)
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
        C⁻¹ * |Real.log (-p.1)| ≤ |φbg p| ∧ |φbg p| ≤ C * |Real.log (-p.1)| ∧
        C⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V0) φbg p| ∧
        |partialU (regionExt uIn V0) φbg p| ≤ C * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] φbg) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) φbg))) p| ≤
              C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1)) ∧
        |rbg p + p.1 / 2| ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ∧
        |partialU (regionExt uIn V0) rbg p + 1 / 2| ≤
          C * |p.1| ^ (b0c n ^ (2 : ℕ) + 1) ∧
        |partialV (regionExt uIn V0) rbg p - (kappaLN n (b0c n) Λ) / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| ≤
          C * (|(kappaLN n (b0c n) Λ) / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| * |p.1| ^ (2 - b0alpha n)) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V0))^[i] rbg) p| ≤
          C * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1) + 1)) ∧
        |partialU (regionExt uIn V0) rbg p| ≤ C ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V0))^[i - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) rbg))) p| ≤
              C * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        C⁻¹ * |p.1| ^ (b0c n ^ (2 : ℕ)) ≤ Ωbg p ∧ Ωbg p ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ)) ∧
        |partialU (regionExt uIn V0) Ωbg p| ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ) - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] (fun q => Real.log (Ωbg q))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0)
              (partialV (regionExt uIn V0) (fun q => Real.log (Ωbg q))))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1)))))),
    ∃ epsFam > 0, ∀ J : Set ℝ, IsCompact J → J.Nonempty → J ⊆ Ioo 0 epsFam →
    ∃ εa, IsLeast J εa ∧ ∃ vStar ∈ Ioo (uEps εa) 0,
    let H := bnc01CommonCoordinate n vStar
    let W := min (min 1 ((kappaLN n (b0c n) Λ)/(2*C))*(4 : ℝ)^(-(b0c n^2+2))*V0/2) V0
    let cut := fun ε => Function.invFunOn (bnTildeV n uIn V0 Ωbg rbg ε) (Icc 0 V0) W
    let X := H ∘ cut
    let D := fun ε => kM uIn (uEps ε) (X ε)
    let P := fun i ε => bncdClosedPiece n Λ uIn vStar ε (X ε) i
    let Dbg := kM uIn (uEps εa) (H V0)
    let G := Function.invFunOn H (Icc (b0VGamma n uIn) V0)
    let ΩB := paperChartLapse (Icc uIn (H V0)) G Ωbg
    let rB := paperChartField G rbg
    let φB := paperChartField G φbg
    ∀ Ω r φ : ℝ → ℝ × ℝ → ℝ,
      (∀ ε ∈ J, IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε) ∧
        (∀ p ∈ D ε, p.1 < p.2 → 0 < r ε p) ∧
        (∀ u ∈ Icc uIn (uEps ε), r ε (u,u) = 0 ∧ Ω ε (u,u) = 1 ∧
          partialV (D ε) (r ε) (u,u) = 1/2 ∧
          φ ε (u,u) = (1-ε)*phiCenterLog (b0c n) u) ∧
        ∀ x ∈ Icc (uEps ε) (X ε),
          let T := BnChainE.bndTopData Dbg ΩB rB φB ε x
          Ω ε (uEps ε,x) = Real.exp T.2.1 ∧
          r ε (uEps ε,x) = T.1 ∧ φ ε (uEps ε,x) = T.2.2) →
    ∃ δ > 0,
      (∃ m > 0, ∀ ε ∈ J, ∀ p ∈ D ε,
        m ≤ partialV (D ε) (r ε) p ∧ m*(p.2-p.1) ≤ r ε p ∧
        (δ ≤ p.2-p.1 → m*δ ≤ r ε p)) ∧
      let firstOrder := fun (i : Fin 6) (M : ℝ) =>
        ∀ ε ∈ J, ∀ p ∈ P i ε,
          M⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ M ∧ 0 ≤ r ε p ∧ r ε p ≤ M ∧
          |partialV (P i ε) (r ε) p| + |partialV (P i ε) (φ ε) p| +
            |partialV (P i ε) (fun q => Real.log (Ω ε q)) p| ≤ M
      let H5 := ∃ M > 0, firstOrder 4 M
      let H6 := ∃ M > 0, firstOrder 5 M
      let rows := fun (i : Fin 6) (ε K : ℝ) =>
        ∀ p ∈ P i ε,
          K⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ K ∧ r ε p ≤ K ∧
          ∀ f ∈ [r ε, φ ε, (fun q => Real.log (Ω ε q)), Ω ε],
            (|partialU (P i ε) f p| + |partialV (P i ε) f p| ≤ K) ∧
            (δ ≤ p.2-p.1 →
              (∀ j : ℕ, 1 ≤ j → j ≤ 3 → |((partialV (P i ε))^[j] f) p| ≤ K) ∧
              (∀ j : ℕ, j ≤ 2 → |partialU (P i ε) ((partialV (P i ε))^[j] f) p| ≤ K))
      (∃ K > 0, ∀ ε ∈ J, ∀ i : Fin 6, i.val < 4 → rows i ε K) ∧
      (H5 → H6 → ∃ K > 0, ∀ ε ∈ J, ∀ i : Fin 6, rows i ε K ∧
        (4 ≤ i.val → ∀ p ∈ P i ε, |((partialV (P i ε))^[3] (fun q => Real.log (Ω ε q))) p| ≤ K)) := by
  let κ := kappaLN n (b0c n) Λ
  have hκ : 0 < κ := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hΛabs : 0 < |Λ| := abs_pos.mpr hΛ.ne
    dsimp [κ,kappaLN]
    positivity
  obtain ⟨UC,hUC,cover⟩ := bn10_covering_closed_range hn κ C hκ hC
  obtain ⟨UR,hUR,eR,heR,regionI⟩ := bncdZ_regionI_rows_on_retained_development hn hΛ
  obtain ⟨UF,hUF,eF,heF,_,firstStrip⟩ := bncdZ_first_strip_rows_on_retained_development hn hΛ
  obtain ⟨US,hUS,eS,heS,heS16,hCover⟩ := bncd_retained_six_piece_cover hn hΛ
  obtain ⟨UP,hUP,hPastCover⟩ := EpsChainB.firstStrip_compactPastCover hΛ
  let UG := ((2 : ℝ)^(33/20 : ℝ)*curveCoeffEps (b0c n) Λ 0)^(-4/7 : ℝ)
  let eG := min (1/16) (1/(16*(1+|Real.log |Λ| / Real.log 4|)))
  have hg := bncdThm_order_from_reviewed_curve_cutoff hn hΛ
  obtain ⟨hUG,heG,hOrder⟩ : 0 < UG ∧ 0 < eG ∧ _ := hg
  let U := min UC (min UR (min UF (min US (min UP (min 1 UG)))))
  refine ⟨U,lt_min hUC (lt_min hUR (lt_min hUF (lt_min hUS
    (lt_min hUP (lt_min one_pos hUG))))),1,one_pos,?_⟩
  intro uIn hu V0 hV Ωbg rbg φbg hBG
  have liftU {T : ℝ} (h : U ≤ T) : uIn ∈ Ico (-T) 0 :=
    ⟨((neg_le_neg h).trans_lt hu.1).le,hu.2⟩
  have huSmall : -1 < uIn := (neg_le_neg (by simp [U,min_le_iff] : U ≤ 1)).trans_lt hu.1
  have huAbs : |uIn| < 1 := by rw [abs_of_neg hu.2]; linarith
  have hCap : 0 < eps1 uIn := by
    unfold eps1
    exact one_div_pos.mpr (Real.logb_pos (by norm_num)
      ((lt_div_iff₀ (abs_pos.mpr hu.2.ne)).mpr (by simpa using huAbs)))
  let cap := min 1 (min eR (min eF (min eS (min eG (eps1 uIn)))))
  refine ⟨cap,lt_min one_pos (lt_min heR.1 (lt_min heF (lt_min heS (lt_min heG hCap)))),?_⟩
  intro J hJ hNE hRange
  obtain ⟨εa,ha⟩ := hJ.exists_isLeast hNE
  obtain ⟨εb,hb⟩ := hJ.exists_isGreatest hNE
  have hHull : J ⊆ Icc εa εb := fun _ he => ⟨ha.2 he,hb.2 he⟩
  have hRange' : Icc εa εb ⊆ Ioo 0 cap :=
    fun _ he => ⟨(hRange ha.1).1.trans_le he.1,he.2.trans_lt (hRange hb.1).2⟩
  have hBound {ε t : ℝ} (he : ε ∈ Icc εa εb) (ht : cap ≤ t) : ε < t :=
    (hRange' he).2.trans_le ht
  have hTime (ε : ℝ) (he : ε ∈ J) : uEps ε ∈ Ioo uIn 0 :=
    (bn01_between_iff hu.2 huSmall (hRange he).1).mpr
      (hBound (hHull he) (by simp [cap,min_le_iff]))
  let vStar := uEps εa/4
  have hStar : vStar ∈ Ioo (uEps εa) 0 := by
    have ht := uEps_neg (hRange ha.1).1
    exact ⟨by dsimp [vStar]; linarith,by dsimp [vStar]; linarith⟩
  refine ⟨εa,ha,vStar,hStar,?_⟩
  intro H W cut X D P Dbg G ΩB rB φB Ω r φ hInput
  have hn1 : 1 ≤ n := by omega
  have hSmooth := bnc01_common_smooth hn1 hStar.2
  have hMono : StrictMono H := hSmooth.2.1
  have htA (ε : ℝ) (he : ε ∈ J) : uEps ε ≤ uEps εa :=
    bn01_strictAntiOn.antitoneOn (hRange ha.1).1 (hRange he).1 (ha.2 he)
  have htStar (ε : ℝ) (he : ε ∈ J) : uEps ε < vStar :=
    (htA ε he).trans_lt hStar.1
  have hε (ε : ℝ) (he : ε ∈ J) : ε ∈ Ioo (0 : ℝ) 1 :=
    ⟨(hRange he).1,hBound (hHull he) (by simp [cap,min_le_iff])⟩
  -- The covering Jacobian controls the cutoff on the prescribed background.
  have hCutRange (ε : ℝ) (he : ε ∈ J) : cut ε ∈ Ioc 0 V0 := by
    have huC : |uIn| ≤ UC := by
      rw [abs_of_neg hu.2]
      exact neg_le.mp (liftU (by simp [U,min_le_iff])).1
    have hparam : ε ∈ Ioc (0 : ℝ) (min 1 (eps1 uIn)) :=
      ⟨(hε ε he).1,le_min (hε ε he).2.le
        (hBound (hHull he) (by simp [cap,min_le_iff])).le⟩
    have hT := (cover huC hu.2 hV.1 Ωbg rbg φbg hBG ε hparam).1
    let k := min 1 (κ/(2*C))*(4 : ℝ)^(-(b0c n^2+2))
    have hk : 0 < k := mul_pos (lt_min one_pos (by positivity))
      (Real.rpow_pos_of_pos (by norm_num) _)
    have hW := bn10_canonical_width (n := n) hκ hC hV.1
    have ht := hTime ε he
    obtain ⟨hFull,_,hF,_,_,_⟩ := bncdCH_full_outgoing_integral hn hΛ hu.2 hV.1
      hBG.1 hBG.2.2.1 (show uEps ε ∈ Ico uIn 0 from ⟨ht.1.le,ht.2⟩)
    have hCT : ContDiffOn ℝ 1 (bnTildeV n uIn V0 Ωbg rbg ε) (Icc 0 V0) :=
      ((hFull.contDiffOn.mono (Icc_subset_Icc_left (b0Vchart_neg (n := n) ht.2).le)).of_le
        (by norm_num)).congr hF.symm
    have hCut := bn04_cutoff_geometry hV.1 hk (hW.1.trans hW.2.1)
      hW.2.2.2.le hCT (by simp [bnTildeV]) (fun V hV' => (hT V hV').1) (R := id)
      contDiffOn_id (by simp)
      (fun y hy => by rw [(hasDerivWithinAt_id y (Icc 0 V0)).derivWithin
        (uniqueDiffOn_Icc hV.1 y hy)]; exact one_pos)
    exact ⟨hCut.1.1,hCut.1.2.le⟩
  have hCutTop (ε : ℝ) (he : ε ∈ J) : X ε ≤ H V0 :=
    hMono.monotone (hCutRange ε he).2
  let z := fun ε => H (coordV n (vCurveEps (b0c n) Λ ε (uEps ε)))
  let T := fun ε => kM uIn (uEps ε) (z ε)
  have hGap (ε : ℝ) (he : ε ∈ J) :
      uEps ε < z ε ∧ z ε < H 0 ∧ H 0 < X ε := by
    have hSmall : ε ∈ Ioc (0 : ℝ) eS :=
      ⟨(hRange he).1,(hBound (hHull he) (by simp [cap,min_le_iff])).le⟩
    obtain ⟨hs,h0,_⟩ := hCover uIn (liftU (by simp [U,min_le_iff])) ε hSmall
      (hTime ε he).1 vStar ⟨htStar ε he,hStar.2⟩ (cut ε) (hCutRange ε he).1.le
    exact ⟨hs,h0,hMono (hCutRange ε he).1⟩
  have hX (ε : ℝ) (he : ε ∈ J) : uEps ε < X ε :=
    (hGap ε he).1.trans ((hGap ε he).2.1.trans (hGap ε he).2.2)
  have hTD (ε : ℝ) (he : ε ∈ J) : T ε ⊆ D ε := fun _ hp =>
    ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans ((hGap ε he).2.1.trans (hGap ε he).2.2).le⟩
  have hSol (ε : ℝ) (he : ε ∈ J) := (hInput ε he).1
  have hCentre (ε : ℝ) (he : ε ∈ J) := (hInput ε he).2.2.1
  have hBgSlope := Prio18.bnc02_background_slope hn hu.2 hV.1 hBG.1.1
    (fun p hp => (hBG.2.1 p hp).2.1)
    (fun p hp => (hBG.2.2.1 p hp).2.trans_le (hBG.2.2.1 p hp).1)
  obtain ⟨hPaper,hPaperCentre⟩ :=
    NonColl.nonCollapsingDataDefinition_smoothPaperBackground hn hΛ hu.2 hV.1 hBG.1
  obtain ⟨hBg,hPositive,hBgCentre⟩ := bncdTU_background_on_common_polygon hn1
    (hTime εa ha.1).1 hStar.1 hStar.2 hV.1 hBG.1.1 hBgSlope
    (fun u hu' => by
      have hu₀ := hu'.2.trans_lt (hStar.1.trans hStar.2)
      exact ⟨(hPaperCentre.2 (u,u) ⟨hu'.1,le_rfl,hu₀⟩ rfl).2.2.2.2.1,
        (hBG.1.2.2 u ⟨hu'.1,hu₀⟩).2.2.2⟩)
  have hChart := (bndO1_source_chart hn1 (hTime εa ha.1).1 hStar.1.le hStar.2 hV.1.le).2
  -- The cone traces identify the prescribed fields in both charts.
  have hTrace (ε : ℝ) (he : ε ∈ J) (x : ℝ) (hx : x ∈ Icc (uEps ε) (X ε)) :
      r ε (uEps ε,x) = rB (uEps ε,x) ∧ φ ε (uEps ε,x) = (1-ε)*φB (uEps ε,x) := by
    have hw := (hInput ε he).2.2.2 x hx
    exact ⟨hw.2.1, hw.2.2⟩
  have hTraceOld (ε : ℝ) (he : ε ∈ J) (V : ℝ)
      (hv : V ∈ Icc (b0VGamma n (uEps ε)) (cut ε)) :
      r ε (uEps ε,H V) = rbg (uEps ε,V) ∧
      φ ε (uEps ε,H V) = (1-ε)*φbg (uEps ε,V) := by
    have hCentreV : H (b0VGamma n (uEps ε)) = uEps ε :=
      bnc01_common_centre hn1 hStar.2 (htStar ε he).le
    have hv' : V ∈ Icc (b0VGamma n uIn) V0 :=
      ⟨((b0Vchart_le_iff hn1 hu.2 (hTime ε he).2).2 (hTime ε he).1.le).trans hv.1,
        hv.2.trans (hCutRange ε he).2⟩
    have hh := hTrace ε he (H V) ⟨hCentreV ▸ hMono.monotone hv.1,hMono.monotone hv.2⟩
    have hInv : G (H V) = V := hChart.hg.leftInvOn hv'
    simpa only [rB,φB,paperChartField,hInv] using hh
  obtain ⟨m,hm,hRadial⟩ := bncdR_propagate_across_compact_common_cones hn1 hΛ
    (hTime εb hb.1).1 (htA εb hb.1) hStar.1.le hStar.2 hV.1.le
    hBG.1.1.2.2.2.1 hBG.1.1.2.1 hBgSlope
  have hRad (ε : ℝ) (he : ε ∈ J) (p : ℝ × ℝ) (hp : p ∈ D ε) :
      m ≤ partialV (D ε) (r ε) p ∧ m*(p.2-p.1) ≤ r ε p ∧
      ∀ t > 0, t ≤ p.2-p.1 → m*t ≤ r ε p := by
    have htB : uEps εb ≤ uEps ε :=
      bn01_strictAntiOn.antitoneOn (hRange he).1 (hRange hb.1).1 (hb.2 he)
    exact hRadial (uEps ε) ⟨htB,htA ε he⟩ (cut ε) ⟨(hCutRange ε he).1.le,(hCutRange ε he).2⟩
      (Ω ε) (r ε) (φ ε) (fun u => (1-ε)*phiCenterLog (b0c n) u) (hSol ε he)
      (fun u hu' => by
        obtain ⟨hR,hO,hV,hP⟩ := hCentre ε he u hu'
        exact ⟨hR,hV,hO,hP⟩)
      (fun V hv => (hTraceOld ε he V hv).1) p hp
  have hCone (ε : ℝ) (he : ε ∈ J) (x : ℝ) (hx : x ∈ Icc (uEps ε) (X ε)) :
      (uEps ε,x) ∈ Dbg ∩ D ε :=
    ⟨⟨(hTime ε he).1.le,htA ε he,hx.1,hx.2.trans (hCutTop ε he)⟩,
     ⟨(hTime ε he).1.le,le_rfl,hx.1,hx.2⟩⟩
  obtain ⟨A,hA,hJets⟩ := bncdTU_common_cone_jet_bounds
    (P := Dbg) (v := uEps) (z := uEps) (X := X) (D := D)
    hJ (isCompact_kM _ _ _) hBg hPositive
    (fun ε he => ⟨le_rfl,hX ε he⟩) hSol hCone hTrace
    (fun ε he =>
      let bg := hBgCentre (uEps ε) ⟨(hTime ε he).1.le,htA ε he⟩
      ⟨bg.1,(hCentre ε he _ ⟨(hTime ε he).1.le,le_rfl⟩).2.1,bg.2⟩)
  have hMG : bncMassGapCutoff (fun _ => True) = 1 :=
    le_antisymm (bnc0901S_massGapCutoff_le_one _) ((bnc0901S_massGapCutoff_spec _).2 1
      le_rfl (fun _ _ => trivial))
  have hCornerRange : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 uIn) 1 1 (fun _ => True)) := by
    intro ε he
    simp only [bncFamilyCutoff,hMG,min_assoc,min_self]
    exact ⟨(hRange' he).1,lt_min (hBound he (by simp [cap,min_le_iff]))
      (hBound he (by simp [cap,min_le_iff]))⟩
  obtain ⟨dNear,hdNear,Cnear,hCnear,hNear⟩ := FrontierBNC.retainedNearCentreBounds
    hn hΛ hu.2 huAbs hV.1 (ha.2 hb.1) hCornerRange hStar hBG.1
    hHull (X := X) (Ω := Ω) (r := r) (φ := φ)
    (fun ε he => by
      rw [← bnc01_common_centre hn1 hStar.2 (show vStar ≤ vStar from le_rfl)]
      exact hMono.monotone ((b0Vchart_neg hStar.2).le.trans (hCutRange ε he).1.le))
    hSol (fun ε he => (hInput ε he).2.1) hCentre
    (fun ε he v hv => by
      have hv₀ := hv.2.trans_lt hStar.2
      have hV' : b0VGamma n v ∈ Icc (b0VGamma n (uEps ε)) (cut ε) :=
        ⟨(b0Vchart_le_iff hn1 (hTime ε he).2 hv₀).2 hv.1,
          (b0Vchart_neg hv₀).le.trans (hCutRange ε he).1.le⟩
      have hh := hTraceOld ε he (b0VGamma n v) hV'
      rw [show H (b0VGamma n v) = v from bnc01_common_centre hn1 hStar.2 hv.2] at hh
      exact hh)
  have hcone := bn01_continuousOn.mono (fun ε he => (hRange he).1)
  have hz : ContinuousOn z J := by
    have hi := (Prio18.bnc02_interfaces (b0Par_c_pos n hn).ne' hΛ.ne
      (hRange ha.1).1 (hε εb hb.1).2 n).2
    refine hSmooth.1.continuous.comp_continuousOn ((hi.mono hHull).congr (fun ε _ => ?_))
    simp only [vCurveEps,cEps,zEps,alphaEps,vCurve,zC,alphaC,
      neg_mul,Real.rpow_eq_pow,coordV]
  obtain ⟨d,hd,hMinGap⟩ := bncdTU_strip_separation hJ hz hcone (fun ε he => (hGap ε he).1)
  let width := min dNear d
  have hwidth : 0 < width := lt_min hdNear hd
  let δ := width/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδd : δ ≤ d := by
    dsimp [δ]
    linarith [show width ≤ d from min_le_right _ _]
  have hClear (i : Fin 6) (hi : 4 ≤ i.val) (ε : ℝ) (he : ε ∈ J) (p : ℝ × ℝ)
      (hp : p ∈ P i ε) : d ≤ p.2-p.1 := by
    have h := (bncdThm_canonical_pieces (X := X ε) (a := uIn) hn hΛ hStar.2
      (hε ε he)).2.2 i hi p hp
    have hh : p.1 ≤ uEps ε ∧ z ε ≤ p.2 := by
      simpa only [z,H,vCurveEps,cEps,zEps,alphaEps,vCurve,zC,alphaC,neg_mul,
        Real.rpow_eq_pow] using h
    exact (hMinGap ε he).trans (sub_le_sub hh.2 hh.1)
  have hPiece (ε : ℝ) (he : ε ∈ J) (i : Fin 6) :
      UniqueDiffOn ℝ (P i ε) ∨ P i ε = {(uIn,uEps ε)} := by
    by_cases hi : i.val < 4
    · have huG : uIn ∈ Ico (-(min 1 UG)) 0 := liftU (by simp [U,min_le_iff])
      have heG' : ε ∈ Ioc (0 : ℝ) eG :=
        ⟨(hRange he).1,(hBound (hHull he) (by simp [cap,min_le_iff])).le⟩
      exact ((bncdThm_early_piece_derivatives hn hΛ (htStar ε he).le hStar.2 (hε ε he)
        (hTime ε he).1 (hOrder uIn huG ε heG' (hTime ε he).1.le).1
        (hGap ε he).2.2.le i hi).2).imp And.left id
    · obtain ⟨hs,h0,hx⟩ := hGap ε he
      exact Or.inl (bncdThm_late_piece_derivatives (hTime ε he).1 hs h0 hx i (by omega)).1
  have hPos (ε : ℝ) (he : ε ∈ J) (p : ℝ × ℝ) (hp : p ∈ D ε) (hc : p ∉ centerLine) :
      0 < r ε p := (hInput ε he).2.1 p hp (lt_of_le_of_ne hp.2.2.1 hc)
  have hCen (ε : ℝ) (he : ε ∈ J) (p : ℝ × ℝ) (hp : p ∈ D ε ∩ centerLine) :
      r ε p = 0 ∧ partialV (D ε) (r ε) p = 1/2 ∧ Ω ε p = 1 ∧
      φ ε p = phiCenterLog (cEps (b0c n) ε) p.1 := by
    have h := hCentre ε he p.1 ⟨hp.1.1,hp.1.2.1⟩
    have hEq : (p.1,p.1) = p := Prod.ext rfl hp.2
    rw [hEq] at h
    refine ⟨h.1,h.2.2.1,h.2.1,?_⟩
    rw [h.2.2.2]
    unfold phiCenterLog cEps
    ring
  obtain ⟨MR,hMR,hRegion⟩ := regionI uIn (liftU (by simp [U,min_le_iff]))
    (hRange ha.1).1 (hBound (hHull hb.1) (by simp [cap,min_le_iff])) hStar.2
  obtain ⟨MS,hMS,hStrip⟩ := firstStrip uIn (liftU (by simp [U,min_le_iff]))
    (hRange ha.1).1 (hBound (hHull hb.1) (by simp [cap,min_le_iff])) hStar.2
  let M := max MR MS
  have hM : 1 ≤ M := hMR.trans (le_max_left _ _)
  let Base := fun (N ε : ℝ) (p : ℝ × ℝ) =>
    N⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ N ∧ 0 ≤ r ε p ∧ r ε p ≤ N ∧
    |partialV (D ε) (r ε) p|+|partialV (D ε) (φ ε) p|+
      |partialV (D ε) (fun q => Real.log (Ω ε q)) p| ≤ N
  have widen {N K ε : ℝ} {p : ℝ × ℝ} (hN : 0 < N) (hNK : N ≤ K) (h : Base N ε p) :
      Base K ε p :=
    ⟨((inv_le_inv₀ (hN.trans_le hNK) hN).mpr hNK).trans h.1,
     h.2.1.trans hNK,h.2.2.1,h.2.2.2.1.trans hNK,h.2.2.2.2.trans hNK⟩
  have earlyBase (ε : ℝ) (he : ε ∈ J) (p : ℝ × ℝ) (hp : p ∈ T ε) : Base M ε p := by
    let t := uEps ε
    let s := vCurveEps (b0c n) Λ ε t
    let g := fun v => H (b0Vchart n v)
    have he16 : ε ≤ 1/16 :=
      (hBound (hHull he) (by simp [cap,min_le_iff] : cap ≤ eS)).le.trans heS16
    obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn (b0c_sq_eq n hn)
    have hcε : 3/4 ≤ (cEps (b0c n) ε)^2 :=
      (rrP_parameterShifts hc₀ hc₁ (hRange he).1.le he16).2.2.2.1.le
    have hEarly := (hPastCover (b0c n) ε (hRange he).1 hcε uIn
      (liftU (by simp [U,min_le_iff])) s le_rfl).1
    have hHps : g p.1 = p.1 := bnc01_common_centre hn1 hStar.2
      (hp.2.1.trans (htStar ε he).le)
    have hHs : g s = z ε := rfl
    have hg : Continuous g := hSmooth.1.continuous.comp
      ((continuous_abs.rpow_const (fun _ => Or.inr (by positivity))).neg)
    have hs : t < s := by
      by_contra! hst
      have hneg : s < 0 := hst.trans_lt (hTime ε he).2
      have hh := hMono.monotone ((b0Vchart_le_iff hn1 hneg (hTime ε he).2).2 hst)
      have hHt : H (b0Vchart n t) = t := bnc01_common_centre hn1 hStar.2 (htStar ε he).le
      change g s ≤ H (b0Vchart n t) at hh
      rw [hHs,hHt] at hh
      exact (not_le_of_gt (hGap ε he).1) hh
    have hps : p.1 ≤ s := hp.2.1.trans hs.le
    have hp2 : p.2 ∈ Icc (g p.1) (g s) :=
      ⟨hHps.symm ▸ hp.2.2.1,hHs.symm ▸ hp.2.2.2⟩
    obtain ⟨v,hv,hgv⟩ := intermediate_value_Icc hps hg.continuousOn hp2
    have hv' : (p.1,v) ∈ kM uIn t s := ⟨hp.1,hp.2.1,hv.1,hv.2⟩
    have heq : (p.1,g v) = p := Prod.ext rfl hgv
    rcases hEarly.symm ▸ hv' with hRI | hFS
    · have h := hRegion Ωbg rbg φbg (hPaper 3 (by norm_num)) hPaperCentre ε (hHull he)
        (hTime ε he).1 (htStar ε he).le (hCutRange ε he).1.le (Ω ε) (r ε) (φ ε)
        (hSol ε he) (hPos ε he) (hCen ε he) (hTraceOld ε he) (p.1,v) hRI
      exact widen (zero_lt_one.trans_le hMR) (le_max_left _ _) (heq ▸ h.2)
    · have h := hStrip V0 hV.1 Ωbg rbg φbg hBG.1.1 hPaperCentre ε (hHull he)
        (hBound (hHull he) (by simp [cap,min_le_iff])) (hTime ε he).1
        (htStar ε he).le (hCutRange ε he).1.le (Ω ε) (r ε) (φ ε)
        (hSol ε he) (hPos ε he) (hCen ε he)
        (fun y hy => hm.trans_le (hRad ε he _ ⟨(hTime ε he).1.le,le_rfl,hy.1,hy.2⟩).1)
        (hTraceOld ε he) (p.1,v) hFS
      exact widen (zero_lt_one.trans_le hMS) (le_max_right _ _) (heq ▸ h.2)
  let ω := fun ε p => Real.log (Ω ε p)
  have hr3 (ε : ℝ) (he : ε ∈ J) : ContDiffOn ℝ 3 (r ε) (D ε) :=
    (hSol ε he).2.2.2.1.of_le (by norm_num)
  have hω3 (ε : ℝ) (he : ε ∈ J) : ContDiffOn ℝ 3 (ω ε) (D ε) :=
    (hSol ε he).2.2.1.log (fun p hp => ((hSol ε he).2.2.2.2.2.1 p hp).ne')
  have hfp (ε : ℝ) (he : ε ∈ J) (f : ℝ × ℝ → ℝ)
      (hf : f ∈ [r ε,φ ε,ω ε,Ω ε]) : ContDiffOn ℝ 3 f (D ε) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hr3 ε he
    · exact (hSol ε he).2.2.2.2.1
    · exact hω3 ε he
    · exact (hSol ε he).2.2.1
  have hvPiece (ε : ℝ) (he : ε ∈ J) (i : Fin 6) (p : ℝ × ℝ) (hp : p ∈ P i ε)
      (hP : UniqueDiffOn ℝ (P i ε)) (f : ℝ × ℝ → ℝ) (hf : f ∈ [r ε,φ ε,ω ε,Ω ε])
      (j : ℕ) (hj : j ≤ 3) :
      ((partialV (P i ε))^[j] f) p = ((partialV (D ε))^[j] f) p := by
    simpa only [Function.iterate_zero,id_eq] using
      bncdThm_canonical_restrict (D := D ε) (Q := P i ε) (fun _ hq => hq.1)
        hP (hSol ε he).2.1 (hfp ε he f hf) (show 0+j ≤ 3 by omega) hp
  let L := max 0 (H V0-uIn)
  have hL : 0 ≤ L := le_max_left _ _
  let I := Icc uIn (uEps εa)
  have hCont : ContinuousOn (phiCenterLog (b0c n)) I := by
    unfold phiCenterLog
    exact continuousOn_const.mul (continuousOn_id.neg.log (fun u hu' =>
      neg_ne_zero.mpr (hu'.2.trans_lt (hTime εa ha.1).2).ne))
  obtain ⟨A₀,hA₀⟩ := isCompact_Icc.bddAbove_image hCont.abs
  let M₀ := max 0 A₀
  have hM₀ : 0 ≤ M₀ := le_max_left _ _
  have hCentreBound (ε : ℝ) (he : ε ∈ J) (u : ℝ) (hu' : u ∈ Icc uIn (uEps ε)) :
      |φ ε (u,u)| ≤ M₀ := by
    rw [(hCentre ε he u hu').2.2.2,abs_mul,abs_of_nonneg (sub_nonneg.mpr (hε ε he).2.le)]
    have hDatum := hA₀ (mem_image_of_mem _ (show u ∈ I from ⟨hu'.1,hu'.2.trans (htA ε he)⟩))
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hε ε he).1])).trans
      (hDatum.trans (le_max_right _ _))
  have hMass (ε : ℝ) (he : ε ∈ J) (t : ℝ) (ht : (t,t) ∈ D ε) :
      r ε (t,t) = 0 ∧ Ω ε (t,t) = 1 ∧ hawkingMass Λ (D ε) (Ω ε) (r ε) (t,t) = 0 := by
    have hc := hCentre ε he t ⟨ht.1,ht.2.1⟩
    exact ⟨hc.1,hc.2.1,(BnChainA.bndO1_centre_mass (hTime ε he).1 (hX ε he).le (hSol ε he)
      (fun p hp => ⟨(hCen ε he p hp).1,(hCen ε he p hp).2.1,(hCen ε he p hp).2.2.1⟩)
      (t,t) ⟨ht,rfl⟩).2⟩
  let First := fun (N ε : ℝ) (p : ℝ × ℝ) =>
    |r ε p| ≤ N ∧ |Ω ε p| ≤ N ∧ |partialU (D ε) (r ε) p| ≤ N ∧
    |partialU (D ε) (φ ε) p| ≤ N ∧ |partialU (D ε) (ω ε) p| ≤ N ∧
    |partialV (D ε) (r ε) p| ≤ N ∧ |partialV (D ε) (φ ε) p| ≤ N ∧
    |partialV (D ε) (ω ε) p| ≤ N
  -- Integrate the first u-derivatives on the polygon ending at Y.
  have firstOn {Y : ℝ → ℝ} {N : ℝ} (hN : 0 < N)
      (hY : ∀ ε ∈ J, uEps ε < Y ε ∧ Y ε ≤ X ε)
      (hBase : ∀ ε ∈ J, ∀ p ∈ kM uIn (uEps ε) (Y ε), Base N ε p) :
      ∃ K ≥ 1, N ≤ K ∧ ∀ ε ∈ J, ∀ p ∈ kM uIn (uEps ε) (Y ε), First K ε p := by
    let N' := N+(M₀+N*L)
    have hNN' : N ≤ N' := by dsimp [N']; linarith [mul_nonneg hN.le hL]
    have hN' := hN.trans_le hNN'
    have hYLen (ε : ℝ) (he : ε ∈ J) := (hY ε he).2.trans (hCutTop ε he)
    have hZ (ε : ℝ) (he : ε ∈ J) (p : ℝ × ℝ) (hp : p ∈ kM uIn (uEps ε) (Y ε)) :
        N'⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ N' ∧ 0 ≤ r ε p ∧ r ε p ≤ N' ∧
        |partialV (D ε) (r ε) p|+|partialV (D ε) (φ ε) p|+
          |partialV (D ε) (ω ε) p|+|φ ε p| ≤ N' := by
      have hseg (s : ℝ) (hs : s ∈ Icc p.1 p.2) : (p.1,s) ∈ kM uIn (uEps ε) (Y ε) :=
        ⟨hp.1,hp.2.1,hs.1,hs.2.trans hp.2.2.2⟩
      have hsegD (s : ℝ) (hs : s ∈ Icc p.1 p.2) : (p.1,s) ∈ D ε :=
        ⟨hp.1,hp.2.1,hs.1,hs.2.trans (hp.2.2.2.trans (hY ε he).2)⟩
      have hLen : p.2-p.1 ≤ L :=
        (sub_le_sub (hp.2.2.2.trans (hYLen ε he)) hp.1).trans (le_max_right _ _)
      have hValue := bncdZ_scalar_bound ((hSol ε he).2.2.2.2.1.of_le (by norm_num))
        hp.2.2.1 hLen hN.le (hCentreBound ε he p.1 ⟨hp.1,hp.2.1⟩) hsegD
        (fun s hs => by
          have h := (hBase ε he _ (hseg s hs)).2.2.2.2
          linarith [abs_nonneg (partialV (D ε) (r ε) (p.1,s)),
            abs_nonneg (partialV (D ε) (ω ε) (p.1,s))])
      have h := hBase ε he p hp
      refine ⟨((inv_le_inv₀ hN' hN).mpr hNN').trans h.1,h.2.1.trans hNN',h.2.2.1,
        h.2.2.2.1.trans hNN',?_⟩
      exact add_le_add h.2.2.2.2 hValue
    obtain ⟨K,hK,hU⟩ := bncdThm_first_rows_on_truncated_polygon (s := Y) (X := X)
      hm hN' hL (fun ε he => (hTime ε he).1)
      (fun ε he => ⟨(hY ε he).1,(hY ε he).2,
        (sub_le_sub_right (hYLen ε he) _).trans (le_max_right _ _)⟩)
      hSol hMass hRad hZ
    let K' := N+K+1
    have hKK' : K ≤ K' := by dsimp [K']; linarith
    have hNK' : N ≤ K' := by dsimp [K']; linarith
    refine ⟨K',by dsimp [K']; linarith,hNK',?_⟩
    intro ε he p hp
    obtain ⟨_,hΩ,hr0,hr,hVsum⟩ := hBase ε he p hp
    have hU' := hU ε he p hp
    have hΩ0 : 0 < Ω ε p := (hSol ε he).2.2.2.2.2.1 p
      ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans (hY ε he).2⟩
    unfold First
    rw [abs_of_nonneg hr0,abs_of_pos hΩ0]
    refine ⟨hr.trans hNK',hΩ.trans hNK',?_,?_,?_,?_,?_,?_⟩
    all_goals linarith [abs_nonneg (partialU (D ε) (r ε) p),
      abs_nonneg (partialU (D ε) (φ ε) p), abs_nonneg (partialU (D ε) (ω ε) p),
      abs_nonneg (partialV (D ε) (r ε) p), abs_nonneg (partialV (D ε) (φ ε) p),
      abs_nonneg (partialV (D ε) (ω ε) p)]
  obtain ⟨E,hE,hME,hEarlyFirst⟩ := firstOn (zero_lt_one.trans_le hM)
    (fun ε he => ⟨(hGap ε he).1,((hGap ε he).2.1.trans (hGap ε he).2.2).le⟩) earlyBase
  have hE₂ : 1 ≤ 2*E := by linarith
  have hEarlyFirst' (ε : ℝ) (he : ε ∈ J) (p : ℝ × ℝ) (hp : p ∈ T ε) :
      |r ε p| ≤ 2*E ∧ |Ω ε p| ≤ 2*E ∧
      ∀ f ∈ [r ε,φ ε,ω ε], |partialU (D ε) f p|+|partialV (D ε) f p| ≤ 2*E := by
    obtain ⟨hr,hΩ,hur,hup,huo,hvr,hvp,hvo⟩ := hEarlyFirst ε he p hp
    refine ⟨by linarith,by linarith,?_⟩
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl <;> linarith
  have hGapWidth (ε : ℝ) (he : ε ∈ J) : uEps ε+width ≤ z ε := by
    have hw : width ≤ d := min_le_right _ _
    linarith [hMinGap ε he]
  -- The cone and near-centre jets supply the early transport data.
  obtain ⟨N,hN,hInitial⟩ := bncdThm_early_initial_jets_from_near_centre
    (c := uEps) (s := z) (X := X) hwidth (zero_le_one.trans hE₂) hCnear
    (fun ε he => ⟨(hTime ε he).1,hGapWidth ε he,
      ((hGap ε he).2.1.trans (hGap ε he).2.2).le⟩)
    hSol hEarlyFirst' (fun ε he p hp hp' => by
      have hThird := (hNear ε he p (hTD ε he hp) (hp'.trans (min_le_left _ _))).2
        [false,false,false] rfl
      simpa only [wordPartial,Function.iterate_succ_apply',Function.iterate_zero_apply] using hThird)
  obtain ⟨Kearly,hKearly,hEarly⟩ := bncdThm_transport_from_near_centre_and_cone
    (c := uEps) (s := z) (X := X) (δ := δ) (A := max A N) (L := -uIn)
    hm hδ hE₂ (hA.le.trans (le_max_left _ _))
    (fun ε he => ⟨(hTime ε he).1,(hGap ε he).1.le,
      ((hGap ε he).2.1.trans (hGap ε he).2.2).le,
      by linarith [(hTime ε he).2]⟩)
    hSol (fun ε he p hp => (hRad ε he p (hTD ε he hp)).2.1) hEarlyFirst'
    (fun ε he p hp hEdge j hj hj' => by
      rcases hEdge with hTop | hSome
      · rcases p with ⟨u,v⟩
        change u = uEps ε at hTop
        subst u
        exact (hJets ε he v ⟨hp.2.2.1,(hTD ε he hp).2.2.2⟩ j hj').trans (le_max_left _ _)
      · exact (hInitial ε he p hp hSome j hj hj').trans (le_max_right _ _))
  refine ⟨δ,hδ,⟨m,hm,fun ε he p hp => ⟨(hRad ε he p hp).1,(hRad ε he p hp).2.1,
    (hRad ε he p hp).2.2 δ hδ⟩⟩,?_⟩
  intro firstOrder H5 H6 rows
  let High := fun (K ε : ℝ) (p : ℝ × ℝ) =>
    (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      (|((partialV (D ε))^[j] (r ε)) p|+|((partialV (D ε))^[j] (φ ε)) p|+
        |((partialV (D ε))^[j] (ω ε)) p| ≤ K) ∧ |((partialV (D ε))^[j] (Ω ε)) p| ≤ K) ∧
    (∀ j : ℕ, j ≤ 2 →
      |partialU (D ε) ((partialV (D ε))^[j] (r ε)) p| ≤ K ∧
      |partialU (D ε) ((partialV (D ε))^[j] (φ ε)) p| ≤ K ∧
      |partialU (D ε) ((partialV (D ε))^[j] (ω ε)) p| ≤ K ∧
      |partialU (D ε) ((partialV (D ε))^[j] (Ω ε)) p| ≤ K)
  let coefficient := fun B N K : ℝ => max B (max K (2*N^2))
  have renderRows (B N K : ℝ) (hB : 0 < B) (hN : 1 ≤ N)
      (ε : ℝ) (he : ε ∈ J) (i : Fin 6) (p : ℝ × ℝ) (hp : p ∈ P i ε)
      (hBase : Base B ε p) (hFirst : First N ε p) (hHigh : δ ≤ p.2-p.1 → High K ε p) :
      (coefficient B N K)⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ coefficient B N K ∧ r ε p ≤ coefficient B N K ∧
      ∀ f ∈ [r ε,φ ε,ω ε,Ω ε],
        (|partialU (P i ε) f p|+|partialV (P i ε) f p| ≤ coefficient B N K) ∧
        (δ ≤ p.2-p.1 →
          (∀ j : ℕ, 1 ≤ j → j ≤ 3 → |((partialV (P i ε))^[j] f) p| ≤ coefficient B N K) ∧
          (∀ j : ℕ, j ≤ 2 → |partialU (P i ε) ((partialV (P i ε))^[j] f) p| ≤ coefficient B N K)) := by
    let C := coefficient B N K
    have hBC : B ≤ C := le_max_left _ _
    have hC : 0 < C := hB.trans_le hBC
    have hKC : K ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hNC : 2*N^2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    have h2N : 2*N ≤ 2*N^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ N-1) (by linarith : 0 ≤ N)]
    refine ⟨((inv_le_inv₀ hC hB).mpr hBC).trans hBase.1,hBase.2.1.trans hBC,
      hBase.2.2.2.1.trans hBC,?_⟩
    intro f hf
    rcases hPiece ε he i with hP | hP
    · have hv (j : ℕ) (hj : j ≤ 3) := hvPiece ε he i p hp hP f hf j hj
      have hu (j : ℕ) (hj : j ≤ 2) :
          partialU (P i ε) ((partialV (P i ε))^[j] f) p =
            partialU (D ε) ((partialV (D ε))^[j] f) p := by
        simpa only [Function.iterate_one] using
          bncdThm_canonical_restrict (D := D ε) (Q := P i ε) (fun _ hq => hq.1)
            hP (hSol ε he).2.1 (hfp ε he f hf) (show 1+j ≤ 3 by omega) hp
      have hu₀ := hu 0 (by omega)
      have hv₁ := hv 1 (by omega)
      simp only [Function.iterate_zero,Function.iterate_one,id_eq] at hu₀ hv₁
      refine ⟨?_,fun hg => ⟨?_,?_⟩⟩
      · rw [hu₀,hv₁]
        obtain ⟨_,ho,hur,hup,huo,hvr,hvp,hvo⟩ := hFirst
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl
        · exact (add_le_add hur hvr).trans (by linarith only [h2N,hNC])
        · exact (add_le_add hup hvp).trans (by linarith only [h2N,hNC])
        · exact (add_le_add huo hvo).trans (by linarith only [h2N,hNC])
        · have hs := hSol ε he
          have hpΩ := hs.2.2.2.2.2.1 p hp.1
          have hd := hs.2.2.1.differentiableOn (by norm_num) p hp.1
          have hdu := GT03.partialU_log (hs.2.1 p hp.1) hd hpΩ.ne'
          have hdv := GT03.partialV_log (hs.2.1 p hp.1) hd hpΩ.ne'
          change partialU (D ε) (ω ε) p = (Ω ε p)⁻¹ * partialU (D ε) (Ω ε) p at hdu
          change partialV (D ε) (ω ε) p = (Ω ε p)⁻¹ * partialV (D ε) (Ω ε) p at hdv
          have hu' : |partialU (D ε) (Ω ε) p| = Ω ε p*|partialU (D ε) (ω ε) p| := by
            rw [hdu,abs_mul,abs_of_pos (inv_pos.mpr hpΩ),← mul_assoc,mul_inv_cancel₀ hpΩ.ne',one_mul]
          have hv' : |partialV (D ε) (Ω ε) p| = Ω ε p*|partialV (D ε) (ω ε) p| := by
            rw [hdv,abs_mul,abs_of_pos (inv_pos.mpr hpΩ),← mul_assoc,mul_inv_cancel₀ hpΩ.ne',one_mul]
          rw [hu',hv',← mul_add]
          exact (mul_le_mul ((le_abs_self _).trans ho) (add_le_add huo hvo) (by positivity)
            (by linarith)).trans (by linarith)
      · intro j hj hj'
        rw [hv j hj']
        obtain ⟨hs,ho⟩ := (hHigh hg).1 j hj hj'
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl
        · linarith [abs_nonneg (((partialV (D ε))^[j] (φ ε)) p), abs_nonneg (((partialV (D ε))^[j] (ω ε)) p)]
        · linarith [abs_nonneg (((partialV (D ε))^[j] (r ε)) p), abs_nonneg (((partialV (D ε))^[j] (ω ε)) p)]
        · linarith [abs_nonneg (((partialV (D ε))^[j] (r ε)) p), abs_nonneg (((partialV (D ε))^[j] (φ ε)) p)]
        · exact ho.trans hKC
      · intro j hj
        rw [hu j hj]
        obtain ⟨hr,hφ,hw,hΩ⟩ := (hHigh hg).2 j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl
        · exact hr.trans hKC
        · exact hφ.trans hKC
        · exact hw.trans hKC
        · exact hΩ.trans hKC
    · have hp' : p = (uIn,uEps ε) := mem_singleton_iff.mp (hP ▸ hp)
      have hZero (g : ℝ × ℝ → ℝ) :
          partialU (P i ε) g p = 0 ∧ partialV (P i ε) g p = 0 := by
        rw [hP,hp']
        exact singleton_partials g
      refine ⟨by simpa [(hZero f).1,(hZero f).2] using hC.le,fun _ => ⟨?_,?_⟩⟩
      · intro j hj _
        cases j with
        | zero => omega
        | succ j =>
          rw [Function.iterate_succ_apply',(hZero ((partialV (P i ε))^[j] f)).2,abs_zero]
          exact hC.le
      · intro j _
        rw [(hZero ((partialV (P i ε))^[j] f)).1,abs_zero]
        exact hC.le
  have earlyRows (ε : ℝ) (he : ε ∈ J) (i : Fin 6) (hi : i.val < 4) :
      rows i ε (coefficient M E Kearly) := by
    intro p hp
    have hUnion := bncdThm_early_piece_union (X := X ε) (a := uIn)
      hn hΛ hStar.2 (hε ε he) (((hGap ε he).2.1.trans (hGap ε he).2.2).le)
    have hpT : p ∈ T ε := by
      change p ∈ kM uIn (uEps ε) (z ε)
      rw [← hUnion]
      exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,hp⟩⟩
    exact renderRows M E Kearly (zero_lt_one.trans_le hM) hE ε he i p hp
      (earlyBase ε he p hpT) (hEarlyFirst ε he p hpT) (hEarly ε he p hpT)
  refine ⟨⟨coefficient M E Kearly,(zero_lt_one.trans_le hM).trans_le (le_max_left _ _),earlyRows⟩,?_⟩
  -- H5 and H6 provide first-order data for transport on the late rectangle.
  intro h5 h6
  obtain ⟨M5,hM5,hRows5⟩ := h5
  obtain ⟨M6,hM6,hRows6⟩ := h6
  let B := max M (max M5 M6)
  have hMB : M ≤ B := le_max_left _ _
  have hB : 0 < B := (zero_lt_one.trans_le hM).trans_le hMB
  have lateBase (i : Fin 6) (hi : 4 ≤ i.val) (N : ℝ) (hN : 0 < N) (hNB : N ≤ B)
      (hf : firstOrder i N) (ε : ℝ) (he : ε ∈ J) (p : ℝ × ℝ) (hp : p ∈ P i ε) :
      Base B ε p := by
    obtain ⟨hs,h0,hx⟩ := hGap ε he
    have hP := (bncdThm_late_piece_derivatives (hTime ε he).1 hs h0 hx i hi).1
    have hVr := hvPiece ε he i p hp hP (r ε) (by simp) 1 (by norm_num)
    have hVφ := hvPiece ε he i p hp hP (φ ε) (by simp) 1 (by norm_num)
    have hVω := hvPiece ε he i p hp hP (ω ε) (by simp) 1 (by norm_num)
    simp only [Function.iterate_one] at hVr hVφ hVω
    apply widen hN hNB
    have h : N⁻¹ ≤ Ω ε p ∧ Ω ε p ≤ N ∧ 0 ≤ r ε p ∧ r ε p ≤ N ∧
        |partialV (P i ε) (r ε) p|+|partialV (P i ε) (φ ε) p|+
          |partialV (P i ε) (ω ε) p| ≤ N := hf ε he p hp
    rw [hVr,hVφ,hVω] at h
    exact h
  have globalBase (ε : ℝ) (he : ε ∈ J) (p : ℝ × ℝ) (hp : p ∈ D ε) : Base B ε p := by
    by_cases hpz : p.2 ≤ z ε
    · exact widen (zero_lt_one.trans_le hM) hMB (earlyBase ε he p ⟨hp.1,hp.2.1,hp.2.2.1,hpz⟩)
    · by_cases hp0 : p.2 ≤ H 0
      · exact lateBase 4 (by decide) M5 hM5 ((le_max_left _ _).trans (le_max_right _ _))
          hRows5 ε he p ⟨hp,(lt_of_not_ge hpz).le,hp0⟩
      · exact lateBase 5 (by decide) M6 hM6 ((le_max_right _ _).trans (le_max_right _ _))
          hRows6 ε he p ⟨hp,(lt_of_not_ge hp0).le⟩
  obtain ⟨F,hF,hBF,hGlobalFirst⟩ := firstOn hB (Y := X)
    (fun ε he => ⟨hX ε he,le_rfl⟩) globalBase
  obtain ⟨Klate,hKlate,hTransport⟩ := bncdALG_ambient_rectangle Λ (m*d) F A (-uIn)
    (mul_pos hm hd) hF hA.le
  have lateHigh (ε : ℝ) (he : ε ∈ J) (i : Fin 6) (hi : 4 ≤ i.val) (p : ℝ × ℝ)
      (hp : p ∈ P i ε) : High Klate ε p := by
    have hLate := (bncdThm_canonical_pieces (X := X ε) (a := uIn) hn hΛ hStar.2 (hε ε he)).2.2 i hi p hp
    have hz' : z ε ≤ p.2 := by
      simpa only [z,H,vCurveEps,cEps,zEps,alphaEps,vCurve,zC,alphaC,neg_mul,Real.rpow_eq_pow] using hLate.2
    have hSub (q : ℝ × ℝ) (hq : q ∈ Icc uIn (uEps ε) ×ˢ Icc (z ε) (X ε)) : q ∈ D ε :=
      ⟨hq.1.1,hq.1.2,hq.1.2.trans ((hGap ε he).1.le.trans hq.2.1),hq.2.2⟩
    apply hTransport uIn (uEps ε) (z ε) (X ε) (D ε) (Ω ε) (r ε) (φ ε)
      (hTime ε he).1 ((hGap ε he).2.1.trans (hGap ε he).2.2)
      (by linarith [(hTime ε he).2]) (hSol ε he) hSub
    · intro q hq
      exact (hRad ε he q (hSub q hq)).2.2 d hd
        ((hMinGap ε he).trans (sub_le_sub hq.2.1 hq.1.2))
    · intro q hq
      obtain ⟨hr,hΩ,hur,hup,_,hvr,hvp,hvo⟩ := hGlobalFirst ε he q (hSub q hq)
      exact ⟨hr,hΩ,hur,hup,hvr,hvp,hvo⟩
    · intro q hq
      exact (hGlobalFirst ε he q (hSub q hq)).2.2.2.2.1
    · intro x hx j _ hj
      exact hJets ε he x ⟨(hGap ε he).1.le.trans hx.1,hx.2⟩ j hj
    · exact ⟨⟨hp.1.1,hp.1.2.1⟩,hz',hp.1.2.2.2⟩
  let K := max (coefficient M E Kearly) (coefficient B F Klate)
  have hK : 0 < K := ((zero_lt_one.trans_le hM).trans_le
    (le_max_left M (max Kearly (2*E^2)))).trans_le (le_max_left _ _)
  have widenRows {N : ℝ} (hN : 0 < N) (hNK : N ≤ K)
      {ε : ℝ} {i : Fin 6} (hr : rows i ε N) : rows i ε K := by
    intro p hp
    obtain ⟨hLo,hHi,hR,hf⟩ := hr p hp
    refine ⟨((inv_le_inv₀ hK hN).mpr hNK).trans hLo,hHi.trans hNK,hR.trans hNK,?_⟩
    intro f hf'
    have h := hf f hf'
    exact ⟨h.1.trans hNK,fun hg => ⟨fun j hj hj' => ((h.2 hg).1 j hj hj').trans hNK,
      fun j hj => ((h.2 hg).2 j hj).trans hNK⟩⟩
  refine ⟨K,hK,?_⟩
  intro ε he i
  have hRows : rows i ε K := by
    by_cases hi : i.val < 4
    · exact widenRows ((zero_lt_one.trans_le hM).trans_le (le_max_left _ _))
        (le_max_left _ _) (earlyRows ε he i hi)
    · refine widenRows (hB.trans_le (le_max_left _ _)) (le_max_right _ _) ?_
      intro p hp
      exact renderRows B F Klate hB hF ε he i p hp (globalBase ε he p hp.1)
        (hGlobalFirst ε he p hp.1) (fun _ => lateHigh ε he i (by omega) p hp)
  refine ⟨hRows,fun hi p hp => ?_⟩
  have hf := (hRows p hp).2.2.2 (fun q => Real.log (Ω ε q))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  exact ((hf.2 (hδd.trans (hClear i hi ε he p hp))).1 3 (by decide) le_rfl)
end CriticalCollapse.FrontierORPH
