module

public import CriticalCollapse.Proofs.FrontierBNC.RetainedMember
public import CriticalCollapse.Proofs.BnChainE.SolutionExtension
public import CriticalCollapse.Proofs.BnChainB.StandingBackwardRadius
public import CriticalCollapse.Proofs.BnChainB.SharedBackwardRadius
public import CriticalCollapse.Proofs.BnChainA.LandedSourceFamilies
public import CriticalCollapse.Proofs.BnChainA.LandedBackgroundCharts
public import CriticalCollapse.Proofs.LocRi191.Continuation
public import CriticalCollapse.Proofs.Rm267.RootM
public import CriticalCollapse.Proofs.Ri211.BndPos
public import CriticalCollapse.Proofs.Tr215.RadiusPositivity
public import CriticalCollapse.Proofs.Mono.Monotone
public import CriticalCollapse.Proofs.B0ChainB.SourceExports
public import CriticalCollapse.Proofs.B0ChainB.Uniform
public import CriticalCollapse.Proofs.B0ChainB.PaperChart

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.FrontierBNC

open Set B0 B0x287 B0ChainB BnChainA BnChainB BnChainE BnChainC DoubleNull
  Elem Eps290 GammaCe Gcc258 Geom GtCt14 Bnc181 P51x289

/-- Graph node BND-EXT.
At every parameter in the source family, the actual retained backward member
has a positive-width classical extension in the common chart of the reference
interval. The extension keeps the Def. 6.1 data on the entire top edge. -/
theorem bndExt
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (eta : ℝ)
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ)))
    (C C_I C_H : ℝ) (hC : 0 < C) (hCI : 0 < C_I) (hCH : 1 ≤ C_H) :
    ∃ U > 0, ∃ Vstar > 0,
    ∀ uIn ∈ Ioo (-U) 0, ∀ V0 ∈ Ioc (0 : ℝ) Vstar,
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    ∀ (_hB0Bg :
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
    ∀ (B : ExteriorBackground 3 n Λ (kappaLN n (b0c n) Λ) C_H uIn)
      (F₀ : ExteriorAuxiliaryFamily B V0),
    localCkLimit 3 uIn V0 F₀.lapse Ω2 →
    localCkLimit 4 uIn V0 F₀.radius r →
    localCkLimit 3 uIn V0 F₀.scalar φ →
    ∃ δ > 0,
    let Wret := min (min 1 ((kappaLN n (b0c n) Λ)/(2*C))*(4 : ℝ)^(-(b0c n^2+2))*V0/2) V0
    ∀ (ε₂ : ℝ) (P : ℝ → Prop),
    let εFam := bncFamilyCutoff (eps1 uIn) ε₂ δ P
    ∀ ε ∈ Ioo 0 εFam,
    let vStar := (uEps (ε/2))/4
    let H := bnc01CommonCoordinate n vStar
    let t := uEps ε
    let Vcut := Function.invFunOn (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) Wret
    let X := H Vcut
    let J := Icc (b0VGamma n uIn) Vcut
    let F := Function.invFunOn H J
    let D := bnc04Domain uIn t X
    Vcut ∈ Icc 0 V0 ∧
    ∃ s ∈ Ioo t 0, ∃ ΩH rH φH : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (kM uIn t (bnc01CommonCoordinate n s Vcut)) ΩH rH φH ∧
      let χ := bnc01CommonCoordinate n s ∘ F
      let ΩB := paperChartLapse (Icc uIn X) χ ΩH
      let rB := paperChartField χ rH
      let φB := paperChartField χ φH
      IsDoubleNullSolution 3 Λ D ΩB rB φB ∧
      (∀ p ∈ D ∩ centerLine,
        rB p = 0 ∧ partialV D rB p = 1/2 ∧ ΩB p = 1 ∧
          φB p = (1-ε)*phiCenterLog (b0c n) p.1) ∧
      ∃ σ ∈ Ioo (0 : ℝ) 1, ∃ Ωe re φe : ℝ × ℝ → ℝ,
        let De := bnc04Domain (uIn-σ) t X
        IsDoubleNullSolution 3 Λ De Ωe re φe ∧
        (EqOn Ωe ΩB D ∧ EqOn re rB D ∧ EqOn φe φB D) ∧
        (∀ p ∈ De ∩ centerLine,
          re p = 0 ∧ partialV De re p = 1/2 ∧ Ωe p = 1 ∧
            φe p = (1-ε)*phiCenterLog (b0c n) p.1) ∧
        (∀ p ∈ De, p ∉ centerLine → 0 < re p) ∧
        ∀ ξ ∈ Icc t X,
          Ωe (t,ξ) = derivWithin F (Icc t X) ξ * bnc09PhysicalConeLapse n uIn V0 ε Ω2 r (F ξ) ∧
          re (t,ξ) = r (t,F ξ) ∧ φe (t,ξ) = (1-ε)*φ (t,F ξ) := by
  obtain ⟨U,hU,Vstar,hVstar,background⟩ :=
    retainedMemberInCommonChart n hn Λ hΛ eta heta heta1 C C_I C_H hC hCI hCH
  let κ := kappaLN n (b0c n) Λ
  have hκ : 0 < κ := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
    dsimp [κ,kappaLN]
    positivity
  obtain ⟨UE,hUE,_,exterior⟩ := b0Extpos_uniform_of_inputs hn Λ κ C hκ hC
  let U' := min U (min UE (1/2))
  refine ⟨U',lt_min hU (lt_min hUE (by norm_num)),Vstar,hVstar,?_⟩
  intro uIn hu V0 hV0 Ω2 r φ hBG B F₀ hΩ hR hφ
  have huU : uIn ∈ Ioo (-U) 0 :=
    ⟨(neg_le_neg (min_le_left U _)).trans_lt hu.1,hu.2⟩
  have huE : |uIn| ≤ UE := by
    rw [abs_of_neg hu.2]
    have hBound : U' ≤ UE := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hu.1]
  have hu1 : -1 < uIn := by
    have hBound : U' ≤ 1/2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [hu.1]
  obtain ⟨hBackground,hRadius,hGauge,hMain⟩ := hBG
  have hMono := b0Mono_fromSolution_of_inputs hn hΛ hu.2 hV0.1 hBackground
  have hSub : regionExt uIn V0 ⊆ b0P n uIn V0 := fun p hp =>
    ⟨hp.1,hp.2.1,(b0Vchart_neg hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  have hExtSol := Model2.isDoubleNullSolution_mono hBackground.1 hSub
    (CovRootA.uniqueDiffOn_regionExt hV0.1)
  have hExt := exterior uIn V0 Ω2 r φ Ω2 r φ huE
    ⟨hExtSol,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,hMain.2.2.2⟩
  obtain ⟨δ,hδ,members⟩ := background uIn huU V0 hV0 Ω2 r φ
    ⟨hBackground,hMono,hExt,hRadius,hGauge,hMain⟩ B F₀ hΩ hR hφ
  refine ⟨δ,hδ,?_⟩
  intro Wret ε₂ P εFam ε hε vStar H
  have ha : ε/2 ≤ ε := by linarith [hε.1]
  have hb : ε ≤ (ε+εFam)/2 := by linarith [hε.2]
  have hRange : Icc (ε/2) ((ε+εFam)/2) ⊆ Ioo 0 (min δ (eps1 uIn)) := by
    have hCut : εFam ≤ min δ (eps1 uIn) := by
      dsimp [εFam, bncFamilyCutoff]
      exact le_min ((min_le_left _ _).trans (min_le_right _ _))
        ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    intro e he
    refine ⟨by linarith [he.1,hε.1],?_⟩
    exact (show e < εFam by linarith [he.2,hε.2]).trans_le hCut
  intro t Vcut X J F D
  have hεJ : ε ∈ Icc (ε/2) ((ε+εFam)/2) := ⟨ha,hb⟩
  have htn : t < 0 := uEps_neg hε.1
  have hut : uIn < t := ((bn01_between_iff hu.2 hu1 hε.1).mpr
    ((hRange hεJ).2.trans_le (min_le_right _ _))).1
  obtain ⟨hcut,s,hs,ΩH,rH,φH,hNative,hSol,hCentre,hX,hSlope,hTop⟩ :=
    members (ha.trans hb) hRange ε hεJ
  have hLog : ContDiffOn ℝ 4 (fun u : ℝ => Real.log (-u)) (Icc (uIn-1) t) :=
    contDiffOn_id.neg.log (fun _ hu' => neg_ne_zero.mpr (hu'.2.trans_lt htn).ne)
  have hDatum : ContDiffOn ℝ 4 (fun u => (1-ε)*phiCenterLog (b0c n) u) (Icc (uIn-1) t) :=
    contDiffOn_const.mul (contDiffOn_const.mul hLog)
  obtain ⟨σ,hσ,hσ₁,Ωe,re,φe,hExt,hEq,hCen,hPos,hTrace⟩ :=
    bndExt_from_solution hΛ hut hX hDatum hSol hCentre hSlope
  refine ⟨hcut,s,hs,ΩH,rH,φH,hNative,hSol,hCentre,σ,⟨hσ,hσ₁⟩,
    Ωe,re,φe,hExt,hEq,hCen,hPos,?_⟩
  intro ξ hξ
  obtain ⟨hΩe,hre,hφe⟩ := hTrace ξ hξ
  obtain ⟨hΩB,hrB,hφB⟩ := hTop ξ hξ
  exact ⟨hΩe.trans hΩB,hre.trans hrB,hφe.trans hφB⟩

end CriticalCollapse.FrontierBNC
