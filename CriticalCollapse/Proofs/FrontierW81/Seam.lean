module

public import CriticalCollapse.Proofs.Bnc04e.Main
public import CriticalCollapse.Proofs.BnChainB.SharedBackwardRadius
public import CriticalCollapse.Proofs.BnChainB.StandingBackwardRadius
public import CriticalCollapse.Proofs.FrontierBNC.CornerIdentification
public import CriticalCollapse.Proofs.FrontierBNC.RetainedMember
public import CriticalCollapse.Proofs.FrontierBP.Background

@[expose] public section

namespace CriticalCollapse.FrontierW81

open Set Function B0 B0x287 BnChainA BnChainB BnChainC Bnc181 DoubleNull Elem
  Eps290 GammaCe Geom Gcc258 Loc4 P51x289 RrChainC RrChainD Rrx294
set_option autoImplicit false

/-- Graph node BNC09-10: the retained backward member
in the common centre-normalized chart has classical third derivatives of
the scalar and log lapse and fourth derivatives of the radius across the
ingoing ray, on the closed polygon through the initial cone. -/
theorem bnc0910
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (eta : ℝ)
    (heta : 0 < eta) (heta1 : eta ≤ 1 / (4 * (n : ℝ)))
    (C C_I C_H : ℝ) (hC : 0 < C) (hCI : 0 < C_I) (hCH : 1 ≤ C_H) :
    ∃ U > 0, ∃ Vstar > 0,
    ∀ uIn ∈ Ioo (-U) 0, ∀ V0 ∈ Ioc (0 : ℝ) Vstar,
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    FrontierBP.IsB0Background n Λ (kappaLN n (b0c n) Λ) C C_I uIn V0 Ω2 r φ →
    ∀ (B : ExteriorBackground 3 n Λ (kappaLN n (b0c n) Λ) C_H uIn)
      (F : ExteriorAuxiliaryFamily B V0),
    localCkLimit 3 uIn V0 F.lapse Ω2 →
    localCkLimit 4 uIn V0 F.radius r →
    localCkLimit 3 uIn V0 F.scalar φ →
    ∃ εStar > 0,
    let Wret := min (min 1 ((kappaLN n (b0c n) Λ) / (2 * C)) *
      (4 : ℝ) ^ (-(b0c n ^ 2 + 2)) * V0 / 2) V0
    ∀ {εa εb ε₂ : ℝ} {P : ℝ → Prop},
    εa ≤ εb →
    Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 uIn) ε₂ εStar P) →
    let H := bnc01CommonCoordinate n (uEps εa / 4)
    ∀ ε ∈ Icc εa εb,
    let t := uEps ε
    let Vcut := invFunOn (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) Wret
    let X := H Vcut
    let G := invFunOn H (Icc (b0VGamma n uIn) Vcut)
    let D := bnc04Domain uIn t X
    Vcut ∈ Icc 0 V0 ∧
    ∃ s ∈ Ioo t 0, ∃ ΩH rH φH : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (kM uIn t (bnc01CommonCoordinate n s Vcut)) ΩH rH φH ∧
      let χ := bnc01CommonCoordinate n s ∘ G
      let ΩB := paperChartLapse (Icc uIn X) χ ΩH
      let rB := paperChartField χ rH
      let φB := paperChartField χ φH
      (∀ p ∈ D ∩ centerLine,
        rB p = 0 ∧ partialV D rB p = 1 / 2 ∧ ΩB p = 1 ∧
          φB p = (1 - ε) * phiCenterLog (b0c n) p.1) ∧
      (∀ ξ ∈ Icc t X,
        ΩB (t, ξ) = derivWithin G (Icc t X) ξ * bnc09PhysicalConeLapse n uIn V0 ε Ω2 r (G ξ) ∧
        rB (t, ξ) = r (t, G ξ) ∧ φB (t, ξ) = (1 - ε) * φ (t, G ξ)) ∧
      ContDiffOn ℝ 3 φB D ∧
      ContDiffOn ℝ 3 (fun p => Real.log (ΩB p)) D ∧
      ContDiffOn ℝ 4 rB D := by
  obtain ⟨U, hU, Vstar, hVstar, hFamily⟩ :=
    FrontierBNC.retainedMemberInCommonChart n hn Λ hΛ eta heta heta1 C C_I C_H hC hCI hCH
  refine ⟨U, hU, Vstar, hVstar, ?_⟩
  intro uIn hu V0 hV0 Ω2 r φ hbg B F hΩ hR hφ
  obtain ⟨εStar, hεStar, hMembers⟩ := hFamily uIn hu V0 hV0 Ω2 r φ hbg B F hΩ hR hφ
  refine ⟨εStar, hεStar, ?_⟩
  intro Wret εa εb ε₂ P hab hJ
  have hRange : Icc εa εb ⊆ Ioo 0 (min εStar (eps1 uIn)) := by
    intro e he
    obtain ⟨hPos, hEnd⟩ := hJ he
    exact ⟨hPos, lt_min
      (hEnd.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      (hEnd.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))⟩
  intro H ε hε t Vcut X G D
  obtain ⟨hCut, s, hs, ΩH, rH, φH, hNative, hSolution, hCentre, _, _, hTop⟩ :=
    hMembers hab hRange ε hε
  exact ⟨hCut, s, hs, ΩH, rH, φH, hNative, hCentre, hTop, hSolution.2.2.2.2.1,
    hSolution.2.2.1.log (fun p hp => (hSolution.2.2.2.2.2.1 p hp).ne'),
    hSolution.2.2.2.1⟩

end CriticalCollapse.FrontierW81
