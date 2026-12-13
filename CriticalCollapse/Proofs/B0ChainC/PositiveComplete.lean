module

public import CriticalCollapse.Proofs.B0ChainC.BackgroundSource
public import CriticalCollapse.Proofs.B0ChainC.PositiveMassSource
public import CriticalCollapse.Proofs.BpChainC.ClosedInstability

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.B0ChainC
open Set Filter Topology B0 B0x287 B0ChainB DoubleNull Elem Geom GtMisc Bpx292
open scoped ContDiff

/-- Graph node COV-ROOT#trapped-spacelike (COVERING L.344): instantiate
the complete BP-INST export on the single source-selected B0 background.
The prescribed positive datum and all maximal-development quantifiers are
unchanged; all predecessor conclusions are discharged internally. -/
theorem covRoot_trappedSpacelike_source
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∃ Ω2 r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) ∧
      ∀ Vflat ∈ Ioc 0 V0,
    let rIn := gaugeF uIn r Vflat / 2
    let vStar := gaugeF uIn r 0
    let φ₀ := initialScalar n uIn V0 r φ
    ∀ lam : ℝ, 0 < lam →
      ∀ (D : Set (ℝ × ℝ)) (Ωm rm φm : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn
          (phiLam φ₀ vStar lam) D Ωm rm φm →
        HasTrappedCircle D rm ∧ HasSpacelikeOnlySingularity rIn D rm := by
  obtain ⟨U,Vstar,κ,C,C_I,hU,hVstar,hκ,hC,hCI,hSource⟩ := b0Bg_source n hn Λ hΛ
  refine ⟨U,Vstar,hU,hVstar,?_⟩
  intro uIn V0 hu huIn hV0 hV
  obtain ⟨Ω2,r,φ,hBG⟩ := hSource uIn V0 hu huIn hV0 hV
  refine ⟨Ω2,r,φ,hBG.1,?_⟩
  intro Vflat hVflat rIn vStar φ₀ lam hlam D Ωm rm φm hm
  have hmain := b0Main_allCutoffs_of_inputs hn hΛ huIn hBG.1 hBG.2.2.1 Vflat hVflat
  have hG := b0Gauge_fromSolution_of_inputs hn hΛ huIn hVflat hBG.1 hBG.2.2.1
  have hblow := (b0Blowup_fromSolution_of_inputs hn hΛ huIn
    hBG.1 hBG.2.2.1 (hVflat.1.trans_le hVflat.2)).2
  have hmass := backgroundMass_model_limit_sourceBG hBG hn hΛ huIn hVflat
  have hBPINST := BpChainC.General.bpInst_closed (by norm_num : 2 ≤ (5 : ℕ))
    hΛ ⟨hG.2.2.1.1,hG.2.2.1.2.1⟩ hmain.2.1 rfl
    hmain.2.2.2.1.2.1 hblow hmass
  have hBPINSTfive : ∀ lam : ℝ, lam ≠ 0 →
      ∀ (D : Set (ℝ × ℝ)) (Ωm rm φm : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ωm rm φm →
        (∃ uDprime ∈ Ioo (-vStar) 0, ∀ uBar ∈ Ico uDprime 0,
          ∃ q ∈ D, uBar ≤ incomingGauge (gaugeRadius n uIn V0 r) vStar q.1 ∧
            incomingGauge (gaugeRadius n uIn V0 r) vStar q.1 < 0 ∧
            0 ≤ q.2 - vStar ∧ q.2 - vStar ≤
              sourceVSharp Λ (gaugeRadius n uIn V0 r) vStar (gaugeD rIn vStar)
                (gaugeLapse n uIn V0 Ω2 r) lam uBar ∧ partialV D rm q < 0) ∧
        (vStar, vStar) ∈ closure {p ∈ D | partialV D rm p < 0} := by
    intro μ hμ D' Ω' r' φ' hm'
    have hInst := hBPINST μ hμ (D := D') (Ω2 := Ω') (r := r') (φ := φ') hm'
    simpa only [BpChainC.General.sourceVSharp, BpChainC.General.curveHeight,
      Bpx292.sourceVSharp, Nat.cast_ofNat, show (10 : ℝ)*5 = 50 by norm_num] using hInst
  have hroot := BpChainC.bpRoot_of_inputs Λ hΛ rIn vStar
    ⟨hG.2.2.1.1,hG.2.2.1.2.1⟩ φ₀ hmain.1.2
    (gaugeD rIn vStar) (gaugeLapse n uIn V0 Ω2 r) (gaugeRadius n uIn V0 r)
    (gaugeScalar n uIn V0 r φ) rfl hmain.2.1 hmain.2.2.2.1.2.1 hblow hmass hBPINSTfive
  have hpositive := (hroot lam hlam).2 D Ωm rm φm hm
  have hvr := firstSingularCentre_lt_outer_of_singularBoundary hm.1.2.1
    hpositive.2.2.2.2.1 hpositive.2.2.2.2.2.2
  exact ⟨hpositive.1, (spbPred_geometric_of_inputs hm hΛ hpositive.2.2.2.1 hvr
    hpositive.2.2.2.2.2.1).1⟩


end CriticalCollapse.B0ChainC
