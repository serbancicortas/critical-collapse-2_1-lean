module

public import CriticalCollapse.Proofs.BnChainA.FixedConeAssembly
public import CriticalCollapse.Proofs.BnChainA.SourceRegionCover

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Elem NCData Rrx294

/-- Graph node BNASM-C0, actual source-piece minimum
. The four native source pieces of one old-V
solution give a positive lower bound in old V and in the fixed common
coordinate, even when the retained exterior cutoff moves with epsilon.
Coverage is proved using the actual forward V-image of the v-curve.
These analytic regional rows still require their full graph suppliers. -/
theorem bnasmC0_actual_source_cone_minimum {n : ℕ} (hn : 1 ≤ n)
    {c Λ uIn vStar V0 εStar cI cS c₂ c₃ : ℝ}
    (hΛ : Λ < 0) (hc : c ≠ 0)
    (hu : uIn ≤ vStar) (hvStar : vStar < 0) (hV0 : 0 ≤ V0)
    (hcI : 0 < cI) (hcS : 0 < cS) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    let H := bnc01CommonCoordinate n vStar
    let A := B0.b0VGamma n uIn
    let J := Icc A V0
    let G := Function.invFunOn H J
    ∃ c₀ > 0,
    ∀ ε ∈ Ioo (0:ℝ) (min εStar 1), uIn < uEps ε → ∀ B ∈ Icc (0:ℝ) V0,
    let T := Icc A B
    let Tξ := Icc uIn (H B)
    let M := epsilonVSeam n c Λ ε
    let D := bndRetainedOldV n uIn (uEps ε) B
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 3 Λ D Ω r φ →
    (∀ V ∈ T,
      V ≤ M →
      (uIn,GammaCe.inverseOutgoingChart n V) ∈ regionIEps uIn (uEps ε) c Λ ε →
      cI ≤ partialV D r (uIn,V)) →
    (∀ V ∈ T, B0.b0Vchart n (vCurveEps c Λ ε uIn) ≤ V → V ≤ M →
      cS ≤ partialV D r (uIn,V)) →
    (∀ V ∈ T ∩ Icc M 0, c₂ ≤ partialV D r (uIn,V)) →
    (∀ V ∈ T ∩ Icc 0 B, c₃ ≤ partialV D r (uIn,V)) →
    (∀ V ∈ T, c₀ ≤ partialV D r (uIn,V)) ∧
    (∀ ξ ∈ Tξ, c₀ ≤ derivWithin (fun y => r (uIn,G y)) Tξ ξ) := by
  intro H A J G
  let Jξ := Icc uIn (H V0)
  have hA : A < 0 := B0.b0Vchart_neg (hu.trans_lt hvStar)
  have hAV := hA.trans_le hV0
  have hStart : H A = uIn := bnc01_common_centre hn hvStar hu
  have hd := (bnc01_common_compact_charts hn hvStar hAV).1
  obtain ⟨C,hC,hFactors⟩ := bnasm_fixed_chart_factors hn hvStar hAV
  change bnc01CommonCoordinate n vStar A = uIn at hStart
  rw [hStart] at hd hFactors
  have hMono : StrictMono H := (bnc01_common_smooth hn hvStar).2.1
  let d := min (min cI cS) (min c₂ c₃)
  have hdp : 0 < d := lt_min (lt_min hcI hcS) (lt_min hc₂ hc₃)
  refine ⟨min d (d/C),lt_min hdp (div_pos hdp hC),?_⟩
  intro ε hεCap hε B hB T Tξ M D Ω r φ hs hI hS h₂ h₃
  have hce : cEps c ε ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (by
    linarith [hεCap.2.trans_le (min_le_right εStar 1)])) hc
  have hSlice : ∀ V ∈ T, (uIn,V) ∈ D := fun V hV => ⟨le_rfl,hε.le,hV.1,hV.2⟩
  have lower (V : ℝ) (hV : V ∈ T) : d ≤ partialV D r (uIn,V) := by
    rcases bnasmB2_actual_source_cover hn hΛ hce hεCap.1 (uIn,V) (hSlice V hV) with
      h₁ | h₂' | h₃' | h₄
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans (hI V hV h₁.2.2 h₁.1)
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans
        (hS V hV h₂'.1 h₂'.2.2)
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (h₂ V ⟨hV,h₃'⟩)
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (h₃ V ⟨hV,h₄⟩)
  refine ⟨fun V hV => (min_le_left _ _).trans (lower V hV),?_⟩
  intro ξ hξ
  have hBξ : uIn < H B := by rw [← hStart]; exact hMono (hA.trans_le hB.1)
  have hsub : Tξ ⊆ Jξ := Icc_subset_Icc le_rfl (hMono.monotone hB.2)
  have hGmap : MapsTo G Tξ T := by
    intro y hy
    have hV := hd.mapsTo_inv (hsub hy)
    have hVimage : H (G y) = y := hd.rightInvOn (hsub hy)
    refine ⟨hV.1,hMono.le_iff_le.mp ?_⟩
    rw [hVimage]
    exact hy.2
  let V := G ξ
  have hVT : V ∈ T := hGmap hξ
  have hVJ : V ∈ J := hd.mapsTo_inv (hsub hξ)
  have he : H V = ξ := hd.rightInvOn (hsub hξ)
  have hgD := (hd.contDiffOn_inv.differentiableOn (by norm_num) ξ (hsub hξ)).hasDerivWithinAt
  have hrD := GammaCe.trace_hasDerivWithinAt hSlice
    (hs.2.2.2.1.differentiableOn (by norm_num) (uIn,V) (hSlice V hVT))
  have hprod := (hrD.comp ξ (hgD.mono hsub) hGmap).derivWithin (uniqueDiffOn_Icc hBξ ξ hξ)
  change derivWithin (fun y => r (uIn,G y)) Tξ ξ =
    partialV D r (uIn,V) * derivWithin G Jξ ξ at hprod
  have hfactor : C⁻¹ ≤ derivWithin G Jξ ξ := by
    rw [← he]
    exact (hFactors V hVJ).2.2.2.2.2.1
  rw [hprod]
  apply (min_le_right _ _).trans
  rw [div_eq_mul_inv]
  exact mul_le_mul (lower V hVT) hfactor (inv_nonneg.mpr hC.le) (hdp.le.trans (lower V hVT))

end CriticalCollapse.BnChainA
