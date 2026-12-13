module

public import CriticalCollapse.Proofs.BnChainA.MovingCentreChart
public import CriticalCollapse.Proofs.BnChainA.AmbientCentreCone

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set B0 Elem DoubleNull Geom BnChainB NCData Rrx294

/-- BNASM-C0: the three remaining regional
lower estimates on the old-V representation of the continued polygon
give the uniform full-cone lower bound in both coordinates. Region I
follows from the same polygon's centre and wave equation. The smoothing
point and retained right endpoint may vary after epsilon is chosen.
The three analytic rows still need their actual regional suppliers. -/
theorem bnasmC0_moving_chart_cone_assembly {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0)
    {uIn cS c₂ c₃ : ℝ} (hu1 : -1 ≤ uIn) (hu0 : uIn < 0)
    (hcS : 0 < cS) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    ∃ cap > 0, ∃ c₀ > 0,
    ∀ ε ∈ Ioo 0 cap, uIn < uEps ε →
    ∀ vStar ∈ Ioo (uEps ε) 0, ∀ B ≥ (0:ℝ),
    let a := uEps ε
    let H := bnc01CommonCoordinate n vStar
    let T := Icc (b0VGamma n uIn) B
    let Tξ := Icc uIn (H B)
    let K := kM uIn a (H B)
    let D := bndRetainedOldV n uIn a B
    let M := epsilonVSeam n (b0c n) Λ ε
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    let rV := paperChartField H r
    IsDoubleNullSolution 3 Λ K Ω r φ →
    (∀ p ∈ K, 0 ≤ r p) →
    (∀ v ∈ Icc uIn a, partialV K r (v,v) = 1/2) →
    (∀ V ∈ T, b0Vchart n (vCurveEps (b0c n) Λ ε uIn) ≤ V → V ≤ M →
      cS ≤ partialV D rV (uIn,V)) →
    (∀ V ∈ T ∩ Icc M 0, c₂ ≤ partialV D rV (uIn,V)) →
    (∀ V ∈ T ∩ Icc 0 B, c₃ ≤ partialV D rV (uIn,V)) →
    (∀ V ∈ T, c₀ ≤ partialV D rV (uIn,V)) ∧
    (∀ ξ ∈ Tξ, c₀ ≤ partialV K r (uIn,ξ)) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨cap,hcap,cI,hcI,hRegionI⟩ := bnasmC0_regionI_from_polygon hn hΛ uIn hu1 hu0
  let d := min (min cI cS) (min c₂ c₃)
  have hd : 0 < d := lt_min (lt_min hcI hcS) (lt_min hc₂ hc₃)
  obtain ⟨c₀,hc₀,_,transfer⟩ := bnasmC0_moving_chart_transfer (Λ := Λ) hn1 hu0 hd
  refine ⟨min cap 1,lt_min hcap zero_lt_one,c₀,hc₀,?_⟩
  intro ε hε htime vStar hvStar B hB a H T Tξ K D M Ω r φ rV hs hNonneg hCentre hS h₂ h₃
  have hεcap : ε ∈ Ioo 0 cap := ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  have hce : cEps (b0c n) ε ≠ 0 := mul_ne_zero
    (sub_ne_zero.mpr (hε.2.trans_le (min_le_right _ _)).ne')
    (b0Par_c_pos n hn).ne'
  have hM : M < 0 := b0Vchart_neg
    (vCurveEps_neg _ _ _ _ hΛ hce (uEps_neg hε.1))
  have hSlice : ∀ V ∈ T, (uIn,V) ∈ D := fun V hV => ⟨le_rfl,htime.le,hV.1,hV.2⟩
  obtain ⟨he,hChart⟩ := bndO1_source_chart hn1 htime hvStar.1.le hvStar.2 hB
  have hChart' := hChart
  rw [← he] at hChart'
  have hOld := bn05_paper_representation hChart' hs
  rw [he] at hOld
  have lower (V : ℝ) (hV : V ∈ T) : d ≤ partialV D rV (uIn,V) := by
    rcases bnasmB2_actual_source_cover hn1 hΛ hce hε.1 (uIn,V) (hSlice V hV) with
      hI | hS' | h₂' | h₃'
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans
        (hRegionI ε hεcap htime vStar hvStar B hB Ω r φ hs hNonneg hCentre
          V (hI.2.2.trans_lt hM) hI.1)
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans (hS V hV hS'.1 hS'.2.2)
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (h₂ V ⟨hV,h₂'⟩)
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (h₃ V ⟨hV,h₃'⟩)
  obtain ⟨hVbound,hξbound⟩ :=
    transfer a vStar htime hvStar.1.le hvStar.2 B hB _ rV _ hOld lower
  refine ⟨hVbound,?_⟩
  intro ξ hξ
  have hMem : ∀ z ∈ Tξ, (uIn,z) ∈ K := fun z hz => ⟨le_rfl,htime.le,hz.1,hz.2⟩
  have hTr := GammaCe.trace_hasDerivWithinAt hMem
    (hs.2.2.2.1.differentiableOn (by norm_num) (uIn,ξ) (hMem ξ hξ))
  have hStart : H (b0VGamma n uIn) = uIn :=
    bnc01_common_centre hn1 hvStar.2 (htime.le.trans hvStar.1.le)
  have hBξ : uIn < H B := by
    rw [← hStart]
    exact (bnc01_common_smooth hn1 hvStar.2).2.1 ((b0Vchart_neg hu0).trans_le hB)
  rw [← hTr.derivWithin (uniqueDiffOn_Icc hBξ ξ hξ)]
  refine (hξbound ξ hξ).trans_eq (derivWithin_congr ?_ ?_)
  · intro z hz
    change r (uIn,H (Function.invFunOn H T z)) = r (uIn,z)
    exact congrArg (fun w => r (uIn,w)) (hChart.hg.rightInvOn hz)
  · change r (uIn,H (Function.invFunOn H T ξ)) = r (uIn,ξ)
    exact congrArg (fun w => r (uIn,w)) (hChart.hg.rightInvOn hξ)

end CriticalCollapse.BnChainA
