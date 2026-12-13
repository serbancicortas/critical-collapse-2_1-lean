module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.Charts
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.IncomingBounds
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.IncomingCone
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.IncomingProfile

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 BdFam BondiConv2 Elem Gt36 RrChainD Rrx294

set_option autoImplicit false
/-- The cutoff at the midpoint of the fixed incoming time places the physical
seam in the compact negative segment used for the radius margin. -/
theorem regionIIEpsilonPart2_incomingGeometry {n : ℕ} (hn : 1 ≤ n)
    {uIn V₀ : ℝ} (hu : -1 ≤ uIn) (hu₀ : uIn < 0) (hV₀ : 0 ≤ V₀) :
    ∃ e > (0 : ℝ), ∀ ε ∈ Ioo 0 e, ∀ v ∈ Ioo (uEps ε) 0,
      let VEps := b0Vchart n v
      b0Vchart n (uIn/2) ≤ VEps ∧ |VEps| ≤ 1 ∧
      Icc uIn (uEps ε) ×ˢ Icc VEps 0 ⊆ b0P n uIn V₀ ∧
      Icc uIn (uEps ε) ×ˢ Icc VEps 0 ⊆ closure (interior (b0P n uIn V₀)) := by
  have hMid : uIn/2 < 0 := by linarith only [hu₀]
  have hMid₁ : -1 < uIn/2 := by linarith only [hu]
  refine ⟨eps1 (uIn/2), ?_, ?_⟩
  · unfold eps1
    apply one_div_pos.mpr (Real.logb_pos (by norm_num) ?_)
    rw [lt_div_iff₀ (abs_pos.mpr hMid.ne), one_mul, abs_of_neg hMid]
    linarith only [hMid₁]
  intro ε he v hv VEps
  have hTime := ((bn01_between_iff hMid hMid₁ he.1).2 he.2).1
  have hVlow := hTime.trans hv.1
  have hChartLow := (b0Vchart_le_iff hn hMid hv.2).2 hVlow.le
  have hV₁ : |v| ≤ 1 := by
    rw [abs_of_neg hv.2]
    linarith only [hVlow,hMid₁]
  have hAbs : |VEps| ≤ 1 := by
    rw [abs_of_neg (b0Vchart_neg hv.2)]
    change -(-|v| ^ (1/(2*(n : ℝ)))) ≤ 1
    rw [neg_neg]
    exact Real.rpow_le_one (abs_nonneg _) hV₁ (chartExp_pos hn).le
  have hSub := regionIIEpsilonPart2_backgroundStrip hn
    (show uIn < uEps ε from (by linarith only [hu₀] : uIn < uIn/2).trans hTime)
    hv.1 hv.2 hV₀
  have hProduct : Icc uIn (uEps ε) ×ˢ Icc VEps 0 ⊆ strip2 uIn (uEps ε) (b0Vchart n v) :=
    fun _ hp => ⟨hp.1.1,hp.1.2,hp.2⟩
  exact ⟨hChartLow,hAbs,fun p hp => (hSub (hProduct hp)).1,fun p hp => (hSub (hProduct hp)).2⟩

/-- Proposition 6.5, Step 6 (L.2760–2764). The two incoming derivative
comparisons on the strip and the first two radial scalar comparisons on the
initial slice suffice for the equal-radius conclusion. -/
theorem regionIIEpsilonPart2_frozenIncomingOfScalarRows
    {n : ℕ} (hn : 1 ≤ n) {Λ uIn V₀ η C : ℝ}
    {Ωb rb φb : ℝ × ℝ → ℝ}
    (hu : -1 ≤ uIn) (hu₀ : uIn < 0) (hV₀ : 0 < V₀)
    (hη : η ≤ 2) (hWeight : 0 < 2 - alphaC (b0c n) - η) (hC : 0 ≤ C) :
    let P_full := b0P n uIn V₀
    let L := b0VGamma n uIn
    let Vmin := b0Vchart n (uIn/2)
    IsDoubleNullSolution 3 Λ P_full Ωb rb φb →
    (∀ p ∈ P_full, 0 < partialV P_full rb p) →
    rb (uIn,L) = 0 →
    ∃ ε₀ C_in : ℝ, ε₀ > 0 ∧ C_in > 0 ∧
    ∀ {ε uEps VEps : ℝ} {tildeV : ℝ → ℝ} {Ω2Tε rTε φTε : ℝ × ℝ → ℝ},
      let tildeVEps := tildeV VEps
      let S2T := strip2 uIn uEps tildeVEps
      ε ∈ Ioo 0 ε₀ → uIn ≤ uEps → uEps < 0 → Vmin ≤ VEps →
      tildeVEps < 0 → |tildeVEps| ≤ 1 →
      IsDoubleNullSolution 3 Λ S2T Ω2Tε rTε φTε →
      (∀ p ∈ S2T, 0 < partialV S2T rTε p) →
      Icc uIn uEps ×ˢ Icc VEps 0 ⊆ P_full →
      BijOn tildeV (Icc VEps 0) (Icc tildeVEps 0) →
      (∀ V ∈ Icc VEps 0,
        rTε (uEps,tildeV V) = rb (uEps,V) ∧
        φTε (uEps,tildeV V) = (1-ε) * φb (uEps,V)) →
      (∀ V ∈ Icc VEps 0,
        let x := |uIn|
        ∀ j : Fin 2,
          let q := KFamily.scalar j
          |q.value S2T Ω2Tε rTε φTε (uIn,tildeV V) - q.scale ε * q.value P_full Ωb rb φb (uIn,V)| ≤
            C * (ε * x^(-q.weight - η) + ε * |tildeVEps|^(1/2 : ℝ) * x^(-20 : ℝ))) →
      (∀ u ∈ Icc uIn uEps, ∀ V ∈ Icc VEps 0,
        let x := |u|
        |lapseGammaBar S2T rTε (u,tildeV V) - lapseGammaBar P_full rb (u,V)| ≤ C * ε * x^(2-η) ∧
        |partialU S2T φTε (u,tildeV V) - (1-ε) * partialU P_full φb (u,V)| ≤
          C * ε * x^(1-alphaC (b0c n)-η)) →
      (∀ W ∈ Icc tildeVEps 0,
        |bondiDr1 S2T rTε φTε (uIn,W)| ≤
          C * (|uIn|^(-1 : ℝ) + |W|^(1/2 : ℝ) * |uIn|^(-20 : ℝ)) ∧
        |bondiDr2 S2T rTε φTε (uIn,W)| ≤
          C * (|uIn|^(-2 : ℝ) + |W|^(1/2 : ℝ) * |uIn|^(-20 : ℝ)) ∧
        |bondiDr3 S2T rTε φTε (uIn,W)| ≤
          C * (|uIn|^(-3 : ℝ) + |W|^(1/2 : ℝ) * |uIn|^(-20 : ℝ))) →
      (∀ W ∈ Set.Icc tildeVEps 0,
            |φTε (uIn, W)| ≤ C_in ∧ |bondiDr1 S2T rTε φTε (uIn, W)| ≤ C_in ∧
            |bondiDr2 S2T rTε φTε (uIn, W)| ≤ C_in ∧ |bondiDr3 S2T rTε φTε (uIn, W)| ≤ C_in) ∧
      (∀ W ∈ Set.Icc tildeVEps 0,
        ∃ V', (uIn, V') ∈ P_full ∧ rTε (uIn, W) = rb (uIn, V')) ∧
      (∀ W V', W ∈ Set.Icc tildeVEps 0 → (uIn, V') ∈ P_full →
        rTε (uIn, W) = rb (uIn, V') →
        |φTε (uIn, W) - φb (uIn, V')| ≤ C_in * ε ∧
        |bondiDr1 S2T rTε φTε (uIn, W) -
          bondiDr1 P_full rb φb (uIn, V')| ≤ C_in * ε ∧
        |bondiDr2 S2T rTε φTε (uIn, W) -
          bondiDr2 P_full rb φb (uIn, V')| ≤ C_in * ε) := by
  intro P_full L Vmin hsol hpos hZero
  have hLow : L < Vmin := (b0Vchart_lt_iff hn hu₀ (by linarith)).2 (by linarith)
  have hMin : Vmin < 0 := b0Vchart_neg (by linarith only [hu₀] : uIn/2 < 0)
  have hL := hLow.trans (hMin.trans hV₀)
  have hBgSlice : fixedUSlice P_full uIn = Icc L V₀ := by
    ext V
    change (uIn ≤ uIn ∧ uIn < 0 ∧ L ≤ V ∧ V ≤ V₀) ↔ _
    simp [hu₀]
  have hCone (V : ℝ) (hV : V ∈ Icc L V₀) : (uIn,V) ∈ P_full :=
    ⟨le_rfl,hu₀,hV⟩
  obtain ⟨hInj,hInv⟩ := regionIIEpsilonPart2_fullBackgroundInverse hn hsol hpos
  obtain ⟨hMono,hImage,hReg,⟨B,hB0,hB⟩,hJets⟩ :=
    regionIIEpsilonPart2_bondiProfile hL hsol hpos hCone hInj hInv
  rw [hZero] at hImage hReg hB hJets
  let f := RiiEps.backgroundConeData n uIn V₀ rb φb
  have hBgProfile : EqOn f (fun ρ => φb (Function.invFunOn (bondiMap rb) P_full (uIn,ρ)))
      (Icc 0 (rb (uIn,V₀))) := by
    intro ρ hρ
    rw [← hImage] at hρ
    obtain ⟨V,hV,rfl⟩ := hρ
    exact (RiiEps.backgroundConeData_at_radius hMono hV).trans (hJets V hV).1.symm
  have hReg' : ContDiffOn ℝ 3 f (Icc 0 (rb (uIn,V₀))) := hReg.congr hBgProfile
  have hB' (i : ℕ) (hi : i ≤ 3) (ρ : ℝ) (hρ : ρ ∈ Icc 0 (rb (uIn,V₀))) :
      |iteratedDerivWithin i f (Icc 0 (rb (uIn,V₀))) ρ| ≤ B := by
    rw [iteratedDerivWithin_congr hBgProfile hρ]
    exact hB i hi ρ hρ
  have hJets' (V : ℝ) (hV : V ∈ Icc L V₀) :
      f (rb (uIn,V)) = φb (uIn,V) ∧
      iteratedDerivWithin 1 f (Icc 0 (rb (uIn,V₀))) (rb (uIn,V)) = bondiDr1 P_full rb φb (uIn,V) ∧
      iteratedDerivWithin 2 f (Icc 0 (rb (uIn,V₀))) (rb (uIn,V)) = bondiDr2 P_full rb φb (uIn,V) := by
    have hρ : rb (uIn,V) ∈ Icc 0 (rb (uIn,V₀)) := by
      rw [← hImage]
      exact mem_image_of_mem _ hV
    rw [hBgProfile hρ, iteratedDerivWithin_congr hBgProfile hρ,
      iteratedDerivWithin_congr hBgProfile hρ]
    exact hJets V hV
  have hFirst : 0 < rb (uIn,Vmin) := by
    simpa only [hZero] using hMono ⟨le_rfl,hL.le⟩
      ⟨hLow.le,hMin.le.trans hV₀.le⟩ hLow
  have hLast : rb (uIn,0) < rb (uIn,V₀) :=
    hMono ⟨(hLow.trans hMin).le,hV₀.le⟩ ⟨hL.le,le_rfl⟩ hV₀
  have hEnd : 0 < rb (uIn,V₀) :=
    (hFirst.trans_le (hMono.monotoneOn ⟨hLow.le,hMin.le.trans hV₀.le⟩
      ⟨(hLow.trans hMin).le,hV₀.le⟩ hMin.le)).trans hLast
  let d := min (rb (uIn,Vmin)) (rb (uIn,V₀) - rb (uIn,0))
  have hd : 0 < d := lt_min hFirst (sub_pos.mpr hLast)
  have hMargin (V : ℝ) (hV : V ∈ Icc Vmin 0) :
      rb (uIn,V) ∈ Icc d (rb (uIn,V₀)-d) := by
    have hVV : V ∈ Icc L V₀ := ⟨hLow.le.trans hV.1,hV.2.trans hV₀.le⟩
    have hLower := hMono.monotoneOn ⟨hLow.le,hMin.le.trans hV₀.le⟩ hVV hV.1
    have hUpper := hMono.monotoneOn hVV ⟨(hLow.trans hMin).le,hV₀.le⟩ hV.2
    have hdUpper : d ≤ rb (uIn,V₀) - rb (uIn,0) := min_le_right _ _
    exact ⟨(min_le_left _ _).trans hLower, by linarith only [hUpper,hdUpper]⟩
  have hr := hsol.2.2.2.1.differentiableOn (by norm_num)
  have hφ := hsol.2.2.2.2.1.differentiableOn (by norm_num)
  obtain ⟨A,hA,hBounds⟩ := regionIIEpsilonPart2_frozenIncomingBounds hu hη hWeight hC
    hr hφ (fun V hV => hCone V ⟨hLow.le.trans hV.1,hV.2.trans hV₀.le⟩)
  let K := C * ((2 - alphaC (b0c n) - η)⁻¹
      + |uIn| ^ (-1 - η) + |uIn| ^ (-2 - η) + |uIn| ^ (-20 : ℝ))
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  let C_in := max A (K + B * (C / 2) + B)
  refine ⟨min 1 (d/(C+1)), C_in, lt_min one_pos (by positivity),
    hA.trans_le (le_max_left _ _), ?_⟩
  intro ε uEps VEps tildeV Ω2Tε rTε φTε tildeVEps S2T he hut ht hVlow hW hWidth
    hsolT hPosT hSub hPair hTerm hScalarRows hOrders hBondi
  have he₁ : ε ≤ 1 := he.2.le.trans (min_le_left _ _)
  have hSmall : C * ε / 2 ≤ d := by
    have hε := (le_div_iff₀ (by positivity : 0 < C+1)).mp
      (he.2.le.trans (min_le_right _ _))
    linarith only [hε, he.1, mul_nonneg hC he.1.le]
  have hPairMem (u : ℝ) (hu' : u ∈ Icc uIn uEps) (V : ℝ) (hV : V ∈ Icc VEps 0) :
      (u,V) ∈ P_full ∧ (u,tildeV V) ∈ S2T :=
    ⟨hSub ⟨hu',hV⟩,hu'.1,hu'.2,hPair.mapsTo hV⟩
  have hIncomingBound := hBounds hut ht hVlow he.1.le he₁ hWidth
    (hsolT.2.2.2.1.differentiableOn (by norm_num))
    (hsolT.2.2.2.2.1.differentiableOn (by norm_num))
    hPair.surjOn hPairMem hTerm hOrders hBondi
  refine ⟨fun W hw => ?_, ?_⟩
  · have hA' : A ≤ C_in := le_max_left _ _
    obtain ⟨h0,h1,h2,h3⟩ := hIncomingBound W hw
    exact ⟨h0.trans hA',h1.trans hA',h2.trans hA',h3.trans hA'⟩
  have hBgId (V : ℝ) (hV : V ∈ Icc VEps 0) (i : ℕ) (hi : i ≤ 2) :
      iteratedDerivWithin i (RiiEps.backgroundConeData n uIn V₀ rb φb) (Icc 0 (rb (uIn,V₀)))
          (rb (uIn,V)) = (BdBondi.radial P_full rb)^[i] φb (uIn,V) := by
    have hV' : V ∈ Icc L V₀ := ⟨(hLow.le.trans hVlow).trans hV.1,hV.2.trans hV₀.le⟩
    obtain ⟨h0,h1,h2⟩ := hJets' V hV'
    interval_cases i
    · exact h0
    · exact h1
    · exact h2
  obtain ⟨hIncl,hConv⟩ := regionIIEpsilonPart2_incomingConeOfScalarRows
    hut ht hu he.1 he₁ hη hWeight hC hB0 hSmall hW hWidth hsol hsolT hPosT hSub hPair hEnd hReg' hB'
    (fun V hV => hMargin V ⟨hVlow.trans hV.1,hV.2⟩) hBgId hTerm hScalarRows hOrders
  have hSliceT : fixedUSlice S2T uIn = Icc tildeVEps 0 := by
    ext W
    exact ⟨fun h => h.2.2, fun h => ⟨le_rfl,hut,h⟩⟩
  have hImageT := RiiEps.fixed_u_bondi_image (D := S2T) (r := rTε) uIn
  rw [hSliceT] at hImageT
  let fT := fun ρ => φTε (Function.invFunOn (bondiMap rTε) S2T (uIn,ρ))
  have hTJ (W : ℝ) (hW' : W ∈ Icc tildeVEps 0) :
      fT (rTε (uIn,W)) = φTε (uIn,W) ∧
      iteratedDerivWithin 1 fT (fixedUSlice (bondiMap rTε '' S2T) uIn)
        (rTε (uIn,W)) = bondiDr1 S2T rTε φTε (uIn,W) ∧
      iteratedDerivWithin 2 fT (fixedUSlice (bondiMap rTε '' S2T) uIn)
        (rTε (uIn,W)) = bondiDr2 S2T rTε φTε (uIn,W) := by
    have hp : (uIn,W) ∈ S2T := ⟨le_rfl,hut,hW'⟩
    have jets (i : ℕ) (hi : i ≤ 3) :=
      strip2_sourceRadialJet_iterate hW hsolT hPosT hi le_rfl hsolT.2.2.2.2.1 hp
    exact ⟨jets 0 (by omega),jets 1 (by omega),jets 2 (by omega)⟩
  exact regionIIEpsilonPart2_frozenIncomingComparison hBgSlice hImage hImageT.symm hJets' hTJ
    ⟨hIncl, fun ρ hρ i hi => (hConv ρ hρ i hi).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) he.1.le)⟩

/-- The fixed background and the two strip solutions suffice for the frozen
incoming clauses once the paired strip differences are available. The
comparison uses the margin on the given cone to choose the epsilon cutoff. -/
theorem regionIIEpsilonPart2_frozenIncomingOfStrip
    {n : ℕ} (hn : 1 ≤ n) {Λ uIn V₀ η C : ℝ}
    {Ωb rb φb : ℝ × ℝ → ℝ}
    (hu : -1 ≤ uIn) (hu₀ : uIn < 0) (hV₀ : 0 < V₀)
    (hη : η ≤ 2) (hWeight : 0 < 2 - alphaC (b0c n) - η) (hC : 0 ≤ C) :
    let P_full := b0P n uIn V₀
    let L := b0VGamma n uIn
    let Vmin := b0Vchart n (uIn/2)
    IsDoubleNullSolution 3 Λ P_full Ωb rb φb →
    (∀ p ∈ P_full, 0 < partialV P_full rb p) →
    rb (uIn,L) = 0 →
    ∃ ε₀ C_in : ℝ, ε₀ > 0 ∧ C_in > 0 ∧
    ∀ {ε uEps VEps : ℝ} {tildeV : ℝ → ℝ} {Ω2Tε rTε φTε : ℝ × ℝ → ℝ},
      let tildeVEps := tildeV VEps
      let S2T := strip2 uIn uEps tildeVEps
      ε ∈ Ioo 0 ε₀ → uIn ≤ uEps → uEps < 0 → Vmin ≤ VEps →
      tildeVEps < 0 → |tildeVEps| ≤ 1 →
      IsDoubleNullSolution 3 Λ S2T Ω2Tε rTε φTε →
      (∀ p ∈ S2T, 0 < partialV S2T rTε p) →
      Icc uIn uEps ×ˢ Icc VEps 0 ⊆ P_full →
      BijOn tildeV (Icc VEps 0) (Icc tildeVEps 0) →
      (∀ V ∈ Icc VEps 0,
        rTε (uEps,tildeV V) = rb (uEps,V) ∧
        φTε (uEps,tildeV V) = (1-ε) * φb (uEps,V)) →
      (∀ u ∈ Icc uIn uEps, ∀ V ∈ Icc VEps 0,
        let x := |u|
        (∀ q : KFamily,
          |q.value S2T Ω2Tε rTε φTε (u,tildeV V) - q.scale ε * q.value P_full Ωb rb φb (u,V)| ≤
            C * (ε * x^(-q.weight - η) + ε * |tildeVEps|^(1/2 : ℝ) * x^(-20 : ℝ))) ∧
        |lapseGammaBar S2T rTε (u,tildeV V) - lapseGammaBar P_full rb (u,V)| ≤ C * ε * x^(2-η) ∧
        |partialU S2T φTε (u,tildeV V) - (1-ε) * partialU P_full φb (u,V)| ≤
          C * ε * x^(1-alphaC (b0c n)-η)) →
      (∀ W ∈ Icc tildeVEps 0,
        |bondiDr1 S2T rTε φTε (uIn,W)| ≤
          C * (|uIn|^(-1 : ℝ) + |W|^(1/2 : ℝ) * |uIn|^(-20 : ℝ)) ∧
        |bondiDr2 S2T rTε φTε (uIn,W)| ≤
          C * (|uIn|^(-2 : ℝ) + |W|^(1/2 : ℝ) * |uIn|^(-20 : ℝ)) ∧
        |bondiDr3 S2T rTε φTε (uIn,W)| ≤
          C * (|uIn|^(-3 : ℝ) + |W|^(1/2 : ℝ) * |uIn|^(-20 : ℝ))) →
      (∀ W ∈ Set.Icc tildeVEps 0,
            |φTε (uIn, W)| ≤ C_in ∧ |bondiDr1 S2T rTε φTε (uIn, W)| ≤ C_in ∧
            |bondiDr2 S2T rTε φTε (uIn, W)| ≤ C_in ∧ |bondiDr3 S2T rTε φTε (uIn, W)| ≤ C_in) ∧
      (∀ W ∈ Set.Icc tildeVEps 0,
        ∃ V', (uIn, V') ∈ P_full ∧ rTε (uIn, W) = rb (uIn, V')) ∧
      (∀ W V', W ∈ Set.Icc tildeVEps 0 → (uIn, V') ∈ P_full →
        rTε (uIn, W) = rb (uIn, V') →
        |φTε (uIn, W) - φb (uIn, V')| ≤ C_in * ε ∧
        |bondiDr1 S2T rTε φTε (uIn, W) -
          bondiDr1 P_full rb φb (uIn, V')| ≤ C_in * ε ∧
        |bondiDr2 S2T rTε φTε (uIn, W) -
          bondiDr2 P_full rb φb (uIn, V')| ≤ C_in * ε) := by
  intro P_full L Vmin hs hp hc
  obtain ⟨e,K,he,hK,H⟩ := regionIIEpsilonPart2_frozenIncomingOfScalarRows hn hu hu₀ hV₀ hη hWeight hC hs hp hc
  refine ⟨e,K,he,hK,?_⟩
  intro ε t V χ O r f W S he' hut ht hv hw hwidth hsol hpos hsub hmap hterm hcomp hbondi
  exact H he' hut ht hv hw hwidth hsol hpos hsub hmap hterm
    (fun z hz j => (hcomp uIn ⟨le_rfl,hut⟩ z hz).1 (.scalar j))
    (fun u hi z hz => (hcomp u hi z hz).2) hbondi

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_frozenIncomingOfStrip
#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_incomingGeometry

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_frozenIncomingOfScalarRows
