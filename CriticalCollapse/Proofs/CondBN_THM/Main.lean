module

public import CriticalCollapse.Proofs.Skel.BN_THM
public import CriticalCollapse.Proofs.Skel.BN_10
public import CriticalCollapse.Proofs.Skel.BN_13
public import CriticalCollapse.Proofs.Skel.BN_DEF
import CriticalCollapse.Proofs.CondBN_THM.Forward
import CriticalCollapse.Proofs.CondBN_THM.Gluing
import CriticalCollapse.Proofs.MgEndA.RadiusBase
import CriticalCollapse.Proofs.GammaCe.GammaFormula
import CriticalCollapse.Proofs.Ri211.BndPos

@[expose] public section

namespace CriticalCollapse.Cond

open Set Function B0 B0ChainB BnChainA BnChainB BnChainC CextO Elem FrontierBP
  Geom LocRi191 DoubleNull

set_option autoImplicit false

/-- The prescribed cone radius and the unshortened family cutoff are positive. -/
private theorem positiveCutoffs
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    {η CE CI Cd Cc εMG uIn V₀ V₆ εStar : ℝ}
    (hCE : 1 ≤ CE) (hCd : 0 < Cd) (hCc : 0 < Cc) (hMG : 0 < εMG)
    (hu : uIn ∈ Ioo (-1 : ℝ) 0) (hV₀ : 0 < V₀) (hV₆ : V₆ ∈ Ioc 0 V₀)
    {Ωbg rbg φbg : ℝ × ℝ → ℝ}
    (hBg : IsB0Background n Λ (kappaLN n (b0c n) Λ) CE CI uIn V₀ Ωbg rbg φbg)
    (hStar : 0 < εStar) {extra : List ℝ} (hExtra : ∀ s ∈ extra, 0 < s) :
    let c := b0c n
    let κ := kappaLN n c Λ
    let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(c ^ 2 + 2))
    let VSharp := min (κ₁ * V₀ / 2) V₆
    let VFlat := VSharp / 2
    let ε₂ := κ * VSharp * |uIn|^(2 * η) / (16 * Cd)
    let ε₃ := κ * VFlat * |uIn|^η / (8 * Cc)
    let hc := b0Par_c_sq_mem n hn
    let UF := R1fu287.r1fU_UF Λ hΛ c (hc.2 hc.1).1 (hc.2 hc.1).2
    0 < rbg (uIn, VFlat) ∧
      0 < familyThreshold (eps1 uIn) ε₂ ε₃ εStar εMG (1 / Real.logb 2 (1 / UF)) extra := by
  intro c κ κ₁ VSharp VFlat ε₂ ε₃ hc UF
  have hκ : 0 < κ := by
    have h := (hBg.2.2.1 (uIn, 0) ⟨le_rfl, hu.2, le_rfl, hV₀.le⟩).2
    linarith only [pos_of_mul_pos_left h (by positivity)]
  have hCEpos := zero_lt_one.trans_le hCE
  have hκ₁ : 0 < κ₁ := mul_pos (lt_min one_pos (by positivity)) (by positivity)
  have hSharp : 0 < VSharp := lt_min (by positivity) hV₆.1
  have hSharpWidth : VSharp ≤ V₀ := (min_le_right _ _).trans hV₆.2
  have hFlat : 0 < VFlat := half_pos hSharp
  have hFlatWidth : VFlat ≤ V₀ := by dsimp only [VFlat]; linarith only [hSharp, hSharpWidth]
  obtain ⟨hCompare, hAtZero, hPos⟩ :=
    hBg.2.2.2.1.2 (uIn, VFlat) ⟨le_rfl, hu.2, hFlat.le, hFlatWidth⟩
  have hAbs : |uIn| < 1 := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have hUF := R1fu287.r1fU Λ hΛ c (hc.2 hc.1).1 (hc.2 hc.1).2
  have hUFpos : 0 < UF := hUF.2.2.2.2.1
  have hUFlt : UF < 1 := by
    change R1fu287.r1fU_UF Λ hΛ c (hc.2 hc.1).1 (hc.2 hc.1).2 < 1
    rw [hUF.2.2.2.2.2.1]
    linarith only [hUF.2.1]
  obtain ⟨hε₁, hεF, _⟩ := bnDef_logarithmic_cutoffs hu.2 hAbs hUFpos hUFlt
  have hAbsPos := abs_pos.mpr hu.2.ne
  have hε₂ : 0 < ε₂ := by dsimp only [ε₂]; positivity
  have hε₃ : 0 < ε₃ := by dsimp only [ε₃]; positivity
  exact ⟨hPos.trans_le (hAtZero.trans hCompare),
    (bnDef_threshold hε₁ hε₂ hε₃ hStar hMG hεF hExtra).1⟩

/-- BN-13 converts the classical developments of the retained negative datum
into the two maximal-development conclusions on a common parameter interval. -/
private theorem maximalityOfTriangle
    (h_BN_13 : Skel.BN_13) {Λ R e δ : ℝ} {family : ℝ → ℝ → ℝ}
    (he : 0 < e) (hδ : 0 < δ)
    (hDev : ∀ ε ∈ Ioo 0 (min e δ),
      ∃ Ω r φ : ℝ × ℝ → ℝ,
        IsDevelopment 3 Λ R (family (-ε)) (domainOfDependence R) Ω r φ) :
    ∃ εFam > 0, εFam ≤ e ∧
      ∀ lam ∈ Ioo (-εFam) 0,
        (∃ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ R (family lam) D Ω r φ) ∧
        ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ R (family lam) D Ω r φ → D = domainOfDependence R :=
  ⟨min e δ, lt_min he hδ, min_le_left _ _, h_BN_13 Λ R (min e δ) family hDev⟩

/-- Outgoing expansion on the top edge and the centre propagates to the
whole mixed polygon by the radius wave equation. -/
private theorem backwardExpansion {Λ a t b : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ ≤ 0) (hSol : IsDoubleNullSolution 3 Λ (kM a t b) Ω r φ)
    (hCentre : ∀ x, (x,x) ∈ kM a t b → r (x,x) = 0 ∧ partialV (kM a t b) r (x,x) = 1 / 2)
    (hPositive : ∀ p ∈ kM a t b, p.1 ≠ p.2 → 0 < r p)
    (hTop : ∀ v ∈ Icc t b, 0 < partialV (kM a t b) r (t,v)) :
    ∀ p ∈ kM a t b, 0 < partialV (kM a t b) r p := by
  rintro ⟨u,v⟩ hp
  let w := min t v
  have huw : u ≤ w := le_min hp.2.1 hp.2.2.1
  have hSegment (x : ℝ) (hx : x ∈ Icc u w) : (x,v) ∈ kM a t b :=
    ⟨hp.1.trans hx.1, hx.2.trans (min_le_left _ _), hx.2.trans (min_le_right _ _), hp.2.2.2⟩
  have hNonnegative (x : ℝ) (hx : x ∈ Icc u w) : 0 ≤ r (x,v) := by
    by_cases h : x = v
    · subst x
      exact (hCentre v (hSegment v hx)).1.ge
    · exact (hPositive _ (hSegment x hx) h).le
  apply lt_of_lt_of_le _ (Ri211.bndPos_segment hSol hΛ huw hSegment hNonnegative)
  rcases le_total t v with htv | hvt
  · rw [show w = t from min_eq_left htv]
    exact hTop v ⟨htv, hp.2.2.2⟩
  · have hw : w = v := min_eq_right hvt
    rw [hw, (hCentre v (hw ▸ hSegment w ⟨huw, le_rfl⟩)).2]
    norm_num

set_option linter.unusedVariables false in
/-- The standing forward solution and the supplied mixed development give
the classical full triangle for the literal negative family. -/
theorem BN_THM_of_skel (h_BN_10 : Skel.BN_10) (h_BN_13 : Skel.BN_13)
    (h_BN_DEF : Skel.BN_DEF) : Skel.BN_THM := by
  intro n hn Λ hΛ c κ η hη CE hCE CI Cd Cc εMG hCI hCd hCc hMG
    U hU V₀ hV₀ V₆ hV₆ uIn hu Ωbg rbg φbg hBg κ₁ VSharp VFlat ε₂ ε₃ hc UF εF
    εStar hStar extra hExtra e K Ω r φ T cut X hRaw hMargin inverse family
  have huOne : uIn ∈ Ioo (-1 : ℝ) 0 := ⟨(neg_lt_neg hU.2).trans_le hu.1, hu.2⟩
  obtain ⟨hRadius, he⟩ := positiveCutoffs n hn Λ hΛ (η := η)
    hCE hCd hCc hMG huOne hV₀ hV₆ hBg hStar hExtra
  let R := rbg (uIn,VFlat)
  change 0 < R at hRadius
  change 0 < e at he
  obtain ⟨δ, hδ, hForward⟩ := BNThm.forwardClassical hn hΛ hu.2 hV₀ hBg
  have hTriangle (ε : ℝ) (hε : ε ∈ Ioo 0 (min e δ)) :
      ∃ ΩS rS φS : ℝ × ℝ → ℝ,
        IsDevelopment 3 Λ R (family (-ε)) (domainOfDependence R) ΩS rS φS := by
    have hεe : ε ∈ Ioo 0 e := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
    have hεδ : ε ∈ Ioo 0 δ := ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
    let t := uEps ε
    let L := forwardConeInterval n V₀ ε
    let b := K ε V₀
    let D := kM uIn t b
    obtain ⟨hat, ht, hCut, hChart, _, J, XL, hDerK, dev, _, hDomain, hLapse, hRad, hScalar,
      hTrace, _⟩ := hRaw ε hεe
    change IsIncrDiffeoOn 4 (K ε) (invFunOn (K ε) L) L (Icc t b) at hChart
    obtain ⟨_, ΩF, rF, φF, hF⟩ := hForward ε hεδ
    have hBgRad := MgEndA.mgAppData_radiusV_of_inputs hn hΛ hu.2 hV₀ hBg.1 hBg.2.2.1
      hε.1 ⟨hat.le,ht⟩
    have hLeft : b0VGamma n t < cut ε := (b0Vchart_neg ht).trans hCut.1
    have hLo : b0VGamma n t ∈ L := ⟨le_rfl, hLeft.le.trans hCut.2.le⟩
    have hHi : V₀ ∈ L := ⟨hLo.2, le_rfl⟩
    have hCutL : cut ε ∈ L := ⟨hLeft.le, hCut.2.le⟩
    have hLeftImage : K ε (b0VGamma n t) = t := by
      have htI : t ∈ Icc t b := ⟨le_rfl, (hChart.mapsTo hLo).1.trans (hChart.mapsTo hLo).2⟩
      have h := hChart.strictMonoOn.monotoneOn hLo (hChart.mapsTo_inv htI)
        (hChart.mapsTo_inv htI).1
      rw [hChart.rightInvOn htI] at h
      exact le_antisymm h (hChart.mapsTo hLo).1
    have hCutImage : t < X ε := by
      rw [← hLeftImage]
      exact hChart.strictMonoOn hLo hCutL hLeft
    have hCutBound : X ε ≤ b := hChart.strictMonoOn.monotoneOn hCutL hHi hCut.2.le
    have hb : t < b := hCutImage.trans_le hCutBound
    have hSolution : IsDoubleNullSolution 3 Λ D (Ω ε) (r ε) (φ ε) := by
      simpa only [D, t, b, hDomain, hLapse, hRad, hScalar] using dev.solution
    have hTopLine (v : ℝ) (hv : v ∈ Icc t b) : (t,v) ∈ D :=
      ⟨hat.le, le_rfl, hv.1, hv.2⟩
    have hTopSlope (v : ℝ) (hv : v ∈ Icc t b) : 0 < partialV D (r ε) (t,v) := by
      let V := invFunOn (K ε) L v
      have hV : V ∈ L := hChart.mapsTo_inv hv
      have hKV : K ε V = v := hChart.rightInvOn hv
      have hDer := GammaCe.trace_hasDerivWithinAt hTopLine
        (hSolution.2.2.2.1.differentiableOn (by norm_num) _ (hTopLine v hv))
      rw [← hKV] at hDer
      have hComp := hDer.comp V (hDerK V).1.hasDerivWithinAt hChart.mapsTo
      have hTraceEq : EqOn ((fun x => r ε (t,x)) ∘ K ε) (fun x => rbg (t,x)) L :=
        fun x hx => (hTrace x hx).1
      have hEq := (hComp.congr hTraceEq.symm (hTraceEq hV).symm).derivWithin
        (hChart.uniqueDiffOn V hV)
      change derivWithin (fun x => rbg (t,x)) L V = partialV D (r ε) (t,K ε V) * J V at hEq
      rw [hKV] at hEq
      have hPos := (hBgRad.2.2.1 V hV).2
      rw [hEq] at hPos
      exact pos_of_mul_pos_left hPos (hDerK V).2.le
    have hCentre (x : ℝ) (hx : (x,x) ∈ D) :
        r ε (x,x) = 0 ∧ partialV D (r ε) (x,x) = 1 / 2 := by
      have h := dev.centre (x,x) ⟨hDomain.symm ▸ hx,rfl⟩
      simpa only [D, t, b, hDomain, hRad] using And.intro h.1 h.2.1
    have hPositive (p : ℝ × ℝ) (hp : p ∈ D) (hp' : p.1 ≠ p.2) : 0 < r ε p := by
      rw [← hRad]
      exact dev.positive p (hDomain.symm ▸ hp) hp'
    have hSlope := backwardExpansion hΛ.le hSolution hCentre hPositive hTopSlope
    have hMarginDev : R < dev.radius (uIn,X ε) := by
      rw [hRad]
      exact hMargin ε hεe
    have hSlopeDev : ∀ p ∈ dev.domain, 0 < partialV dev.domain dev.radius p := by
      simpa only [D, t, b, hDomain, hRad] using hSlope
    have hTraceDev (V : ℝ) (hV : V ∈ L) :
        dev.radius (t,K ε V) = rbg (t,V) ∧ dev.scalar (t,K ε V) = (1 - ε) * φbg (t,V) := by
      rw [hRad, hScalar]
      exact hTrace V hV
    obtain ⟨ΩS, rS, φS, hDevelopment⟩ := BNThm.glueRetained dev hat hCutImage hCutBound
      hDomain hRadius hMarginDev hSlopeDev hChart hTraceDev hBgRad.1 hF
    have hFamily : family (-ε) = coneDatum uIn uIn (X ε) (r ε) (φ ε) := by
      funext ρ
      simp only [family, negativeFamily, ite_eq_left (neg_lt_zero.mpr hε.1), neg_neg, inverse, coneDatum]
    exact ⟨ΩS, rS, φS, by simpa only [hFamily, hRad, hScalar] using hDevelopment⟩
  obtain ⟨εFam, hεFam, hCap, hConclusion⟩ := maximalityOfTriangle h_BN_13 he hδ hTriangle
  exact ⟨εFam, hεFam, hCap, R, hRadius, rfl, hConclusion⟩

end CriticalCollapse.Cond
