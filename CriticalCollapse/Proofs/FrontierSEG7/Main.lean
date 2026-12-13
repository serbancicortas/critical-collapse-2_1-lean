module

public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_2_proposition
import CriticalCollapse.Proofs.FrontierSEG7.Prescribed
import CriticalCollapse.Proofs.FrontierSEG7.IncomingProfile
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.Background
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.Charts
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.BondiJets
import CriticalCollapse.Proofs.RrChainD.StripSourceJets
import CriticalCollapse.Proofs.RrChainA.ApproximateStripSource
import CriticalCollapse.Proofs.RrChainC.Coordinate
import CriticalCollapse.Proofs.RrChainC.DispersionOnSuppliedDevelopment
import CriticalCollapse.Proofs.RrChainD.PrescribedFiniteEstimates
import CriticalCollapse.Proofs.RrChainD.PrescribedMixedBondi

import CriticalCollapse.Proofs.MiscBGB.SourceSeam
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.PrescribedSeam
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.BackgroundSeam
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.MixedSeam
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.FrozenBondi
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.LowerSeamEstimates
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.FullBackgroundEndpoint
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.BackgroundFamilySlopes
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.UpperStrip
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.LowerStrip
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.StripFamilyVariation
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.StripWidth
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.PairedVariation
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.OrderZeroPropagation

import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.IncomingAssembly

@[expose] public section

namespace CriticalCollapse.FrontierSEG7

open Set B0 B0x287 BdFam Cond DoubleNull Elem Eps290 GammaCe Gcc258 Geom Gt36 LocRi191
  NCData Rrx294 RrChainA RrChainC RrChainD
open scoped ContDiff

set_option autoImplicit false

/-- Proposition 6.5, background equation (L.2636–2638). Positivity on the
paper chart and exterior transfers to the supplied full-cone solution. -/
private theorem backgroundSlopePositive {n : ℕ} (hn : 4 ≤ n)
    {Λ u V₀ Cbg : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hu : u < 0) (hV : 0 < V₀)
    (hDom : regionI (b0c n) Λ u ∪ CriticalCollapse.regionII (b0c n) Λ u = b0D u)
    (hBg : IsSection3to5Background n (b0c n) Λ u V₀ Cbg
      (paperLapse n Ω) (r ∘ toUV n) (φ ∘ toUV n) Ω r φ)
    (hSol : IsDoubleNullSolution 3 Λ (b0P n u V₀) Ω r φ) :
    ∀ p ∈ b0P n u V₀, 0 < partialV (b0P n u V₀) r p := by
  intro p hp
  have hn₁ : 1 ≤ n := by omega
  rcases lt_or_ge p.2 0 with h | h
  · have hp' : p ∈ toUV n '' b0D u := by
      rw [toUV_image_b0D hn₁]
      exact ⟨hp.1,hp.2.1,hp.2.2.1,h⟩
    obtain ⟨q,hq,rfl⟩ := hp'
    have hpos := hBg.2.2.2.2.2.1
    rw [hDom] at hpos
    have hDeriv := (B0ChainB.paperChart_solutionAndPartialV hn hu hV hSol).2 q hq
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hDenom := mul_pos (mul_pos two_pos hn0)
      (Real.rpow_pos_of_pos (abs_pos.mpr (b0Vchart_neg (n := n) hq.2.2).ne) (2*(n:ℝ)-1))
    exact (div_pos_iff_of_pos_right hDenom).mp (hDeriv ▸ hpos q hq)
  · let F := regionIIV n (b0c n) Λ u ∪ regionExt u V₀
    have hSub : F ⊆ b0P n u V₀ := by
      intro z hz
      rcases hz with hz | hz
      · obtain ⟨q,hq,rfl⟩ := hz
        have hq' : q ∈ b0D u := hDom ▸ Or.inr hq
        have hU := hq'.2.1.trans_lt hq'.2.2
        exact ⟨hq'.1,hU,(b0Vchart_le_iff hn₁ hU hq'.2.2).2 hq'.2.1,
          (b0Vchart_neg hq'.2.2).le.trans hV.le⟩
      · exact ⟨hz.1,hz.2.1,(b0Vchart_neg hz.2.1).le.trans hz.2.2.1,hz.2.2.2⟩
    have hpF : p ∈ F := Or.inr ⟨hp.1,hp.2.1,h,hp.2.2.2⟩
    rw [← Model2.partialV_subset hSub hBg.2.2.2.1.2.1 hpF
      (hSol.2.2.2.1.differentiableOn (by norm_num) _ hp)]
    exact (hBg.2.2.2.2.2.2.1 p hpF).2

/-- Proposition 6.5, Step 4. All the noncompact estimates remain valid
when their standing constant is enlarged. -/
private theorem widenPointwise {S₂ : Set (ℝ × ℝ)} {Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ}
    {a₀ m T ε C C' CJ : ℝ} (hC : 0 < C) (hC' : C ≤ C') (hT : 0 ≤ T) :
    let logΩ₂ := fun p => Real.log (Ω₂ p)
    let γ₂ := Gt36.bondiGamma S₂ Ω₂ r₂
    let g₂ := Gt36.bondiGammabar S₂ r₂
    let n₂ := partialU S₂ φ₂
    let dv := partialV S₂
    let dr := BdBondi.radial S₂ r₂
    (∀ p ∈ S₂,
      let x := |p.1|
      let w := |p.2|
      let h := a₀ + 2
      let y := x^h + w^(2 * m - 1)
      let j₃ := |(dv^[3]) logΩ₂ p|
      let j₄ := |(dv^[4]) r₂ p|
      x / C ≤ r₂ p ∧ r₂ p ≤ C * x ∧
      y / C ≤ dv r₂ p ∧ dv r₂ p ≤ C * y ∧
      (x^a₀ / y) / C ≤ γ₂ p ∧ γ₂ p ≤ C * (x^a₀ / y) ∧
      x^a₀ / C ≤ Ω₂ p ∧ Ω₂ p ≤ C * x^a₀ ∧
      |dv φ₂ p| ≤ C * (x^(a₀ + 1) + w^(m - 1) * x^(-(1 / 2 : ℝ))) ∧
      |dv logΩ₂ p| ≤ C * (x^(a₀ + 1) + w^(m - 1 - m / h)) ∧
      |(dv^[2]) r₂ p| ≤ C * (x^(2 * a₀ + 3) + x^h * w^(m - 1 - m / h) + w^(2 * m - 2)) ∧
      |(dv^[2]) φ₂ p| ≤ C * (x^(2 * a₀ + 2) + w^(m - 2) * x^(-(1 / 2 : ℝ))) ∧
      |(dv^[2]) logΩ₂ p| ≤ C * (x^(2 * a₀ + 2) + w^(m - 2 - m / h)) ∧
      |(dv^[3]) r₂ p| ≤ C * (x^(3 * a₀ + 4) + x^h * w^(m - 2 - m / h) + w^(2 * m - 3)) ∧
      |(dv^[3]) φ₂ p| ≤ C *
        (x^(3 * a₀ + 3) + w^(m - 3) * x^(-(1 / 2 : ℝ)) + w^(m - 2 - m / h) * x^(a₀ + 1)) ∧
      j₃ ≤ C * T^(-1 / (4 * m - 2)) *
        (x^(3 * a₀ + 3) + w^(m - 2 - m / h) + w^(m - 3) * T^(-(1 / 2 : ℝ))) ∧
      j₄ ≤ C * T^(-1 / (4 * m - 2)) *
        (x^(4 * a₀ + 5) + x^h * w^(m - 2 - m / h) + w^(m - 3) + y * w^(m - 3) * T^(-(1 / 2 : ℝ))) ∧
      (∀ εa ∈ Ioc (0 : ℝ) ε,
        j₃ + j₄ ≤ CJ * (2 : ℝ)^(m / ((2 * m - 1) * εa)) ∧
        CJ * (2 : ℝ)^(m / ((2 * m - 1) * εa)) ≤ CJ * (2 : ℝ)^(4 / (7 * εa))) ∧
      |g₂ p| ≤ C ∧ |n₂ p| ≤ C * x^(-1 : ℝ) ∧
      ∀ j ∈ Icc (1 : ℕ) 3,
        let rem := w^(1 / 2 : ℝ) * x^(-20 : ℝ)
        |(dr^[j]) γ₂ p| ≤ C * (x^(-2 - (j : ℝ)) + rem) ∧
        |(dr^[j]) g₂ p| ≤ C * (x^(-(j : ℝ)) + rem) ∧
        |(dr^[j]) φ₂ p| ≤ C * (x^(-(j : ℝ)) + rem) ∧
        |(dr^[j]) n₂ p| ≤ C * (x^(-1 - (j : ℝ)) + rem)) →
    (∀ p ∈ S₂,
      let x := |p.1|
      let w := |p.2|
      let h := a₀ + 2
      let y := x^h + w^(2 * m - 1)
      let j₃ := |(dv^[3]) logΩ₂ p|
      let j₄ := |(dv^[4]) r₂ p|
      x / C' ≤ r₂ p ∧ r₂ p ≤ C' * x ∧
      y / C' ≤ dv r₂ p ∧ dv r₂ p ≤ C' * y ∧
      (x^a₀ / y) / C' ≤ γ₂ p ∧ γ₂ p ≤ C' * (x^a₀ / y) ∧
      x^a₀ / C' ≤ Ω₂ p ∧ Ω₂ p ≤ C' * x^a₀ ∧
      |dv φ₂ p| ≤ C' * (x^(a₀ + 1) + w^(m - 1) * x^(-(1 / 2 : ℝ))) ∧
      |dv logΩ₂ p| ≤ C' * (x^(a₀ + 1) + w^(m - 1 - m / h)) ∧
      |(dv^[2]) r₂ p| ≤ C' * (x^(2 * a₀ + 3) + x^h * w^(m - 1 - m / h) + w^(2 * m - 2)) ∧
      |(dv^[2]) φ₂ p| ≤ C' * (x^(2 * a₀ + 2) + w^(m - 2) * x^(-(1 / 2 : ℝ))) ∧
      |(dv^[2]) logΩ₂ p| ≤ C' * (x^(2 * a₀ + 2) + w^(m - 2 - m / h)) ∧
      |(dv^[3]) r₂ p| ≤ C' * (x^(3 * a₀ + 4) + x^h * w^(m - 2 - m / h) + w^(2 * m - 3)) ∧
      |(dv^[3]) φ₂ p| ≤ C' *
        (x^(3 * a₀ + 3) + w^(m - 3) * x^(-(1 / 2 : ℝ)) + w^(m - 2 - m / h) * x^(a₀ + 1)) ∧
      j₃ ≤ C' * T^(-1 / (4 * m - 2)) *
        (x^(3 * a₀ + 3) + w^(m - 2 - m / h) + w^(m - 3) * T^(-(1 / 2 : ℝ))) ∧
      j₄ ≤ C' * T^(-1 / (4 * m - 2)) *
        (x^(4 * a₀ + 5) + x^h * w^(m - 2 - m / h) + w^(m - 3) + y * w^(m - 3) * T^(-(1 / 2 : ℝ))) ∧
      (∀ εa ∈ Ioc (0 : ℝ) ε,
        j₃ + j₄ ≤ CJ * (2 : ℝ)^(m / ((2 * m - 1) * εa)) ∧
        CJ * (2 : ℝ)^(m / ((2 * m - 1) * εa)) ≤ CJ * (2 : ℝ)^(4 / (7 * εa))) ∧
      |g₂ p| ≤ C' ∧ |n₂ p| ≤ C' * x^(-1 : ℝ) ∧
      ∀ j ∈ Icc (1 : ℕ) 3,
        let rem := w^(1 / 2 : ℝ) * x^(-20 : ℝ)
        |(dr^[j]) γ₂ p| ≤ C' * (x^(-2 - (j : ℝ)) + rem) ∧
        |(dr^[j]) g₂ p| ≤ C' * (x^(-(j : ℝ)) + rem) ∧
        |(dr^[j]) φ₂ p| ≤ C' * (x^(-(j : ℝ)) + rem) ∧
        |(dr^[j]) n₂ p| ≤ C' * (x^(-1 - (j : ℝ)) + rem)) := by
  intro logΩ₂ γ₂ g₂ n₂ dv dr rows p hp x w h y j₃ j₄
  have up {a b : ℝ} (hn : 0 ≤ b) (H : a ≤ C*b) : a ≤ C'*b :=
    H.trans (mul_le_mul_of_nonneg_right hC' hn)
  have lo {a b : ℝ} (hn : 0 ≤ b) (H : b/C ≤ a) : b/C' ≤ a :=
    (div_le_div_of_nonneg_left hn hC hC').trans H
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,k,a19,a20,b⟩ := rows p hp
  exact ⟨lo (by positivity) a1,up (by positivity) a2,lo (by positivity) a3,up (by positivity) a4,
    lo (by positivity) a5,up (by positivity) a6,lo (by positivity) a7,up (by positivity) a8,
    up (by positivity) a9,up (by positivity) a10,up (by positivity) a11,up (by positivity) a12,
    up (by positivity) a13,up (by positivity) a14,up (by positivity) a15,
    a16.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' (by positivity)) (by positivity)),
    a17.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' (by positivity)) (by positivity)),
    k,a19.trans hC',up (by positivity) a20,
    fun j hj => ⟨up (by positivity) (b j hj).1,up (by positivity) (b j hj).2.1,
      up (by positivity) (b j hj).2.2.1,up (by positivity) (b j hj).2.2.2⟩⟩


/-- Proposition 6.5, Step 3. The uniform lower bound for the renormalized
coordinate derivative bounds the width of the image strip from below. -/
private theorem stripChartLower {V κ : ℝ} {χ J : ℝ → ℝ}
    (hV : V < 0) (hW : χ V < 0) (hZero : χ 0 = 0)
    (hD : ∀ z ∈ Icc V 0, HasDerivWithinAt χ (J z) (Icc V 0) z)
    (hJ : ∀ z ∈ Icc V 0, κ ≤ J z) : κ*|V| ≤ |χ V| := by
  let g := fun z : ℝ => χ z - κ*z
  have dg (z : ℝ) (hz : z ∈ Icc V 0) : HasDerivWithinAt g (J z-κ) (Icc V 0) z := by
    simpa only [g,id_eq,mul_one] using
      (hD z hz).fun_sub ((hasDerivWithinAt_id z (Icc V 0)).const_mul κ)
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc V (0:ℝ))
    (fun z hz => (dg z hz).continuousWithinAt)
    (fun z hz => (dg z (interior_subset hz)).mono interior_subset)
    (fun z hz => sub_nonneg.mpr (hJ z (interior_subset hz)))
  have h := hm ⟨le_rfl,hV.le⟩ ⟨hV.le,le_rfl⟩ hV.le
  dsimp only [g] at h
  rw [hZero,mul_zero,sub_zero] at h
  rw [abs_of_neg hV,abs_of_neg hW]
  linarith only [h]

/-- Graph node P:region-ii-epsilon-part-2-proposition (L.2636–2765).
Proposition 6.5 on a single prescribed maximal mixed development. -/
theorem regionIIEpsilonPart2Proposition :
    CriticalCollapse.Skel.P_region_ii_epsilon_part_2_proposition := by
  unfold CriticalCollapse.Skel.P_region_ii_epsilon_part_2_proposition
  intro n hn Λ hΛ c α a₀ m η hη Cbg hCbg
  have hn₁ : 1 ≤ n := by omega
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hc := b0c_sq_eq n hn
  have hη₁ := hη.2.trans (min_le_left _ _)
  have hδ : 0 < 2 - alphaC c := by
    change 0 < 2 - c^2 * (c^2 + 1)
    have ha := (b0Par_c_sq_mem n hn).1.2
    nlinarith only [mul_pos (sub_pos.mpr ha) (show 0 < c^2 + 2 by positivity)]
  obtain ⟨UBase,hUBase,_,εBase,hεBase,hεCap,C,hC,CK,hCK,prescribed⟩ :=
    regionIIEpsilonPart2Proposition_prescribedEstimates n hn Λ hΛ η hη Cbg hCbg
  have hC0 : 0 < C := one_pos.trans_le hC
  obtain ⟨USGeom,hUSGeom,eSGeom,heSGeom,_,seamGeometry⟩ := strip2G_sourceSeamBetween n hn hΛ
  obtain ⟨UD,hUD,domain⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  obtain ⟨UB,hUB,background⟩ := regionIIEpsilonPart2_backgroundData n hn Λ hΛ Cbg hCbg
  obtain ⟨ηLim,hηLim,allSeam⟩ := regionIIEpsilonPart2_prescribedSeam hn hΛ
  let ηNative := min η ηLim
  have hηNative : ηNative ∈ Ioc (0 : ℝ) ηLim := ⟨lt_min hη.1 hηLim,min_le_right _ _⟩
  obtain ⟨M,hM,USeam,hUSeam,eSeam,heSeam,compare⟩ := allSeam ηNative hηNative
  obtain ⟨ULE,hULE,eLE,heLE,_,AL,hAL,leading⟩ :=
    regionIIEpsilonPart2_lowerStripLeading hn hΛ
  obtain ⟨UE,hUE,CE,hCE,backgroundEndpoint⟩ := regionIIEpsilonPart2_fullBackgroundEndpoint hn hΛ hCbg
  obtain ⟨UFam,hUFam,CFam,hCFam,backgroundSlopes⟩ := regionIIEpsilonPart2_fullBackgroundFamilySlopes hn hΛ
  let LSize := AL
  have hLSize : 0 < LSize := hAL
  obtain ⟨UOrd,hUOrd,eOrd,heOrd,orderRun⟩ :=
    regionIIEpsilonPart2_orderZeroPropagation hn hΛ hC0 hLSize
  obtain ⟨UWidth,hUWidth,_,eWidthBack,heWidthBack,_,_,_,_,_,widthBackground⟩ :=
    Prio10.bd_standing_background_slopes_and_width hn hΛ
  let κ := C⁻¹
  have hκ : 0 < κ := inv_pos.mpr hC0
  obtain ⟨eWide,heWide,widthCut⟩ := regionIIEpsilonPart2_stripWidthCutoff hn₁ hκ
  obtain ⟨eThin,heThin,thinCut⟩ := regionIIEpsilonPart2_hardWidthCutoff hn₁ hη.1 (by norm_num : (0:ℝ) < 19)
  let CSlope := max CFam (4*C^2)
  have hCSlope : 0 < CSlope := hCFam.trans_le (le_max_left _ _)
  let CFinal := max C (max (M+1) (C+CE+2*M+2*CSlope))
  have hCFinal : C ≤ CFinal := le_max_left _ _
  obtain ⟨UProfile,hUProfile,profile⟩ := regionIIEpsilonPart2Proposition_uniformIncomingProfile n hn Λ hΛ Cbg hCbg
  obtain ⟨U,hU,hUs⟩ := RiiOwnerA.common_positive_cutoff
    [1/2, UBase, UD, UB, USeam, ULE, UE, UFam, UOrd, UWidth, UProfile, USGeom] (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals positivity)
  let cap := (1 : ℝ)/16
  obtain ⟨ε₅,hε₅,hEs⟩ := RiiOwnerA.common_positive_cutoff
      [εBase, cap, eSeam, eLE, eOrd, eWidthBack, eWide, eThin, eSGeom] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals positivity)
  have hUhalf := hUs (1/2) (by simp)
  refine ⟨U,hU,hUhalf.trans (by norm_num),ε₅,hε₅,(hEs εBase (by simp)).trans hεCap,
    CFinal,hC.trans hCFinal,CK,hCK,?_⟩
  intro uIn hu
  have cut {Z : ℝ} (hZ : Z ∈ [1/2,UBase,UD,UB,USeam,ULE,UE,UFam,UOrd,UWidth,UProfile,USGeom]) :
      uIn ∈ Ico (-Z) 0 := ⟨(neg_le_neg (hUs _ hZ)).trans hu.1,hu.2⟩
  have hAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; exact neg_le.mp hu.1
  have hu₁ : -1 < uIn := by linarith only [hu.1,hUhalf]
  have he1 : 0 < eps1 uIn := by
    unfold eps1
    apply one_div_pos.mpr (Real.logb_pos (by norm_num) ?_)
    rw [lt_div_iff₀ (abs_pos.mpr hu.2.ne), one_mul, abs_of_neg hu.2]
    linarith
  obtain ⟨Bbg,hBbg,profileAtCone⟩ := profile uIn (cut (by simp))
  have hηδ : η ≤ (2-alphaC c)/40 := hη.2.trans (min_le_right _ _)
  have hWeight : 0 < 2-alphaC c-η := by linarith only [hηδ,hδ]
  have hηBound : η ≤ 2 :=
    hη₁.trans ((div_le_iff₀ (by positivity : 0 < 4*(n:ℝ))).2 (by linarith))
  have hCFinPos := hC0.trans_le hCFinal
  let Cin := CFinal * ((2-alphaC c-η)⁻¹ + |uIn|^(-1-η) + |uIn|^(-2-η) +
      |uIn|^(-20:ℝ)) + Bbg*(CFinal/2) + Bbg
  have hCin : 0 < Cin := by dsimp [Cin]; positivity
  refine ⟨Cin,hCin,?_⟩
  intro V₀ hV₀
  obtain ⟨εP,hεP,_,runPrefix⟩ := prescribed uIn (cut (by simp)) V₀ hV₀
  obtain ⟨eGeo,heGeo,geometry⟩ := regionIIEpsilonPart2_incomingGeometry hn₁ hu₁.le hu.2 hV₀.1.le
  let s := kappaLN n c Λ/4
  have hs : 0 < s := by
    have hn0 : (0 : ℝ) < n := by linarith
    have hΛ' : 0 < |Λ| := abs_pos.mpr hΛ.ne
    dsimp [s,kappaLN]
    positivity
  let margin := min (|uIn|/4) (s*|uIn|^(c^2+2)*V₀)
  have hMargin0 : 0 < margin := lt_min (div_pos (abs_pos.mpr hu.2.ne) (by norm_num))
    (mul_pos (mul_pos hs (Real.rpow_pos_of_pos (abs_pos.mpr hu.2.ne) _)) hV₀.1)
  let εIn := min (min ε₅ (eps1 uIn)) (min εP (min eGeo (margin/(CFinal+1))))
  have hεIn : 0 < εIn :=
    lt_min (lt_min hε₅ he1) (lt_min hεP (lt_min heGeo (div_pos hMargin0 (by positivity))))
  refine ⟨εIn,hεIn,min_le_left _ _,?_⟩
  intro Ωb rb φb DB hBg hSol ε hε t v V L a
  have he0 : 0 ≤ ε := hε.1.le
  have hε5 : ε < ε₅ := hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hε1 : ε < eps1 uIn := hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ecut {z : ℝ} (hz : z ∈ [εBase,cap,eSeam,eLE,eOrd,eWidthBack,eWide,eThin,eSGeom]) :
      ε ≤ z := hε5.le.trans (hEs _ hz)
  have ecutStrict {z : ℝ} (hz : z ∈ [εBase,cap,eSeam,eLE,eOrd,eWidthBack,eWide,eThin,eSGeom]) :
      ε ∈ Ioo 0 (min z (eps1 uIn)) := ⟨hε.1,lt_min (hε5.trans_le (hEs _ hz)) hε1⟩
  have he16 : ε ≤ 1/16 := ecut (z := cap) (by simp)
  have he_lt : ε < 1 := he16.trans_lt (by norm_num)
  obtain ⟨K,J,O,G,XL,d,hMax,hDer,hK,hChart,hMixed,hTrace,hNeg,hO,hOpos,hO0,hORay,D,E,
    hDom,hDO,hDR,hDF,hED,hEO,hER,hEF,hSourceTrace,hut,htv,hVneg,hW,hKV,hBgStrip,hCover,hPhys,
    hUpperSol,hTerm,hχ,hWithin,hNorm,hDisp,hRegφ,hRegΩ,hRegr,hRows⟩ :=
      runPrefix Ωb rb φb hBg hSol ε ⟨hε.1,hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have ht : t < 0 := uEps_neg hε.1
  have hv : v < 0 := E.hvC.2
  have hDomain := domain c hc uIn (cut (by simp))
  obtain ⟨hJets,hCentre,hCurve,hExt⟩ :=
    background uIn (cut (by simp)) V₀ hV₀.1 Ωb rb φb hBg hSol
  have hBG := And.intro hSol (And.intro hJets hCentre)
  obtain ⟨hPaperSol,hPaperCenter⟩ :=
    NonColl.nonCollapsingDataDefinition_smoothPaperBackground hn hΛ hu.2 hV₀.1 hBG
  have hCenter := NonColl.nonCollapsingDataDefinition_centerNormalization hut
    (fun x hx => by
      unfold phiCenterLog
      exact (differentiableAt_id.neg.log (neg_pos.mpr (hx.2.trans_lt ht)).ne').const_mul _) d
  have hLV : L < V := (b0Vchart_lt_iff hn₁ ht hv).2 htv
  have hvb : v < b0vC n Λ t :=
    (seamGeometry uIn hu.2 (hAbs.trans (hUs _ (by simp))) ε hε.1 (ecut (by simp)) hut).2.1
  have hb : b0vC n Λ t < 0 := b0vC_neg n hΛ ht
  have hSub : Icc V 0 ⊆ Icc L V₀ := Icc_subset_Icc hLV.le hV₀.1.le
  have hSubE : Icc V 0 ⊆ Icc V V₀ := Icc_subset_Icc le_rfl hV₀.1.le
  have hK2 := (BnChainA.bnc01_compact_diffeomorphism hVneg (hChart.contDiffOn.mono hSub)
    (fun z hz => by
      rw [(hDer z).1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hVneg z hz)]
      exact (hDer z).2)).1
  have hNative := strip2G_wholeCone_negativeTrace hn₁ htv hvb hb hV₀.1.le hK hDer hNeg hTrace
  have hNativeTrace (z : ℝ) (hz : z ∈ Icc t v) :
      d.radius (t,z) = rb (t,b0Vchart n z) ∧ d.scalar (t,z) = (1-ε)*φb (t,b0Vchart n z) :=
    ⟨(hNative z hz).2.1,(hNative z hz).2.2.2⟩
  let B := strip2 uIn t V
  let map : ℝ × ℝ → ℝ × ℝ := fun p => (p.1,K p.2)
  let Ω : ℝ × ℝ → ℝ := fun p => d.lapse (map p) * derivWithin K (Icc V 0) p.2
  let R := d.radius ∘ map
  let P := d.scalar ∘ map
  let γ : ℝ → ℝ := fun z => Gt36.bondiGamma DB Ωb rb (t,z)
  let χ := tildeV ε (c^2) |t| γ
  let W := χ V
  let inv := Function.invFunOn χ (Icc V 0)
  let S := strip2 uIn t W
  let changeCoord : ℝ × ℝ → ℝ × ℝ := fun p => (p.1,inv p.2)
  let Ω₂ : ℝ × ℝ → ℝ := fun p => Ω (changeCoord p) * Real.exp (-coneLogJacobian E (c^2) (inv p.2))
  let r₂ := R ∘ changeCoord
  let φ₂ := P ∘ changeCoord
  let logΩ₂ : ℝ × ℝ → ℝ := fun p => Real.log (Ω₂ p)
  have hGamma : (fun z => E.OmegaSq (t,z) / partialV E.domain E.radius (t,z)) = γ := by
    rw [hED,hEO,hER]
    rfl
  have hPosSlope (p : ℝ × ℝ) (hp : p ∈ S) : 0 < partialV S r₂ p := by
    have hx := abs_pos.mpr (hp.2.1.trans_lt ht).ne
    exact (div_pos (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hx _) (by positivity)) hC0).trans_le
      (hRows p hp).2.2.1
  have hBgStrip' : B ⊆ DB ∩ closure (interior DB) := hBgStrip
  change K V = v at hKV
  have hPosBg := backgroundSlopePositive hn hu.2 hV₀.1 hDomain hBg hSol
  have hTopPos := regionIIEpsilonPart2_mixedTerminalSlope d
    ((b0Vchart_neg (n := n) ht).trans hV₀.1) hChart hDer
    (fun z hz => show (t,z) ∈ DB from ⟨hut.le,ht,hz.1,hz.2⟩)
    (hSol.2.2.2.1.differentiableOn (by norm_num))
    (fun z hz => hPosBg _ ⟨hut.le,ht,hz.1,hz.2⟩) (fun z hz => (hTrace z hz).1)
  have hPosNative := regionIIEpsilonPart2_nativeSlope hΛ d hTopPos
  have hTop : v ≤ K V₀ := by
    rw [← hKV]
    exact (hChart.mapsTo (hSub ⟨le_rfl,hVneg.le⟩)).2
  let Q := kM uIn t v
  have hCornerNative : (uIn,v) ∈ d.domain := by
    have h := hCover (show (uIn,V) ∈ B from ⟨le_rfl,hut.le,le_rfl,hVneg.le⟩)
    change (uIn,K V) ∈ d.domain at h
    rwa [hKV] at h
  have hSubQ : Q ⊆ d.domain := fun p hp => d.past.2 _ hCornerNative p
    ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hTop⟩ ⟨hp.1,hp.2.2.2⟩
  have hUQ := gtContU_uniqueDiff_kM hut htv
  have hSolQ := Model2.isDoubleNullSolution_mono d.solution hSubQ hUQ
  have hCenterQ := LocRi191.hasCenterData_restrict (LocRi191.gtContU_solution_two d.solution)
    hCenter hSubQ hUQ
  have hSlopeQ : ∀ p ∈ Q, 0 < partialV Q d.radius p := fun p hp => by
    rw [Model2.partialV_subset hSubQ hUQ hp
      (d.solution.2.2.2.1.differentiableOn (by norm_num) _ (hSubQ hp))]
    exact hPosNative _ (hSubQ hp)
  have hNativeCover : Icc uIn t ×ˢ Icc (K V) (K 0) ⊆ d.domain := by
    intro p hp
    have hz := hK2.mapsTo_inv hp.2
    have hzImage := hCover (show (p.1,Function.invFunOn K (Icc V 0) p.2) ∈ B from
      ⟨hp.1.1,hp.1.2,hz⟩)
    change (p.1,K (Function.invFunOn K (Icc V 0) p.2)) ∈ d.domain at hzImage
    rwa [hK2.rightInvOn hp.2,Prod.mk.eta] at hzImage
  have hχzero : χ 0 = 0 := intervalIntegral.integral_same
  have hDensity (z : ℝ) (hz : z ∈ Icc V 0) :
      derivWithin χ (Icc V 0) z = Real.exp (coneLogJacobian E (c^2) z) := by
    have hq : EqOn χ (RrChainB.renormalizedV (coneLogJacobian E (c^2)) 0) (Icc V 0) := by
      change EqOn (tildeV ε (c^2) |t| γ) _ _
      rw [← hGamma]
      exact strip2G_actualChart_eq_integral (a := c^2) E hV₀.1.le
    rw [derivWithin_congr hq (hq hz)]
    exact (RrChainB.rrF1ChDef_hasDerivWithinAt
      ((strip2G_actualLogJacobianC3 (a := c^2) E).continuousOn.mono hSubE) hz).derivWithin
        (uniqueDiffOn_Icc hVneg _ hz)
  have hSeamIDs (u : ℝ) (hu' : u ∈ Icc uIn t) :=
    regionIIEpsilonPart2_mixedSeam hut hVneg d.solution hPosNative hSubQ hUQ
      hK2 hNativeCover hχ hχzero hDensity u hu'
      (show (u,K V) ∈ Q by rw [hKV]; exact ⟨hu'.1,hu'.2,hu'.2.trans htv.le,le_rfl⟩)
  have hSeamCmp (u : ℝ) (hu' : u ∈ Icc uIn t) :
      (∀ q : KFamily, |q.value S Ω₂ r₂ φ₂ (u,W) - q.scale ε*q.value DB Ωb rb φb (u,V)| ≤
        M*(ε*|u|^(-q.weight-η) + ε*|V| * |u|^(-10:ℝ))) ∧
      |bondiGammabar S r₂ (u,W)-bondiGammabar DB rb (u,V)| ≤ M*ε*|u|^(2-η) ∧
      |partialU S φ₂ (u,W)-(1-ε)*partialU DB φb (u,V)| ≤ M*ε*|u|^(1-α-η) := by
    have hBack := regionIIEpsilonPart2_backgroundSeam hn hu.2 hV₀.1 hSol hPosBg
      (p := (u,v)) ⟨hu'.1,hu'.2.trans htv.le,hv⟩
    have hFront := hSeamIDs u hu'
    rw [hKV] at hFront
    have rows := compare uIn (cut (by simp)) V₀ hV₀.1 Ωb rb φb hSol hPaperCenter ε
      (ecutStrict (by simp))
      d.lapse d.radius d.scalar hSolQ hCenterQ hNativeTrace hSlopeQ u hu'
    have hx := abs_pos.mpr (hu'.2.trans_lt ht).ne
    have hx1 : |u| ≤ 1 := (abs_le_abs_of_nonpos (hu'.2.trans ht.le) hu'.1).trans
      (hAbs.trans (hUhalf.trans (by norm_num)))
    have shift (e : ℝ) : |u|^(e-ηNative) ≤ |u|^(e-η) :=
      Real.rpow_le_rpow_of_exponent_ge hx hx1 (sub_le_sub_left (min_le_left _ _) _)
    refine ⟨?_,?_,?_⟩
    · intro q
      have hEq : q.value S Ω₂ r₂ φ₂ (u,W) = q.value Q d.lapse d.radius d.scalar (u,v) := hFront.1 q
      have hEqB : q.value DB Ωb rb φb (u,V) =
          q.value (b0D uIn) (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) (u,v) :=
        hBack.1 q
      rw [hEq,hEqB]
      exact (rows.1 q).trans (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (shift (-q.weight)) hε.1.le) (le_refl _)) hM.le)
    · have hEq : bondiGammabar S r₂ (u,W) = bondiGammabar Q d.radius (u,v) := hFront.2.1
      have hEqB : bondiGammabar DB rb (u,V) = bondiGammabar (b0D uIn) (rb ∘ toUV n) (u,v) :=
        hBack.2.1
      rw [hEq,hEqB]
      exact rows.2.1.trans (mul_le_mul_of_nonneg_left (shift 2) (by positivity))
    · have hEq : partialU S φ₂ (u,W) = partialU Q d.scalar (u,v) := hFront.2.2
      have hEqB : partialU DB φb (u,V) = partialU (b0D uIn) (φb ∘ toUV n) (u,v) := hBack.2.2
      rw [hEq,hEqB]
      exact rows.2.2.trans (mul_le_mul_of_nonneg_left (shift (1-α)) (by positivity))
  have hNativeLeading := leading uIn (cut (by simp)) V₀ hV₀.1 Ωb rb φb hSol hPaperCenter ε
    (ecutStrict (by simp)) hut htv d.lapse d.radius d.scalar hSolQ hCenterQ
    (fun z hz => hSlopeQ _ ⟨hut.le,le_rfl,hz⟩) hNativeTrace
  have hNativeEdge (u : ℝ) (hu' : u ∈ Icc uIn t) : (u,v) ∈ RrChainC.firstStrip c Λ uIn ε :=
    MiscBGB.source_firstStrip_seam hΛ
      (mul_ne_zero (by linarith only [he_lt]) (b0Par_c_pos n hn).ne') ht hu'
  have hRadMap (u : ℝ) : r₂ (u,W) = d.radius (u,v) := by
    change d.radius (u,K (inv W)) = _
    have hInvSeam : inv W = V := hχ.leftInvOn (show V ∈ Icc V 0 from ⟨le_rfl,hVneg.le⟩)
    rw [hInvSeam,hKV]
  have lowerRadiusAtSeam (u : ℝ) (hu' : u ∈ Icc uIn t) :
      |r₂ (u,W)-|u|/2| ≤ LSize*|u|^((cEps c ε)^2+2) := by
    rw [hRadMap]
    exact (hNativeLeading (u,v) (hNativeEdge u hu')).1.trans
      (le_refl _)
  have hBij : BijOn χ (Icc V 0) (Icc W 0) :=
    ⟨hχ.mapsTo,hχ.strictMonoOn.injOn,fun _ hw => ⟨_,hχ.mapsTo_inv hw,hχ.rightInvOn hw⟩⟩
  have hRadU (u : ℝ) (hu' : u ∈ Icc uIn t) : |partialU S r₂ (u,W)+1/2| ≤ LSize*|u|^2 := by
    have hQ (s : ℝ) (hs : s ∈ Icc uIn t) : (s,v) ∈ Q :=
      ⟨hs.1,hs.2,hs.2.trans htv.le,le_rfl⟩
    have hS (s : ℝ) (hs : s ∈ Icc uIn t) : (s,W) ∈ S := ⟨hs.1,hs.2,le_rfl,hW.le⟩
    have eq := strip2G_horizontalTracePartialU (uniqueDiffOn_Icc hut) hu' hS hQ
      (hUpperSol.2.2.2.1.differentiableOn (by norm_num) _ (hS _ hu'))
      (hSolQ.2.2.2.1.differentiableOn (by norm_num) _ (hQ _ hu')) (fun s _ => hRadMap s)
    rw [eq]
    exact (hNativeLeading (u,v) (hNativeEdge u hu')).2.1
  have hGeomData := geometry ε
    ⟨hε.1,hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
    v ⟨htv,hv⟩
  have hWle : |W| ≤ |V| := (widthBackground uIn (cut (by simp)) V₀ hV₀.1 hSol hPaperCenter
    ε hε.1 (ecut (by simp)) hε1).1.2.2.2
  have hW1 : |W| ≤ 1 := hWle.trans hGeomData.2.1
  have hLowerChart : κ*|V| ≤ |W| :=
    stripChartLower hVneg hW hχzero (fun z hz => (hWithin z hz).1)
      (fun z hz => (hWithin z hz).2.1)
  have hεSimple : ε ∈ Icc (0:ℝ) 1 := ⟨hε.1.le,he_lt.le⟩
  have backgroundEnd u hu' := backgroundEndpoint uIn (cut (by simp)) V₀ hV₀.1 Ωb rb φb
    hDomain.subset (hPaperSol 2 le_rfl) hPaperCenter hCurve hSol hPosBg u hu'
  have hSlot (u : ℝ) (hu' : u ∈ Icc uIn t) {z : ℝ} (hz : z ∈ Icc W 0) :
      (u,z) ∈ S := ⟨hu'.1,hu'.2,hz⟩
  have hSlots (u : ℝ) (hu' : u ∈ Icc uIn t) {z : ℝ} (hz : z ∈ Icc V 0) :
      (u,z) ∈ DB := (hBgStrip (show (u,z) ∈ B from ⟨hu'.1,hu'.2,hz⟩)).1
  have hPowerSmall (u : ℝ) (hu' : u ∈ Icc uIn t) : |u| ≤ 1 :=
    (abs_le_abs_of_nonpos (hu'.2.trans ht.le) hu'.1).trans (hAbs.trans (hUhalf.trans (by norm_num)))
  have hQuant :=
    backgroundSlopes uIn (cut (by simp)) V₀ hV₀.1 Ωb rb φb
      (hPaperSol 2 le_rfl) hPaperCenter hSol hPosBg ε hε.1 he16
  have order (u : ℝ) (hu' : u ∈ Icc uIn t) :
      ∀ z ∈ Icc V 0, ∀ w ∈ Icc W 0,
        |bondiGammabar S r₂ (u,w)-bondiGammabar DB rb (u,z)| ≤ (M+1)*ε*|u|^(2-η) ∧
        |partialU S φ₂ (u,w)-(1-ε)*partialU DB φb (u,z)| ≤ (M+1)*ε*|u|^(1-α-η) := by
    have hRadiusSeam := lowerRadiusAtSeam u hu'
    have slope (z : ℝ) (hz : z ∈ Icc W 0) :
        0 < partialV S r₂ (u,z) ∧
        partialV S r₂ (u,z) ≤ C*(|u|^(c^2+2)+|z|^(2*(n:ℝ)-1)) ∧
        Ω₂ (u,z) ≤ C*|u|^(c^2) ∧
        |partialV S φ₂ (u,z)| ≤ C*(|u|^(c^2+1)+|z|^((n:ℝ)-1)*|u|^(-(1/2:ℝ))) ∧
        |partialU S φ₂ (u,z)| ≤ C*|u|^(-1:ℝ) := by
      have hp := hSlot u hu' hz
      obtain ⟨_,_,_,rv,_,_,_,o,fv,_,_,_,_,_,_,_,_,_,_,nu,_⟩ := hRows (u,z) hp
      exact ⟨hPosSlope _ hp,rv,o,fv,nu⟩
    have hCmp := hSeamCmp u hu'
    exact orderRun uIn (cut (by simp)) V₀ hV₀.1 Ωb rb φb hSol hPaperCenter ε
      ⟨hε.1,lt_min (((hε.2.trans_le (show εIn ≤ min ε₅ (eps1 uIn) from min_le_left _ _)).trans_le (min_le_left _ _)).trans_le (hEs _ (by simp))) hε1⟩
      u hu' hW.le hW1 S Ω₂ r₂ φ₂ hUpperSol
      (fun z hz => ⟨hSlot u hu' hz,(strip2_closureInterior hut hW).symm ▸ hSlot u hu' hz⟩)
      hRadiusSeam (hRadU u hu') slope η hη.1.le M hCmp.2.1 hCmp.2.2
  have fam (u : ℝ) (hu' : u ∈ Icc uIn t) (q : KFamily) :
      |q.value S Ω₂ r₂ φ₂ (u,0)-q.scale ε*q.value DB Ωb rb φb (u,0)| ≤
        (C+CE+2*M+2*CSlope)*ε*|u|^(-q.weight-η) ∧
      ∀ z ∈ Icc V 0, ∀ w ∈ Icc W 0,
        |q.value S Ω₂ r₂ φ₂ (u,w)-q.scale ε*q.value DB Ωb rb φb (u,z)| ≤
          (C+CE+2*M+2*CSlope)*(ε*|u|^(-q.weight-η)+ε*|W|^(1/2:ℝ)*|u|^(-20:ℝ)) := by
    have hu0 := hu'.2.trans_lt ht
    have hx := abs_pos.mpr hu0.ne
    have hx1 := hPowerSmall u hu'
    obtain ⟨_,_,_,_,_,hgam,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hJets⟩ :=
      hRows (u,0) (hSlot u hu' ⟨hW.le,le_rfl⟩)
    have g1 := (hJets 1 (by decide : (1:ℕ) ∈ Icc 1 3)).1
    have g2 := (hJets 2 (by decide : (2:ℕ) ∈ Icc 1 3)).1
    have b1 := (hJets 1 (by decide : (1:ℕ) ∈ Icc 1 3)).2.1
    have b2 := (hJets 2 (by decide : (2:ℕ) ∈ Icc 1 3)).2.1
    have f1 := (hJets 1 (by decide : (1:ℕ) ∈ Icc 1 3)).2.2.1
    have f2 := (hJets 2 (by decide : (2:ℕ) ∈ Icc 1 3)).2.2.1
    have j1 := (hJets 1 (by decide : (1:ℕ) ∈ Icc 1 3)).2.2.2
    simp only [abs_zero, Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0),zero_mul,add_zero] at g1 g2 b1 b2 f1 f2 j1
    change lapseGamma S Ω₂ r₂ (u,0) ≤ C*(|u|^(c^2)/(|u|^(c^2+2)+|(0:ℝ)|^(2*(n:ℝ)-1))) at hgam
    rw [abs_zero, Real.zero_rpow (by linarith only [hnR]), add_zero,
      ← Real.rpow_sub hx, show c^2-(c^2+2) = (-2:ℝ) by ring] at hgam
    have hgp : 0 < lapseGamma S Ω₂ r₂ (u,0) := div_pos
      (hUpperSol.2.2.2.2.2.1 _ (hSlot u hu' ⟨hW.le,le_rfl⟩)) (hPosSlope _ (hSlot u hu' ⟨hW.le,le_rfl⟩))
    have front := regionIIEpsilonPart2_endpointFields (D := S) (O := Ω₂) (r := r₂) (φ := φ₂)
      (by change |lapseGamma S Ω₂ r₂ (u,0)| ≤ _; rwa [abs_of_pos hgp])
      (by convert g1 using 3 <;> first | rfl | norm_num)
      (by convert g2 using 3 <;> first | rfl | norm_num)
      (by convert b1 using 3 <;> first | rfl | norm_num)
      (by convert b2 using 3 <;> first | rfl | norm_num)
      (by convert f1 using 3 <;> first | rfl | norm_num)
      (by convert f2 using 3 <;> first | rfl | norm_num)
      (by convert j1 using 3 <;> first | rfl | norm_num) q
    have back := backgroundEnd u ⟨hu'.1,hu0⟩ q
    have hend (hsmall : |u|^η ≤ ε) :
        |q.value S Ω₂ r₂ φ₂ (u,0)-q.scale ε*q.value DB Ωb rb φb (u,0)| ≤
          (C+CE)*ε*|u|^(-q.weight-η) := by
      have hweight : |u|^(-q.weight) ≤ ε * |u|^(-q.weight-η) := by
        calc
          _ = |u|^η*|u|^(-q.weight-η) := by rw [← Real.rpow_add hx]; congr 1; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (by positivity)
      have hscale := BdFam.scale_abs_le_one q hε.1.le he_lt.le
      have hsum := add_le_add front (by simpa only [abs_mul] using
        (mul_le_of_le_one_left (abs_nonneg (q.value DB Ωb rb φb (u,0))) hscale).trans back)
      rw [← add_mul] at hsum
      have hBound : (C+CE)*|u|^(-q.weight) ≤ (C+CE)*ε*|u|^(-q.weight-η) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hweight (add_nonneg hC0.le hCE.le)
      exact (abs_sub _ _).trans (by simpa only [abs_mul] using hsum.trans hBound)
    have bSlope (z : ℝ) (hz : z ∈ Icc V 0) :
        |partialV DB (q.value DB Ωb rb φb) (u,z)| ≤ CSlope*|u|^(-20:ℝ) :=
      ((hQuant (u,z) ⟨hu'.1,hu'.2,hz⟩).1 q).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have eSlope (z : ℝ) (hz : z ∈ Icc W 0) :
        |partialV S (q.value S Ω₂ r₂ φ₂) (u,z)| ≤ CSlope*|u|^(-20:ℝ) := by
      have hz1 := (abs_le_abs_of_nonpos hz.2 hz.1).trans hW1
      have hp := hSlot u hu' hz
      obtain ⟨_,_,_,rv,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hJets⟩ := hRows (u,z) hp
      have hrv : partialV S r₂ (u,z) ≤ 2*C := rv.trans (by
        have a := Real.rpow_le_one hx.le hx1 (show 0 ≤ c^2+2 by positivity)
        have b := Real.rpow_le_one (abs_nonneg z) hz1 (show 0 ≤ 2*(n:ℝ)-1 by linarith)
        nlinarith only [mul_le_mul_of_nonneg_left (add_le_add a b) hC0.le])
      have g1 := (hJets 1 (by decide : (1:ℕ) ∈ Icc 1 3)).1
      have g2 := (hJets 2 (by decide : (2:ℕ) ∈ Icc 1 3)).1
      have g3 := (hJets 3 (by decide : (3:ℕ) ∈ Icc 1 3)).1
      have b2 := (hJets 2 (by decide : (2:ℕ) ∈ Icc 1 3)).2.1
      have b3 := (hJets 3 (by decide : (3:ℕ) ∈ Icc 1 3)).2.1
      have f2 := (hJets 2 (by decide : (2:ℕ) ∈ Icc 1 3)).2.2.1
      have f3 := (hJets 3 (by decide : (3:ℕ) ∈ Icc 1 3)).2.2.1
      have n2 := (hJets 2 (by decide : (2:ℕ) ∈ Icc 1 3)).2.2.2
      have hb := regionIIEpsilonPart2_familySlopeFromJets (D := S) (O := Ω₂) (r := r₂) (φ := φ₂)
        hx hx1 hz1 hC0.le (hPosSlope _ hp) hrv
        (by convert g1 using 3 <;> first | rfl | norm_num)
        (by convert g2 using 3 <;> first | rfl | norm_num)
        (by convert g3 using 3 <;> first | rfl | norm_num)
        (by convert b2 using 3 <;> first | rfl | norm_num)
        (by convert b3 using 3 <;> first | rfl | norm_num)
        (by convert f2 using 3 <;> first | rfl | norm_num)
        (by convert f3 using 3 <;> first | rfl | norm_num)
        (by convert n2 using 3 <;> first | rfl | norm_num) q
      exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hWide := widthCut ε ⟨hε.1,((hε.2.trans_le (show εIn ≤ min ε₅ (eps1 uIn) from min_le_left _ _)).trans_le (min_le_left _ _)).trans_le (hEs _ (by simp))⟩
      v ⟨htv.le,hv.le⟩ W (show κ*|V| ≤ |W| from hLowerChart)
    have hThin := thinCut ε ⟨hε.1,((hε.2.trans_le (show εIn ≤ min ε₅ (eps1 uIn) from min_le_left _ _)).trans_le (min_le_left _ _)).trans_le (hEs _ (by simp))⟩
      v ⟨htv.le,hv.le⟩ |u| hx
    exact (regionIIEpsilonPart2_familyReduction hSol hUpperSol hPosBg hPosSlope
      (fun z hz => hSlots u hu' hz) (fun z hz => hSlot u hu' hz) hVneg.le hW.le hWle
      (hCFam.le.trans (le_max_left _ _)) (add_nonneg hC0.le hCE.le)
      hx hx1 hη.1.le hεSimple hWide hThin q bSlope eSlope hend).2
      M hM.le (fun _ => (hSeamCmp u hu').1 q)
  refine ⟨K,J,O,G,XL,d,hMax,hDer,hK,hChart,hMixed,hTrace,hNeg,hO,hOpos,hO0,hORay,
    D,E,hDom,hDO,hDR,hDF,hED,hEO,hER,hEF,hSourceTrace,hut,htv,hVneg,hW,hKV,hBgStrip,hCover,
    hPhys,hUpperSol,hTerm,hχ,?_,hNorm,?_,hRegφ,hRegΩ,hRegr,?_,?_,?_⟩
  · intro z hz
    have h := hWithin z hz
    exact ⟨h.1,⟨(inv_anti₀ hC0 hCFinal).trans h.2.1,h.2.2.trans hCFinal⟩⟩
  · intro b mB gEnd rVEnd ψ f g p hp
    obtain ⟨h1,h2,h3,h4⟩ := hDisp p hp
    have up {x y : ℝ} (h : x ≤ C*y) (hy : 0 ≤ y) : x ≤ CFinal*y :=
      h.trans (mul_le_mul_of_nonneg_right hCFinal hy)
    exact ⟨up h1 (by positivity),up h2 (by positivity),up h3 (by positivity),up h4 (by positivity)⟩
  · exact widenPointwise hC0 hCFinal (abs_nonneg t) hRows
  · intro diff
    have hCF : C+CE+2*M+2*CSlope ≤ CFinal := (le_max_right _ _).trans (le_max_right _ _)
    have hCO : M+1 ≤ CFinal := (le_max_left _ _).trans (le_max_right _ _)
    have lift {a k y : ℝ} (hk : k ≤ CFinal) (hy : 0 ≤ y) (h : a ≤ k*y) : a ≤ CFinal*y :=
      h.trans (mul_le_mul_of_nonneg_right hk hy)
    have nonneg (u : ℝ) (q : KFamily) :
        0 ≤ ε*|u|^(-q.weight-η)+ε*|W|^(1/2:ℝ)*|u|^(-20:ℝ) := by positivity
    constructor
    · intro u hu' z hz x
      have h := order u hu' z hz (χ z) (hχ.mapsTo hz)
      refine ⟨fun q => lift hCF (nonneg u q) ((fam u hu' q).2 z hz (χ z) (hχ.mapsTo hz)),?_,?_⟩
      · exact h.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCO hε.1.le) (by positivity))
      · exact h.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCO hε.1.le) (by positivity))
    · intro u hu' x
      have h := order u hu' 0 ⟨hVneg.le,le_rfl⟩ 0 ⟨hW.le,le_rfl⟩
      refine ⟨?_,?_,?_⟩
      · intro q
        exact ((fam u hu' q).1).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCF hε.1.le) (by positivity))
      · exact h.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCO hε.1.le) (by positivity))
      · exact h.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCO hε.1.le) (by positivity))
  · have hMargin := (regionIIEpsilonPart2_backgroundConeMargin hn hΛ hu.2 hV₀.1 hSol hCentre
        hs (fun p hp => (hExt p hp).1)).2
    have heG : ε ∈ Ioo 0 eGeo :=
      ⟨hε.1,hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
    obtain ⟨hVLow,_,hSubBg,_⟩ := geometry ε heG v ⟨htv,hv⟩
    have hSmall : CFinal*ε/2 ≤ margin := by
      have hCut : ε ≤ margin/(CFinal+1) :=
        hε.2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have h := (le_div_iff₀ (by positivity : 0 < CFinal+1)).mp hCut
      linarith only [h,hε.1,mul_nonneg hCFinPos.le hε.1.le]
    obtain ⟨hEnd,hReg,hJetsCone,hId⟩ := profileAtCone V₀ hV₀.1 Ωb rb φb hBg hSol hPaperCenter
      hPosBg (hCentre uIn ⟨le_rfl,hu.2⟩).1 (fun p hp => (hExt p hp).1)
    have hTop (z : ℝ) (hz : z ∈ Icc V 0) :
        r₂ (t,χ z) = rb (t,z) ∧ φ₂ (t,χ z) = (1-ε)*φb (t,z) := by
      have hz' : inv (χ z) = z := hχ.leftInvOn hz
      have ht' := hTerm z hz
      rw [E.radius_data z (hSubE hz), E.scalar_data z (hSubE hz),hER,hEF] at ht'
      change R (t,inv (χ z)) = _ ∧ P (t,inv (χ z)) = _
      rw [hz']
      exact ⟨ht'.1,ht'.2.2⟩
    have hCF : C+CE+2*M+2*CSlope ≤ CFinal := (le_max_right _ _).trans (le_max_right _ _)
    have hCO : M+1 ≤ CFinal := (le_max_left _ _).trans (le_max_right _ _)
    exact regionIIEpsilonPart2_incomingConeOfScalarRows (C := CFinal) (η := η) (χ := χ)
      hut.le ht hu₁.le hε.1 he_lt.le hηBound hWeight hCFinPos.le hBbg.le hSmall hW hW1
      hSol hUpperSol hPosSlope hSubBg hBij hEnd hReg hJetsCone
      (fun z hz => hMargin z ⟨hVLow.trans hz.1,hz.2⟩) (fun z hz => hId z ⟨((b0Vchart_le_iff hn₁ hu.2 hv).2 (hut.trans htv).le).trans hz.1, hz.2.trans hV₀.1.le⟩) hTop
      (fun z hz j => ((fam uIn ⟨le_rfl,hut.le⟩ (.scalar j)).2 z hz (χ z) (hχ.mapsTo hz)).trans
        (mul_le_mul_of_nonneg_right hCF
          (show 0 ≤ ε*|uIn|^(-(.scalar j : KFamily).weight-η)+ε*|W|^(1/2:ℝ)*|uIn|^(-20:ℝ) by positivity)))
      (fun u hu' z hz => by
        have h := order u hu' z hz (χ z) (hχ.mapsTo hz)
        exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCO hε.1.le) (by positivity)),
          h.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCO hε.1.le) (by positivity))⟩)

end CriticalCollapse.FrontierSEG7
