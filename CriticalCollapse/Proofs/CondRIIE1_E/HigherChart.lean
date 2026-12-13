module

public import CriticalCollapse.Proofs.CondRIIE1_E.PrescribedStrip

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter MeasureTheory Geom NCData Elem EpsChainB Gcc258 LocRi191 B0 B0x287
  RrChainC RrChainD DoubleNull GammaCe Prio12 Rrx294 Ri211 RrChainB GarfEight
open FrontierSIDES FrontierW74 BondiConv2 Gt36
open scoped Topology

set_option autoImplicit false

namespace FirstStrip

noncomputable def splitStripEstimates : FirstStrip.TwoCases (chooseStripCharts.obligation) := by
  refine ⟨?_, ?_, ?_⟩
  case refine_3 =>
    intro leftCase rightCase
    intro_strip_case
    have hB2Rows := hB2 eta hEta uIn ⟨huCommon,hu.2⟩
      V0 hV0 Ωb rb φb hBg hBgCenter eps
      ⟨hε.1,hε.2.trans_le (min_le_min_right _ (min_le_right _ _))⟩
      Ω r φ hSolU hCentre hData source z hz hDom hDomEps hΩ hr hφ hH hMap
    have hSeamRows := hSeam uIn huCH V0 hV0 Ωb rb φb hBg hBgCenter eps hεCH
      Ω r φ hSolU hCentre hData source z hz hDom hDomEps hΩ hr hφ hH hMap
    obtain ⟨hC23,hClosed,hOpen,hCancellation⟩ := hB2Rows
    obtain ⟨hR₂,hP₂,hPu₂,hLu₁,hRu₁,hRu₂,hLu₂,_,_,hJumpH,hCompare,hAtSeam⟩ := hSeamRows
    obtain ⟨hDense,hGeoRight,hGeoLeft,hGeoDeg⟩ := riiE1E_sideGeometry hΛ hε.1 hut htX ha0 ha1
    apply joinStripRows
    · clear * - leftCase rightCase F T Fhat S t z c Λ eps uIn a b m d H
        seam Vend left right leftOpen rightOpen logHat logPower rHat φHat R scalar g'
        c23 closedRows openRows hR₂ hP₂ hPu₂ hLu₁ hRu₁ hRu₂ hLu₂ hC23 hClosed hOpen
        hCancellation hJumpH hCompare hAtSeam hC₂le hC₂ hGeoLeft hGeoRight hGeoDeg
        hH hMap ha1 ht hX htX hz
      generalize_strip_case leftCase after rightCase
    · generalize_strip_case rightCase after rightCase

theorem higherChartEstimates : splitStripEstimates.first := by
  intro_strip_case
  have hInj : InjOn Fhat T := by
    have hseamLt : seam < Vend := by
      change firstStripPowerV c eps t < firstStripPowerV c eps X
      rw [riiE1E_powerLabel ha1 ht,riiE1E_powerLabel ha1 hX]
      exact (negativePowerChart_diffeomorphism (sub_pos.mpr ha1) 1).strictMonoOn ht hX htX
    have hχ := (rrF1ChDef_diffeomorphism (hz.trans hseamLt) 1 hH).strictMonoOn.injOn
    intro p hp q hq heq
    have hfst : (Fhat p).1 = (Fhat q).1 := congrArg Prod.fst heq
    exact Prod.ext hfst (hχ (hMap hp) (hMap hq) (congrArg Prod.snd heq))
  have hReadSide {E : Set (ℝ × ℝ)} (hE : E ⊆ S) {q : ℝ × ℝ} (hq : q ∈ T)
      (hp : Fhat q ∈ (Fhat ∘ F) '' E) : q ∈ F '' E := by
    obtain ⟨p,hp,heq⟩ := hp
    have hpT : F p ∈ T := mem_image_of_mem _ (hE hp)
    exact hInj hpT hq heq ▸ mem_image_of_mem F hp
  have hImage (E : Set (ℝ × ℝ)) : Fhat '' (F '' E) = (Fhat ∘ F) '' E := image_image _ _ _
  have hDOpenL : Fhat '' (F '' (S ∩ Prod.snd ⁻¹' Iio t)) = leftOpen := hImage _
  have hDOpenR : Fhat '' (F '' (S ∩ Prod.snd ⁻¹' Ioi t)) = rightOpen := hImage _
  refine ⟨?_,?_,?_,?_,hJumpH,?_⟩
  · intro q hq
    refine ⟨?_,?_,?_,?_,?_⟩
    · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hC23 q hq
      exact ⟨riiE1E_scale h₁ hC₂le (by positivity),riiE1E_scale h₂ hC₂le (by positivity),
        riiE1E_scale h₃ hC₂le (by positivity),riiE1E_scale h₄ hC₂le (by positivity),
        riiE1E_scale h₅ hC₂le (by positivity),riiE1E_scale h₆ hC₂le (by positivity),
        riiE1E_scale h₇ hC₂le (by positivity)⟩
    · intro hp
      by_cases hs : vCurveEps c Λ eps uIn < t
      · have hEq := hGeoLeft hs
        have hq' := hReadSide inter_subset_left hq hp
        have h := hClosed false q (hEq.symm ▸ hq')
        have hSide : Fhat '' (F '' closure (S ∩ Prod.snd ⁻¹' Iio t)) = left := by
          rw [hEq]
          exact hImage _
        rw [← hSide]
        exact ⟨riiE1E_scale h.1 hC₂le (by positivity),riiE1E_scale h.2.1 hC₂le (by positivity),
          riiE1E_scale h.2.2.1 hC₂le (by positivity)⟩
      · have hSmall : left.Subsingleton := (hGeoDeg (le_of_not_gt hs)).2.image _
        have hleft : left = {Fhat q} := hSmall.eq_singleton_of_mem hp
        simp only [closedRows,hleft,riiE1E_partialV_singleton,mul_zero,abs_zero]
        exact ⟨by positivity,by positivity,by positivity⟩
    · intro hp
      have hq' := hReadSide inter_subset_left hq hp
      have h := hClosed true q (hGeoRight.symm ▸ hq')
      have hSide : Fhat '' (F '' closure (S ∩ Prod.snd ⁻¹' Ioi t)) = right := by
        rw [hGeoRight]
        exact hImage _
      rw [← hSide]
      exact ⟨riiE1E_scale h.1 hC₂le (by positivity),riiE1E_scale h.2.1 hC₂le (by positivity),
        riiE1E_scale h.2.2.1 hC₂le (by positivity)⟩
    · intro hp
      have h := hOpen false q (hReadSide inter_subset_left hq hp)
      rw [← hDOpenL]
      exact ⟨riiE1E_scale h.2.2.2.2.2.2.2.1 hC₂le (by positivity),
        riiE1E_scale h.2.2.2.2.2.2.2.2.1 hC₂le (by positivity)⟩
    · intro hp
      have h := hOpen true q (hReadSide inter_subset_left hq hp)
      rw [← hDOpenR]
      exact ⟨riiE1E_scale h.2.2.2.2.2.2.2.1 hC₂le (by positivity),
        riiE1E_scale h.2.2.2.2.2.2.2.2.1 hC₂le (by positivity)⟩
  · intro f hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals assumption
  · intro side hs q hq hp
    simp only [mem_insert_iff,mem_singleton_iff] at hs
    rcases hs with rfl|rfl
    · have h := hCompare (S ∩ Prod.snd ⁻¹' Iio t) (mem_insert _ _) q
        (hReadSide inter_subset_left hq hp)
      rw [← hDOpenL]
      exact h
    · have h := hCompare (S ∩ Prod.snd ⁻¹' Ioi t) (mem_insert_of_mem _ (mem_singleton _)) q
        (hReadSide inter_subset_left hq hp)
      rw [← hDOpenR]
      exact h
  · intro q hq
    have h := hCancellation q hq
    have hExp : (g' q)^3 = Real.exp (-3*H q.2) := by
      change (Real.exp (-H q.2))^3 = _
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hExp]
    exact h
  · intro q hq hqSeam
    obtain ⟨p,hp,rfl⟩ := hq
    have hpSeam : p.2 = t := by
      have hv : p.2 < 0 := hp.2.trans_lt hX
      refine (negativePowerChart_diffeomorphism (sub_pos.mpr ha1) 1).strictMonoOn.injOn hv ht ?_
      exact hqSeam.trans (riiE1E_powerLabel ha1 ht)
    obtain ⟨hlL,hrL,hlR,hrR,hlP,hrP,hlM,hrM,hLC,hRC,hJL,hJR,hJP,_⟩ :=
      hAtSeam p ⟨hp,hpSeam⟩
    have hEmpty (hs : ¬ vCurveEps c Λ eps uIn < t) :=
      (hGeoDeg (le_of_not_gt hs)).1
    have tL := riiE1E_traceFromClosures (F := Fhat ∘ F)
      (f := fun side => (partialV side)^[2] logHat) hp hpSeam hGeoRight hGeoLeft hEmpty
      hlL hrL (fun h => (hLC h).1) (fun h => (hRC h).1)
    have tR := riiE1E_traceFromClosures (F := Fhat ∘ F)
      (f := fun side => (partialV side)^[3] rHat) hp hpSeam hGeoRight hGeoLeft hEmpty
      hlR hrR (fun h => (hLC h).2.1) (fun h => (hRC h).2.1)
    have tP := riiE1E_traceFromClosures (F := Fhat ∘ F)
      (f := fun side => fun q => Real.sqrt (rHat q) * ((partialV side)^[3] φHat) q) hp hpSeam hGeoRight hGeoLeft hEmpty
      hlP hrP (fun h => (hLC h).2.2.1) (fun h => (hRC h).2.2.1)
    have tM := riiE1E_traceFromClosures (F := Fhat ∘ F)
      (f := fun side => partialU side ((partialV side)^[2] logHat)) hp hpSeam hGeoRight hGeoLeft hEmpty
      hlM hrM (fun h => (hLC h).2.2.2) (fun h => (hRC h).2.2.2)
    refine ⟨⟨tL.1,tL.2.1⟩,⟨tR.1,tR.2.1⟩,⟨tP.1,tP.2.1⟩,⟨tM.1,tM.2.1⟩,?_⟩
    intro hs
    let δ := (2*m*|seam|^(2*m-1))^2*(eps*(2-eps)*|Λ|/2)
    have hHAt : H (F p).2 = H seam := congrArg H hqSeam
    change _ = -Real.exp (-H (F p).2)^2*δ at hJL
    change _ = -Real.exp (-H (F p).2)^3*δ*partialV T R (F p) at hJR
    change _ = -Real.exp (-H (F p).2)^3*δ*Real.sqrt (R (F p))*partialV T scalar (F p) at hJP
    rw [hHAt] at hJL hJR hJP
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [left,right,Function.comp_apply,Function.iterate_succ_apply',Function.iterate_zero_apply] using
        (tL.2.2 hs).trans hJL
    · simpa only [left,right,Function.comp_apply,Function.iterate_succ_apply',Function.iterate_zero_apply] using
        (tR.2.2 hs).trans hJR
    · have h := (tP.2.2 hs).trans hJP
      rw [← mul_sub] at h
      simpa only [left,right,Function.comp_apply,Function.iterate_succ_apply',Function.iterate_zero_apply] using h
    · have h := sub_eq_zero.mp ((tM.2.2 hs).trans (sub_self _))
      simpa only [left,right,Function.comp_apply,Function.iterate_succ_apply',Function.iterate_zero_apply] using h

end FirstStrip
end CriticalCollapse.Cond
