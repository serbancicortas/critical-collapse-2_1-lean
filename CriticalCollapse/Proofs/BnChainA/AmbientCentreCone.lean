module

public import CriticalCollapse.Proofs.BnChainA.SourceConeCentreAssembly

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology B0 Elem DoubleNull Geom BnChainB NCData Rrx294

/-- BNASM-C0: the Region-I portion of the
initial cone of the continued polygon has a positive old-V lower bound.
Its centre endpoint and incoming segment lie in the polygon by the
uniform fixed-cone curve margin. The radius wave equation applies in
the polygon chart, so no comparison with a separately built Region-I
solution is required. -/
theorem bnasmC0_regionI_from_polygon {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∀ uIn : ℝ, -1 ≤ uIn → uIn < 0 →
    ∃ cap > 0, ∃ cI > 0,
    ∀ ε ∈ Ioo 0 cap, uIn < uEps ε →
    ∀ vStar ∈ Ioo (uEps ε) 0, ∀ B ≥ 0,
    let a := uEps ε
    let H := bnc01CommonCoordinate n vStar
    let K := kM uIn a (H B)
    let D := bndRetainedOldV n uIn a B
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 3 Λ K Ω r φ →
    (∀ p ∈ K, 0 ≤ r p) →
    (∀ v ∈ Icc uIn a, partialV K r (v,v) = 1/2) →
    ∀ V < 0, (uIn,GammaCe.inverseOutgoingChart n V) ∈
      regionIEps uIn a (b0c n) Λ ε →
      cI ≤ partialV D (paperChartField H r) (uIn,V) := by
  intro uIn hu1 hu0
  obtain ⟨Klo,hKlo,margin⟩ := bnasmC0_regionI_native_margin hn hΛ
  obtain ⟨cI,hcI,factor⟩ := bnasmC0_regionI_source_coefficient hn hΛ uIn hu1 hu0
  let b := -(Klo*|uIn|^(3:ℝ))
  have hb : b < 0 := neg_neg_of_pos
    (mul_pos hKlo (Real.rpow_pos_of_pos (abs_pos.mpr hu0.ne) _))
  have ht : ∀ᶠ ε : ℝ in 𝓝[>] 0, b < uEps ε :=
    (bn01_tendsto_zero.mono_right nhdsWithin_le_nhds).eventually
      (eventually_gt_nhds hb)
  obtain ⟨cap,hcap,hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
  refine ⟨min cap (1/16),lt_min hcap (by norm_num),cI,hcI,?_⟩
  intro ε hε htime vStar hvStar B hB a H K D Ω r φ hs hNonneg hCentre V hVneg hRI
  let T := Icc (b0VGamma n uIn) B
  have hn1 : 1 ≤ n := by omega
  have hε16 := hε.2.le.trans (min_le_right cap (1/16))
  have hc := b0c_sq_eq n hn
  let v := GammaCe.inverseOutgoingChart n V
  have hvb : v ≤ b := hRI.2.2.2.trans (margin uIn hu1 hu0 _ ε hc hε.1.le hε16).1
  have hva : v < a := hvb.trans_lt (hsmall ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩)
  have hvneg := hvb.trans_lt hb
  have hvIn : uIn ≤ v := hRI.2.2.1
  have hBack : b0Vchart n v = V := by
    change b0Vchart n (GammaCe.inverseOutgoingChart n V) = V
    rw [GammaCe.inverseOutgoingChart_eq_b0vOfV,b0Vchart_b0vOfV hn1 hVneg]
  have hH : H V = v := by
    rw [← hBack]
    exact bnc01_common_centre hn1 hvStar.2 (hva.le.trans hvStar.1.le)
  have hMono : StrictMono H := (bnc01_common_smooth hn1 hvStar.2).2.1
  have hvB : v ≤ H B := by rw [← hH]; exact hMono.monotone (hVneg.le.trans hB)
  have hSeg (s : ℝ) (ht : s ∈ Icc uIn v) : (s,v) ∈ K :=
    ⟨ht.1,ht.2.trans hva.le,ht.2,hvB⟩
  have hLower := Ri211.bndPos_segment hs hΛ.le hvIn hSeg (fun s ht => hNonneg _ (hSeg s ht))
  rw [hCentre v ⟨hvIn,hva.le⟩] at hLower
  have hLo : b0VGamma n uIn ≤ V := by
    rw [← hBack]
    exact (b0Vchart_le_iff hn1 hu0 hvneg).2 hvIn
  have hVT : V ∈ T := ⟨hLo,hVneg.le.trans hB⟩
  have hVmem : (uIn,V) ∈ D := ⟨le_rfl,htime.le,hVT.1,hVT.2⟩
  obtain ⟨he,hChart⟩ := bndO1_source_chart hn1 htime hvStar.1.le hvStar.2 hB
  have hChart' := hChart
  rw [← he] at hChart'
  have hOld := bn05_paper_representation hChart' hs
  rw [he] at hOld
  have hCov := (partials_r_of_reparam (k := 3) hChart (by norm_num)
    hOld.2.1 (hOld.2.2.2.1.of_le (by norm_num)) (fun _ _ => rfl) hVmem).2
  let G := Function.invFunOn H T
  change partialV K r (uIn,H V) =
    derivWithin G (Icc uIn (H B)) (H V) *
      partialV D (paperChartField H r) (uIn,V) at hCov
  rw [hH] at hCov
  have hJ : derivWithin H T V = GammaCe.outgoingJacobian n V := by
    have hAround : H =ᶠ[𝓝 V] GammaCe.inverseOutgoingChart n := by
      have hLT : v < vStar := hva.trans hvStar.1
      have hCont := (GammaCe.inverseOutgoingChart_hasDerivAt n V).continuousAt
      filter_upwards [gt_mem_nhds hVneg,hCont.eventually (gt_mem_nhds hLT)] with W hW hWs
      simp only [H,bnc01CommonCoordinate,ite_eq_left hW]
      exact bnc01_coordinate_eq_identity hvStar.2 (bnc01_power_chart hn1).1
        (bnc01_power_chart hn1).2 hWs.le
    exact ((GammaCe.inverseOutgoingChart_hasDerivAt n V).congr_of_eventuallyEq
      hAround).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc ((b0Vchart_neg hu0).trans_le hB) V hVT)
  have hRecip := hChart.hg.derivWithin_inv_mul (by norm_num : 1 ≤ 4) hVT
  change derivWithin G (Icc uIn (H B)) (H V) * derivWithin H T V = 1 at hRecip
  rw [hH,hJ] at hRecip
  have hEq : partialV D (paperChartField H r) (uIn,V) =
      GammaCe.outgoingJacobian n V * partialV K r (uIn,v) := by
    rw [hCov,← mul_assoc,mul_comm (GammaCe.outgoingJacobian n V),hRecip,one_mul]
  have hFactor := factor (b0c n) ε v hc hε.1.le hε16 hRI
  rw [hBack] at hFactor
  rw [hEq]
  refine hFactor.trans ?_
  calc
    GammaCe.outgoingJacobian n V/4 = GammaCe.outgoingJacobian n V*(1/4) := by ring
    _ ≤ GammaCe.outgoingJacobian n V*partialV K r (uIn,v) :=
      mul_le_mul_of_nonneg_left ((by norm_num : (1/4:ℝ) ≤ 1/2).trans hLower)
        (GammaCe.outgoingJacobian_pos hn1 hVneg).le

end CriticalCollapse.BnChainA
