module

public import CriticalCollapse.Proofs.RrChainC.StripEnergyRectangle
public import CriticalCollapse.Proofs.GammaCe.GammaFormula

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory Rrx294 DoubleNull GammaCe

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.6): the weighted A2
energy identity on every closed source subrectangle, with the incoming
tangential datum zero. Within-domain Schwarz symmetry is derived at
all closed edges, and both mixed source products are retained. -/
theorem strip2B_transversalEnergyIdentity_closed {uIn uEnd VEnd a : ℝ}
    {ψ G : ℝ × ℝ → ℝ} (huIn : uIn < uEnd) (huEnd : uEnd < 0)
    (hVEnd : VEnd < 0) (hψ : ContDiffOn ℝ 2 ψ (strip2 uIn uEnd VEnd))
    (hG : ContinuousOn G (strip2 uIn uEnd VEnd))
    (hzero : ∀ s ∈ Icc uIn uEnd, ψ (s,VEnd) = 0)
    (hode : ∀ p ∈ strip2 uIn uEnd VEnd,
      partialU (strip2 uIn uEnd VEnd) (partialV (strip2 uIn uEnd VEnd) ψ) p =
        partialV (strip2 uIn uEnd VEnd) ψ p/(2*|p.1|) + G p) :
    ∀ p ∈ strip2 uIn uEnd VEnd,
      (∫ s in p.1..uEnd, |s|^a * partialU (strip2 uIn uEnd VEnd) ψ (s,p.2)^2) =
      ∫ s in p.1..uEnd, ∫ t in VEnd..p.2,
        (|s|^(a-1)*partialU (strip2 uIn uEnd VEnd) ψ (s,t)*
          partialV (strip2 uIn uEnd VEnd) ψ (s,t) +
        2*|s|^a*partialU (strip2 uIn uEnd VEnd) ψ (s,t)*G (s,t)) := by
  let D := strip2 uIn uEnd VEnd
  have hD : UniqueDiffOn ℝ D := strip2_uniqueDiffOn huIn hVEnd
  have hcl : closure (interior D) = D := by
    dsimp [D]
    rw [strip2_eq_prod,interior_prod_eq,closure_prod_eq,
      closure_interior_Icc huIn.ne,closure_interior_Icc hVEnd.ne]
  have hu : ContDiffOn ℝ 1 (partialU D ψ) D := contDiffOn_partialU hψ hD
  have hv : ContDiffOn ℝ 1 (partialV D ψ) D := contDiffOn_partialV hψ hD
  intro p hp
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hp.2.1] at hs
  have hsI : s ∈ Icc uIn uEnd := ⟨hp.1.trans hs.1,hs.2⟩
  have hsU : 0 < |s| := abs_pos.mpr (hs.2.trans_lt huEnd).ne
  have hmap : ∀ t ∈ Icc VEnd 0, (s,t) ∈ D :=
    fun t ht => ⟨hsI.1,hsI.2,ht.1,ht.2⟩
  have huc : ContinuousOn (fun t => partialU D ψ (s,t)) (Icc VEnd p.2) :=
    hu.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => hmap t ⟨ht.1,ht.2.trans hp.2.2.2⟩)
  have hvc : ContinuousOn (fun t => partialV D ψ (s,t)) (Icc VEnd p.2) :=
    hv.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => hmap t ⟨ht.1,ht.2.trans hp.2.2.2⟩)
  have hgc : ContinuousOn (fun t => G (s,t)) (Icc VEnd p.2) :=
    hG.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => hmap t ⟨ht.1,ht.2.trans hp.2.2.2⟩)
  have hder : ∀ t ∈ Ioo VEnd p.2,
      HasDerivAt (fun t => |s|^a * partialU D ψ (s,t)^2)
        (|s|^(a-1)*partialU D ψ (s,t)*partialV D ψ (s,t) +
          2*|s|^a*partialU D ψ (s,t)*G (s,t)) t := by
    intro t ht
    have htI : t ∈ Icc VEnd 0 := ⟨ht.1.le,ht.2.le.trans hp.2.2.2⟩
    have hq := hmap t htI
    have hcomm := partialU_partialV_comm hψ hD hq (by rwa [hcl])
    have hd := trace_hasDerivWithinAt hmap
      ((hu (s,t) hq).differentiableWithinAt (by norm_num))
    rw [← hcomm,hode (s,t) hq] at hd
    have h := ((hd.hasDerivAt (Icc_mem_nhds ht.1 (ht.2.trans_le hp.2.2.2))).pow 2).const_mul (|s|^a)
    convert h using 1
    rw [Real.rpow_sub hsU,Real.rpow_one]
    ring
  have hcont : ContinuousOn (fun t =>
      |s|^(a-1)*partialU D ψ (s,t)*partialV D ψ (s,t) +
      2*|s|^a*partialU D ψ (s,t)*G (s,t)) (Icc VEnd p.2) :=
    ((huc.const_mul _).mul hvc).add ((huc.const_mul _).mul hgc)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.2.2.1
    ((huc.pow 2).const_mul (|s|^a)) hder
    (hcont.intervalIntegrable_of_Icc hp.2.2.1)
  have hz : partialU D ψ (s,VEnd) = 0 :=
    RiiEps.horizontal_zero_partial (D := D) (f := ψ) huIn
      (fun u hu => ⟨hu.1,hu.2,le_rfl,hVEnd.le⟩) hzero hsI
  simpa only [Pi.pow_apply,hz,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] using hftc.symm

end CriticalCollapse.RrChainC
