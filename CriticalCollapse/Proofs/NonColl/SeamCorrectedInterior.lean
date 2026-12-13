module

public import CriticalCollapse.Proofs.EpsChainB.NegativePowerChart
public import CriticalCollapse.Proofs.RrChainB.ChartInverse

@[expose] public section

namespace CriticalCollapse.NonColl

open Set EpsChainB RrChainB
open scoped Topology

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4).
The corrected outgoing chart transports density of the interior.
Neither the initial incoming endpoint nor the top outgoing endpoint
needs to be an interior point of the physical side. -/
theorem seamC3S1_correctedImageInterior
    {a b β : ℝ} {H : ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hab : a < b) (hβ : 0 < β) (hb : b < 0)
    (hH : ContDiffOn ℝ 1 H (Icc a b))
    (hNeg : ∀ p ∈ S, p.2 < 0)
    (hMap : ∀ p ∈ S, negativePowerChart β p.2 ∈ Icc a b)
    (hDense : S ⊆ closure (interior S)) :
    let g := renormalizedV H b
    let chart := fun p : ℝ × ℝ => (p.1,g (negativePowerChart β p.2))
    chart '' S ⊆ closure (interior (chart '' S)) := by
  intro g chart
  let P := negativePowerChart β
  let K := Icc (g a) b
  let inv := Function.invFunOn g (Icc a b)
  let back := fun q : ℝ × ℝ => (q.1,negativePowerChart β⁻¹ (inv q.2))
  have hg : DoubleNull.IsIncrDiffeoOn 2 g inv (Icc a b) K :=
    rrF1ChDef_diffeomorphism hab 1 hH
  have hBack : LeftInvOn back chart S := by
    intro p hp
    refine Prod.ext (show (back (chart p)).1 = p.1 from rfl) ?_
    change negativePowerChart β⁻¹ (inv (g (P p.2))) = p.2
    rw [hg.leftInvOn (hMap p hp)]
    exact negativePowerChart_inverse hβ.ne' (hNeg p hp)
  have hRight : RightInvOn back chart (Prod.snd ⁻¹' K) := by
    intro q hq
    refine Prod.ext (show (chart (back q)).1 = q.1 from rfl) ?_
    have hqJ := hg.mapsTo_inv hq
    change g (negativePowerChart β (negativePowerChart β⁻¹ (inv q.2))) = q.2
    rw [(negativePowerChart_diffeomorphism hβ 1).rightInvOn
      (show inv q.2 ∈ Iio 0 from hqJ.2.trans_lt hb), hg.rightInvOn hq]
  have hBackCont : ContinuousOn back (Prod.snd ⁻¹' K) := by
    refine continuous_fst.continuousOn.prodMk ?_
    exact (negativePowerChart_contDiffOn β⁻¹ 1).continuousOn.comp
      (hg.contDiffOn_inv.continuousOn.comp continuous_snd.continuousOn (fun _ hq => hq))
      (fun _ hq => (hg.mapsTo_inv hq).2.trans_lt hb)
  have hChartCont : ContinuousOn chart S :=
    continuous_fst.continuousOn.prodMk (hg.contDiffOn.continuousOn.comp
      ((negativePowerChart_contDiffOn β 1).continuousOn.comp
        continuous_snd.continuousOn hNeg) hMap)
  have hOpenMap : MapsTo chart (interior S) (interior (chart '' S)) := by
    intro p hp
    have hpS := interior_subset hp
    have hpNeg := hNeg p hpS
    have hNeighbour : (fun v : ℝ => (p.1,v)) ⁻¹' interior S ∩ Iio 0 ∈ 𝓝 p.2 :=
      ((isOpen_interior.preimage (continuous_const.prodMk continuous_id)).inter
        isOpen_Iio).mem_nhds ⟨show (p.1,p.2) ∈ interior S from hp,hpNeg⟩
    obtain ⟨l,h,⟨hl,hh⟩,hN⟩ := mem_nhds_iff_exists_Ioo_subset.mp hNeighbour
    obtain ⟨x,hx⟩ := exists_between hl
    obtain ⟨y,hy⟩ := exists_between hh
    have hxSN : (p.1,x) ∈ interior S ∧ x < 0 := hN (show x ∈ Ioo l h from ⟨hx.1,hx.2.trans hh⟩)
    have hySN : (p.1,y) ∈ interior S ∧ y < 0 := hN (show y ∈ Ioo l h from ⟨hl.trans hy.1,hy.2⟩)
    have hxJ := hMap (p.1,x) (interior_subset hxSN.1)
    have hyJ := hMap (p.1,y) (interior_subset hySN.1)
    have hPJ := hMap p hpS
    have hPM : StrictMonoOn P (Iio 0) := (negativePowerChart_diffeomorphism hβ 1).strictMonoOn
    have hPInner : P p.2 ∈ Ioo a b :=
      ⟨hxJ.1.trans_lt (hPM hxSN.2 hpNeg hx.2),(hPM hpNeg hySN.2 hy.1).trans_le hyJ.2⟩
    have hpK : (chart p).2 ∈ Ioo (g a) b := by
      constructor
      · exact hg.strictMonoOn ⟨le_rfl,hab.le⟩ hPJ hPInner.1
      · have hi := hg.strictMonoOn hPJ ⟨hab.le,le_rfl⟩ hPInner.2
        simpa only [g,rrF1ChDef_normalization] using hi
    let O : Set (ℝ × ℝ) := Prod.snd ⁻¹' Ioo (g a) b
    have hO : IsOpen O := isOpen_Ioo.preimage continuous_snd
    have hContAt : ContinuousAt back (chart p) :=
      (hBackCont (chart p) (show (chart p).2 ∈ K from Ioo_subset_Icc_self hpK)).continuousAt
        (Filter.mem_of_superset (hO.mem_nhds hpK) (preimage_mono Ioo_subset_Icc_self))
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hO.mem_nhds hpK,
      hContAt (isOpen_interior.mem_nhds (show back (chart p) ∈ interior S from (hBack hpS).symm ▸ hp))] with q hq hqS
    exact ⟨back q,interior_subset hqS,hRight (Ioo_subset_Icc_self hq)⟩
  rintro q ⟨p,hp,rfl⟩
  exact ((hChartCont p hp).mono interior_subset).mem_closure (hDense hp) hOpenMap

end CriticalCollapse.NonColl
