module

public import CriticalCollapse.Proofs.BpChainA.BackgroundRegion
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
namespace CriticalCollapse.BpChainA
open Set Filter Topology

/-- Graph node BP-BG, region step:
monotonicity of the source s makes P a past set inside its source strip. -/
theorem bg_region_past {u0 v0 eps5 : ℝ} {s : ℝ → ℝ}
    (hs : MonotoneOn s (Ico u0 0)) (hs0 : ∀ u ∈ Ico u0 0, 0 ≤ s u)
    {p q : ℝ × ℝ} (hp : p ∈ backgroundRegion u0 v0 eps5 s)
    (hq : q ∈ Ico u0 0 ×ˢ Icc 0 v0) (hqp : q.1 ≤ p.1 ∧ q.2 ≤ p.2) :
    q ∈ backgroundRegion u0 v0 eps5 s := by
  refine ⟨hq.1, hq.2, ?_⟩
  exact (mul_le_mul (Real.sqrt_le_sqrt hqp.2) (hs hq.1 hp.1 hqp.1)
    (hs0 _ hq.1) (Real.sqrt_nonneg _)).trans hp.2.2

/-- Graph node BP-BG, source bootstrap path:
the path (u0+t(u-u0),tv) remains in P for 0<=t<=1. -/
theorem bg_region_path {u0 v0 eps5 : ℝ} {s : ℝ → ℝ}
    (hs : MonotoneOn s (Ico u0 0)) (hs0 : ∀ u ∈ Ico u0 0, 0 ≤ s u)
    {p : ℝ × ℝ} (hp : p ∈ backgroundRegion u0 v0 eps5 s)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    (u0 + t * (p.1 - u0), t * p.2) ∈ backgroundRegion u0 v0 eps5 s := by
  have hup : 0 ≤ p.1 - u0 := sub_nonneg.mpr hp.1.1
  have huq : u0 + t * (p.1 - u0) ≤ p.1 := by nlinarith [ht.2]
  have hvq : t * p.2 ≤ p.2 := by nlinarith [hp.2.1.1, ht.2]
  apply bg_region_past hs hs0 hp
  · exact ⟨⟨by nlinarith [mul_nonneg ht.1 hup], huq.trans_lt hp.1.2⟩,
      mul_nonneg ht.1 hp.2.1.1, hvq.trans hp.2.1.2⟩
  · exact ⟨huq, hvq⟩

/-- Graph node BP-BG, continuity argument:
two continuous bootstrap ratios, initially bounded by 100, remain bounded
by 100 when every bounded prefix improves its endpoint to 1 and 2.
The improved bounds then hold on the full path. This analysis helper still
requires the actual source ratios and their estimates to be instantiated. -/
theorem bg_bootstrap_path {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (h0 : f 0 ≤ 100 ∧ g 0 ≤ 100)
    (himprove : ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ z ∈ Icc 0 t, f z ≤ 100 ∧ g z ≤ 100) → f t ≤ 1 ∧ g t ≤ 2) :
    ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ 1 ∧ g t ≤ 2 := by
  let S := {t : ℝ | f t ≤ 100 ∧ g t ≤ 100}
  have hclosed : IsClosed (S ∩ Icc 0 1) := by
    have hfc := hf.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (100 : ℝ)))
    have hgc := hg.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (100 : ℝ)))
    convert hfc.inter hgc using 1
    ext t
    simp only [S, mem_inter_iff, mem_preimage, mem_Iic, mem_ofPred_eq]
    tauto
  have hall : Icc (0 : ℝ) 1 ⊆ S := by
    apply hclosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset h0
    intro t ht hprefix
    have hi := himprove t ⟨ht.1, ht.2.le⟩ (fun z hz => hprefix hz)
    have hfn : ∀ᶠ z in 𝓝[Icc (0 : ℝ) 1] t, f z < 100 :=
      (hf t ⟨ht.1, ht.2.le⟩).eventually (Iio_mem_nhds (by linarith [hi.1]))
    have hgn : ∀ᶠ z in 𝓝[Icc (0 : ℝ) 1] t, g z < 100 :=
      (hg t ⟨ht.1, ht.2.le⟩).eventually (Iio_mem_nhds (by linarith [hi.2]))
    have hI : Icc (0 : ℝ) 1 ∈ 𝓝[>] t :=
      mem_of_superset (Ioo_mem_nhdsGT ht.2) (fun z hz => ⟨ht.1.trans hz.1.le, hz.2.le⟩)
    have hfilter : 𝓝[>] t ≤ 𝓝[Icc (0 : ℝ) 1] t :=
      le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hI)
    filter_upwards [hfn.filter_mono hfilter, hgn.filter_mono hfilter] with z hz hz'
    exact ⟨hz.le, hz'.le⟩
  intro t ht
  exact himprove t ht (fun z hz => hall ⟨hz.1, hz.2.trans ht.2⟩)

end CriticalCollapse.BpChainA
