module

public import CriticalCollapse.Proofs.Ap263.Basic

@[expose] public section
namespace CriticalCollapse.Slab266
open Set Filter Topology

/-- Graph node GT-CONT-SLAB, edge enlargement:
a closed vertical edge in a relatively open classical domain extends a
positive distance at its top, capped at the outer chart boundary. The
radius margin is halved and the C1 bound doubled. Only within-domain
continuity is used; no global regularity assumption is needed. -/
theorem gtContSlab_extendEdge {K D : Set (ℝ × ℝ)} {r F : ℝ × ℝ → ℝ}
    {t b vtop X₂ rflat C : ℝ}
    (hD : ∃ O, IsOpen O ∧ D = O ∩ K)
    (hr : ContinuousOn r D) (hF : ContinuousOn F D)
    (hgap : 0 < rflat) (hC : 0 < C) (hb : b ≤ vtop) (_htop : vtop ≤ X₂)
    (hK : ∀ v ∈ Icc b X₂, (t,v) ∈ K)
    (hline : ∀ v ∈ Icc b vtop, (t,v) ∈ D ∧ 2*rflat ≤ r (t,v) ∧ F (t,v) ≤ C) :
    ∃ e > 0, ∀ v ∈ Icc b (min (vtop+e) X₂),
      (t,v) ∈ D ∧ rflat ≤ r (t,v) ∧ F (t,v) ≤ 2*C := by
  obtain ⟨O,hO,heD⟩ := hD
  have hp := hline vtop ⟨hb,le_rfl⟩
  have hpO : (t,vtop) ∈ O := (heD ▸ hp.1).1
  have hnD : D ∈ 𝓝[K] (t,vtop) := by
    rw [heD]
    simpa only [inter_comm] using inter_mem_nhdsWithin K (hO.mem_nhds hpO)
  have hrc := (hr (t,vtop) hp.1).mono_of_mem_nhdsWithin hnD
  have hFc := (hF (t,vtop) hp.1).mono_of_mem_nhdsWithin hnD
  have hrg : {p | rflat < r p} ∈ 𝓝[K] (t,vtop) :=
    hrc (isOpen_Ioi.mem_nhds (show rflat < r (t,vtop) by linarith [hp.2.1]))
  have hFg : {p | F p < 2*C} ∈ 𝓝[K] (t,vtop) :=
    hFc (isOpen_Iio.mem_nhds (show F (t,vtop) < 2*C by linarith [hp.2.2]))
  obtain ⟨e,he,hball⟩ := Metric.mem_nhdsWithin_iff.mp (inter_mem hnD (inter_mem hrg hFg))
  refine ⟨e/2,by linarith,?_⟩
  intro v hv
  by_cases hvtop : v ≤ vtop
  · have hvL := hline v ⟨hv.1,hvtop⟩
    exact ⟨hvL.1,by linarith [hvL.2.1],by linarith [hvL.2.2]⟩
  · have hvX : v ≤ X₂ := hv.2.trans (min_le_right _ _)
    have hdist : dist (t,v) (t,vtop) < e := by
      rw [Prod.dist_eq,dist_self,Real.dist_eq,abs_of_nonneg (by linarith : 0 ≤ v-vtop)]
      exact max_lt he (by have := hv.2.trans (min_le_left _ _); linarith)
    obtain ⟨hd,hr',hF'⟩ := hball ⟨hdist,hK v ⟨hv.1,hvX⟩⟩
    exact ⟨hd,hr'.le,hF'.le⟩

end CriticalCollapse.Slab266
