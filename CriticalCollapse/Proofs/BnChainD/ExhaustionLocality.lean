module

public import CriticalCollapse.Proofs.BnChainD.PolygonExhaustion
public import CriticalCollapse.Proofs.BnChainD.Extension

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology Bnc181

/-- Graph node BNC-05#extension:
the Euclidean interior of the closed polygon lies in K0-minus.
Consequently K0-minus has unique within-domain derivatives, even on
its retained initial and centre edges. -/
theorem bnc05_open_polygon_uniqueDiff {a u X : ℝ} (hu : a < u) (hX : u < X) :
    interior (bnc04Domain a u X) ⊆ bnc05OpenPolygon a u X ∧
      UniqueDiffOn ℝ (bnc05OpenPolygon a u X) := by
  have hint : interior (bnc04Domain a u X) ⊆ bnc05OpenPolygon a u X := by
    intro p hp
    have hpK := interior_subset hp
    have hf : p ∈ interior (Prod.fst ⁻¹' Iic u) :=
      interior_mono (fun q hq => hq.2.1) hp
    have hg : p ∈ interior (Prod.snd ⁻¹' Iic X) :=
      interior_mono (fun q hq => hq.2.2.2) hp
    have hfu := IsOpenMap.interior_preimage_subset_preimage_interior isOpenMap_fst hf
    have hgX := IsOpenMap.interior_preimage_subset_preimage_interior isOpenMap_snd hg
    rw [interior_Iic] at hfu hgX
    exact ⟨hpK.1,hfu,hpK.2.2.1,hgX⟩
  refine ⟨hint,uniqueDiffOn_convex (bnc05_polygon_dense hu hX).1 ?_⟩
  exact (Cext206.bn17_interior_nonempty hu hX).mono
    (isOpen_interior.subset_interior_iff.mpr hint)

/-- Graph node BNC-05#compactness:
classical Ck limits reconstructed on the compact exhaustion give a
single classical Ck function on all of K0-minus. The neighborhoods are
relative to K0-minus, so this includes points on Gamma and the initial
edge rather than only interior points. -/
theorem bnc05_exhaustion_contDiffOn {a u X : ℝ} (hu : a < u) (hX : u < X)
    {k : WithTop ℕ∞} {f : ℝ × ℝ → ℝ}
    (hf : ∀ m, ContDiffOn ℝ k f (bnc05Exhaustion a u X m)) :
    ContDiffOn ℝ k f (bnc05OpenPolygon a u X) := by
  apply contDiffOn_of_locally_contDiffOn
  intro p hp
  let q : ℝ × ℝ := ((p.1+u)/2,(p.2+X)/2)
  have hq : q ∈ bnc05OpenPolygon a u X := by
    change a ≤ (p.1+u)/2 ∧ (p.1+u)/2 < u ∧
      (p.1+u)/2 ≤ (p.2+X)/2 ∧ (p.2+X)/2 < X
    rcases hp with ⟨h1,h2,h3,h4⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  obtain ⟨m,hm⟩ := eventually_atTop.mp ((bnc05_exhaustion hu hX).2.2.2
    {q} isCompact_singleton (singleton_subset_iff.mpr hq))
  have hqm := hm m le_rfl (mem_singleton q)
  let U : Set (ℝ × ℝ) :=
    {z | z.1 < u-(u-a)/((m:ℝ)+2)} ∩ {z | z.2 < X-(u-a)/((m:ℝ)+2)}
  refine ⟨U,(isOpen_lt continuous_fst continuous_const).inter
    (isOpen_lt continuous_snd continuous_const),?_,(hf m).mono ?_⟩
  · change p.1 < u-(u-a)/((m:ℝ)+2) ∧ p.2 < X-(u-a)/((m:ℝ)+2)
    have h1 : p.1 < q.1 := by dsimp [q]; linarith [hp.2.1]
    have h2 : p.2 < q.2 := by dsimp [q]; linarith [hp.2.2.2]
    exact ⟨h1.trans_le hqm.2.1,h2.trans_le hqm.2.2.2⟩
  · rintro z ⟨hz,hzU⟩
    exact ⟨hz.1,hzU.1.le,hz.2.2.1,hzU.2.le⟩

/-- Graph node BNC-05#extension:
uniform continuity of the source Frechet jets extends each actual
compactness-limit field to the concrete closed polygon. The resulting
C2 function agrees on the whole retained polygon, including its edges. -/
theorem bnc05_polygon_classical_extension {a u X : ℝ} (hu : a < u) (hX : u < X)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (bnc05OpenPolygon a u X))
    (huf : UniformContinuousOn f (bnc05OpenPolygon a u X))
    (hjets : ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
      UniformContinuousOn (iteratedFDerivWithin ℝ j f (bnc05OpenPolygon a u X))
        (bnc05OpenPolygon a u X)) :
    ∃ g : ℝ × ℝ → ℝ, EqOn g f (bnc05OpenPolygon a u X) ∧
      ContDiffOn ℝ 2 g (bnc04Domain a u X) :=
  bnc05_classical_extension (Cext206.bn17_convex _ _ _)
    (Cext206.bn17_interior_nonempty hu hX)
    (bnc05_open_polygon_uniqueDiff hu hX).1 hf huf hjets

end CriticalCollapse.BnChainD
