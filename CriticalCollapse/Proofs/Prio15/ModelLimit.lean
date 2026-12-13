module

public import CriticalCollapse.Proofs.Prio15.GaugeGeometry
public import CriticalCollapse.Proofs.Prio15.GaugeLapse
public import CriticalCollapse.Proofs.DoubleNull.Reparam
public import CriticalCollapse.Proofs.MiscBGA.GaugeInverse

@[expose] public section

namespace CriticalCollapse.Prio15
open Set Filter Topology B0 Elem DoubleNull

/-- Analytic helper for Graph node GT-35:
the actual inverse-coordinate model lapse has zero limit at every point
of the missing model boundary u=H(0), along the whole truncated triangle.
This includes approaches with varying outgoing coordinate and the centre
endpoint. Whole-cone positivity and the uniform source lapse bound remain
explicit helper inputs, not full manuscript predecessor hypotheses. -/
theorem gt35_modelLapse_boundary {n : ℕ} (hn : 4 ≤ n) {a b q C : ℝ}
    (ha : a < 0) (hb : 0 < b) (hq : 0 < q) {H : ℝ → ℝ} {Ω : ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ 4 H (Icc (b0VGamma n a) b))
    (hpos : ∀ V ∈ Icc (b0VGamma n a) b,
      0 < derivWithin H (Icc (b0VGamma n a) b) V)
    (hvertex : H (b0VGamma n a) = 0)
    (hΩ : ∀ p ∈ b0P n a b, |Ω p| ≤ C * |p.1| ^ q) :
    let J := Icc (b0VGamma n a) b
    let f : ℝ → ℝ := fun s => H (b0VGamma n s)
    let fi := Function.invFunOn f (Ico a 0)
    let Hi := Function.invFunOn H J
    let D0 := {p ∈ domainOfDependence (H b / 2) | p.1 < H 0}
    let Ωm : ℝ × ℝ → ℝ := fun p => Ω (fi p.1, Hi p.2) /
      (derivWithin f (Ico a 0) (fi p.1) * derivWithin H J (Hi p.2))
    ∀ v0 : ℝ, Tendsto Ωm (𝓝[D0] (H 0, v0)) (𝓝 0) := by
  intro J f fi Hi D0 Ωm v0
  obtain ⟨dH, df, ht0, -⟩ := gt35_coordinateDiffeomorphisms hn ha hb hH hpos hvertex
  change IsIncrDiffeoOn 4 H Hi J (Icc 0 (H b)) at dH
  change IsIncrDiffeoOn 4 f fi (Ico a 0) (Ico 0 (H 0)) at df
  have hmaps := gt35_centreChart_mapsTo (n := n) (a := a) (by omega) hb.le
  have hsub : b0P n a b ⊆ Ico a 0 ×ˢ J := by
    intro p hp
    exact ⟨⟨hp.1, hp.2.1⟩,
      (hmaps ⟨hp.1, hp.2.1⟩).1.trans hp.2.2.1, hp.2.2.2⟩
  have hdom : D0 = (fun p : ℝ × ℝ => (f p.1, H p.2)) '' b0P n a b :=
    (gt35_modelDomain hn ha hb hH hpos hvertex).symm
  have hc : IsNullReparam 4 f fi H Hi (Ico a 0) (Ico 0 (H 0))
      J (Icc 0 (H b)) (b0P n a b) D0 := ⟨df, dH, hsub, hdom⟩
  have hfst : Tendsto Prod.fst (𝓝[D0] (H 0, v0)) (𝓝[<] H 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_fst.tendsto (H 0, v0)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with p hp using hp.2
  have hu : Tendsto (fun p : ℝ × ℝ => fi p.1)
      (𝓝[D0] (H 0, v0)) (𝓝[<] 0) :=
    (MiscBGA.gt35_inverseEndpoint ha ht0 df).comp hfst
  have hmem : ∀ᶠ p in 𝓝[D0] (H 0, v0), (fi p.1, Hi p.2) ∈ b0P n a b := by
    filter_upwards [self_mem_nhdsWithin] with p hp using (hc.mem hp).1
  exact gt35_modelLapse_varyingV hn ha hb hq hH hpos hΩ hu hmem

end CriticalCollapse.Prio15
