module

public import CriticalCollapse.Proofs.RiiOwnerC.FrozenBridge
public import CriticalCollapse.Proofs.RiiOwnerC.DenseSolution

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set Filter Topology B0

/-- Analytic helper for #extension-to-C0-minus (arXiv v1 L.1880): local
one-sided closed-rectangle regularity and interior regularity give regularity
on the entire Region II union cone, including the initial u edge. -/
theorem reg41_regularOn_union {n : ℕ} (hn : 4 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {k : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (toUV n '' B0.regionII n Λ uIn))
    (hrect : ∀ uEnd : ℝ, uEnd < 0 → ∀ V1 ∈ Ioo (b0VC n Λ uEnd) 0,
      ContDiffOn ℝ k f (Icc uIn uEnd ×ˢ Icc V1 0)) :
    ContDiffOn ℝ k f (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn) := by
  intro p hp
  rcases hp with hp | hp
  · apply (hf p hp).mono_of_mem_nhdsWithin
    have hv := (reg41_region_iff (by omega) hΛ).1 hp
    have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.2 < 0 :=
      continuousAt_snd.eventually_lt continuousAt_const hv.2.2.2
    filter_upwards [self_mem_nhdsWithin, hnear.filter_mono nhdsWithin_le_nhds] with q hq hqv
    rcases hq with hq | hq
    · exact hq
    · exact False.elim ((ne_of_lt hqv) hq.2.2)
  · let b := p.1 / 2
    have hpb : p.1 < b := by dsimp [b]; linarith [hp.2.1]
    have hb : b < 0 := by dsimp [b]; linarith [hp.2.1]
    have hc : b0VC n Λ b < 0 := b0Vchart_neg (B0.b0vC_neg n hΛ hb)
    obtain ⟨a, hca, ha⟩ := exists_between hc
    have hpQ : p ∈ Icc uIn b ×ˢ Icc a 0 :=
      ⟨⟨hp.1, hpb.le⟩, by rw [hp.2.2]; exact ⟨ha.le, le_rfl⟩⟩
    apply (hrect b hb a ⟨hca, ha⟩ p hpQ).mono_of_mem_nhdsWithin
    have hnearU : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.1 < b :=
      continuousAt_fst.eventually_lt continuousAt_const hpb
    have hnearV : ∀ᶠ q : ℝ × ℝ in 𝓝 p, a < q.2 :=
      continuousAt_const.eventually_lt continuousAt_snd (by simpa only [hp.2.2] using ha)
    filter_upwards [self_mem_nhdsWithin, hnearU.filter_mono nhdsWithin_le_nhds,
      hnearV.filter_mono nhdsWithin_le_nhds] with q hq hqu hqv
    have hbound : uIn ≤ q.1 ∧ q.2 ≤ 0 := by
      rcases hq with hq | hq
      · have hqr := (reg41_region_iff (by omega) hΛ).1 hq
        exact ⟨hqr.1, hqr.2.2.2.le⟩
      · exact ⟨hq.1, hq.2.2.le⟩
    exact ⟨⟨hbound.1, hqu.le⟩, hqv.le, hbound.2⟩

/-- Analytic helper for #extension-to-C0-minus (arXiv v1 L.1880): the
closed one-sided domain has unique derivatives. At the cone the witnessing
rectangle has positive width in both coordinates, including at u=uIn. -/
theorem reg41_uniqueDiffOn_union {n : ℕ} (hn : 4 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    (hR : UniqueDiffOn ℝ (toUV n '' B0.regionII n Λ uIn)) :
    UniqueDiffOn ℝ (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn) := by
  intro p hp
  rcases hp with hp | hp
  · exact (hR p hp).mono subset_union_left
  · let b := p.1 / 2
    have hpb : p.1 < b := by dsimp [b]; linarith [hp.2.1]
    have hb : b < 0 := by dsimp [b]; linarith [hp.2.1]
    have hc : b0VC n Λ b < 0 := b0Vchart_neg (B0.b0vC_neg n hΛ hb)
    obtain ⟨a, hca, ha⟩ := exists_between hc
    have hQ : UniqueDiffOn ℝ (Icc uIn b ×ˢ Icc a 0) :=
      (uniqueDiffOn_Icc (hp.1.trans_lt hpb)).prod (uniqueDiffOn_Icc ha)
    have hpQ : p ∈ Icc uIn b ×ˢ Icc a 0 :=
      ⟨⟨hp.1, hpb.le⟩, by rw [hp.2.2]; exact ⟨ha.le, le_rfl⟩⟩
    apply (hQ p hpQ).mono
    intro q hq
    rcases lt_or_eq_of_le hq.2.2 with hneg | hz
    · exact Or.inl (product_subset_regionII (by omega) hΛ hb ⟨hca, ha⟩ ⟨hq.1, hq.2.1, hneg⟩)
    · exact Or.inr ⟨hq.1.1, hq.1.2.trans_lt hb, hz⟩

/-- Analytic helper for #extension-to-C0-minus (arXiv v1 L.1880): the
source Region II domain is dense in its union with the cone, including
the initial u edge. The excluded vertex is never added. -/
theorem reg41_union_subset_closure {n : ℕ} (hn : 4 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0) :
    toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn ⊆
      closure (toUV n '' B0.regionII n Λ uIn) := by
  intro p hp
  rcases hp with hp | hp
  · exact subset_closure hp
  · have heP : p = (p.1, 0) := Prod.ext rfl hp.2.2
    rw [heP]
    have hVC : b0VC n Λ p.1 < 0 := b0Vchart_neg (B0.b0vC_neg n hΛ hp.2.1)
    have ht : Tendsto (fun V : ℝ => (p.1, V)) (𝓝[<] 0) (𝓝 (p.1, 0)) :=
      tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
    apply mem_closure_of_tendsto ht
    filter_upwards [(eventually_gt_nhds hVC).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with V hV hV0
    exact (reg41_region_iff (by omega) hΛ).2 ⟨hp.1, hp.2.1, hV.le, hV0⟩

/-- Analytic assembly for #extension-to-C0-minus (arXiv v1 L.1880;
BRANCH-ZERO Q0/Q1' and S3): the landed regularity construction gives
an actual C3/C4/C3 solution on the entire closed one-sided domain.
All five equations, positive lapse, and field agreement are conclusions. -/
theorem extensionToC0Minus_of_reg41Inputs {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn : ℝ} (hΛ : Λ < 0) {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : Reg41Inputs n Λ uIn Ω2 r φ) :
    ∃ Ω2' r' φ' : ℝ × ℝ → ℝ,
      EqOn Ω2' Ω2 (toUV n '' B0.regionII n Λ uIn) ∧
      EqOn r' r (toUV n '' B0.regionII n Λ uIn) ∧
      EqOn φ' φ (toUV n '' B0.regionII n Λ uIn) ∧
      IsDoubleNullSolution 3 Λ
        (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn) Ω2' r' φ' := by
  obtain ⟨Ω2', r', φ', hΩe, hre, hφe, _, _, _, hΩp, hrect⟩ := b0Reg41 hn hΛ h
  have hs := GarfProv.solution_congr hΩe hre hφe (h.smoothSolution 3 (by norm_num))
  have hΩ := reg41_regularOn_union hn hΛ hs.2.2.1
    (fun u hu V hV => (hrect u hu V hV).2.2.2)
  have hr := reg41_regularOn_union hn hΛ hs.2.2.2.1
    (fun u hu V hV => (hrect u hu V hV).2.2.1)
  have hφ := reg41_regularOn_union hn hΛ hs.2.2.2.2.1
    (fun u hu V hV => (hrect u hu V hV).1)
  refine ⟨Ω2', r', φ', hΩe, hre, hφe, solution_of_dense_extension subset_union_left
    (reg41_union_subset_closure hn hΛ) hs (reg41_uniqueDiffOn_union hn hΛ hs.2.1) hΩ hr hφ ?_⟩
  intro p hp
  rcases hp with hp | hp
  · exact hs.2.2.2.2.2.1 p hp
  · exact hΩp p hp

end CriticalCollapse.RiiOwnerC
