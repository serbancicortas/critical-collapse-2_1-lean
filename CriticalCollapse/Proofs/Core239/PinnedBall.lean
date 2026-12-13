module

public import CriticalCollapse.Proofs.Core239.BallLimit

@[expose] public section
namespace CriticalCollapse.Core239
open Set Filter Topology YClass

/-- The source pinned ball G of CTX-VC,,
written in the translated coordinate x=v-u₁. The old interval is [0,η]
and the new one [0,δ]; the C² and top Holder bounds are separate. -/
def pinnedBall (β η δ K R : ℝ) (F : ℝ → ℝ) : Set (ℝ → ℝ) :=
  {G | MemC2Holder β δ G ∧ EqOn G F (Icc 0 η) ∧ ckNorm 2 δ G ≤ K ∧
    holderSemi β δ (iteratedDerivWithin 2 G (Icc 0 δ)) ≤ R}

/-- Graph node CTX-VC, closedness: the
pinned ball embeds into the source trace ball with radius K+R. -/
theorem pinnedBall_subset_traceBall {β η δ K R : ℝ} {F : ℝ → ℝ} (hη : 0 ≤ η) :
    pinnedBall β η δ K R F ⊆ traceBall β δ (K + R) (F 0) := by
  intro G hG
  exact ⟨hG.1, hG.2.1 ⟨le_rfl, hη⟩, add_le_add hG.2.2.1 hG.2.2.2⟩

/-- Graph node CTX-VC, closedness: C² jet
limits preserve pinning and each of the two source bounds. -/
theorem pinnedBall_limit {β η δ K R : ℝ} {F f : ℝ → ℝ} {fs : ℕ → ℝ → ℝ}
    (hηδ : η ≤ δ) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hfs : ∀ n, fs n ∈ pinnedBall β η δ K R F)
    (hf : ContDiffOn ℝ 2 f (Icc 0 δ))
    (hl : ∀ j, j ≤ 2 → ∀ x, x ∈ Icc 0 δ →
      Tendsto (fun n => iteratedDerivWithin j (fs n) (Icc 0 δ) x) atTop
        (𝓝 (iteratedDerivWithin j f (Icc 0 δ) x))) :
    f ∈ pinnedBall β η δ K R F := by
  have hb : ∀ j, j ≤ 2 → ∀ x, x ∈ Icc 0 δ →
      |iteratedDerivWithin j f (Icc 0 δ) x| ≤ K := by
    intro j hj x hx
    exact le_of_tendsto (hl j hj x hx).abs (Eventually.of_forall fun n =>
      (abs_le_ckNorm (hfs n).1.1 hj hx).trans (hfs n).2.2.1)
  have hquot : ∀ q ∈ holderSet β δ (iteratedDerivWithin 2 f (Icc 0 δ)), q ≤ R := by
    rintro q ⟨x, hx, y, hy, hxy, rfl⟩
    apply le_of_tendsto (((hl 2 le_rfl x hx).sub (hl 2 le_rfl y hy)).abs.div_const _)
      (Eventually.of_forall ?_)
    intro n
    exact (le_csSup (hfs n).1.2 ⟨x, hx, y, hy, hxy, rfl⟩).trans (hfs n).2.2.2
  refine ⟨⟨hf, ⟨R, hquot⟩⟩, ?_, ckNorm_le hK hb, Real.sSup_le hquot hR⟩
  intro x hx
  have hxδ : x ∈ Icc 0 δ := ⟨hx.1, hx.2.trans hηδ⟩
  have ht := hl 0 (by omega) x hxδ
  simp only [iteratedDerivWithin_zero] at ht
  exact tendsto_nhds_unique ht (by
    have he : (fun n => fs n x) = fun _ => F x := funext fun n => (hfs n).2.1 hx
    rw [he]
    exact tendsto_const_nhds)

/-- Graph node CTX-VC, compactness/closedness:
the actual pinned ball is sequentially compact in C², hence also in
the source C¹,β norm by sourceNorm_tendsto. -/
theorem pinnedBall_compact {β η δ K R : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hη : 0 ≤ η) (hηδ : η ≤ δ)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hK : 0 ≤ K) (hR : 0 ≤ R)
    {fs : ℕ → ℝ → ℝ} (hfs : ∀ n, fs n ∈ pinnedBall β η δ K R F) :
    ∃ (σ : ℕ → ℕ) (f : ℝ → ℝ), StrictMono σ ∧ f ∈ pinnedBall β η δ K R F ∧
      ∀ j, j ≤ 2 → TendstoUniformlyOn
        (fun n => iteratedDerivWithin j (fs (σ n)) (Icc 0 δ))
        (iteratedDerivWithin j f (Icc 0 δ)) atTop (Icc 0 δ) := by
  obtain ⟨σ, f, hσ, hf, hl⟩ := traceBall_compact hδ hδ1 hβ hβ1 (add_nonneg hK hR)
    (fun n => pinnedBall_subset_traceBall hη (hfs n))
  exact ⟨σ, f, hσ, pinnedBall_limit hηδ hK hR (fun n => hfs (σ n)) hf.1.1
    (fun j hj x hx => (hl j hj).tendsto_at hx), hl⟩

end CriticalCollapse.Core239
