module

public import CriticalCollapse.Proofs.BnChainA.DataRestriction
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology Bnc04b

/-- Graph nodes BNC09-Rp-LOC#uniform-bounds and #limit-c3,
restriction of the actual marched sequence.
The starting index is retained, the base is clipped to a positive
width and actual cone convergence holds on the common smaller interval.
Only the tail needs classical regularity. -/
theorem bnc09RpLoc_approximants_restrict {Λ c H η : ℝ}
    (hη : 0 < η) (hηH : η ≤ H) {n₀ : ℕ}
    {X : ℕ → ℝ × ℝ → ℝ × ℝ × ℝ} {S : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hs : ∀ n ≥ n₀, IsDoubleNullSolution 3 Λ (bncQuadrant c H)
      (fun p => Real.exp (X n p).2.1) (fun p => (X n p).1) (fun p => (X n p).2.2))
    (hb : ∀ n ≥ n₀, ∃ ρ, 0 < ρ ∧ ρ ≤ H ∧
      EqOn (X n) S (Icc (c-H) c ×ˢ Icc c (c+ρ)))
    {rC ωC φC : ℝ → ℝ}
    (cr : ContDiffOn ℝ 4 rC (Icc 0 H)) (cw : ContDiffOn ℝ 3 ωC (Icc 0 H))
    (cp : ContDiffOn ℝ 3 φC (Icc 0 H))
    (hl : Tendsto (fun n => YClass.ckNorm 3 H ((fun y => (X n (c,c+y)).2.2)-φC)+
      YClass.ckNorm 4 H ((fun y => (X n (c,c+y)).1)-rC)+
      YClass.ckNorm 3 H ((fun y => (X n (c,c+y)).2.1)-ωC)) atTop (𝓝 0)) :
    (∀ n ≥ n₀, IsDoubleNullSolution 3 Λ (bncQuadrant c η)
      (fun p => Real.exp (X n p).2.1) (fun p => (X n p).1) (fun p => (X n p).2.2)) ∧
    (∀ n ≥ n₀, ∃ ρ, 0 < ρ ∧ ρ ≤ η ∧
      EqOn (X n) S (Icc (c-η) c ×ˢ Icc c (c+ρ))) ∧
    Tendsto (fun n => YClass.ckNorm 3 η ((fun y => (X n (c,c+y)).2.2)-φC)+
      YClass.ckNorm 4 η ((fun y => (X n (c,c+y)).1)-rC)+
      YClass.ckNorm 3 η ((fun y => (X n (c,c+y)).2.1)-ωC)) atTop (𝓝 0) := by
  have hH : 0 < H := hη.trans_le hηH
  have sub : bncQuadrant c η ⊆ bncQuadrant c H := by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1],hp.1.2⟩,⟨hp.2.1,by linarith [hp.2.2]⟩⟩
  have hu : UniqueDiffOn ℝ (bncQuadrant c η) :=
    (uniqueDiffOn_Icc (by linarith : c-η<c)).prod (uniqueDiffOn_Icc (by linarith : c<c+η))
  refine ⟨fun n hn => Model2.isDoubleNullSolution_mono (hs n hn) sub hu,?_,?_⟩
  · intro n hn
    obtain ⟨ρ,hρ,hρH,he⟩ := hb n hn
    refine ⟨min ρ η,lt_min hρ hη,min_le_right _ _,?_⟩
    intro p hp
    exact he ⟨⟨by linarith [hp.1.1],hp.1.2⟩,
      ⟨hp.2.1,by linarith [hp.2.2,min_le_left ρ η]⟩⟩
  · apply squeeze_zero' (Eventually.of_forall (fun n => add_nonneg
      (add_nonneg YClass.ckNorm_nonneg YClass.ckNorm_nonneg) YClass.ckNorm_nonneg)) ?_ hl
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have sol := hs n hn
    have hm : MapsTo (fun y => (c,c+y)) (Icc 0 H) (bncQuadrant c H) := by
      intro y hy
      exact ⟨⟨by linarith,le_rfl⟩,by linarith [hy.1],by linarith [hy.2]⟩
    have rr : ContDiffOn ℝ 4 (fun y => (X n (c,c+y)).1) (Icc 0 H) :=
      sol.2.2.2.1.comp (by fun_prop) hm
    have ff : ContDiffOn ℝ 3 (fun y => (X n (c,c+y)).2.2) (Icc 0 H) :=
      sol.2.2.2.2.1.comp (by fun_prop) hm
    have ww : ContDiffOn ℝ 3 (fun y => (X n (c,c+y)).2.1) (Icc 0 H) := by
      have hh := sol.2.2.1.log (fun p _ => (Real.exp_pos (X n p).2.1).ne')
      have he : (fun p => Real.log (Real.exp (X n p).2.1))=(fun p => (X n p).2.1) :=
        funext (fun _ => Real.log_exp _)
      rw [he] at hh
      exact hh.comp (by fun_prop) hm
    exact add_le_add (add_le_add
      (bnc09RpLoc_ckNorm_restrict hη hηH (ff.sub cp))
      (bnc09RpLoc_ckNorm_restrict hη hηH (rr.sub cr)))
      (bnc09RpLoc_ckNorm_restrict hη hηH (ww.sub cw))

end CriticalCollapse.BnChainA
