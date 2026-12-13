module

public import CriticalCollapse.Proofs.GtCore148.Swap
public import CriticalCollapse.Proofs.GtCore148.HigherPatch

@[expose] public section
namespace CriticalCollapse.Gt22Fp166
open Set GtCore148 GGGou2

/-- Graph node GT-22#higher-order-induction (GENERAL-THEORY L.740):
exchanging the null coordinates exchanges every classical derivative word,
through its available within-domain regularity order. -/
theorem gt22_word_swap {D : Set (ℝ × ℝ)}
    (hD : UniqueDiffOn ℝ D) (hT : UniqueDiffOn ℝ (Prod.swap ⁻¹' D))
    (w : List Bool) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ w.length f D) :
    ∀ p ∈ Prod.swap ⁻¹' D,
      wordPartial (Prod.swap ⁻¹' D) w (fun q => f q.swap) p =
        wordPartial D (w.map Bool.not) f p.swap := by
  induction w with
  | nil => intro _ _; rfl
  | cons d w ih =>
    have hf' : ContDiffOn ℝ w.length f D := hf.of_le (by norm_cast; simp)
    have he := ih hf'
    have hc : ContDiffOn ℝ 1 (wordPartial D (w.map Bool.not) f) D :=
      Gt10Ck.contDiffOn_wordPartial hD _ 1 (by simpa [Nat.add_comm] using hf)
    intro p hp
    cases d
    · change partialV (Prod.swap ⁻¹' D)
        (wordPartial (Prod.swap ⁻¹' D) w (fun q => f q.swap)) p =
        partialU D (wordPartial D (w.map Bool.not) f) p.swap
      rw [Calc.partialV_congr he hp]
      exact (gt10_swap_partials hT (hc.differentiableOn one_ne_zero) hp).2
    · change partialU (Prod.swap ⁻¹' D)
        (wordPartial (Prod.swap ⁻¹' D) w (fun q => f q.swap)) p =
        partialV D (wordPartial D (w.map Bool.not) f) p.swap
      rw [Calc.partialU_congr he hp]
      exact (gt10_swap_partials hT (hc.differentiableOn one_ne_zero) hp).1

/-- Graph node GT-22#higher-order-induction (GENERAL-THEORY L.740):
the pure incoming iterate after coordinate exchange is the original outgoing
iterate. This includes the top continuous jet. -/
theorem gt22_pure_swap {D : Set (ℝ × ℝ)}
    (hD : UniqueDiffOn ℝ D) (hT : UniqueDiffOn ℝ (Prod.swap ⁻¹' D))
    (n : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D)
    {p : ℝ × ℝ} (hp : p ∈ Prod.swap ⁻¹' D) :
    ((partialU (Prod.swap ⁻¹' D))^[n] (fun q => f q.swap)) p =
      ((partialV D)^[n] f) p.swap := by
  have he := gt22_word_swap hD hT (List.replicate n true) (by simpa using hf) p hp
  simpa only [List.map_replicate,Bool.not_true,gt22_word_replicate,Loc4b.pd,
    ite_true,Bool.false_eq_true,ite_false] using he

end CriticalCollapse.Gt22Fp166
