module

public import CriticalCollapse.Proofs.GtCore148.HigherWords
public import CriticalCollapse.Proofs.BnChainD.MetricJetConvergence

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainD
open Set Filter Topology GGGou2 GtCt14

/-- Graph node BNC09-06: recursive uniform
jet convergence is exactly convergence of every ordered derivative
word through the stated order, on the same closed carrier. -/
theorem bnc0906_uniformJetLimit_iff_words {D : Set (ℝ × ℝ)}
    {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ} {k : ℕ} :
    UniformJetLimit k D fn f ↔
      ∀ w : List Bool, w.length ≤ k → TendstoUniformlyOn
        (fun n => wordPartial D w (fn n)) (wordPartial D w f) atTop D := by
  constructor
  · intro hl w
    induction w using List.reverseRecOn generalizing k fn f with
    | nil => intro _; exact hl.tendsto
    | append_singleton w b ih =>
      intro hw
      cases k with
      | zero => simp at hw
      | succ k =>
        have hw' : w.length ≤ k := by simpa using hw
        cases b
        · simpa only [GtCore148.gt22_word_append,wordPartial] using ih hl.2.2 hw'
        · simpa only [GtCore148.gt22_word_append,wordPartial] using ih hl.2.1 hw'
  · intro hl
    induction k generalizing fn f with
    | zero => exact hl [] (by simp)
    | succ k ih =>
      refine ⟨hl [] (by simp),ih ?_,ih ?_⟩
      · intro w hw
        simpa only [GtCore148.gt22_word_append,wordPartial] using
          hl (w++[true]) (by simpa using Nat.succ_le_succ hw)
      · intro w hw
        simpa only [GtCore148.gt22_word_append,wordPartial] using
          hl (w++[false]) (by simpa using Nat.succ_le_succ hw)

/-- Graph nodes BNC09-06 and BNC-07: actual ambient uniform jets restrict
to a uniquely differentiable closed subcarrier, with their derivative
domains changed inside the proof. -/
theorem bnc0906_uniformJetLimit_restrict {D S : Set (ℝ × ℝ)} {k : ℕ}
    (hSD : S ⊆ D) (hS : UniqueDiffOn ℝ S) (hD : UniqueDiffOn ℝ D)
    {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hfn : ∀ n, ContDiffOn ℝ k (fn n) D) (hf : ContDiffOn ℝ k f D)
    (hl : UniformJetLimit k D fn f) : UniformJetLimit k S fn f := by
  apply bnc0906_uniformJetLimit_iff_words.mpr
  intro w hw
  have hkw : (w.length : WithTop ℕ∞) ≤ k := by exact_mod_cast hw
  have he (n : ℕ) := GtCore148.gt22_words_subset hSD hS hD w ((hfn n).of_le hkw)
  have he0 := GtCore148.gt22_words_subset hSD hS hD w (hf.of_le hkw)
  have hh := (bnc0906_uniformJetLimit_iff_words.mp hl w hw).mono hSD
  exact (hh.congr (Eventually.of_forall (fun n p hp => (he n hp).symm))).congr_right (fun p hp => (he0 hp).symm)

/-- Graph node BNC09-06: convergence on
the entire union of the left part and quadrant, using actual
within-union derivatives. The overlap and every closed endpoint
are included; no estimate is assumed on the union itself. -/
theorem bnc0906_uniformJetLimit_union {S T : Set (ℝ × ℝ)} {k : ℕ}
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hfn : ∀ n, ContDiffOn ℝ k (fn n) (S ∪ T)) (hf : ContDiffOn ℝ k f (S ∪ T))
    (hleft : UniformJetLimit k S fn f) (hright : UniformJetLimit k T fn f) :
    UniformJetLimit k (S ∪ T) fn f := by
  have hU : UniqueDiffOn ℝ (S ∪ T) := by
    intro p hp
    exact hp.elim (fun hp => (hS p hp).mono subset_union_left)
      (fun hp => (hT p hp).mono subset_union_right)
  apply bnc0906_uniformJetLimit_iff_words.mpr
  intro w hw
  have hkw : (w.length : WithTop ℕ∞) ≤ k := by exact_mod_cast hw
  have transfer {Q : Set (ℝ × ℝ)} (hQ : UniqueDiffOn ℝ Q) (hQU : Q ⊆ S ∪ T)
      (hl : UniformJetLimit k Q fn f) :
      TendstoUniformlyOn (fun n => wordPartial (S ∪ T) w (fn n))
        (wordPartial (S ∪ T) w f) atTop Q := by
    have he (n : ℕ) := GtCore148.gt22_words_subset hQU hQ hU w ((hfn n).of_le hkw)
    have he0 := GtCore148.gt22_words_subset hQU hQ hU w (hf.of_le hkw)
    exact ((bnc0906_uniformJetLimit_iff_words.mp hl w hw).congr
      (Eventually.of_forall (fun n p hp => he n hp))).congr_right (fun p hp => he0 hp)
  have hl := transfer hS subset_union_left hleft
  have hr := transfer hT subset_union_right hright
  rw [Metric.tendstoUniformlyOn_iff] at hl hr ⊢
  intro ε hε
  filter_upwards [hl ε hε,hr ε hε] with n hn hn' p hp
  exact hp.elim (hn p) (hn' p)

end CriticalCollapse.BnChainD
