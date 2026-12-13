module

public import CriticalCollapse.Proofs.BnChainA.JetAlgebra
public import CriticalCollapse.Proofs.BnChainA.NeighborhoodJets
public import CriticalCollapse.Proofs.GGGou2.FormalRelations
public import CriticalCollapse.Proofs.Loc4Thm171.Compactness

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology GtCt14 Loc4b Loc4Thm171 GGGou2

/-- Graph node BNC09-Rp-LOC#limit-c3, order-preserving frozen
derivative bookkeeping. -/
theorem bnc09RpLoc_word_append {D : Set (ℝ × ℝ)} (w v : List Bool)
    (f : ℝ × ℝ → ℝ) :
    wordPartial D (w++v) f = wordPartial D w (wordPartial D v f) := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp only [List.cons_append,wordPartial,ih]

/-- Graph node BNC09-Rp-LOC#limit-c3, every ordered word in the
extracted jet converges uniformly. -/
theorem bnc09RpLoc_word_limit {D : Set (ℝ × ℝ)} (w : List Bool)
    {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hl : UniformJetLimit w.length D fn f) :
    TendstoUniformlyOn (fun n => wordPartial D w (fn n)) (wordPartial D w f) atTop D := by
  induction w using List.reverseRecOn generalizing fn f with
  | nil => exact hl
  | append_singleton w b ih =>
    have hd : UniformJetLimit w.length D (fun n => pd D b (fn n)) (pd D b f) :=
      (show UniformJetLimit (w.length+1) D fn f from by simpa using hl).pd b
    have hh := ih hd
    cases b <;> simpa [bnc09RpLoc_word_append,wordPartial,pd] using hh

/-- Graph node BNC09-Rp-LOC#limit-c3, converting wordwise Cauchy
control to the full recursive derivative carrier. -/
theorem bnc09RpLoc_cauchy_of_words {D : Set (ℝ × ℝ)} {k : ℕ}
    {fn : ℕ → ℝ × ℝ → ℝ}
    (h : ∀ w : List Bool, w.length ≤ k →
      UniformCauchySeqOn (fun n => wordPartial D w (fn n)) atTop D) :
    UniformJetCauchy k D fn := by
  induction k generalizing fn with
  | zero => exact h [] (by simp)
  | succ k ih =>
    refine ⟨h [] (by simp),?_,?_⟩
    · apply ih
      intro w hw
      simpa [bnc09RpLoc_word_append,wordPartial] using
        h (w++[true]) (by simpa using Nat.succ_le_succ hw)
    · apply ih
      intro w hw
      simpa [bnc09RpLoc_word_append,wordPartial] using
        h (w++[false]) (by simpa using Nat.succ_le_succ hw)

/-- Graph node BNC09-Rp-LOC#limit-c3, general top-order derivative
identification on the same closed convex carrier.
Only Cauchy control at the new order supplements the lower jet limit. -/
theorem bnc09RpLoc_top_words_upgrade {D : Set (ℝ × ℝ)}
    (hv : Convex ℝ D) (hu : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    {k : ℕ} {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hfn : ∀ n, ContDiffOn ℝ (k+1 : ℕ) (fn n) D)
    (hl : UniformJetLimit k D fn f)
    (ht : ∀ w : List Bool, w.length=k+1 →
      UniformCauchySeqOn (fun n => wordPartial D w (fn n)) atTop D) :
    ContDiffOn ℝ (k+1 : ℕ) f D ∧ UniformJetLimit (k+1) D fn f := by
  have hall (w : List Bool) (hw : w.length ≤ k+1) :
      UniformCauchySeqOn (fun n => wordPartial D w (fn n)) atTop D := by
    by_cases he : w.length=k+1
    · exact ht w he
    · exact (bnc09RpLoc_word_limit w
        (uniformJetLimit_mono (by omega : w.length ≤ k) hl)).uniformCauchySeqOn
  obtain ⟨g,hg,hgl⟩ := exists_contDiffOn_uniformJetLimit hv hu hcl (k+1) fn hfn
    (bnc09RpLoc_cauchy_of_words hall)
  have he : EqOn g f D := by
    intro p hp
    exact tendsto_nhds_unique (hgl.tendsto.tendsto_at hp) (hl.tendsto.tendsto_at hp)
  exact ⟨hg.congr he.symm,hgl.congr he⟩

/-- Graph node BNC09-Rp-LOC#limit-c3, metric mixed jets
: the wave equation supplies every mixed top
derivative from the convergent forcing. Only the two pure top transports
remain as Cauchy inputs; no mixed top derivative is assumed. -/
theorem bnc09RpLoc_wave_top_upgrade {D : Set (ℝ × ℝ)}
    (hv : Convex ℝ D) (hu : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    {k : ℕ} (hk : 1 ≤ k) {fn Hn : ℕ → ℝ × ℝ → ℝ} {f H : ℝ × ℝ → ℝ}
    (hfn : ∀ n, ContDiffOn ℝ (k+1 : ℕ) (fn n) D)
    (heq : ∀ n, EqOn (partialU D (partialV D (fn n))) (Hn n) D)
    (hl : UniformJetLimit k D fn f) (hH : UniformJetLimit (k-1) D Hn H)
    (hU : UniformCauchySeqOn (fun n => (partialU D)^[k+1] (fn n)) atTop D)
    (hV : UniformCauchySeqOn (fun n => (partialV D)^[k+1] (fn n)) atTop D) :
    ContDiffOn ℝ (k+1 : ℕ) f D ∧ UniformJetLimit (k+1) D fn f := by
  have cong {an bn : ℕ → ℝ × ℝ → ℝ}
      (ha : UniformCauchySeqOn an atTop D) (he : ∀ n, EqOn (an n) (bn n) D) :
      UniformCauchySeqOn bn atTop D := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro δ hδ
    obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp ha δ hδ
    refine ⟨N,?_⟩
    intro m hm n hn p hp
    rw [← he m hp,← he n hp]
    exact hN m hm n hn p hp
  apply bnc09RpLoc_top_words_upgrade hv hu hcl hfn hl
  intro w hw
  have counts := word_counts w
  have canon (n : ℕ) := wordPartial_eq_canonical hu hcl w (hfn n) hw.le
  by_cases h0 : w.count true=0
  · have hvc : w.count false=k+1 := by omega
    exact cong hV (fun n p hp => by simpa only [h0,hvc,Function.iterate_zero_apply] using (canon n hp).symm)
  by_cases h1 : w.count false=0
  · have huc : w.count true=k+1 := by omega
    exact cong hU (fun n p hp => by simpa only [h1,huc,Function.iterate_zero_apply] using (canon n hp).symm)
  let v := List.replicate (w.count true-1) true ++ List.replicate (w.count false-1) false
  have hlen : v.length ≤ k-1 := by simp only [v,List.length_append,List.length_replicate]; omega
  have hcU : (v++[true,false]).count true=w.count true := by simp [v,List.count_replicate]; omega
  have hcV : (v++[true,false]).count false=w.count false := by simp [v,List.count_replicate]; omega
  have hlen' : (v++[true,false]).length ≤ k+1 := by simp only [List.length_append,List.length_cons,List.length_nil]; omega
  have hlv := bnc09RpLoc_word_limit v (uniformJetLimit_mono hlen hH)
  apply cong hlv.uniformCauchySeqOn
  intro n p hp
  have he : wordPartial D (v++[true,false]) (fn n) p=wordPartial D v (Hn n) p := by
    rw [bnc09RpLoc_word_append]
    exact bnc09RpLoc_words_congr (heq n) v hp
  have hc := wordPartial_eq_canonical hu hcl (v++[true,false]) (hfn n) hlen' hp
  rw [hcU,hcV] at hc
  exact he.symm.trans (hc.trans (canon n hp).symm)

end CriticalCollapse.BnChainA
