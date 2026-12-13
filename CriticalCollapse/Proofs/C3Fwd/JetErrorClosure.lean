module

public import CriticalCollapse.Proofs.C3Fwd.WordJetErrors
public import CriticalCollapse.Proofs.C3Fwd.CompactJointBounds

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set GtCt14 GtCore148 GGGou2 Loc4b

/-- Graph node P53G-CONV, finite-order restriction of an error bound
(P52-GAPS L260–266): a classical ordered-jet distance controls all its
lower orders with the same coefficient. -/
theorem p53gConv_jet_order_le {D : Set (ℝ × ℝ)} {m n : ℕ}
    {f g : ℝ × ℝ → ℝ} {C : ℝ} (hmn : m ≤ n) (h : JetDist n D f g C) :
    JetDist m D f g C := by
  induction n with
  | zero =>
    have hm : m=0 := by omega
    subst m
    exact h
  | succ n ih =>
    by_cases hm : m ≤ n
    · exact ih hm h.lower
    have he : m=n+1 := by omega
    subst m
    exact h

/-- Graph node P53G-CONV, compact reference jets
(P52-GAPS L270): a fixed classical reference field has one finite bound
for all ordered within-domain partials on a compact carrier. This bound
is allowed to depend on that reference field. -/
theorem p53gConv_reference_jet_bound {D : Set (ℝ × ℝ)}
    (hcomp : IsCompact D) (hD : UniqueDiffOn ℝ D) (n : ℕ)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D) :
    ∃ C : ℝ, 1 ≤ C ∧ JetDist n D f (fun _ => 0) C := by
  induction n generalizing f with
  | zero =>
    obtain ⟨C,hC⟩ := hcomp.exists_bound_of_continuousOn hf.continuousOn
    refine ⟨max 1 C,le_max_left _ _,?_⟩
    intro p hp
    simpa only [sub_zero,Real.norm_eq_abs] using (hC p hp).trans (le_max_right 1 C)
  | succ n ih =>
    obtain ⟨B,hB,hb⟩ := ih (hf.of_le (by norm_cast; omega))
    obtain ⟨U,hU,hu⟩ := ih (pd_contDiffOn hD hf true)
    obtain ⟨V,hV,hv⟩ := ih (pd_contDiffOn hD hf false)
    refine ⟨max B (max U V),hB.trans (le_max_left _ _),?_⟩
    rw [jetDist_zero_succ]
    exact ⟨fun p hp => (show |f p| ≤ B from by simpa only [sub_zero] using hb.zero p hp).trans (le_max_left _ _),
      hu.mono ((le_max_left _ _).trans (le_max_right _ _)),
      hv.mono ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- Graph node P53G-CONV, closure of the next error order
(P52-GAPS L261–266): lower errors, all next mixed errors, and the two
next pure errors exhaust the actual ordered derivative errors. The
conclusion is the existing classical jet-distance norm, without a new
result carrier. -/
theorem p53gConv_next_jet_error {D : Set (ℝ × ℝ)}
    (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    {n : ℕ} {f g : ℝ × ℝ → ℝ} {B : ℝ}
    (hf : ContDiffOn ℝ (n+1:ℕ) f D) (hg : ContDiffOn ℝ (n+1:ℕ) g D)
    (hlo : JetDist n D f g B)
    (hm : ∀ w : List Bool, w.length ≤ n+1 → 0 < w.count true → 0 < w.count false →
      ∀ p ∈ D, |wordPartial D w f p-wordPartial D w g p| ≤ B)
    (hpure : ∀ p ∈ D,
      |((partialU D)^[n+1] f) p-((partialU D)^[n+1] g) p| ≤ B ∧
      |((partialV D)^[n+1] f) p-((partialV D)^[n+1] g) p| ≤ B) :
    JetDist (n+1) D f g B := by
  apply jetDist_of_sub hD hf hg
  apply gt22_jetDist_of_words (n+1)
  intro w hw p hp
  rw [p53gConv_word_sub hD w (hf.of_le (by exact_mod_cast hw))
    (hg.of_le (by exact_mod_cast hw)) hp]
  dsimp only
  by_cases hlen : w.length ≤ n
  · exact p53gConv_word_error_of_jetDist hD
      (hf.of_le (by norm_cast; omega)) (hg.of_le (by norm_cast; omega)) hlo w hlen hp
  have hc := word_counts w
  by_cases hu : 0 < w.count true
  · by_cases hv : 0 < w.count false
    · exact hm w hw hu hv p hp
    have hv0 : w.count false=0 := by omega
    have huN : w.count true=n+1 := by omega
    rw [wordPartial_eq_canonical hD hcl w hf hw hp,
      wordPartial_eq_canonical hD hcl w hg hw hp,hv0,huN,Function.iterate_zero_apply]
    exact (hpure p hp).1
  · have hu0 : w.count true=0 := by omega
    have hvN : w.count false=n+1 := by omega
    rw [wordPartial_eq_canonical hD hcl w hf hw hp,
      wordPartial_eq_canonical hD hcl w hg hw hp,hu0,hvN,Function.iterate_zero_apply]
    exact (hpure p hp).2

end CriticalCollapse.C3Fwd
