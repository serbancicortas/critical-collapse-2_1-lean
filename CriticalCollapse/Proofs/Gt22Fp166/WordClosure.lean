module

public import CriticalCollapse.Proofs.GtCore148.HigherPatch
public import CriticalCollapse.Proofs.GtCore148.HigherRay

@[expose] public section
namespace CriticalCollapse.Gt22Fp166
open Set GtCore148 GGGou2

/-- Graph node GT-22#higher-order-induction (GENERAL-THEORY L.739–741):
lower words, next mixed words and the two next pure jets exhaust all words
at the next order, with the original within-domain operators. -/
theorem gt22_words_of_lower_mixed_pure {D S : Set (ℝ × ℝ)} {n : ℕ}
    {f : ℝ × ℝ → ℝ} {B : ℝ}
    (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D)) (hSD : S ⊆ D)
    (hf : ContDiffOn ℝ (n+1 : ℕ) f D)
    (hlo : ∀ w : List Bool, w.length ≤ n → ∀ p ∈ S, |wordPartial D w f p| ≤ B)
    (hm : ∀ w : List Bool, w.length ≤ n+1 → 0 < w.count true → 0 < w.count false →
      ∀ p ∈ S, |wordPartial D w f p| ≤ B)
    (hpure : ∀ p ∈ S, |((partialU D)^[n+1] f) p| ≤ B ∧
      |((partialV D)^[n+1] f) p| ≤ B) :
    ∀ w : List Bool, w.length ≤ n+1 → ∀ p ∈ S, |wordPartial D w f p| ≤ B := by
  intro w hw p hp
  by_cases hlo' : w.length ≤ n
  · exact hlo w hlo' p hp
  have hlen : w.length=n+1 := by omega
  have hc := word_counts w
  by_cases hu : 0 < w.count true
  · by_cases hv : 0 < w.count false
    · exact hm w hw hu hv p hp
    · have hv0 : w.count false=0 := by omega
      have huN : w.count true=n+1 := by omega
      rw [wordPartial_eq_canonical hD hcl w hf hw (hSD hp),hv0,huN,
        Function.iterate_zero_apply]
      exact (hpure p hp).1
  · have hu0 : w.count true=0 := by omega
    have hvN : w.count false=n+1 := by omega
    rw [wordPartial_eq_canonical hD hcl w hf hw (hSD hp),hu0,hvN,
      Function.iterate_zero_apply]
    exact (hpure p hp).2

end CriticalCollapse.Gt22Fp166
