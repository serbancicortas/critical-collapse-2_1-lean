module

public import CriticalCollapse.Proofs.GtChain176.JetTools
public import CriticalCollapse.Proofs.GtCore148.HigherPatch

@[expose] public section
namespace CriticalCollapse.GtChain176
open Set GtCt14 GtCore148 GGGou2 CtxHol Loc4b ZClass
open scoped ENNReal

/-- Graph node C3-HOL: Hölder seminorms depend
only on the field values on their domain. -/
theorem c3Hol_holder_congr {Q : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (he : EqOn f g Q) (γ : ℝ) : holderSemi γ Q f = holderSemi γ Q g := by
  unfold holderSemi
  congr 1
  funext p
  congr 1
  funext hp
  congr 1
  funext q
  congr 1
  funext hq
  rw [he hp,he hq]

/-- Graph node C3-HOL: every top-order mixed word has
a uniform Hölder bound from the forcing jet one order lower. This is the
source's C¹ mixed-derivative argument on the closed rectangle. -/
theorem c3Hol_mixed_holder {u₀ u₁ v₀ v₁ B γ ell : ℝ} {n : ℕ}
    {f H : ℝ × ℝ → ℝ} (hB : 0 ≤ B) (hell : 1 ≤ ell)
    (huLen : u₁-u₀ ≤ ell) (hvLen : v₁-v₀ ≤ ell) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hQ : UniqueDiffOn ℝ (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (hint : (Icc u₀ u₁ ×ˢ Icc v₀ v₁) ⊆ closure (interior (Icc u₀ u₁ ×ˢ Icc v₀ v₁)))
    (cf : ContDiffOn ℝ n f (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (cH : ContDiffOn ℝ (n-1 : ℕ) H (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (heq : EqOn (partialU (Icc u₀ u₁ ×ˢ Icc v₀ v₁) (partialV (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f)) H
      (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (bH : JetDist (n-1) (Icc u₀ u₁ ×ˢ Icc v₀ v₁) H (fun _ => 0) B)
    (w : List Bool) (hw : w.length = n) (hwu : 0 < w.count true) (hwv : 0 < w.count false) :
    holderSemi γ (Icc u₀ u₁ ×ˢ Icc v₀ v₁)
      (wordPartial (Icc u₀ u₁ ×ˢ Icc v₀ v₁) w f) ≤ ENNReal.ofReal (B*ell+B*ell) := by
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let v := List.replicate (w.count true-1) true ++ List.replicate (w.count false-1) false
  have hc := word_counts w
  have hvlen : v.length = n-2 := by simp only [v,List.length_append,List.length_replicate]; omega
  have hvsmall : 1+v.length ≤ n-1 := by omega
  have he := formal_word_relation hQ hint cf heq w hwu hwv hw.le
  have hvword : wordPartial Q v H =
      ((partialU Q)^[w.count true-1] ((partialV Q)^[w.count false-1] H)) := by
    simp only [v,gt22_word_append,gt22_word_replicate,pd,ite_true,Bool.false_eq_true,ite_false]
  have he' : EqOn (wordPartial Q w f) (wordPartial Q v H) Q := by
    rw [hvword]; exact he
  have cv : ContDiffOn ℝ 1 (wordPartial Q v H) Q :=
    Gt10Ck.contDiffOn_wordPartial hQ v 1 (cH.of_le (by exact_mod_cast hvsmall))
  have bv : JetDist 1 Q (wordPartial Q v H) (fun _ => 0) B := by
    apply gt22_jetDist_of_words 1
    intro z hz p hp
    rw [← gt22_word_append]
    exact gt22_words_of_jetDist (z++v) bH (by simp only [List.length_append]; omega) p hp
  rw [c3Hol_holder_congr he' γ]
  exact c3Hol_jet_holder hB hell huLen hvLen hγ0 hγ1 cv bv

/-- Graph node C3-HOL: mixed and the two pure
estimates together control every top-order derivative word. -/
theorem c3Hol_all_words_holder {Q : Set (ℝ × ℝ)} {n : ℕ} {f : ℝ × ℝ → ℝ}
    {γ : ℝ} {C : ℝ≥0∞} (hQ : UniqueDiffOn ℝ Q) (hint : Q ⊆ closure (interior Q))
    (cf : ContDiffOn ℝ n f Q)
    (hU : holderSemi γ Q (((partialU Q)^[n]) f) ≤ C)
    (hV : holderSemi γ Q (((partialV Q)^[n]) f) ≤ C)
    (hm : ∀ w : List Bool, w.length = n → 0 < w.count true → 0 < w.count false →
      holderSemi γ Q (wordPartial Q w f) ≤ C) :
    ∀ w : List Bool, w.length = n → holderSemi γ Q (wordPartial Q w f) ≤ C := by
  intro w hw
  by_cases hu : 0 < w.count true
  · by_cases hv : 0 < w.count false
    · exact hm w hw hu hv
    · have hv0 : w.count false = 0 := by omega
      have hun : w.count true = n := by have hc := word_counts w; omega
      have he := wordPartial_eq_canonical hQ hint w cf hw.le
      simp only [hv0,hun,Function.iterate_zero_apply] at he
      rw [c3Hol_holder_congr he γ]
      exact hU
  · have hu0 : w.count true = 0 := by omega
    have hvn : w.count false = n := by have hc := word_counts w; omega
    have he := wordPartial_eq_canonical hQ hint w cf hw.le
    simp only [hu0,hvn,Function.iterate_zero_apply] at he
    rw [c3Hol_holder_congr he γ]
    exact hV

end CriticalCollapse.GtChain176
