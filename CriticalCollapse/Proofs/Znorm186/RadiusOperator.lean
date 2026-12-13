module

public import CriticalCollapse.Proofs.ReadyD179.Words

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 DsS3 Abel Loc4 Loc4b GtCt14 SmallSet2.Unique Flat
open scoped ENNReal

/-- Graph node C3X-H2: the maximum third-radius
seminorm needs only the maximum of the first source seminorms. This
retains the exact source radius-row constant `72L₂³`. -/
theorem radius_third_semi {t₀ δ α : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hα : 1/2 < α) (hα1 : α < 1) {H : ℝ × ℝ → ℝ} {S : ℝ≥0∞}
    (hH : ContDiffOn ℝ 2 H (deltaJ t₀ δ))
    (hfin : zNorm α (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) H)) < ⊤)
    (hSource : ∀ j : Bool, zSemi α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) j H) ≤ S) :
    zTop 3 α (deltaJ t₀ δ) (fun p => p.1+sideD H p) ≤
      S + ENNReal.ofReal (9*δ^(1-(α-1/2))) *
        zNorm α (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) H)) := by
  let D := deltaJ t₀ δ
  let HTT := partialV D (partialV D H)
  let B := ENNReal.ofReal (9*δ)*zSemi α D HTT +
    ENNReal.ofReal (7*δ^(1-(α-1/2)))*supNorm D HTT
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hD3 : ContDiffOn ℝ 3 (sideD H) D :=
    (loc4D_regularityAndWave hδ (m := 3) (by norm_num) hH).1
  have hHTTc : ContinuousOn HTT D :=
    (contDiffOn_dirD hu (contDiffOn_dirD hu hH) : ContDiffOn ℝ 0 HTT D).continuousOn
  have hsemi : zSemi α D HTT < ⊤ := lt_of_le_of_lt le_add_self hfin
  obtain ⟨w1,w2,w3,w4⟩ := rThird_zSemi hδ hδ1 hα hα1 hH hsemi
  have hB : B ≤ ENNReal.ofReal (9*δ^(1-(α-1/2)))*zNorm α D HTT :=
    (c3xDS hδ hδ1 hα hα1 false false hHTTc hsemi).2.2.1
  refine (shift_zTop hδ (hD3.of_le (by norm_num))).trans ?_
  have hcore : zTop 3 α D (sideD H) ≤ S+B := by
    unfold zTop
    refine iSup_le fun w => ?_
    rw [flatWord_eq_wordPartial_reverse]
    have hlen : (List.ofFn w).reverse.length = 3 := by simp
    generalize (List.ofFn w).reverse = l at hlen ⊢
    have hcan := GGGou2.wordPartial_eq_canonical hu (subset_closure_interior_deltaJ t₀ hδ)
      l hD3 hlen.le
    rw [C3Ab3Full.zSemi_congr hcan]
    have hcnt := GGGou2.word_counts l
    have hc : (l.count true = 0 ∧ l.count false = 3) ∨
        (l.count true = 1 ∧ l.count false = 2) ∨
        (l.count true = 2 ∧ l.count false = 1) ∨
        (l.count true = 3 ∧ l.count false = 0) := by omega
    rcases hc with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rw [h1,h2] <;>
      simp only [Function.iterate_succ,Function.iterate_zero,Function.comp_apply,id]
    · exact w1.trans le_add_self
    · exact w2.trans le_add_self
    · exact w3.trans (add_le_add (hSource false) le_rfl)
    · exact w4.trans (add_le_add (hSource true) le_rfl)
  exact hcore.trans (add_le_add le_rfl hB)

end CriticalCollapse.Znorm186
