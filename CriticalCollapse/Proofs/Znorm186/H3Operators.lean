module

public import CriticalCollapse.Proofs.Znorm186.WordAlgebra
public import CriticalCollapse.Proofs.Znorm186.CentreWords

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 Loc4 Loc4b Flat Abel DsS3 GtCt14 SmallSet2
open scoped ENNReal

/-- Graph node C3X-H3: the four-letter flat word
is the corresponding four nested within-domain partials. -/
theorem flatWord_four (D : Set (ℝ × ℝ)) (i j k l : Bool) (f : ℝ × ℝ → ℝ) :
    flatWordDerivative D [i,j,k,l] f = pd D l (pd D k (pd D j (pd D i f))) := by
  cases i <;> cases j <;> cases k <;> cases l <;> rfl

/-- Graph node C3X-H3: the full fourth-radius
operator bound, with precisely two unsmoothed second-source contributions. -/
theorem radius_fourth_semi {t₀ δ α : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hα : 1/2 < α) (hα1 : α < 1) {H : ℝ × ℝ → ℝ} {S : ℝ≥0∞}
    (hH : ContDiffOn ℝ 3 H (deltaJ t₀ δ))
    (hfin : zNorm α (deltaJ t₀ δ) (partialV (deltaJ t₀ δ)
      (partialV (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) H))) < ⊤)
    (hSource : ∀ i j : Bool, zSemi α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) i (pd (deltaJ t₀ δ) j H)) ≤ S) :
    zTop 4 α (deltaJ t₀ δ) (fun p => p.1+sideD H p) ≤
      2*S+ENNReal.ofReal (9*δ^(1-(α-1/2)))*zNorm α (deltaJ t₀ δ)
        (partialV (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) H))) := by
  let D := deltaJ t₀ δ
  let Ht := partialV D (partialV D (partialV D H))
  let B := ENNReal.ofReal (9*δ)*zSemi α D Ht+ENNReal.ofReal (7*δ^(1-(α-1/2)))*supNorm D Ht
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hD4 : ContDiffOn ℝ 4 (sideD H) D := (loc4D_regularityAndWave hδ (m := 4) (by norm_num) hH).1
  have hDc := hD4.of_le (show (1:WithTop ℕ∞) ≤ 4 by norm_num)
  have hshift : zTop 4 α D (fun p => p.1+sideD H p) ≤ zTop 4 α D (sideD H) := by
    unfold zTop
    refine iSup_le fun w => ?_
    have hw : List.ofFn w = [w 0,w 1,w 2,w 3] := by simp [List.ofFn_succ]
    rw [hw,flatWord_four]
    have h3 := shift_word_three hδ hDc (w 0) (w 1) (w 2)
    have he := GC3.pd_congr h3 (w 3)
    rw [flatWord_three,flatWord_three] at he
    change EqOn (pd D (w 3) (pd D (w 2) (pd D (w 1) (pd D (w 0) (fun p => p.1+sideD H p)))))
      (pd D (w 3) (pd D (w 2) (pd D (w 1) (pd D (w 0) (sideD H))))) D at he
    rw [C3Ab3Full.zSemi_congr he]
    have hh := le_iSup (fun v : Fin 4 → Bool => zSemi α D (flatWordDerivative D (List.ofFn v) (sideD H))) w
    rw [hw,flatWord_four] at hh
    exact hh
  have htc : ContinuousOn Ht D :=
    (contDiffOn_dirD hu (contDiffOn_dirD hu (contDiffOn_dirD hu hH)) : ContDiffOn ℝ 0 Ht D).continuousOn
  have hsemi : zSemi α D Ht < ⊤ := lt_of_le_of_lt le_add_self hfin
  have hB : B ≤ ENNReal.ofReal (9*δ^(1-(α-1/2)))*zNorm α D Ht :=
    (c3xDS hδ hδ1 hα hα1 false false htc hsemi).2.2.1
  obtain ⟨w1,w2,w3,w4,w5⟩ := rFourth_zSemi hδ hδ1 hα hα1 hH hsemi
  have hS2 : S ≤ 2*S := by rw [two_mul]; exact le_self_add
  have hcore : zTop 4 α D (sideD H) ≤ 2*S+B := by
    unfold zTop
    refine iSup_le fun w => ?_
    rw [flatWord_eq_wordPartial_reverse]
    have hlen : (List.ofFn w).reverse.length = 4 := by simp
    generalize (List.ofFn w).reverse = l at hlen ⊢
    rw [C3Ab3Full.zSemi_congr (GGGou2.wordPartial_eq_canonical hu
      (subset_closure_interior_deltaJ t₀ hδ) l hD4 hlen.le)]
    have hcnt := GGGou2.word_counts l
    have hc : (l.count true = 0 ∧ l.count false = 4) ∨ (l.count true = 1 ∧ l.count false = 3) ∨
      (l.count true = 2 ∧ l.count false = 2) ∨ (l.count true = 3 ∧ l.count false = 1) ∨
      (l.count true = 4 ∧ l.count false = 0) := by omega
    rcases hc with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rw [h1,h2] <;>
      simp only [Function.iterate_succ,Function.iterate_zero,Function.comp_apply,id]
    · exact w1.trans le_add_self
    · exact w2.trans le_add_self
    · exact w3.trans (add_le_add ((hSource false false).trans hS2) le_rfl)
    · exact w4.trans (add_le_add ((hSource true false).trans hS2) le_rfl)
    · have hh : zSemi α D (partialU D (partialU D (partialU D (partialU D (sideD H))))) ≤ (S+S)+B :=
        w5.trans (add_le_add (add_le_add (hSource true true) (hSource false false)) le_rfl)
      simpa only [two_mul] using hh
  exact hshift.trans (hcore.trans (add_le_add le_rfl hB))

/-- Graph node C3X-H3: the full third-scalar
operator bound, with the source factor four and a single unsmoothed contribution. -/
theorem scalar_third_semi {t₀ δ α : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hα : 1/2 < α) (hα1 : α < 1) {N : ℝ × ℝ → ℝ} {S : ℝ≥0∞}
    (hN : ContDiffOn ℝ 2 N (deltaJ t₀ δ))
    (hfin : zNorm α (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) N)) < ⊤)
    (hSource : ∀ j : Bool, zSemi α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) j N) ≤ S) :
    zTop 3 α (deltaJ t₀ δ) (sideS N) ≤
      4*(S+ENNReal.ofReal (9*δ^(1-(α-1/2)))*zNorm α (deltaJ t₀ δ)
        (partialV (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) N))) := by
  let D := deltaJ t₀ δ
  let Ntt := partialV D (partialV D N)
  let B := ENNReal.ofReal (9*δ)*zSemi α D Ntt+ENNReal.ofReal (7*δ^(1-(α-1/2)))*supNorm D Ntt
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hS3 : ContDiffOn ℝ 3 (sideS N) D := loc4S_regularity hδ (m := 3) (by norm_num) hN
  have hNt : ContinuousOn Ntt D := (contDiffOn_dirD hu (contDiffOn_dirD hu hN) : ContDiffOn ℝ 0 Ntt D).continuousOn
  have hsemi : zSemi α D Ntt < ⊤ := lt_of_le_of_lt le_add_self hfin
  have hB : B ≤ ENNReal.ofReal (9*δ^(1-(α-1/2)))*zNorm α D Ntt :=
    (c3xDS hδ hδ1 hα hα1 true false hNt hsemi).2.2.1
  have hfirstFin := CtxSmall.ctxL1_derivativeSize_finite hu (convex_deltaJ t₀ δ) (isCompact_deltaJ t₀ δ) hα1.le 1 hN
  have hff (j : Bool) : zSemi α D (pd D j N) < ⊤ :=
    lt_of_le_of_lt (CtxSmall3.ctxL1_firstSemi_le_size j) hfirstFin
  obtain ⟨w1,w2,w3,w4⟩ := phiThird_zSemi hδ hδ1 hα hα1 hN (hff false) (hff true) hsemi
  have hcore : zTop 3 α D (sideS N) ≤ 4*(S+B) := by
    unfold zTop
    refine iSup_le fun w => ?_
    rw [flatWord_eq_wordPartial_reverse]
    have hlen : (List.ofFn w).reverse.length = 3 := by simp
    generalize (List.ofFn w).reverse = l at hlen ⊢
    rw [C3Ab3Full.zSemi_congr (GGGou2.wordPartial_eq_canonical hu
      (subset_closure_interior_deltaJ t₀ hδ) l hS3 hlen.le)]
    have hcnt := GGGou2.word_counts l
    have hc : (l.count true = 0 ∧ l.count false = 3) ∨ (l.count true = 1 ∧ l.count false = 2) ∨
      (l.count true = 2 ∧ l.count false = 1) ∨ (l.count true = 3 ∧ l.count false = 0) := by omega
    have hle : B ≤ 4*(S+B) := (le_add_self : B ≤ S+B).trans (le_mul_of_one_le_left zero_le (by norm_num))
    rcases hc with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rw [h1,h2] <;>
      simp only [Function.iterate_succ,Function.iterate_zero,Function.comp_apply,id]
    · exact w1.trans hle
    · exact w2.trans hle
    · exact w3.trans (mul_le_mul' le_rfl (add_le_add (hSource false) le_rfl))
    · exact w4.trans (mul_le_mul' le_rfl (add_le_add (hSource true) le_rfl))
  exact hcore.trans (mul_le_mul' le_rfl (add_le_add le_rfl hB))

/-- Graph node C3X-H3: the complete scalar-row
operator bound, including the source datum's third Holder seminorm. -/
theorem centreA_add_sideS_third {t₀ δ α : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hα : 1/2 < α) (hα1 : α < 1) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ)) (iteratedDerivWithin 3 F (Icc t₀ (t₀+δ))) < ⊤)
    {N : ℝ × ℝ → ℝ} {S : ℝ≥0∞} (hN : ContDiffOn ℝ 2 N (deltaJ t₀ δ))
    (hfin : zNorm α (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) N)) < ⊤)
    (hSource : ∀ j : Bool, zSemi α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) j N) ≤ S) :
    zTop 3 α (deltaJ t₀ δ) (fun p => centreA F p+sideS N p) ≤
      ENNReal.ofReal (cA α)*holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
        (iteratedDerivWithin 3 F (Icc t₀ (t₀+δ))) +
      4*(S+ENNReal.ofReal (9*δ^(1-(α-1/2)))*zNorm α (deltaJ t₀ δ)
        (partialV (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) N))) := by
  have hA : ContDiffOn ℝ 3 (centreA F) (deltaJ t₀ δ) := flACm3_contDiffOn hδ hF
  have hS : ContDiffOn ℝ 3 (sideS N) (deltaJ t₀ δ) :=
    loc4S_regularity hδ (m := 3) (by norm_num) hN
  exact (zTop_add (uniqueDiffOn_deltaJ t₀ hδ) hA hS).trans (add_le_add
    (centreA_third_zTop hδ hα hα1 hF hFH)
    (scalar_third_semi hδ hδ1 hα hα1 hN hfin hSource))

end CriticalCollapse.Znorm186
