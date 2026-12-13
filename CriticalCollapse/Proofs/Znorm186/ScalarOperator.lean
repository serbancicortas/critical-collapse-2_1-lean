module

public import CriticalCollapse.Proofs.Znorm186.WordAlgebra
public import CriticalCollapse.Proofs.Znorm186.CentreWords

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 Loc4 Loc4b Flat Abel DsS3 SideS SideS2 SideS3 GtCt14
open scoped ENNReal

/-- Graph nodes C3X-H2, CTX-MT2:
the scalar correction's full second Z size obeys the exact REP/DS bound. -/
theorem scalar_second_semi {t₀ δ α : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hα : 1/2 < α) (hα1 : α < 1) {N : ℝ × ℝ → ℝ}
    (hN : ContDiffOn ℝ 1 N (deltaJ t₀ δ))
    (hfinN : zSemi α (deltaJ t₀ δ) N < ⊤)
    (hfinNt : zNorm α (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) N) < ⊤) :
    zTop 2 α (deltaJ t₀ δ) (sideS N) ≤
      4*(zSemi α (deltaJ t₀ δ) N + ENNReal.ofReal (9*δ^(1-(α-1/2)))*
        zNorm α (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) N)) := by
  let D := deltaJ t₀ δ
  let B := ENNReal.ofReal (9*δ)*zSemi α D (partialV D N) +
    ENNReal.ofReal (7*δ^(1-(α-1/2)))*supNorm D (partialV D N)
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hNt : ContinuousOn (partialV D N) D :=
    (contDiffOn_dirD hu hN : ContDiffOn ℝ 0 (partialV D N) D).continuousOn
  have hsemi : zSemi α D (partialV D N) < ⊤ := lt_of_le_of_lt le_add_self hfinNt
  have hDS : B ≤ ENNReal.ofReal (9*δ^(1-(α-1/2)))*zNorm α D (partialV D N) :=
    (c3xDS hδ hδ1 hα hα1 true false hNt hsemi).2.2.1
  obtain ⟨w1,w2,w3⟩ := phiSecond_zSemi hδ hδ1 hα hα1 hN hfinN hsemi
  have hS : ContDiffOn ℝ 2 (sideS N) D := gtCtS0_C2 hδ hN
  have hfour : ∀ i j : Bool, zSemi α D (pd D i (pd D j (sideS N))) ≤ 4*(zSemi α D N+B) := by
    intro i j
    have hle : B ≤ 4*(zSemi α D N+B) := by
      calc B ≤ zSemi α D N+B := le_add_self
        _ ≤ 4*(zSemi α D N+B) := le_mul_of_one_le_left zero_le (by norm_num)
    cases i <;> cases j
    · change zSemi α D (partialV D (partialV D (sideS N))) ≤ _
      exact w1.trans hle
    · change zSemi α D (partialV D (partialU D (sideS N))) ≤ _
      have he : EqOn (partialV D (partialU D (sideS N))) (partialU D (partialV D (sideS N))) D :=
        fun p hp => (DoubleNull.partialU_partialV_comm hS hu hp (subset_closure_interior_deltaJ t₀ hδ hp)).symm
      rw [C3Ab3Full.zSemi_congr he]
      exact w2.trans hle
    · change zSemi α D (partialU D (partialV D (sideS N))) ≤ _
      exact w2.trans hle
    · change zSemi α D (partialU D (partialU D (sideS N))) ≤ _
      exact w3
  have hcore : zTop 2 α D (sideS N) ≤ 4*(zSemi α D N+B) := by
    unfold zTop
    refine iSup_le fun w => ?_
    obtain ⟨i,j,hw⟩ := word_two w
    rw [hw]
    cases i <;> cases j
    · exact hfour false false
    · exact hfour true false
    · exact hfour false true
    · exact hfour true true
  exact hcore.trans (mul_le_mul' le_rfl (add_le_add le_rfl hDS))

/-- Graph node C3X-H2: the complete scalar-row
operator estimate, including the centre datum and all four ordered second partials. -/
theorem centreA_add_sideS_second {t₀ δ α : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hα : 1/2 < α) (hα1 : α < 1) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ)) (iteratedDerivWithin 2 F (Icc t₀ (t₀+δ))) < ⊤)
    {N : ℝ × ℝ → ℝ} (hN : ContDiffOn ℝ 1 N (deltaJ t₀ δ))
    (hfinN : zSemi α (deltaJ t₀ δ) N < ⊤)
    (hfinNt : zNorm α (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) N) < ⊤) :
    zTop 2 α (deltaJ t₀ δ) (fun p => centreA F p+sideS N p) ≤
      ENNReal.ofReal (cA α)*holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
        (iteratedDerivWithin 2 F (Icc t₀ (t₀+δ))) +
      4*(zSemi α (deltaJ t₀ δ) N+ENNReal.ofReal (9*δ^(1-(α-1/2)))*
        zNorm α (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) N)) := by
  have hA : zTop 2 α (deltaJ t₀ δ) (centreA F) ≤ ENNReal.ofReal (cA α)*
      holderSemi1 (α-1/2) (Icc t₀ (t₀+δ)) (iteratedDerivWithin 2 F (Icc t₀ (t₀+δ))) :=
    iSup_le fun w => centreA_word_zSemi hδ hα hα1 (by norm_num) hF hFH (List.ofFn w) (by simp)
  exact (zTop_add (uniqueDiffOn_deltaJ t₀ hδ) (centreA_props hδ hF).1 (gtCtS0_C2 hδ hN)).trans
    (add_le_add hA (scalar_second_semi hδ hδ1 hα hα1 hN hfinN hfinNt))

end CriticalCollapse.Znorm186
