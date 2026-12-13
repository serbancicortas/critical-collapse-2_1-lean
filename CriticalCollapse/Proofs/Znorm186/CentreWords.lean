module

public import CriticalCollapse.Proofs.ReadyD179.CentreA
public import CriticalCollapse.Proofs.ReadyD179.Consts

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 Abel Loc4 Loc4b GtCt14 Flat
open scoped ENNReal Real

/-- Graph nodes CTX-L1, C3X-H2 and C3X-H3 (312–316,370):
every ordered centre-average derivative through order three has the
source `C_A` bound by the corresponding datum's Hölder seminorm. -/
theorem centreA_word_zSemi {t₀ δ α : ℝ} (hδ : 0 < δ) (hα : 1/2 < α) (hα1 : α < 1)
    {n : ℕ} (hn : n ≤ 3) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ n F (Icc t₀ (t₀+δ)))
    (hH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
      (iteratedDerivWithin n F (Icc t₀ (t₀+δ))) < ⊤)
    (w : List Bool) (hw : w.length = n) :
    zSemi α (deltaJ t₀ δ) (flatWordDerivative (deltaJ t₀ δ) w (centreA F)) ≤
      ENNReal.ofReal (cA α) * holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
        (iteratedDerivWithin n F (Icc t₀ (t₀+δ))) := by
  let J := Icc t₀ (t₀+δ)
  let G := iteratedDerivWithin n F J
  have hGc : ContinuousOn G J :=
    hF.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc (by linarith))
  have hEq : EqOn (flatWordDerivative (deltaJ t₀ δ) w (centreA F))
      (arcsineAvg (w.count true) G) (deltaJ t₀ δ) := by
    intro p hp
    have h := flACm3_word_formula (m := n) hδ hF w hw.le p hp
    rw [hw] at h
    exact h
  rw [C3Ab3Full.zSemi_congr hEq]
  exact (c3xEnd_arcsine t₀ δ α hδ hα hα1 (w.count true)
    (by have := List.count_le_length (a := true) (l := w); omega) G hGc hH).2.2.2

/-- Graph node C3X-H3: the full order-three
centre-average Z seminorm is bounded by `C_A [F''']_β`. -/
theorem centreA_third_zTop {t₀ δ α : ℝ} (hδ : 0 < δ) (hα : 1/2 < α) (hα1 : α < 1)
    {F : ℝ → ℝ} (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀+δ)))
    (hH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
      (iteratedDerivWithin 3 F (Icc t₀ (t₀+δ))) < ⊤) :
    zTop 3 α (deltaJ t₀ δ) (centreA F) ≤ ENNReal.ofReal (cA α) *
      holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
        (iteratedDerivWithin 3 F (Icc t₀ (t₀+δ))) := by
  exact iSup_le fun w => centreA_word_zSemi hδ hα hα1 le_rfl hF hH (List.ofFn w) (by simp)

end CriticalCollapse.Znorm186
