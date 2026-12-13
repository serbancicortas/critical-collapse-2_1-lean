module

public import CriticalCollapse.Proofs.C3xCont212.Quant3

@[expose] public section
namespace CriticalCollapse.C3xCont212
open Set Loc4 Loc4b GtCt14 Flat ZClass ReadyD179 Loc4Tame157 Znorm186
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3-X, the radius/lapse Hölder consequence of (b): the sum of their top ordinary and weighted seminorms is
bounded by the same affine T3 star. -/
theorem c3x_metricTopSemi {Λ α t₀ δ : ℝ} {F : ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
      (iteratedDerivWithin 3 F (Icc t₀ (t₀+δ))) < ⊤)
    (hwidth : δ ≤ delta3X Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)) :
    ∀ X ∈ classUJ Λ F t₀ δ,
      fieldCombinedSemi 4 (α-1/2) α (deltaJ t₀ δ) X.1 +
        fieldCombinedSemi 3 (α-1/2) α (deltaJ t₀ δ) X.2.1 ≤
          tThreeStar Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)
            (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F) := by
  intro X hX
  let D := deltaJ t₀ δ
  obtain ⟨hr,hw,_,hz,_⟩ := c3x_regular hΛ hα hα1 hδ hF hFH hwidth X hX
  have htop := c3x_topBound hΛ hα hα1 hδ hF hFH hwidth X hX
  have hzr : zTop 4 α D X.1 < ⊤ :=
    (le_self_add.trans le_self_add : zTop 4 α D X.1 ≤ zThree α D X).trans_lt hz
  have hzw : zTop 3 α D X.2.1 < ⊤ :=
    (le_add_self.trans le_self_add : zTop 3 α D X.2.1 ≤ zThree α D X).trans_lt hz
  have hwr : zTop 4 α D X.1 ≤ ENNReal.ofReal ((zTop 4 α D X.1).toReal) := by
    rw [ENNReal.ofReal_toReal hzr.ne]
  have hww : zTop 3 α D X.2.1 ≤ ENNReal.ofReal ((zTop 3 α D X.2.1).toReal) := by
    rw [ENNReal.ofReal_toReal hzw.ne]
  have hrSemi := (fieldSemis_le_zTop (uniqueDiffOn_deltaJ t₀ hδ) hr
    ENNReal.toReal_nonneg hwr).2.2
  have hwSemi := (fieldSemis_le_zTop (uniqueDiffOn_deltaJ t₀ hδ) hw
    ENNReal.toReal_nonneg hww).2.2
  have hzrzw : (zTop 4 α D X.1).toReal+(zTop 3 α D X.2.1).toReal ≤
      (zThree α D X).toReal := by
    have ha : zTop 4 α D X.1+zTop 3 α D X.2.1 ≤ zThree α D X := le_self_add
    have hfin : zTop 4 α D X.1+zTop 3 α D X.2.1 ≠ ⊤ :=
      ne_top_of_le_ne_top hz.ne ha
    have hb := ENNReal.toReal_mono hz.ne ha
    simpa only [ENNReal.toReal_add hzr.ne hzw.ne] using hb
  linarith [topTripleNorm_nonneg 3 D X]

end CriticalCollapse.C3xCont212
