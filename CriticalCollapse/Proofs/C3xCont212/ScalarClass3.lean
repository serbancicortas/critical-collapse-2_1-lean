module

public import CriticalCollapse.Proofs.C3xCont212.RootParts
public import CriticalCollapse.Proofs.Loc4Thm171.Main

@[expose] public section
namespace CriticalCollapse.C3xCont212
open Set Loc4 Loc4b GtCt14 Flat ZClass ReadyD179 Loc4Tame157 Znorm186
open Loc4Thm171 Loc4Inv163
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3-X, scalar consequence of (b):
the source X3-alpha norm is at most L2 plus the affine T3 bound on the
same closed triangle. -/
theorem c3x_scalarX3Bound {Λ α t₀ δ : ℝ} {F : ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
      (iteratedDerivWithin 3 F (Icc t₀ (t₀+δ))) < ⊤)
    (hwidth : δ ≤ delta3X Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)) :
    ∀ Y ∈ classUJ Λ F t₀ δ,
      x3AlphaNorm α t₀ δ Y.2.2 ≤
        bigL2 Λ (kappa2 t₀ δ F) +
          tThreeStar Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)
            (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F) := by
  let D := deltaJ t₀ δ
  let κ := kappa2 t₀ δ F
  let L := bigL2 Λ κ
  let M := bigM2 Λ κ
  have hF2 : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)) := hF.of_le (by norm_num)
  have hFH2 := c3x_lowerDatumHolder hδ hα1 hF
  obtain ⟨X,hball,hX,_,huniq⟩ := C3xH2_198.c3xH2_exists_bounded hΛ hα hα1 hδ hF2 hFH2
    (le_max_left _ _) (le_max_right _ _) le_rfl (hwidth.trans (min_le_left _ _))
  obtain ⟨hr,hw,hp,hz3,_⟩ := c3x_regular hΛ hα hα1 hδ hF hFH hwidth X hX
  have htop := c3x_topBound hΛ hα hα1 hδ hF hFH hwidth X hX
  have hM : 4*(1+|Λ|+fC2Norm t₀ δ F^2) ≤ M := by
    have hκ0 : 0 ≤ κ := le_trans (by norm_num) (le_max_left _ _)
    have hf0 := fC2Norm_nonneg t₀ δ F
    have hκ : fC2Norm t₀ δ F ≤ κ := le_max_right _ _
    have hh : fC2Norm t₀ δ F^2 ≤ κ^2 := by nlinarith
    dsimp [M,bigM2]
    linarith
  have hdB : δ ≤ min 1 (Real.sqrt (2*M))⁻¹ := by
    unfold delta3X deltaH2 at hwidth
    exact le_min (hwidth.trans ((min_le_left _ _).trans (min_le_left _ _)))
      (hwidth.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))))
  have hlow := lowOrder_of_ball hδ hΛ hF2 hM hdB hball
  have hT0 : 0 ≤ topTripleNorm 3 D X := topTripleNorm_nonneg _ _ _
  have hL0 : 0 ≤ L := by dsimp [L,bigL2,bigM2]; positivity
  have hC0 : 0 ≤ L+topTripleNorm 3 D X := add_nonneg hL0 hT0
  have hCK : fieldCkNorm 3 D X.2.2 ≤ L+topTripleNorm 3 D X := by
    apply ckNorm_le (k := 3) (C := L+topTripleNorm 3 D X)
      (isCompact_deltaJ t₀ δ) (uniqueDiffOn_deltaJ t₀ hδ) hp hC0
    intro n hn
    by_cases he : n = 3
    · subst n
      have hh : fieldOrderNorm 3 D X.2.2 ≤ topTripleNorm 3 D X := by
        dsimp [topTripleNorm]
        linarith [fieldOrderNorm_nonneg 4 D X.1, fieldOrderNorm_nonneg 3 D X.2.1]
      linarith
    · have hn2 : n ≤ 2 := by omega
      exact (hlow.2.2 n hn2).trans (by dsimp [L,bigL2]; linarith)
  have hZreal : zThree α D X ≤ ENNReal.ofReal ((zThree α D X).toReal) := by
    rw [ENNReal.ofReal_toReal hz3.ne]
  have hsemi : fieldCombinedSemi 3 (α-1/2) α D X.2.2 ≤ (zThree α D X).toReal := by
    have hz : zTop 3 α D X.2.2 ≤ ENNReal.ofReal ((zThree α D X).toReal) :=
      (le_add_self : zTop 3 α D X.2.2 ≤ zThree α D X).trans hZreal
    exact (fieldSemis_le_zTop (uniqueDiffOn_deltaJ t₀ hδ) hp ENNReal.toReal_nonneg hz).2.2
  intro Y hY
  obtain ⟨_,_,heφ⟩ := huniq Y hY
  have hYR := (c3x_regular hΛ hα hα1 hδ hF hFH hwidth Y hY).2.2.1
  have hZY : zThree α D Y = zThree α D X := by
    have he := huniq Y hY
    unfold zThree
    rw [zTop_congr he.1 4 α,zTop_congr he.2.1 3 α,zTop_congr he.2.2 3 α]
  have hsemiY : fieldCombinedSemi 3 (α-1/2) α D Y.2.2 ≤ (zThree α D X).toReal := by
    have hz : zTop 3 α D Y.2.2 ≤ ENNReal.ofReal ((zThree α D X).toReal) :=
      calc zTop 3 α D Y.2.2 ≤ zThree α D Y := le_add_self
        _ = zThree α D X := hZY
        _ ≤ ENNReal.ofReal ((zThree α D X).toReal) := hZreal
    exact (fieldSemis_le_zTop (uniqueDiffOn_deltaJ t₀ hδ) hYR ENNReal.toReal_nonneg hz).2.2
  change fieldCkNorm 3 D Y.2.2 + fieldCombinedSemi 3 (α-1/2) α D Y.2.2 ≤ _
  rw [fieldCkNorm_congr heφ]
  linarith

end CriticalCollapse.C3xCont212
