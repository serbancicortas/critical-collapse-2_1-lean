module

public import CriticalCollapse.Proofs.C3xCont212.Quant3

@[expose] public section
namespace CriticalCollapse.C3xCont212
open Set Loc4 GtCt14 Flat ZClass ReadyD179 Loc4Tame157
open Loc4Thm171 Loc4Inv163
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3-X, clauses (a), the T3 bound in (b), and Z2: the unique centre solution has the full closed-triangle orders
and the stated affine top bound. The scalar correction clause is separate. -/
theorem c3x_regularTop {Λ α t₀ δ : ℝ} {F : ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
      (iteratedDerivWithin 3 F (Icc t₀ (t₀+δ))) < ⊤)
    (hwidth : δ ≤ delta3X Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)) :
    ∃ X : Triple, X ∈ classUJ Λ F t₀ δ ∧
      (∀ Y ∈ classUJ Λ F t₀ δ,
        EqOn X.1 Y.1 (deltaJ t₀ δ) ∧
        EqOn X.2.1 Y.2.1 (deltaJ t₀ δ) ∧
        EqOn X.2.2 Y.2.2 (deltaJ t₀ δ)) ∧
      ContDiffOn ℝ 4 X.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 3 X.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 3 X.2.2 (deltaJ t₀ δ) ∧
      topTripleNorm 3 (deltaJ t₀ δ) X+
          (zThree α (deltaJ t₀ δ) X).toReal ≤
        tThreeStar Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)
          (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F) ∧
      zTwo α (deltaJ t₀ δ) X ≤
        ENNReal.ofReal (z2Star Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)) := by
  let κ := kappa2 t₀ δ F
  have hκ1 : 1 ≤ κ := le_max_left _ _
  have hκF : fC2Norm t₀ δ F ≤ κ := le_max_right _ _
  have hF2 : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)) := hF.of_le (by norm_num)
  have hFH2 := c3x_lowerDatumHolder hδ hα1 hF
  obtain ⟨X,_,hX,_,huniq⟩ := C3xH2_198.c3xH2_exists_bounded hΛ hα hα1 hδ hF2 hFH2
    hκ1 hκF le_rfl (hwidth.trans (min_le_left _ _))
  obtain ⟨hr,hw,hp,_,hz2⟩ := c3x_regular hΛ hα hα1 hδ hF hFH hwidth X hX
  refine ⟨X,hX,fun Y hY => ?_,hr,hw,hp,?_,hz2⟩
  · obtain ⟨hR,hW,hP⟩ := huniq Y hY
    exact ⟨hR.symm,hW.symm,hP.symm⟩
  exact c3x_topBound hΛ hα hα1 hδ hF hFH hwidth X hX

end CriticalCollapse.C3xCont212
