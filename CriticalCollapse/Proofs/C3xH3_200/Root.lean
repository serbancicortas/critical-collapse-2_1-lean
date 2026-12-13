module

public import CriticalCollapse.Proofs.C3xH3_200.Holder

@[expose] public section
namespace CriticalCollapse.C3xH3_200
open Set ZClass ReadyD179 Znorm186 Loc4 Loc4b Flat Abel GtCt14 Loc4Tame157
open scoped ENNReal

/-- Graph node C3X-H3, amended : the tame sup estimate, the affine Z3 estimate, and hence the affine T3 estimate, directly in source order.
The datum is C^{3,beta} on J, all field derivatives are within the closed triangle,
and every coefficient uses the concrete standing level-two data. Finiteness of the image Z3 follows from the second clause, so the real T3 in the last clause is the actual finite source sum. -/
theorem c3xH3_root {Λ α t₀ δ : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ)) (iteratedDerivWithin 3 F (Icc t₀ (t₀+δ))) < ⊤)
    (hδ : δ ≤ delta3X Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F))
    (hX : X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ (kappa2 t₀ δ F)))
    (hr : ContDiffOn ℝ 4 X.1 (deltaJ t₀ δ))
    (hw : ContDiffOn ℝ 3 X.2.1 (deltaJ t₀ δ))
    (hp : ContDiffOn ℝ 3 X.2.2 (deltaJ t₀ δ))
    (hz2 : zTwo α (deltaJ t₀ δ) X ≤ ENNReal.ofReal (z2Star Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)))
    (hz3 : zThree α (deltaJ t₀ δ) X ≠ ⊤) :
    topTripleNorm 3 (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X) ≤
      kappa3 t₀ δ F+570*bigL2 Λ (kappa2 t₀ δ F)^5+
        15*bigL2 Λ (kappa2 t₀ δ F)*δ*topTripleNorm 3 (deltaJ t₀ δ) X ∧
    zThree α (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X) ≤
      ENNReal.ofReal (cA α*etaJ t₀ δ α 3 F+δ^(1-(α-1/2))*
        (1100*smallL3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)^6+
          1100*smallL3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)^5*topTripleNorm 3 (deltaJ t₀ δ) X+
          3100*smallL3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)^5*(zThree α (deltaJ t₀ δ) X).toReal)) ∧
    topTripleNorm 3 (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X)+
        (zThree α (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X)).toReal ≤
      (kappa3 t₀ δ F+cA α*etaJ t₀ δ α 3 F+570*bigL2 Λ (kappa2 t₀ δ F)^5+
        1100*smallL3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)^6)+
      4300*smallL3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)^5*δ^(1-(α-1/2))*
        (topTripleNorm 3 (deltaJ t₀ δ) X+(zThree α (deltaJ t₀ δ) X).toReal) := by
  have ht := c3xH3_tameClause hΛ hδ0 hF hδ hX hr hw hp
  have hZ : 0 ≤ (zThree α (deltaJ t₀ δ) X).toReal := ENNReal.toReal_nonneg
  have hz : zThree α (deltaJ t₀ δ) X ≤ ENNReal.ofReal (zThree α (deltaJ t₀ δ) X).toReal := by
    rw [ENNReal.ofReal_toReal hz3]
  have hs := c3xH3_holderEstimate hΛ hα hα1 hδ0 hF hFH hδ hX hr hw hp hz2 hZ hz
  refine ⟨ht,hs,?_⟩
  let κ := kappa2 t₀ δ F
  let L := bigL2 Λ κ
  let l := smallL3 Λ α κ (etaJ t₀ δ α 2 F)
  have hκ1 : 1 ≤ κ := le_max_left _ _
  have hη2 : 0 ≤ etaJ t₀ δ α 2 F := ENNReal.toReal_nonneg
  obtain ⟨hl16,hl100,_⟩ := smallL3_bounds (Λ := Λ) hκ1 hα1 hη2
  have hl : 1 ≤ l := by linarith
  have hL : 1 ≤ L := by dsimp [L,bigL2,bigM2]; nlinarith [abs_nonneg Λ,sq_nonneg κ]
  have hL0 : 0 ≤ L := by linarith
  have hLl : L ≤ l := by
    have hh : L ≤ 100*L^2 := by nlinarith [sq_nonneg (L-1)]
    exact hh.trans hl100
  have hδ1 : δ ≤ 1 := hδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hbound : 0 ≤ cA α*etaJ t₀ δ α 3 F+δ^(1-(α-1/2))*
      (1100*l^6+1100*l^5*topTripleNorm 3 (deltaJ t₀ δ) X+
        3100*l^5*(zThree α (deltaJ t₀ δ) X).toReal) := by
    have hCA : 0 ≤ cA α := by dsimp [cA]; positivity
    have hη3 : 0 ≤ etaJ t₀ δ α 3 F := ENNReal.toReal_nonneg
    have hT := topTripleNorm_nonneg 3 (deltaJ t₀ δ) X
    positivity
  have hsreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
  rw [ENNReal.toReal_ofReal hbound] at hsreal
  exact c3xH3_total_arithmetic hδ0 hδ1 (by linarith : 0 ≤ α-1/2) (by linarith : α-1/2 < 1)
    hl hL0 hLl (topTripleNorm_nonneg _ _ _) hZ ht hsreal

end CriticalCollapse.C3xH3_200
