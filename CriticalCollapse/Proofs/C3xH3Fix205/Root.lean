module

public import CriticalCollapse.Proofs.C3xH3_200.Root

@[expose] public section
namespace CriticalCollapse.C3xH3Fix205
open Set ZClass ReadyD179 Znorm186 Loc4 Loc4b Flat Abel GtCt14 Loc4Tame157 C3xH3_200
open scoped ENNReal

/-- Graph node C3X-H3, amended , with the binder order of
SOURCE_QUANTIFIERS (F, X, delta): the tame sup estimate, the affine Z3 estimate, and hence the
affine T3 estimate. Identical to `C3xH3_200.c3xH3_root` up to binder order. -/
theorem c3xH3_root {Λ α t₀ : ℝ} {F : ℝ → ℝ} {X : Triple} {δ : ℝ}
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
        (topTripleNorm 3 (deltaJ t₀ δ) X+(zThree α (deltaJ t₀ δ) X).toReal) :=
  C3xH3_200.c3xH3_root hΛ hα hα1 hδ0 hF hFH hδ hX hr hw hp hz2 hz3

end CriticalCollapse.C3xH3Fix205
