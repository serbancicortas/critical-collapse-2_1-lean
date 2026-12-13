module

public import CriticalCollapse.Proofs.Znorm186.SourceOrderH3
public import CriticalCollapse.Proofs.Znorm186.FactorsL1

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 Abel Loc4 Loc4b GtCt14 Loc4Tame157 Loc4Inv163 Flat CtxSmall3 SmallSet2.Unique
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3X-H3: every actual unsmoothed
source term has Z seminorm at most 3 delta^(1-beta) U. The classical
source estimates are instantiated from the amended admissible ball. -/
theorem c3xH3_unsmoothed {Λ α t₀ δ : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀+δ)))
    (hδ : δ ≤ delta3X Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F))
    (hX : X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ (kappa2 t₀ δ F)))
    (hr : ContDiffOn ℝ 4 X.1 (deltaJ t₀ δ)) (hω : ContDiffOn ℝ 3 X.2.1 (deltaJ t₀ δ))
    (hφ : ContDiffOn ℝ 3 X.2.2 (deltaJ t₀ δ)) :
    (∀ i j : Bool, zSemi α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) i (pd (deltaJ t₀ δ) j (radiusSource Λ X))) ≤
      ENNReal.ofReal (3*δ^(1-(α-1/2))*(8*bigL2 Λ (kappa2 t₀ δ F)*topTripleNorm 3 (deltaJ t₀ δ) X+400*bigL2 Λ (kappa2 t₀ δ F)^4))) ∧
    (∀ i : Bool, zSemi α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) i (lapseSource Λ t₀ δ X)) ≤
      ENNReal.ofReal (3*δ^(1-(α-1/2))*(8*bigL2 Λ (kappa2 t₀ δ F)*topTripleNorm 3 (deltaJ t₀ δ) X+400*bigL2 Λ (kappa2 t₀ δ F)^4))) ∧
    (∀ i : Bool, zSemi α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) i (scalarSource t₀ δ X)) ≤
      ENNReal.ofReal (3*δ^(1-(α-1/2))*(8*bigL2 Λ (kappa2 t₀ δ F)*topTripleNorm 3 (deltaJ t₀ δ) X+400*bigL2 Λ (kappa2 t₀ δ F)^4))) := by
  have hF2 : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)) := hF.of_le (by norm_num)
  have hκ2 : fC2Norm t₀ δ F ≤ kappa2 t₀ δ F := le_max_right _ _
  have hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ bigM2 Λ (kappa2 t₀ δ F) := by
    have h0 := fC2Norm_nonneg t₀ δ F
    unfold bigM2
    have : fC2Norm t₀ δ F ^ 2 ≤ kappa2 t₀ δ F ^ 2 := by gcongr
    linarith
  have hδ1 : δ ≤ min 1 (Real.sqrt (2 * bigM2 Λ (kappa2 t₀ δ F)))⁻¹ := by
    unfold delta3X deltaH2 at hδ
    exact le_min (hδ.trans ((min_le_left _ _).trans (min_le_left _ _)))
      (hδ.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))))
  let D := deltaJ t₀ δ
  let U := 8*bigL2 Λ (kappa2 t₀ δ F)*topTripleNorm 3 D X+400*bigL2 Λ (kappa2 t₀ δ F)^4
  have hu := uniqueDiffOn_deltaJ t₀ hδ0
  have hc := isCompact_deltaJ t₀ δ
  have hcl := subset_closure_interior_deltaJ t₀ hδ0
  have hb := Loc4Ball156.loc4Ball hΛ hF2 hM hδ1 hX
  have hRpos : ∀ p ∈ D, 0 < loc4R t₀ δ X.1 p := by
    intro p hp
    have hh := (hb.2.2.2.1 p hp).2.2.1
    linarith
  obtain ⟨cR,cW,cN⟩ := loc4Tame_sourcesRegular (Λ := Λ) hδ0 (m := 3) le_rfl hr hω hφ hRpos
  obtain ⟨bR,bW,bN⟩ := c3xH3_sourceOrderBounds hΛ hδ0 hF hδ hX hr hω hφ
  have hδunit : δ ≤ 1 := hδ1.trans (min_le_left _ _)
  have hsemi {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g D)
      (hfirst : ∀ k : Bool, ∀ p ∈ D, |pd D k g p| ≤ U) :
      zSemi α D g ≤ ENNReal.ofReal (3*δ^(1-(α-1/2))*U) := by
    have hh := (c3xZ1_lipschitz t₀ δ α hδ0 hδunit hα hα1 g hg).1
    refine hh.trans ((mul_le_mul' le_rfl (ctxL1_c1Semi_le hfirst)).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
  refine ⟨?_,?_,?_⟩
  · intro i j
    apply hsemi (GC3.pd_contDiffOn hu (GC3.pd_contDiffOn hu cR j) i)
    intro k p hp
    exact (abs_foldr_pd_le_orderNorm hc hu hcl cR [k,i,j] rfl hp).trans bR
  · intro i
    apply hsemi (GC3.pd_contDiffOn hu cW i)
    intro k p hp
    exact (abs_foldr_pd_le_orderNorm hc hu hcl cW [k,i] rfl hp).trans bW
  · intro i
    apply hsemi (GC3.pd_contDiffOn hu cN i)
    intro k p hp
    exact (abs_foldr_pd_le_orderNorm hc hu hcl cN [k,i] rfl hp).trans bN

end CriticalCollapse.Znorm186
