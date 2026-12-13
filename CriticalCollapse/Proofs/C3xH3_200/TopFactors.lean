module

public import CriticalCollapse.Proofs.C3xH3_200.Factors

@[expose] public section
namespace CriticalCollapse.C3xH3_200
open Set ZClass ReadyD179 Znorm186 Loc4 Loc4b Flat Abel GtCt14 Loc4Tame157
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3X-H3: top jets have their sup norm plus their source Z maximum. -/
theorem top_jet_norm {t₀ δ α T Z : ℝ} {n : ℕ} {f : ℝ × ℝ → ℝ}
    (hδ : 0 < δ) (hT : 0 ≤ T) (hZ : 0 ≤ Z)
    (hf : ContDiffOn ℝ n f (deltaJ t₀ δ))
    (hn : fieldOrderNorm n (deltaJ t₀ δ) f ≤ T)
    (hz : zTop n α (deltaJ t₀ δ) f ≤ ENNReal.ofReal Z)
    (w : List Bool) (hw : w.length = n) :
    zNorm α (deltaJ t₀ δ) (w.foldr (fun b g => pd (deltaJ t₀ δ) b g) f) ≤ ENNReal.ofReal (T+Z) := by
  have hs := foldr_zSemi_le_size (deltaJ t₀ δ) α w f
  rw [hw,weightedSize_eq_zTop] at hs
  have hp : supNorm (deltaJ t₀ δ) (w.foldr (fun b g => pd (deltaJ t₀ δ) b g) f) ≤ ENNReal.ofReal T := by
    refine supNorm_le_ofReal fun p hp => ?_
    exact (abs_foldr_pd_le_orderNorm (isCompact_deltaJ t₀ δ) (uniqueDiffOn_deltaJ t₀ hδ)
      (subset_closure_interior_deltaJ t₀ hδ) hf w hw hp).trans hn
  exact (add_le_add hp (hs.trans hz)).trans_eq (ENNReal.ofReal_add hT hZ).symm

/-- Graph node C3X-H3: all actual top field factors are bounded affinely in T and Z3. -/
theorem c3xH3_topFieldJets {t₀ δ α Z : ℝ} {X : Triple}
    (hδ : 0 < δ) (hZ : 0 ≤ Z)
    (hr : ContDiffOn ℝ 4 X.1 (deltaJ t₀ δ))
    (hw : ContDiffOn ℝ 3 X.2.1 (deltaJ t₀ δ))
    (hp : ContDiffOn ℝ 3 X.2.2 (deltaJ t₀ δ))
    (hz : zThree α (deltaJ t₀ δ) X ≤ ENNReal.ofReal Z) :
    (∀ w : List Bool, w.length = 4 → zNorm α (deltaJ t₀ δ)
      (w.foldr (fun b g => pd (deltaJ t₀ δ) b g) X.1) ≤
      ENNReal.ofReal (topTripleNorm 3 (deltaJ t₀ δ) X+Z)) ∧
    (∀ w : List Bool, w.length = 3 → zNorm α (deltaJ t₀ δ)
      (w.foldr (fun b g => pd (deltaJ t₀ δ) b g) X.2.1) ≤
      ENNReal.ofReal (topTripleNorm 3 (deltaJ t₀ δ) X+Z)) ∧
    (∀ w : List Bool, w.length = 3 → zNorm α (deltaJ t₀ δ)
      (w.foldr (fun b g => pd (deltaJ t₀ δ) b g) X.2.2) ≤
      ENNReal.ofReal (topTripleNorm 3 (deltaJ t₀ δ) X+Z)) := by
  have hT := topTripleNorm_nonneg 3 (deltaJ t₀ δ) X
  have nr := fieldOrderNorm_nonneg 4 (deltaJ t₀ δ) X.1
  have nw := fieldOrderNorm_nonneg 3 (deltaJ t₀ δ) X.2.1
  have np := fieldOrderNorm_nonneg 3 (deltaJ t₀ δ) X.2.2
  refine ⟨?_,?_,?_⟩
  · exact top_jet_norm hδ hT hZ hr (by dsimp [topTripleNorm]; linarith)
      ((le_self_add.trans le_self_add).trans hz)
  · exact top_jet_norm hδ hT hZ hw (by dsimp [topTripleNorm]; linarith)
      ((le_add_self.trans le_self_add).trans hz)
  · exact top_jet_norm hδ hT hZ hp (by dsimp [topTripleNorm]; linarith) (le_add_self.trans hz)

/-- Graph node C3X-H3: the third averaged-radius derivative is the average of a fourth radius derivative. -/
theorem avgRadius_third_formula {t₀ δ : ℝ} (hδ : 0 < δ)
    {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 4 r (deltaJ t₀ δ)) (i j k : Bool) :
    EqOn (pd (deltaJ t₀ δ) i (pd (deltaJ t₀ δ) j (pd (deltaJ t₀ δ) k (loc4R t₀ δ r))))
      (avgI (((if k then 1 else 0)+(if j then 1 else 0))+(if i then 1 else 0))
        (pd (deltaJ t₀ δ) i (pd (deltaJ t₀ δ) j (pd (deltaJ t₀ δ) k (pd (deltaJ t₀ δ) true r)))))
      (deltaJ t₀ δ) := by
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hr1 := GC3.pd_contDiffOn hu hr true
  have hr2 := GC3.pd_contDiffOn hu hr1 k
  have hr3 := GC3.pd_contDiffOn hu hr2 j
  intro p hp
  rw [GC3.pd_congr (avgRadius_second_formula hδ (hr.of_le (by norm_num)) j k) i hp]
  exact pd_avgI hδ _ hr3 i hp

/-- Graph node C3X-H3: all third R factors have the exact bound T+3Z3. -/
theorem avgRadius_third_zNorm {t₀ δ α T Z : ℝ} (hδ : 0 < δ) (hα : 1/2 < α)
    (hT : 0 ≤ T) (hZ : 0 ≤ Z) {r : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 4 r (deltaJ t₀ δ))
    (hn : fieldOrderNorm 4 (deltaJ t₀ δ) r ≤ T)
    (hz : zTop 4 α (deltaJ t₀ δ) r ≤ ENNReal.ofReal Z) (i j k : Bool) :
    zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) i (pd (deltaJ t₀ δ) j (pd (deltaJ t₀ δ) k (loc4R t₀ δ r)))) ≤
      ENNReal.ofReal (T+3*Z) := by
  let D := deltaJ t₀ δ
  let a : ℕ := ((if k then 1 else 0)+(if j then 1 else 0))+(if i then 1 else 0)
  let f := pd D i (pd D j (pd D k (pd D true r)))
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hf : ContDiffOn ℝ 0 f D := foldr_regular hu [i,j,k,true] 0 hr
  have hsup : ∀ p ∈ D, |f p| ≤ T := by
    intro p hp
    exact (abs_foldr_pd_le_orderNorm (isCompact_deltaJ t₀ δ) hu
      (subset_closure_interior_deltaJ t₀ hδ) hr [i,j,k,true] rfl hp).trans hn
  have hs := foldr_zSemi_le_size D α [i,j,k,true] r
  rw [weightedSize_eq_zTop] at hs
  have hs' : zSemi α D f ≤ ENNReal.ofReal Z := hs.trans hz
  have hb := (c3xZ3_rhoAvg t₀ δ α a hα (by positivity) f hf.continuousOn
    (lt_of_le_of_lt hs' ENNReal.ofReal_lt_top)).2.2.2.1
  rw [zNorm_congr (avgRadius_third_formula hδ hr i j k)]
  have hn' : supNorm D (avgI a f) ≤ ENNReal.ofReal T := supNorm_le_ofReal
    (fun _ hp => abs_avgI_le (rhoStar_deltaJ t₀ δ) a hsup hp)
  rw [← CtxSmall3.avgI_eq_rhoAvg] at hb
  change supNorm D (avgI a f)+zSemi α D (avgI a f) ≤ _
  refine (add_le_add hn' (hb.trans (mul_le_mul' le_rfl hs'))).trans_eq ?_
  rw [show (3:ENNReal) = ENNReal.ofReal (3:ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add hT (by positivity)]

end CriticalCollapse.C3xH3_200
