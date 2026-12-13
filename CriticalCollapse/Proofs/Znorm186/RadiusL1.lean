module

public import CriticalCollapse.Proofs.Znorm186.Algebra

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 CtxSmall3 CtxSmall CtxSmall2 SmallSet2 Loc4 Loc4b CentreExt DoubleNull

/-- Graph nodes CTX-L1 and CTX-MT2: the actual
radius-source first partial has Z norm at most `64k⁵(1+z₁)`, for either
coordinate direction, under only the source lower-order and level-one bounds. -/
theorem ctxL1_radiusSource_first_zNorm {Λ t₀ δ α k z₁ : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hα : 1/2 < α) (hα1 : α < 1)
    (hz₁ : 0 ≤ z₁)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hz : levelOneSize α (deltaJ t₀ δ) X ≤ ENNReal.ofReal z₁) :
    ∀ j : Bool, zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) j (radiusSource Λ X)) ≤
      ENNReal.ofReal (64*k^5*(1+z₁)) := by
  have hk := hκ.1
  have hk0 : 0 ≤ k := by linarith
  have hΛ := hκ.2.1
  have hR := ctxL1_radius_value hδ hδ1 hX hκ
  have hr1 := hκ.2.2.2.2.1
  have hr2 := hκ.2.2.2.2.2.1
  have hE := ctxL1_exp_zNorm hδ hδ1 hα hα1 hX hκ
  have hr := ctxL1_zNorm_le_four hδ hδ1 hα hα1 hk0
    (hX.1.of_le (by norm_num)) hR hr1
  have hω := (ctxL1_scalarLapse_zNorm hκ hz).2
  have hsum : ENNReal.ofReal k + ENNReal.ofReal z₁ = ENNReal.ofReal (k+z₁) :=
    (ENNReal.ofReal_add hk0 hz₁).symm
  have hD := uniqueDiffOn_deltaJ t₀ hδ
  intro j
  have hdr := ctxL1_zNorm_le_four hδ hδ1 hα hα1 hk0
    (GC3.pd_contDiffOn hD (hX.1.of_le (by norm_num)) j)
    (hr1 j) (fun i => hr2 i j)
  have hωj := hω j
  rw [hsum] at hωj
  have hprod' : zNorm α (deltaJ t₀ δ)
      (fun p => X.1 p * pd (deltaJ t₀ δ) j X.2.1 p) ≤
        ENNReal.ofReal (4*k*(k+z₁)) :=
    zNorm_mul_bound (by positivity) hr hωj
  have hinner := (zNorm_add α (deltaJ t₀ δ) _ _).trans (add_le_add hdr hprod')
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hinner
  have hfull := zNorm_mul3_le_real (α := α) (Ω := deltaJ t₀ δ)
    (2*|Λ|) (4*k^2) (4*k+4*k*(k+z₁)) _ _ (by positivity) hE hinner
  have hEq : EqOn (pd (deltaJ t₀ δ) j (radiusSource Λ X))
      (fun p => 2*|Λ| *Real.exp (X.2.1 p)*
        (pd (deltaJ t₀ δ) j X.1 p + X.1 p*pd (deltaJ t₀ δ) j X.2.1 p))
      (deltaJ t₀ δ) := by
    intro p hp
    cases j
    · exact gtCt14Uniqueness_radiusSourceDerivative hδ hX (0,1) hp
    · exact gtCt14Uniqueness_radiusSourceDerivative hδ hX (1,0) hp
  rw [zNorm_congr hEq]
  refine hfull.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*|Λ|)]
  have hΛ' : 2*|Λ| *(4*k^2*(4*k+4*k*(k+z₁))) ≤
      2*k*(4*k^2*(4*k+4*k*(k+z₁))) := by gcongr
  have hinner' : 4*k+4*k*(k+z₁) ≤ 8*k^2*(1+z₁) := by
    have hkk : k ≤ k^2 := by nlinarith [sq_nonneg (k-1)]
    nlinarith [mul_nonneg hz₁ (show 0 ≤ k^2-k by linarith)]
  calc _ ≤ 2*k*(4*k^2*(4*k+4*k*(k+z₁))) := hΛ'
    _ ≤ 2*k*(4*k^2*(8*k^2*(1+z₁))) := by gcongr
    _ = _ := by ring

end CriticalCollapse.Znorm186
