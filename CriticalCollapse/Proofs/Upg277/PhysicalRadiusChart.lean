module

public import CriticalCollapse.Proofs.Pers270.AreaDatum

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4b YClass CextO2 BdBondi
open scoped ENNReal

/-- Graph node C3-UPG(iv), full physical radius chart
(619–622): persistence and (K) give the actual
translated radius map a positive uniform slope and a uniform C3 cap.
The cap contains no third-order scalar or fourth-order radius size. -/
theorem c3Upg_physicalRadius_low_chart {Λ R a α K C u t : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (ha : 0 ≤ a) (hK : 1 ≤ K) (ht : 0 < t)
    (hD : centreTriangle 0 t ⊆ lowerRegion a D)
    (hC : 0 ≤ C) (hTop : truncatedTopTwo α t Ω r φ ≤ ENNReal.ofReal C)
    (hu : u ∈ Ico 0 t) :
    let l := t-u
    let χ := fun x => r (u,u+x)
    let H := a*K+K+|geometryBound K a (|Λ|)|+C
    ContDiffOn ℝ 3 χ (Icc 0 l) ∧ ckNorm 3 l χ ≤ H ∧
      ∀ x ∈ Icc 0 l,
        K⁻¹ ≤ derivWithin χ (Icc 0 l) x ∧ derivWithin χ (Icc 0 l) x ≤ K ∧
        |iteratedDerivWithin 2 χ (Icc 0 l) x| ≤ H ∧
        |iteratedDerivWithin 3 χ (Icc 0 l) x| ≤ H := by
  dsimp only
  let l := t-u
  let χ := fun x => r (u,u+x)
  have hl : 0 < l := sub_pos.mpr hu.2
  have hm : ∀ x ∈ Icc (0:ℝ) l, (u,u+x) ∈ lowerRegion a D := by
    intro x hx
    exact hD ⟨hu.1,by linarith [hx.1],by dsimp [l] at hx; linarith [hx.2]⟩
  have hr := hdev.2.2.2.2.2.1.2.2.2.1
  have hχ : ContDiffOn ℝ 3 χ (Icc 0 l) :=
    hr.comp (by fun_prop) (fun x hx => (hm x hx).2.2.2)
  have hn := Pers270.ctxPers_radius_norm hdev hb ha (zero_le_one.trans hK) ht hD hC hTop hu
  refine ⟨hχ,hn,?_⟩
  intro x hx
  have hline : HasDerivWithinAt (fun x : ℝ => ((u,u+x) : ℝ × ℝ)) (0,1) (Icc 0 l) x := by
    simpa using ((hasDerivAt_const x u).prodMk
      ((hasDerivAt_const x u).add (hasDerivAt_id x))).hasDerivWithinAt
  have hh := (hr.differentiableOn (by norm_num) _ (hm x hx).2.2.2).hasFDerivWithinAt.comp_hasDerivWithinAt
    x hline (fun x hx => (hm x hx).2.2.2)
  have he : derivWithin χ (Icc 0 l) x = partialV D r (u,u+x) :=
    hh.derivWithin (uniqueDiffOn_Icc hl x hx)
  refine ⟨?_,?_,(abs_le_ckNorm hχ (by norm_num : 2 ≤ 3) hx).trans hn,
    (abs_le_ckNorm hχ le_rfl hx).trans hn⟩
  · rw [he]
    exact hb.radiusVLower _ (hm x hx)
  · rw [he]
    exact hb.radiusVUpper _ (hm x hx)

end CriticalCollapse.Upg277
