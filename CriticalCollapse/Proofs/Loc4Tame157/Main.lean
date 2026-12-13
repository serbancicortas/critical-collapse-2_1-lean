module

public import CriticalCollapse.Proofs.Loc4Tame157.RadiusBounds
public import CriticalCollapse.Proofs.Loc4Tame157.LapseBounds
public import CriticalCollapse.Proofs.Loc4Tame157.ScalarBounds
public import CriticalCollapse.Proofs.Loc4Tame157.OperatorBounds
public import CriticalCollapse.Proofs.Loc4Tame157.Arithmetic

@[expose] public section
namespace CriticalCollapse.Loc4Tame157
open Set Abel Loc4 Loc4b GtCt14 Loc4D3 SmallSet2.Unique Flat _root_.CriticalCollapse.Inv

/-- Graph node LOC4-TAME, contract v2,:
under exactly the admissible ball, regularity, datum seminorm and lower-norm
hypotheses, Φ(X) has C^(m+1) × C^m × C^m regularity and its exact source
seminorm is at most κ_m + c_m L^(m+2) + b_m L δ ⟦X⟧_m. The constants
are the landed source formulas, depending only on m. All derivatives are within Δ_J. -/
theorem loc4Tame {m : ℕ} (hm : 3 ≤ m) {Λ t₀ δ M κ L : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)))
    (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M)
    (hδ : δ ≤ min 1 (Real.sqrt (2 * M))⁻¹)
    (hκ : (flatIntervalOrderSemi t₀ δ m F).toReal ≤ κ)
    (hLM : M + 1 ≤ L) (hX : X ∈ gtCt14Ball Λ t₀ δ F M)
    (hr : ContDiffOn ℝ (m + 1 : ℕ) X.1 (deltaJ t₀ δ))
    (hω : ContDiffOn ℝ m X.2.1 (deltaJ t₀ δ))
    (hφ : ContDiffOn ℝ m X.2.2 (deltaJ t₀ δ))
    (hLower : lowerTripleNorm (m - 1) (deltaJ t₀ δ) X ≤ L) :
    (ContDiffOn ℝ (m + 1 : ℕ) (gtCt14Map Λ t₀ δ F X).1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ m (gtCt14Map Λ t₀ δ F X).2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ m (gtCt14Map Λ t₀ δ F X).2.2 (deltaJ t₀ δ)) ∧
    topTripleNorm m (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X) ≤
      κ + (cConst m : ℝ) * L ^ (m + 2) +
        (bConst m : ℝ) * L * δ * topTripleNorm m (deltaJ t₀ δ) X := by
  refine ⟨loc4Tame_regular hΛ hF hM hδ hm hX hr hω hφ, ?_⟩
  have hL1 : 1 ≤ L := (lowerTripleNorm_le_iff.mp hLower).1
  by_cases hδ0 : 0 < δ
  · let T := topTripleNorm m (deltaJ t₀ δ) X
    have hT : 0 ≤ T := topTripleNorm_nonneg _ _ _
    have hb := Loc4Ball156.loc4Ball hΛ hF hM hδ hX
    have hRhalf : ∀ p ∈ deltaJ t₀ δ, 1 / 2 ≤ loc4R t₀ δ X.1 p :=
      fun p hp => (hb.2.2.2.1 p hp).2.2.1
    have hRpos : ∀ p ∈ deltaJ t₀ δ, 0 < loc4R t₀ δ X.1 p := by
      intro p hp
      linarith [hRhalf p hp]
    have hr0 : ∀ p ∈ deltaJ t₀ δ, |X.1 p| ≤ 1 :=
      fun p hp => (hb.1.2.2.2 p hp).1.trans (hb.1.2.2.2 p hp).2
    have hexp : ∀ p ∈ deltaJ t₀ δ, Real.exp (X.2.1 p) ≤ 2 :=
      fun p hp => (hb.2.2.2.2.1 p hp).le
    have hΛL : |Λ| ≤ L := by
      have hΛM := hb.2.2.2.2.2.2.1
      have hM4 : 4 ≤ M := by nlinarith [abs_nonneg Λ, sq_nonneg (fC2Norm t₀ δ F)]
      linarith
    obtain ⟨_, hrL, hωL, hφL, hRL, _hrT, hωT, hφT, hRT⟩ :=
      loc4Tame_inputBounds hδ0 hm hr hω hφ hLower
    have hR := (loc4Prod_R t₀ hδ0 m hr).1
    have hrb := loc4Tame_radiusBounds hδ0 hm hL1 hT hΛL hr hω hrL hωL hωT hr0 hexp
    have hwb := loc4Tame_lapseBounds hδ0 hm hL1 hT hΛL hω hφ hωL hφL hφT hexp
    have hnb := loc4Tame_scalarBounds hδ0 hm hL1 hT hR hφ hRL hφL hRT hφT hRhalf
    obtain ⟨hHr, hHw, hN⟩ := loc4Tame_sourcesRegular (Λ := Λ) hδ0 hm hr hω hφ hRpos
    have hop := loc4Tame_operatorBound hδ0 hm (loc4Tame_datumRegularity hX hφ) hκ hHr hHw hN
    apply loc4Tame_assemble hm hL1 hδ0.le (hδ.trans (min_le_left _ _)) hT
    apply hop.trans
    gcongr
    · exact hrb.1
    · exact hrb.2
    · exact hwb.1
    · exact hwb.2
    · exact hnb.1
    · exact hnb.2
  · have hδn : δ ≤ 0 := le_of_not_gt hδ0
    have he : (deltaJ t₀ δ).Subsingleton := by
      intro p hp q hq
      have hp1 := hp.1; have hp2 := hp.2.1; have hp3 := hp.2.2.1; have hp4 := hp.2.2.2
      have hq1 := hq.1; have hq2 := hq.2.1; have hq3 := hq.2.2.1; have hq4 := hq.2.2.2
      apply Prod.ext <;> linarith
    have hE : deltaJ t₀ δ = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have ha : ¬ AccPt p (Filter.principal (deltaJ t₀ δ)) := by
        rw [accPt_principal_iff_nhdsWithin]
        have hz : deltaJ t₀ δ \ {p} = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro q hq
          exact hq.2 (he hq.1 hp)
        simp [hz]
      have hp0 : p.1 = 0 := by linarith [hp.1, hp.2.1]
      have hp' : p = (0, p.2) := Prod.ext hp0 rfl
      have hone := (hX.2.1 p.2 (hp' ▸ hp)).2.1
      have hz : partialU (deltaJ t₀ δ) X.1 p = 0 := by
        simp [partialU, fderivWithin_zero_of_not_accPt ha]
      rw [hp'] at hz
      rw [hz] at hone
      norm_num at hone
    have hk0 : 0 ≤ κ := ENNReal.toReal_nonneg.trans hκ
    have hc0 : 0 ≤ (cConst m : ℝ) := cConst_nonneg m
    have hz : ∀ n f, fieldOrderNorm n (∅ : Set (ℝ × ℝ)) f = 0 := by
      intro n f
      simp [fieldOrderNorm, fieldOrderSet]
    simp only [hE, topTripleNorm, hz, mul_zero, add_zero]
    positivity

end CriticalCollapse.Loc4Tame157
