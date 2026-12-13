module

public import CriticalCollapse.Proofs.Loc4Inv163.Bridge
public import CriticalCollapse.Proofs.ReadyD179.Consts

/-!
# C3X-H3, first clause: `⟦Φ(X)⟧₃ ≤ κ₃ + 570 L₂⁵ + 15 L₂ δ T`

Source: L.347-351 (first bullet "LOC4-TAME, m = 3").
-/

@[expose] public section
namespace CriticalCollapse.ReadyD179
open Set Abel Loc4 Loc4b GtCt14 Loc4Tame157 Loc4Inv163 Flat

theorem flatIntervalCmNorm_three_ne_top {t₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ))) : flatIntervalCmNorm t₀ δ 3 F ≠ ⊤ := by
  unfold flatIntervalCmNorm
  have h : ∀ j : Fin (3 + 1), flatIntervalOrderSemi t₀ δ j.1 F ≠ ⊤ := fun j =>
    flACm3_intervalOrderSemi_ne_top j.1 hδ (hF.of_le (by exact_mod_cast (by omega : j.1 ≤ 3)))
  refine ne_top_of_le_ne_top (b := ∑ j : Fin (3 + 1), flatIntervalOrderSemi t₀ δ j.1 F) ?_ ?_
  · exact ENNReal.sum_ne_top.2 (fun j _ => h j)
  · exact iSup_le fun j => Finset.single_le_sum
      (f := fun j : Fin (3 + 1) => flatIntervalOrderSemi t₀ δ j.1 F) (fun _ _ => zero_le)
      (Finset.mem_univ j)

/-- Graph node C3X-H3, first conclusion clause: for `Λ < 0`, `α ∈ (1/2,1)`,
`0 < δ ≤ δ_{3X}`, `F ∈ C³(J)` and `X ∈ 𝔅(𝐌) ∩ C⁴ × C³ × C³` (`𝐌 = 4(1+|Λ|+κ₂²)`, `κ₂ = max(1,‖F‖_{C²})`),
with `T := ⟦X⟧₃` and `L₂ = 𝐌+1`:
`⟦Φ(X)⟧₃ ≤ κ₃ + 570 L₂⁵ + 15 L₂ δ T` (LOC4-TAME at `m = 3`). The clause needs neither
`Z₂(X) ≤ Z₂*` nor `Z₃(X) < ∞`, nor Hölder regularity of `F'''`. All derivatives are within `Δ_J`. -/
theorem c3xH3_tameClause {Λ α t₀ δ : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hδ0 : 0 < δ) (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ)))
    (hδ : δ ≤ delta3X Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F))
    (hX : X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ (kappa2 t₀ δ F)))
    (hr : ContDiffOn ℝ 4 X.1 (deltaJ t₀ δ)) (hω : ContDiffOn ℝ 3 X.2.1 (deltaJ t₀ δ))
    (hφ : ContDiffOn ℝ 3 X.2.2 (deltaJ t₀ δ)) :
    topTripleNorm 3 (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X) ≤
      kappa3 t₀ δ F + 570 * bigL2 Λ (kappa2 t₀ δ F) ^ 5 +
        15 * bigL2 Λ (kappa2 t₀ δ F) * δ * topTripleNorm 3 (deltaJ t₀ δ) X := by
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
  have hlow := lowOrder_of_ball hδ0 hΛ hF2 hM hδ1 hX
  have hM4 : 4 ≤ bigM2 Λ (kappa2 t₀ δ F) := by
    unfold bigM2; nlinarith [abs_nonneg Λ, sq_nonneg (kappa2 t₀ δ F)]
  have hL1 : 1 ≤ bigL2 Λ (kappa2 t₀ δ F) := by unfold bigL2; linarith
  have hLower : lowerTripleNorm 2 (deltaJ t₀ δ) X ≤ bigL2 Λ (kappa2 t₀ δ F) := by
    refine lowerNorm_le hδ0 (n := 2) (hr.of_le (by norm_num)) (hω.of_le (by norm_num)) (hφ.of_le (by norm_num)) hL1
      (fun i hi => (hlow.1 i hi).trans (by unfold bigL2; exact le_rfl))
      (fun i hi => (hlow.2.1 i hi).trans (by unfold bigL2; exact le_rfl))
      (fun i hi => (hlow.2.2 i hi).trans (by unfold bigL2; exact le_rfl))
      (fun i hi3 hi2 => by omega)
  have hκ3 : (flatIntervalOrderSemi t₀ δ 3 F).toReal ≤ kappa3 t₀ δ F := by
    refine le_trans ?_ (le_max_right _ _)
    refine ENNReal.toReal_mono (flatIntervalCmNorm_three_ne_top hδ0 hF) ?_
    exact le_iSup (fun j : Fin (3 + 1) => flatIntervalOrderSemi t₀ δ j.1 F) (⟨3, by omega⟩)
  have h := loc4Tame (m := 3) le_rfl hΛ hF2 hM hδ1 hκ3 (le_refl _) hX hr hω hφ hLower
  have hc := (Loc4.loc4_c3_b3).1
  have hb := (Loc4.loc4_c3_b3).2.2.2.1
  rw [hc, hb] at h
  have := h.2
  simpa [bigL2] using this

end CriticalCollapse.ReadyD179
