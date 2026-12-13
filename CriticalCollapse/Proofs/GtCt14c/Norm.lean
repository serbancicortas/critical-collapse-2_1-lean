module

public import CriticalCollapse.Proofs.GtCt14b.Step5

/-!
# GT-CT-14: the norm `‖F‖_{C²(J)}` and the FL-A bounds on `A[F]` over `Δ_J`

 (`𝐌 := 4(1 + |Λ| + ‖F‖²_{C²})`; free radius) with the norm
of FL-A: `‖F‖_{C²(J)}` is the max over orders `j ≤ 2` of
`sup_J |F^{(j)}|`, with within-`J` derivatives. It is `flatIntervalCmNorm t₀ δ 2 F`, read as a
real number (it is finite for `F ∈ C²(J)`). FL-A (`flACm3_orderSemi_le`) then bounds every ordered
within-`Δ_J` partial of `A[F]` of order `≤ 2` by `‖F‖_{C²(J)}`.
-/

@[expose] public section

namespace CriticalCollapse.GtCt14

open Set Filter Topology Abel Loc4 Loc4b S0R Flat
open scoped ENNReal

/-- `‖F‖_{C²(J)}`, `J = [t₀, t₀+δ]` (FL-A norm):
the maximum over `j ≤ 2` of `sup_J |F^{(j)}|` (within-`J` derivatives), as a real number. -/
noncomputable def fC2Norm (t₀ δ : ℝ) (F : ℝ → ℝ) : ℝ := (flatIntervalCmNorm t₀ δ 2 F).toReal

theorem fC2Norm_nonneg (t₀ δ : ℝ) (F : ℝ → ℝ) : 0 ≤ fC2Norm t₀ δ F := ENNReal.toReal_nonneg

theorem flatIntervalCmNorm_two_ne_top {t₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) : flatIntervalCmNorm t₀ δ 2 F ≠ ∞ := by
  unfold flatIntervalCmNorm
  have h : ∀ j : Fin (2 + 1), flatIntervalOrderSemi t₀ δ j.1 F ≠ ∞ := fun j =>
    flACm3_intervalOrderSemi_ne_top j.1 hδ (hF.of_le (by exact_mod_cast (by omega : j.1 ≤ 2)))
  refine ne_top_of_le_ne_top (b := ∑ j : Fin (2 + 1), flatIntervalOrderSemi t₀ δ j.1 F) ?_ ?_
  · exact ENNReal.sum_ne_top.2 (fun j _ => h j)
  · exact iSup_le fun j => Finset.single_le_sum
      (f := fun j : Fin (2 + 1) => flatIntervalOrderSemi t₀ δ j.1 F) (fun _ _ => zero_le)
      (Finset.mem_univ j)

/-- `|F^{(j)}| ≤ ‖F‖_{C²(J)}` on `J` for `j ≤ 2`. -/
theorem abs_iteratedDerivWithin_le_fC2Norm {t₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) {j : ℕ} (hj : j ≤ 2) {x : ℝ}
    (hx : x ∈ Icc t₀ (t₀ + δ)) :
    |iteratedDerivWithin j F (Icc t₀ (t₀ + δ)) x| ≤ fC2Norm t₀ δ F := by
  have h1 : ENNReal.ofReal |iteratedDerivWithin j F (Icc t₀ (t₀ + δ)) x| ≤
      flatIntervalCmNorm t₀ δ 2 F :=
    le_iSup_of_le (⟨j, by omega⟩ : Fin (2 + 1)) (le_iSup_of_le x (le_iSup_of_le hx le_rfl))
  exact (ENNReal.ofReal_le_iff_le_toReal (flatIntervalCmNorm_two_ne_top hδ hF)).1 h1

/-- FL-A (`flACm3_orderSemi_le`): every ordered within-`Δ_J` partial of `A[F]` of order `≤ 2`
is bounded by `‖F‖_{C²(J)}`. -/
theorem centreA_word_le {t₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) (w : List Bool) (hw : w.length ≤ 2) {p : ℝ × ℝ}
    (hp : p ∈ deltaJ t₀ δ) :
    |flatWordDerivative (deltaJ t₀ δ) w (centreA F) p| ≤ fC2Norm t₀ δ F := by
  have hsemi := flACm3_orderSemi_le (t₀ := t₀) w.length hδ (hF.of_le (by exact_mod_cast hw))
  have h1 : ENNReal.ofReal |flatWordDerivative (deltaJ t₀ δ) w (centreA F) p| ≤
      flatOrderSemi t₀ δ w.length (fun p => flatA F p.2 p.1) := by
    refine le_iSup_of_le w.get (le_iSup_of_le p (le_iSup_of_le hp ?_))
    rw [List.ofFn_get]
    rfl
  have h2 : flatIntervalOrderSemi t₀ δ w.length F ≤ flatIntervalCmNorm t₀ δ 2 F :=
    le_iSup_of_le (⟨w.length, by omega⟩ : Fin (2 + 1)) le_rfl
  exact (ENNReal.ofReal_le_iff_le_toReal (flatIntervalCmNorm_two_ne_top hδ hF)).1
    (h1.trans (hsemi.trans h2))

/-- FL-A, first order: `|∂ A[F]| ≤ ‖F‖_{C²(J)}` on `Δ_J`. -/
theorem centreA_pd_le {t₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) (d : Bool) {p : ℝ × ℝ} (hp : p ∈ deltaJ t₀ δ) :
    |pd (deltaJ t₀ δ) d (centreA F) p| ≤ fC2Norm t₀ δ F := by
  have h := centreA_word_le hδ hF [d] (by simp) hp
  cases d <;> exact h

/-- FL-A, second order: `|∂∂ A[F]| ≤ ‖F‖_{C²(J)}` on `Δ_J`. -/
theorem centreA_pd2_le {t₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) (d₁ d₂ : Bool) {p : ℝ × ℝ}
    (hp : p ∈ deltaJ t₀ δ) :
    |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ (centreA F)) p| ≤ fC2Norm t₀ δ F := by
  have h := centreA_word_le hδ hF [d₂, d₁] (by simp) hp
  cases d₁ <;> cases d₂ <;> exact h

end CriticalCollapse.GtCt14
