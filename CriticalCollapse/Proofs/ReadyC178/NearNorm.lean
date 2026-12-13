module

public import Mathlib
public import CriticalCollapse.Proofs.ReadyC178.NearCongr

@[expose] public section

namespace CriticalCollapse.ReadyC178

open Set GtCt14 Flat

/-- Within-interval derivatives of a `C²` function on a sub-interval agree with those on the
larger interval (orders `≤ 2`). -/
theorem iteratedDerivWithin_subinterval {t₀ δ a s : ℝ} (hδ : 0 < δ) (hs : 0 < s)
    (h : Icc a (a + s) ⊆ Icc t₀ (t₀ + δ)) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) :
    ∀ j : ℕ, j ≤ 2 → ∀ x ∈ Icc a (a + s),
      iteratedDerivWithin j F (Icc a (a + s)) x = iteratedDerivWithin j F (Icc t₀ (t₀ + δ)) x := by
  intro j
  induction j with
  | zero => intro _ x _; simp
  | succ j ih =>
    intro hj x hx
    have hu : UniqueDiffOn ℝ (Icc t₀ (t₀ + δ)) := uniqueDiffOn_Icc (by linarith)
    have hu' : UniqueDiffOn ℝ (Icc a (a + s)) := uniqueDiffOn_Icc (by linarith)
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ]
    have hd : DifferentiableWithinAt ℝ (iteratedDerivWithin j F (Icc t₀ (t₀ + δ)))
        (Icc t₀ (t₀ + δ)) x :=
      (hF.differentiableOn_iteratedDerivWithin (by exact_mod_cast (by omega : j < 2)) hu) x (h hx)
    rw [derivWithin_congr (fun y hy => ih (by omega) y hy) (ih (by omega) x hx)]
    exact derivWithin_subset h (hu' x hx) hd

/-- `‖F‖_{C²(J')} ≤ ‖F‖_{C²(J)}` for `J' ⊆ J`. -/
theorem fC2Norm_subinterval {t₀ δ a s : ℝ} (hδ : 0 < δ) (hs : 0 < s)
    (h : Icc a (a + s) ⊆ Icc t₀ (t₀ + δ)) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) : fC2Norm a s F ≤ fC2Norm t₀ δ F := by
  unfold fC2Norm
  refine ENNReal.toReal_mono (flatIntervalCmNorm_two_ne_top hδ hF) ?_
  unfold flatIntervalCmNorm flatIntervalOrderSemi
  refine iSup_le fun j => iSup_le fun x => iSup_le fun hx => ?_
  rw [iteratedDerivWithin_subinterval hδ hs h hF j (by omega) x hx]
  exact le_iSup_of_le j (le_iSup_of_le x (le_iSup_of_le (h hx) le_rfl))

end CriticalCollapse.ReadyC178
