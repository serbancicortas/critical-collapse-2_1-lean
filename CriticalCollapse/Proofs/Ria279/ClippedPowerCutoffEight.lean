module

public import CriticalCollapse.Proofs.Riabc272.Threshold
public import CriticalCollapse.Proofs.Riabc272.Uniform

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Riabc272

/-- Graph node R63B-3-SRC-CLIPPED (RR-63B-STEPS L150,L158):
positive continuous power margins on a compact parameter set give a common
cutoff, chosen before the initial time or epsilon. -/
theorem r63b3srcClipped_powerCutoff8 {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    {A b : ℝ × ℝ → ℝ} (hA : ContinuousOn A S) (hb : ContinuousOn b S)
    (hAp : ∀ p ∈ S, 0 < A p) (hbp : ∀ p ∈ S, 0 < b p) :
    ∃ U > 0, U ≤ 1 ∧ ∀ p ∈ S, ∀ x : ℝ, 0 ≤ x → x ≤ U → A p*x^(b p) ≤ 1 := by
  let B := fun p => (1/A p)^(1/b p)
  have hBc : ContinuousOn B S := by
    intro p hp
    exact (continuousWithinAt_const.div (hA p hp) (hAp p hp).ne').rpow
      (continuousWithinAt_const.div (hb p hp) (hbp p hp).ne') (Or.inl (ne_of_gt (div_pos zero_lt_one (hAp p hp))))
  have hBp : ∀ p ∈ S, 0 < B p := by intro p hp; dsimp [B]; exact Real.rpow_pos_of_pos (div_pos zero_lt_one (hAp p hp)) _
  by_cases hne : S.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hS.exists_isMinOn hne hBc
    refine ⟨min 1 (B p),lt_min zero_lt_one (hBp p hp),min_le_left _ _,?_⟩
    intro q hq x hx hxU
    exact riaBc_power_cutoff (hAp q hq) (hbp q hq) hx
      (hxU.trans ((min_le_right _ _).trans (hmin hq)))
  · exact ⟨1,zero_lt_one,le_rfl,fun p hp => (hne ⟨p,hp⟩).elim⟩

end CriticalCollapse.Ria279
