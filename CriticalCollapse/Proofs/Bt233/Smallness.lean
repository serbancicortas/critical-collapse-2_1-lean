module

public import CriticalCollapse.Proofs.P52gData3.Smallness

@[expose] public section
namespace CriticalCollapse.Bt233

/-- Graph node P:main-proposition-auxiliary-exterior-region#bootstrap-setup
(source L2056–2060): the gap delta<w absorbs the uniform P15 coefficient,
giving the better bootstrap constant one half, uniformly in derivative order. -/
theorem bootstrap_increment_absorption {w δ C : ℝ} (hδ : δ < w) :
    ∃ U : ℝ, 0 < U ∧ U ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ U → ∀ A V x : ℝ, 0 ≤ V →
        |x| ≤ C * ε ^ (A+w) * V →
        |x| ≤ (1/2 : ℝ) * V * ε ^ (A+δ) := by
  obtain ⟨U,hU,hU1,hsmall⟩ := P52gData.datar_smallness
    (sub_pos.mpr hδ) (by norm_num : (0 : ℝ) < 1/2) C
  refine ⟨U,hU,hU1,?_⟩
  intro ε hε hεU A V x hV hx
  have hp : ε ^ (A+w) = ε ^ (w-δ) * ε ^ (A+δ) := by
    rw [← Real.rpow_add hε]
    congr 1
    ring
  rw [hp] at hx
  calc
    |x| ≤ C * (ε ^ (w-δ) * ε ^ (A+δ)) * V := hx
    _ = (C * ε ^ (w-δ)) * (V * ε ^ (A+δ)) := by ring
    _ ≤ (1/2 : ℝ) * (V * ε ^ (A+δ)) :=
      mul_le_mul_of_nonneg_right (hsmall ε hε hεU) (by positivity)
    _ = _ := by ring

end CriticalCollapse.Bt233
