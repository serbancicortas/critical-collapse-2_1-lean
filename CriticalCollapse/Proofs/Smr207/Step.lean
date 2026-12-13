module

public import CriticalCollapse.Proofs.Smr207.Glue

@[expose] public section

namespace CriticalCollapse.Smr207

open Set LocRi191

/-- Graph node GT-23#stepping-bootstrap: for a maximal
development `D` (with `Λ < 0`), a rectangle `R = [u₁,u₂] × [v₁,v₂]` in the domain of dependence
with left and bottom edges in `D` and `r₀ = inf_{R ∩ D} r > 0`:
`s* = sup {s : the stepped solution exists on [u₁,s] × [v₁,v₂] with r ≥ r₀/2} = u₂`; the stepped
solution exists on all of `R` with `r ≥ r₀/2`; on `R` the stepped radius is `≥ r₀`, the open
rectangle `(u₁,u₂) × (v₁,v₂)` lies in `D`, and the stepped fields agree with those of `D` on
`D ∩ R`. -/
theorem gt23_steppingBootstrap {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ : ℝ}
    {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ rIn φd D Ω r φ) (hΛ : Λ < 0)
    (hu : u₁ < u₂) (hv : v₁ < v₂)
    (hRT : Icc u₁ u₂ ×ˢ Icc v₁ v₂ ⊆ domainOfDependence rIn)
    (hL : {u₁} ×ˢ Icc v₁ v₂ ⊆ D) (hB : Icc u₁ u₂ ×ˢ {v₁} ⊆ D)
    (hgap : 0 < sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D))) :
    sSup (rectangleStepTimes k Λ u₁ u₂ v₁ v₂
        (sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D))) Ω r φ) = u₂ ∧
      u₂ ∈ rectangleStepTimes k Λ u₁ u₂ v₁ v₂
        (sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D))) Ω r φ ∧
      ∃ X : RectangleStep k Λ u₁ u₂ v₁ v₂
          (sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D))) Ω r φ,
        (∀ p ∈ Icc u₁ u₂ ×ˢ Icc v₁ v₂,
          sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D)) ≤ X.radius p) ∧
        Ioo u₁ u₂ ×ˢ Ioo v₁ v₂ ⊆ D ∧
        EqOn Ω X.lapse (D ∩ (Icc u₁ u₂ ×ˢ Icc v₁ v₂)) ∧
        EqOn r X.radius (D ∩ (Icc u₁ u₂ ×ˢ Icc v₁ v₂)) ∧
        EqOn φ X.scalar (D ∩ (Icc u₁ u₂ ×ˢ Icc v₁ v₂)) := by
  set r₀ := sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D)) with hr₀def
  set S := rectangleStepTimes k Λ u₁ u₂ v₁ v₂ r₀ Ω r φ with hSdef
  obtain ⟨h, hh, hnext⟩ := gt23_actual_nextStrip hmax hΛ hu hv hRT hL hB hgap
  have hne : S.Nonempty := gt23_stepTimes_nonempty hmax.1 hu hv hRT hL hgap
  have hsub : S ⊆ Icc u₁ u₂ := fun s hs => ⟨hs.1.le, hs.2.1⟩
  have hstep : ∀ s ∈ S, min u₂ (s + h / 2) ∈ S := by
    intro s hs
    obtain ⟨hs1, hs2, ⟨X⟩⟩ := hs
    by_cases hsu : s = u₂
    · have : min u₂ (s + h / 2) = s := by
        rw [hsu]; exact min_eq_left (by linarith)
      rw [this]
      exact ⟨hs1, hs2, ⟨X⟩⟩
    · have hslt : s < u₂ := lt_of_le_of_ne hs2 hsu
      set b := min u₂ (s + h / 2) with hb
      set a := max u₁ (s - h / 2) with ha
      have hsb : s < b := lt_min hslt (by linarith)
      have hbu : b ≤ u₂ := min_le_left _ _
      have hua : u₁ ≤ a := le_max_left _ _
      have has : a < s := max_lt hs1 (by linarith)
      have hbs : b ≤ s + h / 2 := min_le_right _ _
      have has2 : s - h / 2 ≤ a := le_max_right _ _
      obtain ⟨Y, hY, hpos, hYL, hYB⟩ := hnext s hs1 hs2 X a b hua has (by linarith) hbu
        (by linarith)
      have hΩd : ∀ u ∈ Icc a b, 0 < Ω (u, v₁) := by
        intro u hu'
        have hD : (u, v₁) ∈ D := hB ⟨⟨hua.trans hu'.1, hu'.2.trans hbu⟩, rfl⟩
        exact hmax.1.2.2.2.2.2.1.2.2.2.2.2.1 _ hD
      have hY' := step_strip_glue (Ωd := Ω) (rd := r) (φd := φ) (r₀ := r₀)
        (by linarith) hua has hsb hv X hY hpos hYL hYB hΩd
      exact ⟨hs1.trans hsb, hbu, hY'⟩
  have hsup : sSup S = u₂ := gt23_stepping_supremum hne hsub (by linarith : 0 < h / 2) hstep
  have hmem : u₂ ∈ S := by
    obtain ⟨s, hs, hclose⟩ := exists_lt_of_lt_csSup hne
      (show sSup S - h / 2 < sSup S by linarith)
    have h1 := hstep s hs
    have : min u₂ (s + h / 2) = u₂ := min_eq_left (by rw [hsup] at hclose; linarith)
    rwa [this] at h1
  obtain ⟨-, -, ⟨X⟩⟩ := hmem
  refine ⟨hsup, ⟨hu, le_rfl, ⟨X⟩⟩, X, ?_, ?_, ?_⟩
  · exact gt23_step_radius_boost hmax hu hv le_rfl hRT hL hB hgap X
  · exact (gt23_step_interior_in_maximal hmax hu.le hv.le le_rfl hRT hL hB hgap X).1
  · exact gt23_step_overlap hmax.1 le_rfl hRT hgap X

end CriticalCollapse.Smr207
