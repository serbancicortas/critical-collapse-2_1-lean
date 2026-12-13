module

public import CriticalCollapse.Proofs.MgEndB.Radial

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set

/-- MASS-GAP L708–717, an incoming-generator comparison: an integrable
power bound controlled by the decreasing radius has an explicit primitive,
including the terminal centre. Only interior derivatives are needed. -/
theorem incoming_radius_variation {f rad fp rp : ℝ → ℝ} {l b C E α : ℝ}
    (hlb : l ≤ b) (hα : 0 < α)
    (hfc : ContinuousOn f (Icc l b)) (hrc : ContinuousOn rad (Icc l b))
    (hrb : rad b = 0)
    (hrpos : ∀ t ∈ Ioo l b, 0 < rad t)
    (hfd : ∀ t ∈ Ioo l b, HasDerivAt f (fp t) t)
    (hrd : ∀ t ∈ Ioo l b, HasDerivAt rad (rp t) t)
    (hbound : ∀ t ∈ Ioo l b,
      |fp t| ≤ -(rp t) * (C * rad t ^ (-1 + α) + E)) :
    |f b - f l| ≤ C / α * rad l ^ α + E * rad l := by
  let F : ℝ → ℝ := fun t => C / α * rad t ^ α + E * rad t
  have hFc : ContinuousOn F (Icc l b) :=
    ((hrc.rpow_const (fun _ _ => Or.inr hα.le)).const_mul (C / α)).add (hrc.const_mul E)
  have hFd : ∀ t ∈ Ioo l b,
      HasDerivAt F ((C * rad t ^ (-1 + α) + E) * rp t) t := by
    intro t ht
    have hh := (((hrd t ht).rpow_const (p := α) (Or.inl (hrpos t ht).ne')).const_mul (C / α)).add
      ((hrd t ht).const_mul E)
    convert hh using 1
    have he : α - 1 = -1 + α := by ring
    rw [he]
    field_simp [hα.ne']
  have hmono : MonotoneOn (fun t => f t - F t) (Icc l b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc l b) (hfc.sub hFc)
      (f' := fun t => fp t - (C * rad t ^ (-1 + α) + E) * rp t)
    · intro t ht
      rw [interior_Icc] at ht ⊢
      exact ((hfd t ht).sub (hFd t ht)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hb := (abs_le.mp (hbound t ht)).1
      nlinarith only [hb]
  have hmono' : MonotoneOn (fun t => -f t - F t) (Icc l b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc l b) (hfc.neg.sub hFc)
      (f' := fun t => -fp t - (C * rad t ^ (-1 + α) + E) * rp t)
    · intro t ht
      rw [interior_Icc] at ht ⊢
      exact (((hfd t ht).neg).sub (hFd t ht)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hb := (abs_le.mp (hbound t ht)).2
      nlinarith only [hb]
  have hh := hmono ⟨le_rfl,hlb⟩ ⟨hlb,le_rfl⟩ hlb
  have hh' := hmono' ⟨le_rfl,hlb⟩ ⟨hlb,le_rfl⟩ hlb
  dsimp only [F] at hh hh'
  rw [hrb,Real.zero_rpow hα.ne'] at hh hh'
  exact abs_le.mpr ⟨by linarith only [hh],by linarith only [hh']⟩

end CriticalCollapse.MgEndB
