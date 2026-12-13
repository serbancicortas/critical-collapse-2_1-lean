module

public import CriticalCollapse.Proofs.LocRi191.BottomNorm

@[expose] public section
namespace CriticalCollapse.LocRi191
open Set

/-- Graph node GT-23#stepping-bootstrap:
the actual original bottom data and the outgoing trace of every stepped
solution yield a GT-11 extension of one common positive width. The width
is chosen before the step, its fields, and either edge of the next strip. -/
theorem gt23_actual_nextStrip {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ : ℝ}
    {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ rIn φd D Ω r φ) (hΛ : Λ < 0)
    (hu : u₁ < u₂) (hv : v₁ < v₂)
    (hRT : Icc u₁ u₂ ×ˢ Icc v₁ v₂ ⊆ domainOfDependence rIn)
    (hL : {u₁} ×ˢ Icc v₁ v₂ ⊆ D) (hB : Icc u₁ u₂ ×ˢ {v₁} ⊆ D)
    (hgap : 0 < sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D))) :
    ∃ h > 0, ∀ s : ℝ, u₁ < s → s ≤ u₂ →
    ∀ X : RectangleStep k Λ u₁ s v₁ v₂
      (sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D))) Ω r φ,
    ∀ a b : ℝ, u₁ ≤ a → a < s → a < b → b ≤ u₂ → b-a ≤ h →
    ∃ Y : ℝ × ℝ → ℝ × ℝ × ℝ,
      IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc v₁ v₂)
        (fun p => Real.exp (Y p).2.1) (fun p => (Y p).1) (fun p => (Y p).2.2) ∧
      (∀ p ∈ Icc a b ×ˢ Icc v₁ v₂,
        sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D))/2 ≤ (Y p).1) ∧
      (∀ v ∈ Icc v₁ v₂,
        Y (a,v) = (X.radius (a,v),Real.log (X.lapse (a,v)),X.scalar (a,v))) ∧
      (∀ u ∈ Icc a b, Y (u,v₁) = (r (u,v₁),Real.log (Ω (u,v₁)),φ (u,v₁))) := by
  let r₀ := sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D))
  obtain ⟨C,hC,hN⟩ := gt23_stepping_dataNorm_control hmax hΛ hu hv hRT hL hB hgap
  obtain ⟨h,hh,hget⟩ := gt23_uniform_goursat_width Λ r₀ (v₂-v₁) C hgap
    (sub_nonneg.mpr hv.le) hC.le
  obtain ⟨w,hw,hcollar⟩ := gt23_bottom_collar hmax.1 hv hRT hB
  refine ⟨h,hh,?_⟩
  intro s hus hsu X a b ha has hab hb hshort
  have hsubB : Icc a b ×ˢ Icc v₁ w ⊆ D := fun p hp =>
    hcollar ⟨⟨ha.trans hp.1.1,hp.1.2.trans hb⟩,hp.2⟩
  have hsolB := Model2.isDoubleNullSolution_mono hmax.1.2.2.2.2.2.1 hsubB
    ((uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hw.1))
  have hdataB := gt23_rectangle_edgeData hab.ne hw.1.ne
    (by simpa only [uIcc_of_le hab.le,uIcc_of_le hw.1.le] using hsolB)
  have hsubL : Icc a s ×ˢ Icc v₁ v₂ ⊆ Icc u₁ s ×ˢ Icc v₁ v₂ :=
    fun p hp => ⟨⟨ha.trans hp.1.1,hp.1.2⟩,hp.2⟩
  have hsolL := Model2.isDoubleNullSolution_mono X.solution hsubL
    ((uniqueDiffOn_Icc has).prod (uniqueDiffOn_Icc hv))
  have hdataL := gt23_rectangle_edgeData has.ne hv.ne
    (by simpa only [uIcc_of_le has.le,uIcc_of_le hv.le] using hsolL)
  have hcorner : (r (a,v₁),Real.log (Ω (a,v₁)),φ (a,v₁)) =
      (X.radius (a,v₁),Real.log (X.lapse (a,v₁)),X.scalar (a,v₁)) := by
    have he := X.bottom a ⟨ha,has.le⟩
    rw [he.1,he.2.1,he.2.2]
  have hrdata : ∀ v ∈ uIcc v₁ v₂, r₀ ≤ X.radius (a,v) := by
    intro v hvI
    exact gt23_step_radius_boost hmax hus hv hsu hRT hL hB hgap X
      (a,v) ⟨⟨ha,has.le⟩,by simpa only [uIcc_of_le hv.le] using hvI⟩
  have hnorm := hN s hus hsu X a ⟨ha,has.le⟩ b hab hb
  obtain ⟨Y,hY,hpos,hYL,hYB⟩ := hget k X.solution.1 a b v₁ v₂
    (fun t => (r (t,v₁),Real.log (Ω (t,v₁)),φ (t,v₁)))
    (fun t => (X.radius (a,t),Real.log (X.lapse (a,t)),X.scalar (a,t)))
    hab.ne hv.ne hcorner hrdata hdataB.1 hdataL.2.1 hdataB.2.2.1
    hdataL.2.2.2.1 hdataB.2.2.2.2.1 hdataL.2.2.2.2.2
    (by rw [abs_of_nonneg (sub_nonneg.mpr hv.le)]) hnorm
    (by rwa [abs_of_nonneg (sub_nonneg.mpr hab.le)])
  refine ⟨Y,?_,?_,?_,?_⟩
  · simpa only [uIcc_of_le hab.le,uIcc_of_le hv.le] using hY
  · simpa only [uIcc_of_le hab.le,uIcc_of_le hv.le] using hpos
  · simpa only [uIcc_of_le hv.le] using hYL
  · simpa only [uIcc_of_le hab.le] using hYB

end CriticalCollapse.LocRi191
