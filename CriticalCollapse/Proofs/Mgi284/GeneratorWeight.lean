module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory

/-- Graph node `MG-H1-IMP#weighted-energy`:
on a compact incoming generator, dr/ds≤-1/2 and nonnegative final radius give
r(s)≥(b-s)/2. Thus r⁻ρ is integrable even at centre arrival, for 0≤ρ<1. -/
theorem mgH1Imp_generatorWeight_integrable {a b ρ : ℝ} {rad radp : ℝ → ℝ}
    (hab : a < b) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hc : ContinuousOn rad (Icc a b)) (hb : 0 ≤ rad b)
    (hd : ∀ s ∈ Ioo a b, HasDerivAt rad (radp s) s)
    (hp : ∀ s ∈ Ioo a b, radp s ≤ -(1 / 2)) :
    (∀ s ∈ Icc a b, (b - s) / 2 ≤ rad s) ∧
    IntervalIntegrable (fun s => rad s ^ (-ρ)) volume a b := by
  have hF : ∀ s ∈ Ioo a b, HasDerivAt (fun t => rad t + t / 2) (radp s + 1 / 2) s := by
    intro s hs
    convert (hd s hs).add ((hasDerivAt_id s).div_const 2) using 1
    funext t
    rfl
  have hmono : AntitoneOn (fun t => rad t + t / 2) (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (f := fun t => rad t + t / 2) (convex_Icc a b)
      (hc.add (continuousOn_id.div_const 2))
    · intro s hs
      rw [interior_Icc] at hs
      exact (hF s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hF s hs).deriv]
      linarith [hp s hs]
  have hlow : ∀ s ∈ Icc a b, (b - s) / 2 ≤ rad s := by
    intro s hs
    have hh := hmono hs ⟨hab.le, le_rfl⟩ hs.2
    linarith
  refine ⟨hlow, ?_⟩
  have hi : IntervalIntegrable (fun x : ℝ => x ^ (-ρ)) volume (b - a) 0 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hi' : IntervalIntegrable (fun s => (b - s) ^ (-ρ)) volume a b := by
    simpa only [sub_sub_cancel, sub_zero] using hi.comp_sub_left b
  have hdom : IntegrableOn (fun s => (1 / 2 : ℝ) ^ (-ρ) * (b - s) ^ (-ρ)) (Ioo a b) volume := by
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
      (hi'.const_mul ((1 / 2 : ℝ) ^ (-ρ)))).mono_set Ioo_subset_Ioc_self
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le, integrableOn_Ioc_iff_integrableOn_Ioo]
  have hradpos : ∀ s ∈ Ioo a b, 0 < rad s := by
    intro s hs
    exact lt_of_lt_of_le (by linarith [hs.2] : 0 < (b - s) / 2) (hlow s ⟨hs.1.le, hs.2.le⟩)
  have hcont : ContinuousOn (fun s => rad s ^ (-ρ)) (Ioo a b) :=
    (hc.mono Ioo_subset_Icc_self).rpow_const (fun s hs => Or.inl (hradpos s hs).ne')
  apply hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioo)
  apply ae_restrict_of_forall_mem measurableSet_Ioo
  intro s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hradpos s hs).le (-ρ))]
  have hh := Real.rpow_le_rpow_of_nonpos (by linarith [hs.2] : 0 < (b - s) / 2)
    (hlow s ⟨hs.1.le, hs.2.le⟩) (by linarith : -ρ ≤ 0)
  refine hh.trans_eq ?_
  rw [div_eq_mul_inv, Real.mul_rpow (by linarith [hs.2] : 0 ≤ b - s) (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
  ring

end CriticalCollapse.Mgi284
