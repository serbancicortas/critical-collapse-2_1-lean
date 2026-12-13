module

public import CriticalCollapse.Proofs.Mgi284.WeightedChange

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H1-IMP#weighted-energy`:
change variables on the surviving generators at a fixed time, extending by zero
on generators that have already reached the centre. No continuity of the
integrand at the centre is required. -/
theorem mgH1Imp_stopped_slice {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {t : ℝ} (ht : t ∈ Ico u₀ a)
    {r₁ : ℝ} (h1 : r (u₀,t) ≤ r₁) (h2 : r₁ ≤ r (u₀,a)) (g : ℝ → ℝ)
    (hg : IntervalIntegrable g volume 0 (generatorRadius hd hDp hv hu (uB D r t) r₁)) :
    let f := fun x => if uB D r t ≤ generatorEndTime D r u₀ a x then
      g (generatorRadius hd hDp hv hu (uB D r t) x) * volumeForm hd hDp hv hu (uB D r t) x else 0
    IntervalIntegrable f volume 0 r₁ ∧
      (∫ x in (0 : ℝ)..r₁, f x) = ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu (uB D r t) r₁, g y := by
  classical
  intro f
  let c := r (u₀,t)
  let H := fun x => g (generatorRadius hd hDp hv hu (uB D r t) x) *
    volumeForm hd hDp hv hu (uB D r t) x
  have hc0 : 0 ≤ c :=
    slice_radius_nonneg hd hΛ hDp hv hu ⟨le_rfl,hu.2.le⟩ hu.2 ⟨ht.1,ht.2.le⟩
  have hr0 : 0 ≤ r₁ := hc0.trans h1
  obtain ⟨he,hi⟩ := mgH1Imp_slice_change hΛ hd hDp hv hu ht h1 h2 g
  have hHi : IntegrableOn H (Icc c r₁) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h1).mp (hi.mpr hg)
  have hind : Integrable ((Icc c r₁).indicator H) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hHi
  have hfg : ∀ x ∈ Icc 0 r₁, f x = (Icc c r₁).indicator H x := by
    intro x hx
    have hiff := endTime_le_iff hd hΛ hDp hv hu ht ⟨hx.1,hx.2.trans h2⟩
    by_cases hcx : c ≤ x
    · have htime := hiff.mpr hcx
      simp only [f,ite_eq_left htime,indicator_of_mem (show x ∈ Icc c r₁ from ⟨hcx,hx.2⟩),H]
    · have htime : ¬uB D r t ≤ generatorEndTime D r u₀ a x := fun h => hcx (hiff.mp h)
      simp only [f,ite_eq_right htime,indicator_of_notMem (show x ∉ Icc c r₁ from fun h => hcx h.1)]
  refine ⟨hind.intervalIntegrable.congr_uIoo (fun x hx => ?_), ?_⟩
  · rw [uIoo_of_le hr0] at hx
    exact (hfg x ⟨hx.1.le,hx.2.le⟩).symm
  have heq : (∫ x in (0 : ℝ)..r₁, f x) = ∫ x in c..r₁, H x := by
    rw [intervalIntegral.integral_congr (fun x hx => hfg x (by rwa [uIcc_of_le hr0] at hx)),
      intervalIntegral.integral_of_le hr0,← integral_Icc_eq_integral_Ioc,
      setIntegral_indicator measurableSet_Icc]
    have hs : Icc 0 r₁ ∩ Icc c r₁ = Icc c r₁ := inter_eq_right.mpr
      (Icc_subset_Icc_left hc0)
    rw [hs,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h1]
  exact heq.trans he

end CriticalCollapse.Mgi284
