module

public import CriticalCollapse.Proofs.Mgv242.VolumeAux

@[expose] public section
namespace CriticalCollapse.Mgv242
open Set Filter Topology Mgd230 MeasureTheory

section
variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} (hd : IsDevelopment k Λ R φd D Ω r φ)
  (hΛ : Λ < 0) {a : ℝ} (hDp : Mg155.deltaP a ⊆ D)
  (hv : ∀ q ∈ Mg155.deltaP a, 0 < partialV D r q)
  {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a)
include hd hΛ hDp hv hu

/-- The one-dimensional continuity hypothesis of the slice change of variables is implied by
continuity of `E` on the truncated Bondi domain. -/
lemma slice_continuity {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a))) {u₁ : ℝ}
    (h1a : u₁ < a) (h1v : u₁ ≤ sliceInverse r u₀ a r₁) {E : ℝ × ℝ → ℝ}
    (hE : ContinuousOn E (truncatedDomain D r u₀ u₁ (sliceInverse r u₀ a r₁)))
    {t : ℝ} (ht : t ∈ Icc u₀ u₁) :
    ContinuousOn (fun y => E (Mg155.uB D r t, y))
      (Icc 0 (generatorRadius hd hDp hv hu (Mg155.uB D r t) r₁)) := by
  have htI : t ∈ Ico u₀ a := ⟨ht.1, ht.2.trans_lt h1a⟩
  have hr₁' : r₁ ∈ Icc 0 (r (u₀,a)) := ⟨hr₁.1.le, hr₁.2⟩
  have hV1 := sliceInverse_spec hd hDp hv hu hr₁'
  have htV : t ≤ sliceInverse r u₀ a r₁ := ht.2.trans h1v
  have hc : r (u₀,t) ≤ r₁ := by
    rw [← hV1.2]
    exact (radius_slice_strictMono hd hDp hv hu).monotoneOn ⟨htI.1, htI.2.le⟩ hV1.1 htV
  have hx : r₁ ∈ Icc (r (u₀,t)) (r (u₀,a)) := ⟨hc, hr₁.2⟩
  have hgR := generatorRadius_eq hd hΛ hDp hv hu htI hx
  refine hE.comp (continuousOn_const.prodMk continuousOn_id) ?_
  intro y hy
  rw [hgR] at hy
  have hcont : ContinuousOn (fun v => r (t,v)) (Icc t (sliceInverse r u₀ a r₁)) :=
    (radius_slice_continuous hd hDp ⟨hu.1.trans htI.1, htI.2⟩).mono
      (Icc_subset_Icc_right hV1.1.2)
  have hz : r (t,t) = 0 :=
    (hd.2.2.2.2.2.2.1 _ (hDp (Mg155.mem_deltaP_iff.mpr
      ⟨hu.1.trans htI.1, le_rfl, htI.2.le, htI.2⟩))).2.mpr rfl
  obtain ⟨v, hv', hvy⟩ := intermediate_value_Icc htV hcont (by rw [hz]; exact hy)
  exact ⟨(t, v), ⟨ht.1, ht.2, hv'.1, hv'.2⟩, Prod.ext rfl hvy⟩

end
end CriticalCollapse.Mgv242
