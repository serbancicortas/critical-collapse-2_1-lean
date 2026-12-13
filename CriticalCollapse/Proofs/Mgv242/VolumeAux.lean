module

public import CriticalCollapse.Proofs.Mgv242.SliceVolume

@[expose] public section
namespace CriticalCollapse.Mgv242
open Set Filter Topology Mgd230 MeasureTheory

/-- MASS-GAP L304-306 / WCC2 l.1028: the (normalized) time `u_Γ(u₀,r₀)` at which the generator
`χ_{u₀,r₀}` (the line `v = v(r₀)`) reaches the centre `Γ`, `u_Γ = u_B(v(r₀))`; for the outer
generator `r₀ = r_*` the value is the (unreached) endpoint `u_B(u*)`. -/
noncomputable def generatorEndTime (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) (u₀ a r₀ : ℝ) : ℝ :=
  Mg155.uB D r (sliceInverse r u₀ a r₀)

section
variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} (hd : IsDevelopment k Λ R φd D Ω r φ)
  (hΛ : Λ < 0) {a : ℝ} (hDp : Mg155.deltaP a ⊆ D)
  (hv : ∀ q ∈ Mg155.deltaP a, 0 < partialV D r q)
  {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a)
include hd hΛ hDp hv hu

lemma sliceInverse_monotone {x x' : ℝ} (hx : x ∈ Icc 0 (r (u₀,a)))
    (hx' : x' ∈ Icc 0 (r (u₀,a))) (hxx : x ≤ x') :
    sliceInverse r u₀ a x ≤ sliceInverse r u₀ a x' := by
  have h1 := sliceInverse_spec hd hDp hv hu hx
  have h2 := sliceInverse_spec hd hDp hv hu hx'
  by_contra hlt
  have hlt := lt_of_not_ge hlt
  have : r (u₀,sliceInverse r u₀ a x') < r (u₀,sliceInverse r u₀ a x) :=
    radius_slice_strictMono hd hDp hv hu h2.1 h1.1 hlt
  rw [h1.2, h2.2] at this
  linarith

lemma endTime_le_iff {t : ℝ} (ht : t ∈ Ico u₀ a) {x : ℝ} (hx : x ∈ Icc 0 (r (u₀,a))) :
    Mg155.uB D r t ≤ generatorEndTime D r u₀ a x ↔ r (u₀,t) ≤ x := by
  have ha : 0 ≤ a := hu.1.trans hu.2.le
  have hm := uB_strictMono hd hDp hΛ ha
  have hs := sliceInverse_spec hd hDp hv hu hx
  unfold generatorEndTime
  rw [hm.le_iff_le ⟨hu.1.trans ht.1, ht.2.le⟩ ⟨hu.1.trans hs.1.1, hs.1.2⟩]
  constructor
  · intro h
    rw [← hs.2]
    exact (radius_slice_strictMono hd hDp hv hu).monotoneOn ⟨ht.1, ht.2.le⟩ hs.1 h
  · intro h
    exact le_sliceInverse hd hΛ hDp hv hu ht ⟨h, hx.2⟩

lemma endTime_continuousOn :
    ContinuousOn (generatorEndTime D r u₀ a) (Icc 0 (r (u₀,a))) := by
  have ha : 0 ≤ a := hu.1.trans hu.2.le
  exact (uB_continuous hd hDp hΛ ha).comp (sliceInverse_continuousOn hd hΛ hDp hv hu)
    (fun x hx => let h := (sliceInverse_spec hd hDp hv hu hx).1; ⟨hu.1.trans h.1, h.2⟩)

lemma uB_exists_time {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a) {s : ℝ}
    (hs : s ∈ Icc (Mg155.uB D r u₀) (Mg155.uB D r u₁)) :
    ∃ t ∈ Icc u₀ u₁, Mg155.uB D r t = s := by
  have ha : 0 ≤ a := hu.1.trans hu.2.le
  have hc := (uB_continuous hd hDp hΛ ha).mono
    (show Icc u₀ u₁ ⊆ Icc 0 a from Icc_subset_Icc hu.1 h1a.le)
  exact intermediate_value_Icc h01 hc hs

/-- The generator radius is the radius of the Bondi point `Φ(t,v(r₀))` (`s = u_B(t)`). -/
lemma generatorRadius_eq' {s t : ℝ} (hst : s = Mg155.uB D r t) (ht : t ∈ Ico u₀ a) {x : ℝ}
    (hx : x ∈ Icc (r (u₀,t)) (r (u₀,a))) :
    generatorRadius hd hDp hv hu s x = r (t,sliceInverse r u₀ a x) := by
  subst hst
  exact generatorRadius_eq hd hΛ hDp hv hu ht hx

lemma volumeForm_eq' {s t : ℝ} (hst : s = Mg155.uB D r t) (ht : t ∈ Ico u₀ a) {x : ℝ}
    (hx : x ∈ Icc (r (u₀,t)) (r (u₀,a))) :
    volumeForm hd hDp hv hu s x =
      partialV D r (t,sliceInverse r u₀ a x) / partialV D r (u₀,sliceInverse r u₀ a x) := by
  subst hst
  exact volumeForm_eq hd hΛ hDp hv hu ht hx

/-- `generatorRadius` is the second component of the indexed generator. -/
lemma generatorRadius_chi {r₀ : ℝ} (hr : r₀ ∈ Icc 0 (r (u₀,a))) {s : ℝ}
    (hs : s ∈ generatorTimes hd hDp hv hu r₀ hr) :
    generatorRadius hd hDp hv hu s r₀ = (chi hd hDp hv hu r₀ hr s hs).2 := by
  unfold generatorRadius
  simp only [hr, hs, ↓reduceDIte]

end
end CriticalCollapse.Mgv242
