module

public import CriticalCollapse.Proofs.Upg277.CPUniformRoot
public import CriticalCollapse.Proofs.Cxt273.Upgrade

@[expose] public section

namespace CriticalCollapse.Refl283

open Set Topology CentreExt YClass

/-- Geometric helper for `C3-REFL` ( L.630): if `D ⊆ domainOfDependence R`,
then for any point `(t1, v)` with `v < a`, the closed centre triangle `centreTriangle 0 a` belongs
to `𝓝[D] (t1, v)`. -/
theorem centreTriangle_mem_nhdsWithin_of_lt {R a t1 v : ℝ} {D : Set (ℝ × ℝ)}
    (hDR : D ⊆ domainOfDependence R) (hva : v < a) :
    centreTriangle 0 a ∈ 𝓝[D] (t1, v) := by
  have hW : IsOpen {q : ℝ × ℝ | q.2 < a} := isOpen_lt continuous_snd continuous_const
  refine Filter.mem_of_superset
    (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hW.mem_nhds hva))) ?_
  intro q hq
  have hqR := hDR hq.1
  exact ⟨hqR.1, hqR.2.1, hq.2.le⟩

/-- Geometric helper for `C3-REFL` ( L.630): every strictly interior point
`(t1, v)` with `0 < t1 < v < a` has `centreTriangle 0 a` as a full neighbourhood in `ℝ × ℝ`. -/
theorem centreTriangle_mem_nhds_of_interior {a t1 v : ℝ}
    (ht1 : 0 < t1) (htv : t1 < v) (hva : v < a) :
    centreTriangle 0 a ∈ 𝓝 (t1, v) := by
  have hU : IsOpen {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2 ∧ q.2 < a} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
  refine Filter.mem_of_superset (hU.mem_nhds ⟨ht1, htv, hva⟩) ?_
  intro q hq
  exact ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩

/-- Helper for `C3-REFL` ( L.630): classical `C^3` regularity
(`Ω ∈ C^3`, `r ∈ C^4`, `φ ∈ C^3`) on the closed centre triangle `Δ(0, a)` implies that every
point `(t1, v)` (`v > t1`) on an outgoing ray reflected from `Γ` inside `Δ(0, a)` is a `C^3` point
within `Δ(0, a)`, within `D` for `v < a`, in an open neighbourhood for `0 < t1 < v < a`, and that
each reflected outgoing ray `{t1} × [t1, a]` (both as a subset of `ℝ × ℝ` and as a 1D slice in `v`)
is `C^3`. -/
theorem c3Refl_of_contDiffOn {R a : ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hDR : D ⊆ domainOfDependence R)
    (hΩ : ContDiffOn ℝ 3 Ω (centreTriangle 0 a))
    (hr : ContDiffOn ℝ 4 r (centreTriangle 0 a))
    (hφ : ContDiffOn ℝ 3 φ (centreTriangle 0 a)) :
    (∀ t1 v : ℝ, 0 ≤ t1 → t1 < v → v ≤ a →
      ContDiffWithinAt ℝ 3 Ω (centreTriangle 0 a) (t1, v) ∧
      ContDiffWithinAt ℝ 4 r (centreTriangle 0 a) (t1, v) ∧
      ContDiffWithinAt ℝ 3 φ (centreTriangle 0 a) (t1, v)) ∧
    (∀ t1 v : ℝ, 0 ≤ t1 → t1 < v → v < a →
      ContDiffWithinAt ℝ 3 Ω D (t1, v) ∧
      ContDiffWithinAt ℝ 4 r D (t1, v) ∧
      ContDiffWithinAt ℝ 3 φ D (t1, v)) ∧
    (∀ t1 v : ℝ, 0 < t1 → t1 < v → v < a →
      ContDiffAt ℝ 3 Ω (t1, v) ∧
      ContDiffAt ℝ 4 r (t1, v) ∧
      ContDiffAt ℝ 3 φ (t1, v)) ∧
    (∀ t1 : ℝ, 0 ≤ t1 → t1 ≤ a →
      ContDiffOn ℝ 3 Ω (({t1} : Set ℝ) ×ˢ Icc t1 a) ∧
      ContDiffOn ℝ 4 r (({t1} : Set ℝ) ×ˢ Icc t1 a) ∧
      ContDiffOn ℝ 3 φ (({t1} : Set ℝ) ×ˢ Icc t1 a) ∧
      ContDiffOn ℝ 3 (fun v => Ω (t1, v)) (Icc t1 a) ∧
      ContDiffOn ℝ 4 (fun v => r (t1, v)) (Icc t1 a) ∧
      ContDiffOn ℝ 3 (fun v => φ (t1, v)) (Icc t1 a)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t1 v ht1 htv hva
    have hp : (t1, v) ∈ centreTriangle 0 a := ⟨ht1, htv.le, hva⟩
    exact ⟨hΩ (t1, v) hp, hr (t1, v) hp, hφ (t1, v) hp⟩
  · intro t1 v ht1 htv hva
    have hp : (t1, v) ∈ centreTriangle 0 a := ⟨ht1, htv.le, hva.le⟩
    have hmem := centreTriangle_mem_nhdsWithin_of_lt (t1 := t1) hDR hva
    exact ⟨(hΩ (t1, v) hp).mono_of_mem_nhdsWithin hmem,
      (hr (t1, v) hp).mono_of_mem_nhdsWithin hmem,
      (hφ (t1, v) hp).mono_of_mem_nhdsWithin hmem⟩
  · intro t1 v ht1 htv hva
    have hmem := centreTriangle_mem_nhds_of_interior ht1 htv hva
    exact ⟨hΩ.contDiffAt hmem, hr.contDiffAt hmem, hφ.contDiffAt hmem⟩
  · intro t1 ht1 hta
    have hsub : ({t1} : Set ℝ) ×ˢ Icc t1 a ⊆ centreTriangle 0 a := by
      intro p hp
      rcases hp with ⟨hp1, hp2⟩
      rw [mem_singleton_iff] at hp1
      exact ⟨hp1.symm ▸ ht1, hp1.symm ▸ hp2.1, hp2.2⟩
    have hmaps : MapsTo (fun v : ℝ => (t1, v)) (Icc t1 a) (centreTriangle 0 a) :=
      fun v hv => ⟨ht1, hv.1, hv.2⟩
    have hray : ContDiff ℝ ⊤ (fun v : ℝ => (t1, v)) :=
      contDiff_const.prodMk contDiff_id
    exact ⟨hΩ.mono hsub, hr.mono hsub, hφ.mono hsub,
      hΩ.comp (hray.of_le le_top).contDiffOn hmaps,
      hr.comp (hray.of_le le_top).contDiffOn hmaps,
      hφ.comp (hray.of_le le_top).contDiffOn hmaps⟩

/-- Graph node C3-REFL ( L.395–401): under the exact hypotheses, quantifiers, and
constant scope of `C3-UPG`, every point `(t1, v)` with `v > t1` on an outgoing ray reflected from
the centre `Γ` inside the closed centre triangle `Δ(0, a)` is a classical `C^3` point
(`Ω² ∈ C^3`, `r ∈ C^4`, `φ ∈ C^3`): within `Δ(0, a)` for all `0 ≤ t1 < v ≤ a`, within `D` for
`0 ≤ t1 < v < a`, in a full open neighbourhood for `0 < t1 < v < a`, and along the reflected ray
`{t1} × [t1, a]` (and its `v`-parametrisation). Derived directly from `CriticalCollapse.Upg277.c3Upg`
conclusion (i). -/
theorem c3Refl (Λ α R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ) (a : ℝ)
    (hΛ : Λ < 0) (hα : 1 / 2 < α ∧ α < 1)
    (ha : 0 < a) (haR : a ≤ 2 * R)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hd : MemY3 α R d)
    (hD : centreTriangle 0 a ⊆ D) (hv : ∀ p ∈ centreTriangle 0 a, 0 < partialV D r p) :
    (∀ t1 v : ℝ, 0 ≤ t1 → t1 < v → v ≤ a →
      ContDiffWithinAt ℝ 3 Ω (centreTriangle 0 a) (t1, v) ∧
      ContDiffWithinAt ℝ 4 r (centreTriangle 0 a) (t1, v) ∧
      ContDiffWithinAt ℝ 3 φ (centreTriangle 0 a) (t1, v)) ∧
    (∀ t1 v : ℝ, 0 ≤ t1 → t1 < v → v < a →
      ContDiffWithinAt ℝ 3 Ω D (t1, v) ∧
      ContDiffWithinAt ℝ 4 r D (t1, v) ∧
      ContDiffWithinAt ℝ 3 φ D (t1, v)) ∧
    (∀ t1 v : ℝ, 0 < t1 → t1 < v → v < a →
      ContDiffAt ℝ 3 Ω (t1, v) ∧
      ContDiffAt ℝ 4 r (t1, v) ∧
      ContDiffAt ℝ 3 φ (t1, v)) ∧
    (∀ t1 : ℝ, 0 ≤ t1 → t1 ≤ a →
      ContDiffOn ℝ 3 Ω (({t1} : Set ℝ) ×ˢ Icc t1 a) ∧
      ContDiffOn ℝ 4 r (({t1} : Set ℝ) ×ˢ Icc t1 a) ∧
      ContDiffOn ℝ 3 φ (({t1} : Set ℝ) ×ˢ Icc t1 a) ∧
      ContDiffOn ℝ 3 (fun v => Ω (t1, v)) (Icc t1 a) ∧
      ContDiffOn ℝ 4 (fun v => r (t1, v)) (Icc t1 a) ∧
      ContDiffOn ℝ 3 (fun v => φ (t1, v)) (Icc t1 a)) := by
  obtain ⟨_, _, _, _, _, hupg⟩ := Upg277.c3Upg Λ α hΛ hα
  obtain ⟨hΩ, hr, hφ, _⟩ := hupg R a d D Ω r φ ha haR hdev hd hD hv
  exact c3Refl_of_contDiffOn hdev.2.1 hΩ hr hφ

/-- Graph node C3-REFL: direct derivation of the same
reflected-ray `C^3` conclusion from the landed `Cxt273.c3Upg_classical_tracked`. -/
theorem c3Refl_of_tracked (Λ α R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ) (a : ℝ)
    (hΛ : Λ < 0) (hα : 1 / 2 < α ∧ α < 1)
    (ha : 0 < a) (haR : a ≤ 2 * R)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hd : MemY3 α R d)
    (hD : centreTriangle 0 a ⊆ D) (hv : ∀ p ∈ centreTriangle 0 a, 0 < partialV D r p) :
    (∀ t1 v : ℝ, 0 ≤ t1 → t1 < v → v ≤ a →
      ContDiffWithinAt ℝ 3 Ω (centreTriangle 0 a) (t1, v) ∧
      ContDiffWithinAt ℝ 4 r (centreTriangle 0 a) (t1, v) ∧
      ContDiffWithinAt ℝ 3 φ (centreTriangle 0 a) (t1, v)) ∧
    (∀ t1 v : ℝ, 0 ≤ t1 → t1 < v → v < a →
      ContDiffWithinAt ℝ 3 Ω D (t1, v) ∧
      ContDiffWithinAt ℝ 4 r D (t1, v) ∧
      ContDiffWithinAt ℝ 3 φ D (t1, v)) ∧
    (∀ t1 v : ℝ, 0 < t1 → t1 < v → v < a →
      ContDiffAt ℝ 3 Ω (t1, v) ∧
      ContDiffAt ℝ 4 r (t1, v) ∧
      ContDiffAt ℝ 3 φ (t1, v)) ∧
    (∀ t1 : ℝ, 0 ≤ t1 → t1 ≤ a →
      ContDiffOn ℝ 3 Ω (({t1} : Set ℝ) ×ˢ Icc t1 a) ∧
      ContDiffOn ℝ 4 r (({t1} : Set ℝ) ×ˢ Icc t1 a) ∧
      ContDiffOn ℝ 3 φ (({t1} : Set ℝ) ×ˢ Icc t1 a) ∧
      ContDiffOn ℝ 3 (fun v => Ω (t1, v)) (Icc t1 a) ∧
      ContDiffOn ℝ 4 (fun v => r (t1, v)) (Icc t1 a) ∧
      ContDiffOn ℝ 3 (fun v => φ (t1, v)) (Icc t1 a)) := by
  obtain ⟨hΩ, hr, hφ, _, _, _⟩ :=
    Cxt273.c3Upg_classical_tracked hΛ hα ha haR hdev hd hD hv
  exact c3Refl_of_contDiffOn hdev.2.1 hΩ hr hφ

/-- Graph node C3-REFL, full-triangle specialization (`a = 2 * R`, `D = domainOfDependence R`),
as consumed by `C3-FWD/route-source` ( L.21660;
 L.395–396, L.467): every point `(t1, v)` (`v > t1`) on an
outgoing ray reflected from `Γ` inside `T_R = domainOfDependence R` is a classical `C^3` point
within `T_R` (including `t1 = 0` and `v = 2 * R`) and in an open neighbourhood for
`0 < t1 < v < 2 * R`. -/
theorem c3Refl_fullTriangle (Λ α R : ℝ) (d : ℝ → ℝ) (Ω r φ : ℝ × ℝ → ℝ)
    (hΛ : Λ < 0) (hα : 1 / 2 < α ∧ α < 1)
    (hdev : IsDevelopment 2 Λ R d (domainOfDependence R) Ω r φ) (hd : MemY3 α R d)
    (hv : ∀ p ∈ domainOfDependence R, 0 < partialV (domainOfDependence R) r p) :
    (∀ t1 v : ℝ, 0 ≤ t1 → t1 < v → v ≤ 2 * R →
      ContDiffWithinAt ℝ 3 Ω (domainOfDependence R) (t1, v) ∧
      ContDiffWithinAt ℝ 4 r (domainOfDependence R) (t1, v) ∧
      ContDiffWithinAt ℝ 3 φ (domainOfDependence R) (t1, v)) ∧
    (∀ t1 v : ℝ, 0 < t1 → t1 < v → v < 2 * R →
      ContDiffAt ℝ 3 Ω (t1, v) ∧
      ContDiffAt ℝ 4 r (t1, v) ∧
      ContDiffAt ℝ 3 φ (t1, v)) ∧
    (∀ t1 : ℝ, 0 ≤ t1 → t1 ≤ 2 * R →
      ContDiffOn ℝ 3 Ω (({t1} : Set ℝ) ×ˢ Icc t1 (2 * R)) ∧
      ContDiffOn ℝ 4 r (({t1} : Set ℝ) ×ˢ Icc t1 (2 * R)) ∧
      ContDiffOn ℝ 3 φ (({t1} : Set ℝ) ×ˢ Icc t1 (2 * R)) ∧
      ContDiffOn ℝ 3 (fun v => Ω (t1, v)) (Icc t1 (2 * R)) ∧
      ContDiffOn ℝ 4 (fun v => r (t1, v)) (Icc t1 (2 * R)) ∧
      ContDiffOn ℝ 3 (fun v => φ (t1, v)) (Icc t1 (2 * R))) := by
  have hT : centreTriangle 0 (2 * R) = domainOfDependence R := rfl
  have h := c3Refl Λ α R d (domainOfDependence R) Ω r φ (2 * R) hΛ hα
    (by linarith [hdev.1]) le_rfl hdev hd (by rw [hT]) (by simpa only [hT] using hv)
  refine ⟨?_, h.2.2.1, h.2.2.2⟩
  simpa only [hT] using h.1

end CriticalCollapse.Refl283
