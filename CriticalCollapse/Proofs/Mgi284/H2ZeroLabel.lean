module

public import CriticalCollapse.Proofs.Mgi284.H2EnergyCarrier
public import CriticalCollapse.Proofs.Mgv242.Quartic

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2#absorption`, MASS-GAP L518–523: the zero-radius
label contributes only the zero initial energy to an admissible truncation. -/
theorem mgH2_zero_label_energy {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {s : ℝ}
    (hs : uB D r u₀ ≤ s) (he : s ≤ generatorEndTime D r u₀ a 0) :
    mgH2TruncationEnergy (bondiImage D r a) (bondiW D r φ a) (bondiGamBar D r a)
      (uB D r u₀) (fun t label => generatorRadius hd hDp hv hu t label) s 0 = 0 := by
  have hc : r (u₀,u₀) = 0 := (hd.2.2.2.2.2.2.1 _
    (slice_mem hDp hu ⟨le_rfl,hu.2.le⟩)).2.mpr rfl
  have hrs : 0 ≤ r (u₀,a) := (hd.2.2.2.2.2.2.1 _
    (slice_mem hDp hu ⟨hu.2.le,le_rfl⟩)).1
  have hz := sliceInverse_spec hd hDp hv hu (show (0 : ℝ) ∈ Icc 0 (r (u₀,a)) from ⟨le_rfl,hrs⟩)
  have hzv : sliceInverse r u₀ a 0 = u₀ :=
    (radius_slice_strictMono hd hDp hv hu).injOn hz.1 ⟨le_rfl,hu.2.le⟩ (hz.2.trans hc.symm)
  have htime : s = uB D r u₀ := le_antisymm (by simpa only [generatorEndTime,hzv] using he) hs
  have hrad : generatorRadius hd hDp hv hu (uB D r u₀) 0 = 0 := by
    simpa only [hc] using (generatorRadius_start hd hΛ hDp hv hu (show u₀ ∈ Ico u₀ a from ⟨le_rfl,hu.2⟩))
  simp only [mgH2TruncationEnergy,htime,hrad,intervalIntegral.integral_same,add_zero]

end CriticalCollapse.Mgi284
