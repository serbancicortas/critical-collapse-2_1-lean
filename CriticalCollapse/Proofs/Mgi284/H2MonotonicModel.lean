module

public import CriticalCollapse.Proofs.Mgi284.H2SliceEnergy

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2#absorption`, MASS-GAP L519: the actual finite source
sup-energy is monotone under smaller final time and generator label. -/
theorem mgH2_supEnergy_mono_model {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a)))
    {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
    (h1v : u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩)
    {u₂ r₂ : ℝ} (h02 : u₀ ≤ u₂) (h21 : u₂ ≤ u₁) (hr₂ : r₂ ∈ Icc 0 r₁) :
    let U := bondiImage D r a
    let w := bondiW D r φ a
    let gb := bondiGamBar D r a
    let s0 := uB D r u₀
    let rad := fun s label => generatorRadius hd hDp hv hu s label
    mgH2SupEnergySq U w gb s0 rad
      (mgH2TruncationFamily s0 (uB D r u₂) r₂ (generatorEndTime D r u₀ a)) ≤
    mgH2SupEnergySq U w gb s0 rad
      (mgH2TruncationFamily s0 (uB D r u₁) r₁ (generatorEndTime D r u₀ a)) := by
  dsimp only
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hm' := uB_strictMono hd hDp hΛ ha.le
  have h2a : u₂ < a := h21.trans_lt h1a
  have hs02 := hm'.monotoneOn ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans h02,h2a.le⟩ h02
  have hs21 := hm'.monotoneOn ⟨hu.1.trans h02,h2a.le⟩ ⟨hu.1.trans h01,h1a.le⟩ h21
  have hV0 := sliceInverse_spec hd hDp hv hu
    (show (0 : ℝ) ∈ Icc 0 (r (u₀,a)) from ⟨le_rfl,hr₁.1.le.trans hr₁.2⟩)
  have he0 : uB D r u₀ ≤ generatorEndTime D r u₀ a 0 :=
    hm'.monotoneOn ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans hV0.1.1,hV0.1.2⟩ hV0.1.1
  exact mgH2SupEnergySq_mono (mgH2TruncationFamily_mono hs21 hr₂.2)
    (mgH2TruncationFamily_nonempty hs02 hr₂.1 he0)
    (mgH2_supEnergy_finite_model hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v)

end CriticalCollapse.Mgi284
