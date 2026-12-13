module

public import CriticalCollapse.Proofs.Skel.BP_BG_geometry_improve_A2
public import CriticalCollapse.Proofs.Skel.BP_BG_improve_A1
import CriticalCollapse.Proofs.BPIds2.Identities
import CriticalCollapse.Proofs.FrontierW76.Blueshift
import CriticalCollapse.Proofs.FrontierW86.Gauge
import CriticalCollapse.Proofs.BpChainA.LocalImproveA1
import CriticalCollapse.Proofs.BpChainB.RectangleConstruction

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0x287 B0ChainB Bpx292 BpChainA FrontierBP

set_option autoImplicit false

set_option linter.unusedVariables false in
/-- BP-BG step 6. The target interface already
supplies the pointwise geometry and flux estimates on the localized region. -/
theorem BP_BG_improve_A1_of_skel
    (h_BP_BG_geometry_improve_A2 : Skel.BP_BG_geometry_improve_A2) :
    Skel.BP_BG_improve_A1 := by
  intro n hn Λ hΛ κ C C_I uIn V₀ huIn Ωb rb φb hBg Vflat hVflat
    R vStar D₀ Ω₀ r₀ E u₀ v₁ Ω r L γ s a₀ eps₅ vΓ hvΓ _ v₀ b θ U V P
    hGeometry q hq _ bound
  let φ₀ := initialScalar n uIn V₀ rb φb
  let φm := gaugeScalar n uIn V₀ rb φb
  let φ := barPull r₀ vStar φm
  have hCut := b0Gauge_fromSolution_of_inputs hn hΛ huIn hVflat hBg.1 hBg.2.2.1
  have hvStar : vStar ∈ Ioo 0 (2 * R) := ⟨hCut.2.2.1.1, hCut.2.2.1.2.1⟩
  have hu₀ : u₀ < 0 := neg_neg_iff_pos.mpr hvStar.1
  have hv₁ : 0 < v₁ := sub_pos.mpr hvStar.2
  have hMax : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω₀ r₀ φm :=
    (B0ChainC.b0Main_of_inputs hn hΛ huIn hVflat hBg.1 hBg.2.2.1).2.1
  have hRect : E = Ico u₀ 0 ×ˢ Icc 0 v₁ :=
    BpChainB.background_bar_domain hΛ hvStar hMax.1 rfl
  have hDatum : phiLam φ₀ vStar 0 = φ₀ := by
    funext t
    simp [phiLam]
  have hGauge := FrontierW86.bpGauge hn hΛ huIn hBg hVflat
  obtain ⟨_, _, _, hSolution, _, _, hIncoming, _, hOutgoing⟩ :=
    hGauge.2.2.2.2.2.1 0 le_rfl D₀ Ω₀ r₀ φm (hDatum.symm ▸ hMax)
  change IsDoubleNullSolution 3 Λ E Ω r φ at hSolution
  have hin (u : ℝ) (hu : u ∈ Ico u₀ 0) : r (u, 0) = -u / 2 := by
    linarith only [hIncoming u hu]
  have hout (v : ℝ) (hv : v ∈ Icc 0 v₁) : r (u₀, v) = (v - u₀) / 2 := by
    change r (u₀, v) = (v - -vStar) / 2
    linarith only [hOutgoing v hv]
  have hBS := FrontierW76.bpBs hn hΛ huIn hBg hVflat
  have hTransport : ∀ p ∈ E, partialV E r p = (1 / 2) * Real.exp (-b p) :=
    hBS.2.2.2.1
  have hRegular : ∀ p ∈ E, 0 < partialV E r p := by
    intro p hp
    rw [hTransport p hp]
    positivity
  have hMass : ∀ u ∈ Ico u₀ 0, 1 ≤ hawkingMass Λ E Ω r (u, 0) := by
    intro u hu
    have huE : (u, (0 : ℝ)) ∈ E := by
      rw [hRect]
      exact ⟨hu, le_rfl, hv₁.le⟩
    exact (hBS.2.1 (u, 0) huE).1
  have hWidth := (bgWidth_bounds (abs_pos.mpr hΛ.ne) hBS.1 hu₀ hv₁ hvΓ).2.2.1
  have hqE : q ∈ E := by
    rw [hRect]
    exact ⟨hq.1, hq.2.1.1, hq.2.1.2.trans hWidth⟩
  have hEstimate := bg_local_improve_a1 hΛ hu₀ hv₁ (hRect ▸ hSolution)
    (hRect ▸ hRegular) hin hout (hRect ▸ hMass) vΓ hvΓ U V
  simp only [← hRect] at hEstimate
  have hImproved := hEstimate (by
    simp only [P, v₀, eps₅, L, abs_of_neg hΛ] at hGeometry
    exact hGeometry)
  obtain ⟨hIncrement, hSmall, hLower, hUpper⟩ := hImproved q (by
    have hq' := hq
    simp only [P, v₀, eps₅, L, abs_of_neg hΛ] at hq'
    exact hq')
  simp only [bound, L, abs_of_neg hΛ]
  exact ⟨hIncrement, hSmall, hTransport q hqE, hLower, hUpper⟩

end CriticalCollapse.Cond
