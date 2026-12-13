module

public import CriticalCollapse.Proofs.Skel.EXT_BOOT
public import CriticalCollapse.Proofs.Skel.EXT_C1
import CriticalCollapse.Proofs.Remainder.ExteriorC1Assembly
import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 C3xCont212 Elem Geom LocRi191 NCData Remainder Rrx294 P66ExtA

set_option autoImplicit false

private theorem solution_two {Λ : ℝ} {S : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution 3 Λ S Ω r φ) : IsDoubleNullSolution 2 Λ S Ω r φ := by
  obtain ⟨_, hS, hΩ, hr, hφ, hpos, heq⟩ := h
  exact ⟨le_rfl, hS, hΩ.of_le (by norm_num), hr.of_le (by norm_num),
    hφ.of_le (by norm_num), hpos, heq⟩

set_option linter.unusedVariables false in
/-- EXTE-CLOSE §3.6. The target premises already supply the pointwise output
of the exterior bootstrap. The predecessor argument provides the graph interface. -/
theorem EXT_C1_of_skel (h_EXT_BOOT : Skel.EXT_BOOT) : Skel.EXT_C1 := by
  unfold Skel.EXT_C1
  intro n hn Λ _hΛ c q α β κ η hη CS hCS CD hCD CBoot hCBoot
  have hq := (b0Par_c_sq_mem n hn).1
  change (7 : ℝ) / 8 ≤ q ∧ q < 1 at hq
  have hη1 : η ∈ Icc (0 : ℝ) 1 := by
    have hα : 2 - α < 1 := (b0Par_two_sub_alpha n hn).2.2
    exact ⟨hη.1.le, by linarith only [hη.2, hα]⟩
  obtain ⟨C, hC, estimate⟩ := extC1_from_source_estimates (Λ := Λ)
    (zero_le_one.trans hCS) hCBoot.le hCD.le
    (by linarith only [hq.1] : -1 ≤ q) hq.2.le hη1
  refine ⟨C, hC, ?_⟩
  intro CE _hCE A κJ κ₁ U_X hUX uIn₀ huIn₀ V₀ _hV₀ Ω r φ DB D hDB hD
    VSharp VFlat r₀ rIn _hrIn uIn huIn _hmatch ε hε b old γ χ VEnd V I K Q XL
    hab hb hW hQsub hVzero D₂ Ω₂ r₂ φ₂ _hD₂ _hI₂ XB dev hK hsize hbd
    dV dU dω dR hpoint loss hloss p hp
  have ha : -1 ≤ uIn := (neg_le_neg hUX.2).trans (huIn₀.1.trans huIn.1)
  have hQD : Q ⊆ D := fun z hz => (hQsub hz).1
  have hQK : Q ⊆ K := fun z hz => (hQsub hz).2
  have hQ : UniqueDiffOn ℝ Q :=
    (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hW.1)
  have hDDB : D ⊆ DB := by
    intro z hz
    exact ⟨hz.1.1, hz.1.2,
      (b0Vchart_neg (n := n) hz.1.2).le.trans hz.2.1, hz.2.2⟩
  have restrict {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (hQS : Q ⊆ S)
      (hf : DifferentiableOn ℝ f S) :
      EqOn (partialU Q f) (partialU S f) Q ∧ EqOn (partialV Q f) (partialV S f) Q :=
    ⟨fun _ hz => Model2.partialU_subset hQS hQ hz (hf _ (hQS hz)),
      fun _ hz => Model2.partialV_subset hQS hQ hz (hf _ (hQS hz))⟩
  have hr := restrict hQD (hD.2.2.2.1.differentiableOn (by norm_num))
  have hrE := restrict hQK (hK.2.2.2.1.differentiableOn (by norm_num))
  have hφ := restrict hQD (hD.2.2.2.2.1.differentiableOn (by norm_num))
  have hφE := restrict hQK (hK.2.2.2.2.1.differentiableOn (by norm_num))
  have hcorner : dev.radius (b, 0) = r (b, 0) := by
    have hmem : (b, (0 : ℝ)) ∈ Q := ⟨⟨hab.le, le_rfl⟩, le_rfl, hW.1.le⟩
    have hdata : (b, (0 : ℝ)) ∈ dataR uIn b 0 VEnd := Or.inl ⟨rfl, (hQK hmem).2⟩
    calc
      dev.radius (b, 0) = (rectangleDatum b XB XL (b, 0)).1 := dev.data.2.1 hdata
      _ = r (b, 0) := by simp [rectangleDatum, XL, hVzero]
  have htrace (u : ℝ) (hu : u ∈ I) :
      |partialU Q dev.radius (u, 0) - partialU Q r (u, 0)| ≤ CD * ε * |u|^(2 - η) := by
    have hz : (u, (0 : ℝ)) ∈ Q := ⟨hu, le_rfl, hW.1.le⟩
    have hrestrict := Model2.partialU_subset hDDB hD.2.1 (hQD hz)
      (hDB.2.2.2.1.differentiableOn (by norm_num) _ (hDDB (hQD hz)))
    obtain ⟨hγ, hdev⟩ := hbd u hu
    rw [hrE.1 hz, hr.1 hz, hdev, hrestrict]
    unfold Gt36.bondiGammabar at hγ
    rw [show -2 * partialU D₂ r₂ (u, 0) - -2 * partialU DB r (u, 0) =
      -2 * (partialU D₂ r₂ (u, 0) - partialU DB r (u, 0)) by ring,
      abs_mul, show |(-2 : ℝ)| = 2 by norm_num] at hγ
    linarith only [hγ, abs_nonneg (partialU D₂ r₂ (u, 0) - partialU DB r (u, 0))]
  have hsizeQ (z : ℝ × ℝ) (hz : z ∈ Q) :
      Ω z ≤ CS * |z.1|^q ∧ dev.lapse z ≤ CS * |z.1|^q ∧ |r z| ≤ CS * |z.1| := by
    obtain ⟨hrLower, hrUpper, _, hΩUpper, _, hΩEUpper⟩ := hsize z hz
    have hNonneg : 0 ≤ r z := (div_nonneg (abs_nonneg _) (zero_le_one.trans hCS)).trans hrLower
    exact ⟨hΩUpper, hΩEUpper, by simpa only [abs_of_nonneg hNonneg] using hrUpper⟩
  have hpointQ (z : ℝ × ℝ) (hz : z ∈ Q) :
      |partialV Q dev.scalar z - (1 - ε) * partialV Q φ z| ≤ CBoot * ε * |z.1|^(q+1-η) ∧
      |partialU Q dev.scalar z - (1 - ε) * partialU Q φ z| ≤ CBoot * ε * |z.1|^(1-α-η) ∧
      |Real.log (dev.lapse z) - Real.log (Ω z)| ≤ CBoot * ε * |z.1|^(-η) ∧
      |partialV Q dev.radius z - partialV Q r z| ≤ CBoot * ε * |z.1|^(q+2-η) := by
    rw [hφE.2 hz, hφ.2 hz, hφE.1 hz, hφ.1 hz, hrE.2 hz, hr.2 hz]
    exact hpoint z hz
  have bounds := estimate uIn b VSharp ε α hab hb ha hW hε.1.le Ω r φ
    dev.lapse dev.radius dev.scalar
    (Model2.isDoubleNullSolution_mono (solution_two hD) hQD hQ)
    (Model2.isDoubleNullSolution_mono (solution_two hK) hQK hQ)
    hsizeQ hcorner htrace hpointQ p hp
  dsimp only [dU, dV]
  rw [← hrE.1 hp, ← hr.1 hp, ← hφE.1 hp, ← hφ.1 hp, ← hφE.2 hp, ← hφ.2 hp]
  rcases hloss with rfl | rfl
  · exact bounds.1
  · exact bounds.2

end CriticalCollapse.Cond
