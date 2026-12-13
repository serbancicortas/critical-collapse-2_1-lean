module

public import CriticalCollapse.Proofs.BpChainA.BlueshiftSource
public import CriticalCollapse.Proofs.BpChainA.BackgroundRegion

@[expose] public section
namespace CriticalCollapse.BpChainA
open Set Filter Topology MeasureTheory Model2 Bpx292

/-- Graph nodes BP-BG and BP-BS: extract
all normalized strip hypotheses from the actual background and the complete
B0-ALLMAX, B0-NOTRAP and BP-CONE conclusions. No strip estimate is assumed. -/
theorem bg_model_context_of_inputs {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2 * R)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hd0 : IsDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar})
    (B0_ALLMAX : ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ R φ₀ D Ω2 r φ →
      D = D₀ ∧ EqOn Ω2 Ω0 D₀ ∧ EqOn r r0 D₀ ∧ EqOn φ φ0Dev D₀)
    (B0_NOTRAP : ∀ p ∈ D₀, 0 < partialV D₀ r0 p)
    (BP_CONE : ((∀ u ∈ Ico 0 vStar, 0 < r0 (u, vStar) ∧ r0 (u, vStar) ≤ (vStar - u) / 2) ∧
      Tendsto (fun u => r0 (u, vStar)) (𝓝[<] vStar) (𝓝 0)) ∧
    (∀ u ∈ Ico 0 vStar, partialU D₀ r0 (u, vStar) < 0 ∧ 0 < partialV D₀ r0 (u, vStar)) ∧
    (∀ u ∈ Ico 0 vStar, 1 ≤ hawkingMass Λ D₀ Ω0 r0 (u, vStar)) ∧
    (∀ u ∈ Ico 0 vStar, hawkingMass Λ D₀ Ω0 r0 (u, vStar) < 1 + (-Λ) * r0 (u, vStar)^2))
 :
    let D := Ico (-vStar) 0 ×ˢ Icc 0 (2 * R - vStar)
    let O := barO r0 vStar Ω0
    let r := barPull r0 vStar r0
    barD r0 vStar D₀ = D ∧
    IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev ∧
    IsDoubleNullSolution 3 Λ D O r (barPull r0 vStar φ0Dev) ∧
    (∀ q ∈ D, 0 < partialV D r q) ∧
    (∀ u ∈ Ico (-vStar) 0, r (u, 0) = -u / 2) ∧
    (∀ v ∈ Icc 0 (2 * R - vStar), r (-vStar, v) = (v + vStar) / 2) ∧
    (∀ u ∈ Ico (-vStar) 0, 1 ≤ hawkingMass Λ D O r (u, 0)) := by
  obtain ⟨E, ΩE, rE, φE, hmE, -⟩ :=
    bpExistLam_maximal_of_development ⟨D₀, Ω0, r0, φ0Dev, hd0⟩
  obtain ⟨he, hΩ, hr, hφ⟩ := B0_ALLMAX E ΩE rE φE hmE
  subst E
  have hm0 := Gt21Fix188.isMaximalDevelopment_congr hΩ hr hφ hmE
  obtain ⟨hf, -⟩ := bpGauge_diffeomorphism hΛ hvStar.1 hvStar.2 hd0 hD₀Dom
  have hDu : ∀ p ∈ D₀, p.1 < vStar := by intro p hp; rw [hD₀Dom] at hp; exact hp.2
  have hline : ∀ u ∈ Ico 0 vStar, (u, vStar) ∈ D₀ := by
    intro u hu; rw [hD₀Dom]; exact ⟨⟨hu.1, hu.2.le, hvStar.2.le⟩, hu.2⟩
  have hdatum : phiLam φ₀ vStar 0 = φ₀ := by funext x; simp [phiLam]
  have hm00 : IsMaximalDevelopment 3 Λ R (phiLam φ₀ vStar 0) D₀ Ω0 r0 φ0Dev := hdatum.symm ▸ hm0
  have hcov := bpGauge_covariance_of_domain hΛ hvStar hD₀Dom hm0 0 hm00 hDu
  have hnorms := bpGauge_coneNormalizations_of_reduction hΛ hvStar hD₀Dom hm0 0 hm00
    (fun u hu => ⟨hline u hu, rfl, rfl, rfl⟩)
  have hE : barD r0 vStar D₀ = Ico (-vStar) 0 ×ˢ Icc 0 (2 * R - vStar) := by
    ext q
    constructor
    · rintro ⟨p, ⟨hp, hpv⟩, rfl⟩
      have hpT := hd0.2.1 hp
      change vStar ≤ p.2 at hpv
      exact ⟨hf.mapsTo ⟨hpT.1, hDu p hp⟩, by change 0 ≤ p.2 - vStar; linarith,
        by change p.2 - vStar ≤ 2 * R - vStar; linarith [hpT.2.2]⟩
    · intro hq
      have hu := hf.mapsTo_inv hq.1
      refine ⟨(incomingInverse r0 vStar q.1, q.2 + vStar), ⟨?_, ?_⟩, ?_⟩
      · rw [hD₀Dom]
        exact ⟨⟨hu.1, by linarith [hu.2, hq.2.1], by linarith [hq.2.2]⟩, hu.2⟩
      · change vStar ≤ q.2 + vStar; linarith [hq.2.1]
      · apply Prod.ext
        · exact hf.rightInvOn hq.1
        · change q.2 + vStar - vStar = q.2; ring
  have hs : IsDoubleNullSolution 3 Λ (Ico (-vStar) 0 ×ˢ Icc 0 (2 * R - vStar))
      (barO r0 vStar Ω0) (barPull r0 vStar r0) (barPull r0 vStar φ0Dev) := hE ▸ hcov.1
  have hreg : ∀ q ∈ Ico (-vStar) 0 ×ˢ Icc 0 (2 * R - vStar),
      0 < partialV (Ico (-vStar) 0 ×ˢ Icc 0 (2 * R - vStar)) (barPull r0 vStar r0) q := by
    intro q hq
    have hqb : q ∈ barD r0 vStar D₀ := hE.symm ▸ hq
    obtain ⟨p, ⟨hp, hpv⟩, heq⟩ := hqb
    have hdv := (hcov.2 p hp hpv).2.2.1
    rw [heq, hE] at hdv
    rw [hdv]
    exact B0_NOTRAP p hp
  have hin : ∀ u ∈ Ico (-vStar) 0, barPull r0 vStar r0 (u, 0) = -u / 2 := by
    intro u hu
    have hh := (hnorms.1 u hu).2
    linarith
  have hout : ∀ v ∈ Icc 0 (2 * R - vStar),
      barPull r0 vStar r0 (-vStar, v) = (v - -vStar) / 2 := by
    intro v hv
    have hh := (hnorms.2.1 v hv).2
    linarith
  have hmass : ∀ u ∈ Ico (-vStar) 0,
      1 ≤ hawkingMass Λ (Ico (-vStar) 0 ×ˢ Icc 0 (2 * R - vStar))
        (barO r0 vStar Ω0) (barPull r0 vStar r0) (u, 0) := by
    intro u hu
    have hi := hf.mapsTo_inv hu
    have hmap : barMap r0 vStar (incomingInverse r0 vStar u, vStar) = (u, 0) := by
      apply Prod.ext
      · exact hf.rightInvOn hu
      · simp [barMap]
    have hM := (hcov.2 _ (hline _ hi) le_rfl).1
    rw [hmap, hE] at hM
    rw [hM]
    exact BP_CONE.2.2.1 _ hi
  exact ⟨hE, hm0, hs, hreg, hin, by simpa only [sub_neg_eq_add] using hout, hmass⟩

end CriticalCollapse.BpChainA
