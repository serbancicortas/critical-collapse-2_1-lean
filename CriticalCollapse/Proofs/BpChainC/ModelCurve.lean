module

public import CriticalCollapse.Proofs.BpChainC.GeneralCurve
public import CriticalCollapse.Proofs.BpChainA.BlueshiftSource

@[expose] public section
namespace CriticalCollapse.BpChainC
open Set Filter Topology Bpx292 BpChainA BpChainB Model2

/-- BP-CURVE, source-domain identification:
the common background exterior is exactly the normalized source rectangle. -/
theorem bar_background_domain {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2 * R)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar}) :
    barD r0 vStar D₀ = Ico (-vStar) 0 ×ˢ Icc 0 (2 * R - vStar) := by
  obtain ⟨hf, -⟩ := bpGauge_diffeomorphism hΛ hvStar.1 hvStar.2 hm0.1 hD₀Dom
  have hDu : ∀ p ∈ D₀, p.1 < vStar := by intro p hp; rw [hD₀Dom] at hp; exact hp.2
  ext q
  constructor
  · rintro ⟨p, ⟨hp, hpv⟩, rfl⟩
    have hpT := hm0.1.2.1 hp
    change vStar ≤ p.2 at hpv
    exact ⟨hf.mapsTo ⟨hpT.1, hDu p hp⟩, by change 0 ≤ p.2-vStar; linarith,
      by change p.2-vStar ≤ 2*R-vStar; linarith [hpT.2.2]⟩
  · intro hq
    have hu := hf.mapsTo_inv hq.1
    refine ⟨(incomingInverse r0 vStar q.1, q.2+vStar), ⟨?_, ?_⟩, ?_⟩
    · rw [hD₀Dom]
      exact ⟨⟨hu.1, by linarith [hu.2, hq.2.1], by linarith [hq.2.2]⟩, hu.2⟩
    · change vStar ≤ q.2+vStar; linarith [hq.2.1]
    · apply Prod.ext
      · exact hf.rightInvOn hq.1
      · change q.2+vStar-vStar=q.2; ring

/-- Graph node BP-CURVE, for every p>=2,
on the actual source bar fields. The entire BP-BS conclusion is retained;
the source domain and all derivative transports are proved from the model.
Both cutoffs are fixed before lambda, and the negative uC is chosen after it. -/
theorem bpCurve_model_of_inputs {p : ℕ} (hp : 2 ≤ p)
    {Λ R vStar : ℝ} (hΛ : Λ < 0) (hvStar : vStar ∈ Ioo 0 (2 * R))
    {φ₀ : ℝ → ℝ} {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar})
    {epsPrime v0Prime lam : ℝ} (heps : 0 < epsPrime) (hv0 : 0 < v0Prime)
    (hlam : lam ≠ 0) :
    let D := barD r0 vStar D₀
    let Ω2 := barO r0 vStar Ω0
    let r := barPull r0 vStar r0
    let gamma := renormLapse D Ω2 r
    let b := stripB (-Λ) (-vStar) D Ω2 r
    let s := stripS (-Λ) (-vStar) D Ω2 r
    ∀ (BP_BS : (∀ q ∈ D, 1 ≤ hawkingMass Λ D Ω2 r q ∧ hawkingMass Λ D Ω2 r q ≤ 1 + (-Λ) * r q ^ 2) ∧
    (∀ u ∈ Ico (-vStar) 0, 8 / ((-Λ) * u ^ 2) ≤ gamma (u, 0)) ∧
    (∀ q ∈ D, partialV D r q = (1 / 2) * Real.exp (-b q)) ∧
    (AntitoneOn (fun u => Ω2 (u, 0)) (Ico (-vStar) 0) ∧
      ∀ u ∈ Ico (-vStar) 0, Real.exp (-b (u, 0)) * gamma (u, 0) = 2 * Ω2 (u, 0) ∧
        Real.exp (-b (u, 0)) * gamma (u, 0) ≤ 2 * Ω2 ((-vStar), 0)) ∧
    ((∀ u ∈ Ico (-vStar) 0, 2 * Real.log ((-vStar) / u) ≤ b (u, 0)) ∧
      Tendsto (fun u => b (u, 0)) (𝓝[<] 0) atTop ∧
      ∀ u ∈ Ico (-vStar) 0, Real.exp (-b (u, 0)) ≤ (u / (-vStar)) ^ 2) ∧
    ((∀ u ∈ Ico (-vStar) 0, s u ≤ (|(-vStar)| / 4) * b (u, 0)) ∧
      MonotoneOn s (Ico (-vStar) 0) ∧ MonotoneOn (fun u => b (u, 0)) (Ico (-vStar) 0) ∧
      ∀ u ∈ Ico (-vStar) 0,
        (∫ t in (-vStar)..u, |t| * gamma (t, 0) * Real.exp (b (t, 0))) =
          (4 / (-Λ)) * (Real.exp (b (u, 0)) - 1))),
    let b0 := fun u => b (u,0)
    let g0 := fun u => gamma (u,0)
    let vSharp := General.curveHeight p lam b0 g0
    ContinuousOn vSharp (Ico (-vStar) 0) ∧
    (∀ u ∈ Ico (-vStar) 0, 0 < vSharp u ∧
      |lam| * vSharp u ^ p = Real.exp (-b0 u) *
        |u| ^ (1/2 - 1/(10*p) : ℝ) * Real.sqrt (g0 u)) ∧
    Tendsto vSharp (𝓝[<] 0) (𝓝 0) ∧
    ∃ uC ∈ Ioo (-vStar) 0, ∀ u ∈ Ico uC 0,
      (u, vSharp u) ∈ perturbationRegion p (-vStar) lam epsPrime v0Prime b0 g0 s := by
  dsimp only
  intro BP_BS
  have hE := bar_background_domain hΛ hvStar hm0 hD₀Dom
  have hDu : ∀ p ∈ D₀, p.1 < vStar := by intro p hp; rw [hD₀Dom] at hp; exact hp.2
  have hdatum : phiLam φ₀ vStar 0 = φ₀ := by funext x; simp [phiLam]
  have hm00 : IsMaximalDevelopment 3 Λ R (phiLam φ₀ vStar 0) D₀ Ω0 r0 φ0Dev := hdatum.symm ▸ hm0
  have hcov := bpGauge_covariance_of_domain hΛ hvStar hD₀Dom hm0 0 hm00 hDu
  have hs : IsDoubleNullSolution 3 (-(-Λ)) (Ico (-vStar) 0 ×ˢ Icc 0 (2*R-vStar))
      (barO r0 vStar Ω0) (barPull r0 vStar r0) (barPull r0 vStar φ0Dev) := by
    simpa only [neg_neg, hE] using hcov.1
  have hcorner : ((-vStar), (0 : ℝ)) ∈ Ico (-vStar) 0 ×ˢ Icc 0 (2*R-vStar) :=
    ⟨⟨le_rfl, by linarith [hvStar.1]⟩, le_rfl, by linarith [hvStar.2]⟩
  have hA : 0 < barO r0 vStar Ω0 (-vStar,0) := hs.2.2.2.2.2.1 _ hcorner
  obtain ⟨hmass, hgamma, hdv, hO, hdec, hsdata⟩ := BP_BS
  have hresult := General.bpCurve_of_inputs hp (neg_pos.mpr hΛ)
    (neg_neg_iff_pos.mpr hvStar.1) (by linarith [hvStar.2] : 0 ≤ 2*R-vStar)
    hA hlam heps hv0 (barO r0 vStar Ω0) (barPull r0 vStar r0) (barPull r0 vStar φ0Dev) hs
  have hsEq : BpChainB.coneS (-Λ) (-vStar) (barD r0 vStar D₀)
      (barO r0 vStar Ω0) (barPull r0 vStar r0) =
      stripS (-Λ) (-vStar) (barD r0 vStar D₀) (barO r0 vStar Ω0) (barPull r0 vStar r0) := rfl
  have hBs : _ := hresult
    ⟨by simpa only [neg_neg, ← hE] using hmass,
      by simpa only [← hE] using hgamma,
      by simpa only [← hE, BpChainB.coneB, stripB] using hdv,
      hO.1, by simpa only [← hE, BpChainB.coneB, stripB] using hO.2,
      (by intro u hu; exact ⟨by simpa only [← hE, BpChainB.coneB, stripB] using hdec.1 u hu,
        by simpa only [← hE, BpChainB.coneB, stripB] using hdec.2.2 u hu⟩),
      by simpa only [← hE, BpChainB.coneB, stripB] using hdec.2.1,
      by simpa only [← hE, BpChainB.coneB, BpChainB.coneS, stripB, stripS] using hsdata.1,
      by simpa only [← hE, hsEq] using hsdata.2.1,
      by simpa only [← hE, BpChainB.coneB, stripB] using hsdata.2.2.1,
      by simpa only [← hE, BpChainB.coneB, stripB] using hsdata.2.2.2⟩
  simpa only [← hE, hsEq, BpChainB.coneB, stripB] using hBs

/-- Graph node BP-CURVE, source p=5
interface using exactly sourceVSharp and perturbedRegion, so downstream
model consumers can apply it without a separate field-identification step. -/
theorem bpCurve_source_of_inputs
    {Λ R vStar : ℝ} (hΛ : Λ < 0) (hvStar : vStar ∈ Ioo 0 (2 * R))
    {φ₀ : ℝ → ℝ} {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar})
    {epsPrime v0Prime lam : ℝ} (heps : 0 < epsPrime) (hv0 : 0 < v0Prime)
    (hlam : lam ≠ 0) :
    let D := barD r0 vStar D₀
    let Ω2 := barO r0 vStar Ω0
    let r := barPull r0 vStar r0
    let gamma := renormLapse D Ω2 r
    let b := stripB (-Λ) (-vStar) D Ω2 r
    let s := stripS (-Λ) (-vStar) D Ω2 r
    ∀ (BP_BS : (∀ q ∈ D, 1 ≤ hawkingMass Λ D Ω2 r q ∧ hawkingMass Λ D Ω2 r q ≤ 1 + (-Λ) * r q ^ 2) ∧
    (∀ u ∈ Ico (-vStar) 0, 8 / ((-Λ) * u ^ 2) ≤ gamma (u, 0)) ∧
    (∀ q ∈ D, partialV D r q = (1 / 2) * Real.exp (-b q)) ∧
    (AntitoneOn (fun u => Ω2 (u, 0)) (Ico (-vStar) 0) ∧
      ∀ u ∈ Ico (-vStar) 0, Real.exp (-b (u, 0)) * gamma (u, 0) = 2 * Ω2 (u, 0) ∧
        Real.exp (-b (u, 0)) * gamma (u, 0) ≤ 2 * Ω2 ((-vStar), 0)) ∧
    ((∀ u ∈ Ico (-vStar) 0, 2 * Real.log ((-vStar) / u) ≤ b (u, 0)) ∧
      Tendsto (fun u => b (u, 0)) (𝓝[<] 0) atTop ∧
      ∀ u ∈ Ico (-vStar) 0, Real.exp (-b (u, 0)) ≤ (u / (-vStar)) ^ 2) ∧
    ((∀ u ∈ Ico (-vStar) 0, s u ≤ (|(-vStar)| / 4) * b (u, 0)) ∧
      MonotoneOn s (Ico (-vStar) 0) ∧ MonotoneOn (fun u => b (u, 0)) (Ico (-vStar) 0) ∧
      ∀ u ∈ Ico (-vStar) 0,
        (∫ t in (-vStar)..u, |t| * gamma (t, 0) * Real.exp (b (t, 0))) =
          (4 / (-Λ)) * (Real.exp (b (u, 0)) - 1))),
    let b0 := fun u => b (u,0)
    let g0 := fun u => gamma (u,0)
    let vSharp := sourceVSharp Λ r0 vStar D₀ Ω0 lam
    ContinuousOn vSharp (Ico (-vStar) 0) ∧
    (∀ u ∈ Ico (-vStar) 0, 0 < vSharp u ∧
      |lam| * vSharp u ^ 5 = Real.exp (-b0 u) *
        |u| ^ (1/2 - 1/50 : ℝ) * Real.sqrt (g0 u)) ∧
    Tendsto vSharp (𝓝[<] 0) (𝓝 0) ∧
    ∃ uC ∈ Ioo (-vStar) 0, ∀ u ∈ Ico uC 0,
      (u, vSharp u) ∈ perturbedRegion Λ r0 vStar D₀ Ω0 lam epsPrime v0Prime := by
  have hh := bpCurve_model_of_inputs (p := 5) (by norm_num) hΛ hvStar hm0 hD₀Dom heps hv0 hlam
  dsimp only at hh ⊢
  intro BP_BS
  have hh' := hh BP_BS
  have hfun : General.curveHeight 5 lam
      (fun u => stripB (-Λ) (-vStar) (barD r0 vStar D₀) (barO r0 vStar Ω0) (barPull r0 vStar r0) (u,0))
      (fun u => renormLapse (barD r0 vStar D₀) (barO r0 vStar Ω0) (barPull r0 vStar r0) (u,0)) =
      sourceVSharp Λ r0 vStar D₀ Ω0 lam := by
    funext u
    norm_num [General.curveHeight,sourceVSharp,stripB,barB,barG]
  rw [hfun] at hh'
  simpa only [Nat.cast_ofNat,perturbationRegion,perturbedRegion,stripB,stripS,barB,barG,barS,
    show (10 : ℝ)*5=50 by norm_num] using hh' 

end CriticalCollapse.BpChainC
