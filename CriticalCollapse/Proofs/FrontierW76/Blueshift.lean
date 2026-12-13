module

public import CriticalCollapse.Proofs.FrontierW81.Cone
public import CriticalCollapse.Proofs.FrontierW86.Gauge
public import CriticalCollapse.Proofs.B0ChainB.SourceExports
public import CriticalCollapse.Proofs.B0ChainC.ConsequencesSource
public import CriticalCollapse.Proofs.BPIds2.Identities
public import CriticalCollapse.Proofs.BpMon4.BPMON
public import CriticalCollapse.Proofs.BpChainA.BsAssembly

@[expose] public section

namespace CriticalCollapse.FrontierW76

open Set Filter Topology MeasureTheory B0 B0x287 B0ChainB Bpx292 Elem FrontierBP

set_option autoImplicit false

/-- The incoming primitive x in, with γ in the bar gauge. -/
noncomputable def stripX (u₀ : ℝ) (γ : ℝ × ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ t in u₀..u, (|t| * γ (t, 0)) ^ (3 / 2 : ℝ)

/-- Graph node BP-BS: the mass bounds,
incoming lapse estimate, exact radius transport, lapse monotonicity,
blueshift divergence and decay, and the incoming integral identities for
every standing zero-branch background in the bar gauge. -/
theorem bpBs {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
    {κ C C_I uIn V₀ : ℝ} (huIn : uIn < 0) {Ωb rb φb : ℝ × ℝ → ℝ}
    (hBg : IsB0Background n Λ κ C C_I uIn V₀ Ωb rb φb)
    {Vflat : ℝ} (hVflat : Vflat ∈ Ioc 0 V₀) :
    let R := gaugeF uIn rb Vflat / 2
    let vStar := gaugeF uIn rb 0
    let D₀ := gaugeD R vStar
    let Ω₀ := gaugeLapse n uIn V₀ Ωb rb
    let r₀ := gaugeRadius n uIn V₀ rb
    let E := barD r₀ vStar D₀
    let u₀ := -vStar
    let Ω := barO r₀ vStar Ω₀
    let r := barPull r₀ vStar r₀
    let m := hawkingMass Λ E Ω r
    let L := |Λ|
    let γ := barG r₀ vStar D₀ Ω₀ r₀
    let b := barB Λ r₀ vStar D₀ Ω₀ r₀
    let s := barS Λ r₀ vStar D₀ Ω₀ r₀
    let a₀ := Ω (u₀, 0)
    0 < a₀ ∧
    (∀ q ∈ E, 1 ≤ m q ∧ m q ≤ 1 + L * r q ^ 2) ∧
    (∀ u ∈ Ico u₀ 0, 8 / (L * u ^ 2) ≤ γ (u, 0)) ∧
    (∀ q ∈ E, partialV E r q = (1 / 2) * Real.exp (-b q)) ∧
    (AntitoneOn (fun u => Ω (u, 0)) (Ico u₀ 0) ∧
      ∀ u ∈ Ico u₀ 0, Real.exp (-b (u, 0)) * γ (u, 0) = 2 * Ω (u, 0) ∧
        Real.exp (-b (u, 0)) * γ (u, 0) ≤ 2 * a₀) ∧
    ((∀ u ∈ Ico u₀ 0, 2 * Real.log (u₀ / u) ≤ b (u, 0)) ∧
      Tendsto (fun u => b (u, 0)) (𝓝[<] 0) atTop ∧
      ∀ u ∈ Ico u₀ 0, Real.exp (-b (u, 0)) ≤ (u / u₀) ^ 2) ∧
    ((∀ u ∈ Ico u₀ 0, s u ≤ (|u₀| / 4) * b (u, 0)) ∧
      MonotoneOn s (Ico u₀ 0) ∧ MonotoneOn (fun u => b (u, 0)) (Ico u₀ 0) ∧
      ∀ u ∈ Ico u₀ 0,
        (∫ t in u₀..u, |t| * γ (t, 0) * Real.exp (b (t, 0))) =
          (4 / L) * (Real.exp (b (u, 0)) - 1)) := by
  intro R vStar D₀ Ω₀ r₀ E u₀ Ω r m L γ b s a₀
  let φ₀ := initialScalar n uIn V₀ rb φb
  let φm := gaugeScalar n uIn V₀ rb φb
  let Φ := barMap r₀ vStar
  let I := Ico u₀ 0
  let J := Icc 0 (2 * R - vStar)
  have hB0Gauge := b0Gauge_fromSolution_of_inputs hn hΛ huIn hVflat hBg.1 hBg.2.2.1
  have hStart : 0 < vStar := hB0Gauge.2.2.1.1
  have hEnd : vStar < 2 * R := hB0Gauge.2.2.1.2.1
  have hWidth : 0 < 2 * R - vStar := sub_pos.mpr hEnd
  have hMax : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω₀ r₀ φm :=
    (B0ChainC.b0Main_of_inputs hn hΛ huIn hVflat hBg.1 hBg.2.2.1).2.1
  have hZeroData : phiLam φ₀ vStar 0 = φ₀ := by funext ρ; simp [phiLam]
  have hGauge := FrontierW86.bpGauge hn hΛ huIn hBg hVflat
  have hDiffeo := hGauge.2.2.2.2.1
  obtain ⟨_, _, hFields, hSolution, hCov, _, hIncoming, _, hOutgoing⟩ :=
    hGauge.2.2.2.2.2.1 0 le_rfl D₀ Ω₀ r₀ φm (hZeroData.symm ▸ hMax)
  change IsDoubleNullSolution 3 Λ E Ω r (barPull r₀ vStar φm) at hSolution
  have hRegular₀ : ∀ p ∈ D₀, 0 < partialV D₀ r₀ p :=
    B0ChainC.b0Notrap_of_inputs hn hΛ huIn hVflat hBg.1 hBg.2.2.1
  have hCone := FrontierW81.bpCone hn hΛ huIn hBg hVflat
  have hRect : E = I ×ˢ J := by
    ext q
    constructor
    · rintro ⟨p, ⟨hp, hv⟩, rfl⟩
      change vStar ≤ p.2 at hv
      exact ⟨hDiffeo.mapsTo ⟨hp.1.1, hp.2⟩,
        sub_nonneg.mpr hv, sub_le_sub_right hp.1.2.2 _⟩
    · intro hq
      let u := incomingInverse r₀ vStar q.1
      have hu : u ∈ Ico 0 vStar := hDiffeo.mapsTo_inv hq.1
      refine ⟨(u, q.2 + vStar), ⟨⟨⟨hu.1, ?_, ?_⟩, hu.2⟩, ?_⟩, ?_⟩
      · linarith [hu.2, hq.2.1]
      · linarith [hq.2.2]
      · change vStar ≤ q.2 + vStar
        linarith [hq.2.1]
      · exact Prod.ext (hDiffeo.rightInvOn hq.1) (add_sub_cancel_right q.2 vStar)
  have hRegular : ∀ q ∈ E, 0 < partialV E r q := by
    rintro q ⟨p, ⟨hp, hv⟩, rfl⟩
    exact sign_eq_one_iff.mp ((hCov p hp hv).2.1.trans
      (sign_eq_one_iff.mpr (hRegular₀ p hp)))
  have hMass : ∀ q ∈ E, 1 ≤ m q ∧ m q ≤ 1 + L * r q ^ 2 := by
    have hModelSolution : IsDoubleNullSolution 3 Λ D₀ Ω₀ r₀ φm := hMax.1.2.2.2.2.2.1
    have hMon := BpMon4.bpMon_amended hMax.1 hΛ
    rintro q ⟨p, ⟨hp, hv⟩, rfl⟩
    change vStar ≤ p.2 at hv
    have hpLine : p.1 ∈ Ico 0 vStar := ⟨hp.1.1, hp.2⟩
    have hMonMass := (hMon.2.2.2.2 p.1 vStar p.2 hv (by
      intro v hseg
      have hmem : (p.1, v) ∈ D₀ :=
        ⟨⟨hpLine.1, hpLine.2.le.trans hseg.1, hseg.2.trans hp.1.2.2⟩, hpLine.2⟩
      exact ⟨hmem, hRegular₀ _ hmem⟩)).1
    have hΩpos := hModelSolution.2.2.2.2.2.1 p hp
    have hUpper := (BPIds2.bpIds_regularTrapped_of_nonpos hΩpos (hMon.1 p hp) hΛ.le).1.mp
      (hRegular₀ p hp)
    change 1 ≤ m (Φ p) ∧ m (Φ p) ≤ 1 + L * r (Φ p) ^ 2
    have hMassCov : m (Φ p) = hawkingMass Λ D₀ Ω₀ r₀ p := (hCov p hp hv).1
    have hRadiusCov : r (Φ p) = r₀ p := (hFields p hp hv).2.1
    rw [hMassCov, hRadiusCov]
    exact ⟨(hCone.2.2.1 p.1 hpLine).trans hMonMass, hUpper.le⟩
  have hMassIncoming : ∀ u ∈ I, 1 ≤ hawkingMass Λ E Ω r (u, 0) := by
    intro u hu
    have hp : (u, (0 : ℝ)) ∈ I ×ˢ J := ⟨hu, le_rfl, hWidth.le⟩
    exact (hMass (u, 0) (hRect.symm ▸ hp)).1
  have hNormalized := BpChainA.bs_normalized_strip hΛ (neg_neg_iff_pos.mpr hStart) hWidth
    (hRect ▸ hSolution) (hRect ▸ hRegular)
    (fun u hu => by linarith only [hIncoming u hu])
    (fun v hv => by linarith only [hOutgoing v hv])
    (hRect ▸ hMassIncoming)
  refine ⟨hGauge.2.2.2.2.2.2.1, hMass, ?_⟩
  have hGamma : γ = Model2.renormLapse E Ω r := rfl
  have hB : b = BpChainA.stripB (-Λ) u₀ E Ω r := rfl
  have hS : s = BpChainA.stripS (-Λ) u₀ E Ω r := rfl
  rw [show L = -Λ from abs_of_neg hΛ, hGamma, hB, hS, hRect]
  exact hNormalized.2

end CriticalCollapse.FrontierW76
