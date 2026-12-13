module

public import CriticalCollapse.Proofs.FrontierBP.Regularity
public import CriticalCollapse.Proofs.B0ChainB.SourceExports
public import CriticalCollapse.Proofs.B0ChainC.ConsequencesSource
public import CriticalCollapse.Proofs.GtChain176.ThinStrip
public import CriticalCollapse.Proofs.Goursat.GT17
public import CriticalCollapse.Proofs.Gt21Fix188.Main
public import CriticalCollapse.Proofs.Bpx292.Strip
public import CriticalCollapse.Proofs.Bpx292.Glue
public import CriticalCollapse.Proofs.Bpx292.Existence

@[expose] public section

namespace CriticalCollapse.FrontierW81

open Set B0 B0x287 B0ChainB Bpx292 FrontierBP Elem
set_option autoImplicit false

/-- Graph node BP-EXIST-lam: on the standing
background, each real perturbation has a classical development and a unique
maximal development, with field equality throughout the maximal domain. -/
theorem bpExistLam {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
    {κ uIn V0 : ℝ} (huIn : uIn < 0) {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsB0Solution n Λ uIn V0 Ω2 r φ)
    (hext : ∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2))
    {Vflat : ℝ} (hVflat : Vflat ∈ Ioc 0 V0) :
    let rIn := gaugeF uIn r Vflat / 2
    let vStar := gaugeF uIn r 0
    let φ₀ := initialScalar n uIn V0 r φ
    ∀ lam : ℝ,
      (∃ (D : Set (ℝ × ℝ)) (Ω R Φ : ℝ × ℝ → ℝ),
        IsDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ω R Φ) ∧
      ∃ (D : Set (ℝ × ℝ)) (Ω R Φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ω R Φ ∧
        ∀ (D' : Set (ℝ × ℝ)) (Ω' R' Φ' : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D' Ω' R' Φ' →
          D' = D ∧ EqOn Ω' Ω D ∧ EqOn R' R D ∧ EqOn Φ' Φ D := by
  intro rIn vStar φ₀ lam
  have hg := b0Gauge_fromSolution_of_inputs hn hΛ huIn hVflat hsol hext
  have hv : 0 < vStar := hg.2.2.1.1
  have hvr : vStar < 2 * rIn := hg.2.2.1.2.1
  have hV0 := hVflat.1.trans_le hVflat.2
  have hFull := b0Gauge_fromSolution_of_inputs hn hΛ huIn
    (show V0 ∈ Ioc 0 V0 from ⟨hV0, le_rfl⟩) hsol hext
  have hRadius : rIn ∈ Ioc (vStar / 2) (gaugeF uIn r V0 / 2) := by
    refine ⟨by linarith, ?_⟩
    exact div_le_div_of_nonneg_right
      (hFull.1.1.strictMonoOn.monotoneOn
        ⟨(b0Vchart_neg huIn).le.trans hVflat.1.le, hVflat.2⟩
        ⟨(b0Vchart_neg huIn).le.trans hV0.le, le_rfl⟩ hVflat.2) (by norm_num)
  have hDatum : ContDiffOn ℝ 3 φ₀ (Icc 0 rIn) := by
    have hRegular := (bpReg hn hΛ huIn hV0 hsol hext 1 one_pos rIn hRadius).1
      0 ⟨le_rfl, zero_lt_one⟩
    have hZero : phiLam φ₀ vStar 0 = φ₀ := by
      funext x
      simp [phiLam]
    change ContDiffOn ℝ 3 (phiLam φ₀ vStar 0) (Icc 0 rIn) at hRegular
    rwa [hZero] at hRegular
  have hBackground := B0ChainC.b0Main_of_inputs hn hΛ huIn hVflat hsol hext
  have hd := hBackground.2.1.1
  have hDomain : gaugeD rIn vStar = {p ∈ domainOfDependence rIn | p.1 < vStar} := rfl
  obtain ⟨v0, hv0, width, hwidth, ΩS, rS, φS, hStrip, hPositive, hOutgoing, hIncoming⟩ :=
    bpExistLam_strip hv hvr hDatum hd hDomain lam
  have hv0pos : 0 < v0 := lt_trans (by linarith : 0 < vStar / 2) hv0.1
  obtain ⟨Ω, R, Φ, hDev⟩ := bpExistLam_glue hv hvr hv0pos hv0.2 hwidth.1 hwidth.2
    hDatum hd hDomain lam hStrip hPositive hOutgoing hIncoming
  have hExists : ∃ (D : Set (ℝ × ℝ)) (Ω R Φ : ℝ × ℝ → ℝ),
      IsDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ω R Φ := ⟨_, Ω, R, Φ, hDev⟩
  exact ⟨hExists, bpExistLam_maximal_of_development hExists⟩

end CriticalCollapse.FrontierW81
