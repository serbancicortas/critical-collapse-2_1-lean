module

public import CriticalCollapse.Proofs.FrontierBP.Background
public import CriticalCollapse.Proofs.B0ChainC.ConsequencesSource
public import CriticalCollapse.Proofs.BPIds2.Identities
public import CriticalCollapse.Proofs.Bpx292.Cone
public import CriticalCollapse.Proofs.Trans.H4Commuted

@[expose] public section
namespace CriticalCollapse.FrontierBP

open Set Filter Topology B0 B0x287 B0ChainB Elem
set_option autoImplicit false

/-- Graph node BP-CONE#m-nonincreasing:
the mass obeys the incoming propagation identity with nonpositive derivative
on C₀⁻, is antitone there, and is bounded below by its finite left limit. -/
theorem bpCone_mNonincreasing {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
    {κ uIn V0 : ℝ} (huIn : uIn < 0) {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsB0Solution n Λ uIn V0 Ω2 r φ)
    (hext : ∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2))
    {Vflat : ℝ} (hVflat : Vflat ∈ Ioc 0 V0) :
    let rIn := gaugeF uIn r Vflat / 2
    let vStar := gaugeF uIn r 0
    let D₀ := gaugeD rIn vStar
    let Ωm := gaugeLapse n uIn V0 Ω2 r
    let rm := gaugeRadius n uIn V0 r
    let φm := gaugeScalar n uIn V0 r φ
    let m := hawkingMass Λ D₀ Ωm rm
    (∀ u ∈ Ico 0 vStar,
      partialU D₀ m (u, vStar) =
        -4 * (Ωm (u, vStar))⁻¹ * partialV D₀ rm (u, vStar) * rm (u, vStar) *
          (partialU D₀ φm (u, vStar)) ^ 2 ∧
      partialU D₀ m (u, vStar) ≤ 0) ∧
    AntitoneOn (fun u => m (u, vStar)) (Ico 0 vStar) ∧
    ∃ mStar : ℝ, Tendsto (fun u => m (u, vStar)) (𝓝[<] vStar) (𝓝 mStar) ∧
      ∀ u ∈ Ico 0 vStar, mStar ≤ m (u, vStar) := by
  intro rIn vStar D₀ Ωm rm φm m
  have hmain := B0ChainC.b0Main_of_inputs hn hΛ huIn hVflat hsol hext
  have hg := b0Gauge_fromSolution_of_inputs hn hΛ huIn hVflat hsol hext
  have hd : IsDevelopment 3 Λ rIn (initialScalar n uIn V0 r φ) D₀ Ωm rm φm :=
    hmain.2.1.1
  have hline (u : ℝ) (hu : u ∈ Ico 0 vStar) : (u, vStar) ∈ D₀ :=
    ⟨⟨hu.1, hu.2.le, hg.2.2.1.2.1.le⟩, hu.2⟩
  have hpos := B0ChainC.b0Notrap_of_inputs hn hΛ huIn hVflat hsol hext
  have hmono := Bpx292.bpCone_m_nonincreasing_of_inputs hd hΛ hg.2.2.1.1 hline hpos
  refine ⟨?_, hmono.2⟩
  intro u hu
  have hp := hline u hu
  have hclosed := DoubleNull.mem_closure_interior_of_isDevelopment hd hp
  have hsolution := hd.2.2.2.2.2.1
  have hs := Trans.isDoubleNullSolution_of_le hsolution (le_refl 2) (show 2 ≤ (3 : ℕ) by decide)
  have hr : 0 ≤ rm (u, vStar) :=
    (BpMon4.gt08_radiusFlatBound hd hΛ hp).1
  exact ⟨(BPIds2.bpIds_massAndDvLogGamma hs hp hclosed (hpos _ hp).ne' hr).1.2,
    (hmono.1 u hu).2⟩

end CriticalCollapse.FrontierBP
