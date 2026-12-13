module

public import CriticalCollapse.Proofs.BpMon4.BPMON
public import CriticalCollapse.Proofs.BPIds2.Identities
public import CriticalCollapse.Proofs.B0ChainC.ConsequencesSource
public import CriticalCollapse.Proofs.FrontierBP.ConeMonotonicity
public import CriticalCollapse.Proofs.FrontierBP.ConeLimit

@[expose] public section

namespace CriticalCollapse.FrontierW81

open Set Filter Topology B0 B0x287 B0ChainB FrontierBP Elem
set_option autoImplicit false

/-- Graph node BP-CONE: radius, its left
limit, the two null signs, and the lower and strict upper mass bounds
on the incoming cone of the standing background. -/
theorem bpCone {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
    {κ C C_I uIn V0 : ℝ} (huIn : uIn < 0) {Ω2 r φ : ℝ × ℝ → ℝ}
    (hbg : IsB0Background n Λ κ C C_I uIn V0 Ω2 r φ)
    {Vflat : ℝ} (hVflat : Vflat ∈ Ioc 0 V0) :
    let rIn := gaugeF uIn r Vflat / 2
    let vStar := gaugeF uIn r 0
    let D₀ := gaugeD rIn vStar
    let Ωm := gaugeLapse n uIn V0 Ω2 r
    let rm := gaugeRadius n uIn V0 r
    let m := hawkingMass Λ D₀ Ωm rm
    ((∀ u ∈ Ico 0 vStar, 0 < rm (u, vStar) ∧ rm (u, vStar) ≤ (vStar - u) / 2) ∧
      Tendsto (fun u => rm (u, vStar)) (𝓝[<] vStar) (𝓝 0)) ∧
    (∀ u ∈ Ico 0 vStar, partialU D₀ rm (u, vStar) < 0 ∧ 0 < partialV D₀ rm (u, vStar)) ∧
    (∀ u ∈ Ico 0 vStar, 1 ≤ m (u, vStar)) ∧
    (∀ u ∈ Ico 0 vStar, m (u, vStar) < 1 + |Λ| * rm (u, vStar) ^ 2) := by
  intro rIn vStar D₀ Ωm rm m
  have hsol := hbg.1
  have hext := hbg.2.2.1
  have hg := b0Gauge_fromSolution_of_inputs hn hΛ huIn hVflat hsol hext
  have hv : 0 < vStar := hg.2.2.1.1
  have hBackground := B0ChainC.b0Main_of_inputs hn hΛ huIn hVflat hsol hext
  have hd := hBackground.2.1.1
  have hLine (u : ℝ) (hu : u ∈ Ico 0 vStar) : (u, vStar) ∈ D₀ :=
    ⟨⟨hu.1, hu.2.le, hg.2.2.1.2.1.le⟩, hu.2⟩
  have hBounds (u : ℝ) (hu : u ∈ Ico 0 vStar) :
      0 < rm (u, vStar) ∧ rm (u, vStar) ≤ (vStar - u) / 2 := by
    have hp := hLine u hu
    have hReg := hd.2.2.2.2.2.2.1 _ hp
    refine ⟨lt_of_le_of_ne hReg.1 ?_, (BpMon4.gt08_radiusFlatBound hd hΛ hp).2⟩
    intro hZero
    exact hu.2.ne (hReg.2.mp hZero.symm)
  have hRadiusLimit : Tendsto (fun u => rm (u, vStar)) (𝓝[<] vStar) (𝓝 0) := by
    apply squeeze_zero' (g := fun u : ℝ => (vStar - u) / 2)
    · filter_upwards [Ioo_mem_nhdsLT hv] with u hu
      exact (hBounds u ⟨hu.1.le, hu.2⟩).1.le
    · filter_upwards [Ioo_mem_nhdsLT hv] with u hu
      exact (hBounds u ⟨hu.1.le, hu.2⟩).2
    · have hContinuous : ContinuousAt (fun u : ℝ => (vStar - u) / 2) vStar := by fun_prop
      simpa using hContinuous.tendsto.mono_left nhdsWithin_le_nhds
  have hIn := (BpMon4.bpMon_amended hd hΛ).1
  have hOut := B0ChainC.b0Notrap_of_inputs hn hΛ huIn hVflat hsol hext
  obtain ⟨_, _, mStar, hMassLimit, hMassBound⟩ :=
    bpCone_mNonincreasing hn hΛ huIn hsol hext hVflat
  have hLimitOne := (bpCone_mLimitOne hn hΛ huIn hbg hVflat).2.2
  have hmStar : mStar = 1 := tendsto_nhds_unique hMassLimit hLimitOne
  refine ⟨⟨hBounds, hRadiusLimit⟩, fun u hu => ⟨hIn _ (hLine u hu), hOut _ (hLine u hu)⟩,
    ?_, ?_⟩
  · simpa only [hmStar] using hMassBound
  · intro u hu
    have hp := hLine u hu
    have hΩ := hd.2.2.2.2.2.1.2.2.2.2.2.1 _ hp
    exact (BPIds2.bpIds_regularTrapped_of_nonpos hΩ (hIn _ hp) hΛ.le).1.mp (hOut _ hp)

end CriticalCollapse.FrontierW81
