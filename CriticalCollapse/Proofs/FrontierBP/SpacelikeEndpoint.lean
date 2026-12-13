module

public import CriticalCollapse.Proofs.FrontierBP.ConeLimit
public import CriticalCollapse.Proofs.Geom.Slice
public import CriticalCollapse.Proofs.BpChainC.ClosedBoundary
public import CriticalCollapse.Proofs.Fs224.Closure
public import CriticalCollapse.Proofs.B0ChainC.Main
public import CriticalCollapse.Proofs.Bpx292.Reduction

@[expose] public section
namespace CriticalCollapse.FrontierBP

open Set Filter Topology B0 B0x287 B0ChainB Bpx292 Elem Geom
set_option autoImplicit false

/-- Graph node SPB-POS#u-e-lt-v-star:
for every positive family member and every maximal development, the
outer edge is reached at a time strictly before the centre endpoint. -/
theorem spbPos_uELtVStar {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
    {κ C C_I uIn V0 : ℝ} (huIn : uIn < 0) {Ω2 r φ : ℝ × ℝ → ℝ}
    (hbg : IsB0Background n Λ κ C C_I uIn V0 Ω2 r φ)
    {Vflat : ℝ} (hVflat : Vflat ∈ Ioc 0 V0) :
    let rIn := gaugeF uIn r Vflat / 2
    let vStar := gaugeF uIn r 0
    let φ₀ := initialScalar n uIn V0 r φ
    ∀ lam : ℝ, 0 < lam →
    ∀ (D : Set (ℝ × ℝ)) (Ωm rm φm : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ωm rm φm →
      let uE := sSup {u | u ∈ Ico 0 vStar ∧ (u, 2 * rIn) ∈ D}
      uE < vStar := by
  intro rIn vStar φ₀ lam hlam D Ωm rm φm hm uE
  have hsol := hbg.1
  have hext := hbg.2.2.1
  have hmain := B0ChainC.b0Main_of_inputs hn hΛ huIn hVflat hsol hext
  have hg := b0Gauge_fromSolution_of_inputs hn hΛ huIn hVflat hsol hext
  have hv : vStar ∈ Ioo 0 (2 * rIn) := ⟨hg.2.2.1.1, hg.2.2.1.2.1⟩
  have hblow := (b0Blowup_fromSolution_of_inputs hn hΛ huIn
    hsol hext (hVflat.1.trans_le hVflat.2)).2
  have hmass := (bpCone_mLimitOne hn hΛ huIn hbg hVflat).2.2
  have hnotrap := B0ChainC.b0Notrap_of_inputs hn hΛ huIn hVflat hsol hext
  have hEmpty := (BpChainC.bpRoot_applyB0E_closed Λ hΛ rIn vStar hv φ₀ hmain.1.2
    (gaugeD rIn vStar) (gaugeLapse n uIn V0 Ω2 r) (gaugeRadius n uIn V0 r)
    (gaugeScalar n uIn V0 r φ) rfl hmain.2.1 hnotrap hblow hmass
    lam hlam D Ωm rm φm hm).1
  have hb := (bpRed_background hΛ hv ⟨rfl, hmain.2.1⟩ hblow lam hm).2.1.2.2.1
  have h26 := Fs224.gt26 hm.1 hΛ
  have hproper := h26.2.1.2.mpr (hb.symm ▸ singleton_nonempty _)
  have hct := (Fs224.gt26_proper_centre hm.1 hproper).2.2.2
  have ht : Fs224.centreTime D = vStar :=
    congrArg Prod.fst (singleton_injective (hct.symm.trans hb))
  have hline : ∀ u, 0 ≤ u → u < vStar → (u, vStar) ∈ D := by
    have hmem : (Fs224.centreTime D, Fs224.centreTime D) ∈ centerEndpoint D := by
      rw [hct]
      exact mem_singleton _
    simpa only [ht] using (h26.2.2.1 hm hmem).1
  have hslice := spbSlice_sliceStructure hm.1 hb hv.2 hline
  obtain ⟨e, ⟨hePos, heLe, heEdge⟩, _⟩ := hslice.2.1
  have hEq : uE = e := by
    dsimp only [uE]
    rw [heEdge, csSup_Ico hePos]
  rw [hEq]
  apply lt_of_le_of_ne heLe
  intro he
  obtain ⟨β₀, hlim, _, _, _, hiff⟩ := hslice.2.2.2.2
  have hβ₀ := hiff.mp hEmpty
  have hTop : Tendsto (sliceBeta rIn D) (𝓝[<] vStar) (𝓝 (2 * rIn)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT hv.1] with u hu
    have huEdge : u ∈ Ico 0 e := ⟨hu.1.le, he.symm ▸ hu.2⟩
    rw [← heEdge] at huEdge
    rcases hslice.1.2.1 u hu.1.le hu.2 with hfull | htruncated
    · exact hfull.2.symm
    · have htop : 2 * rIn ∈ Ico u (sliceBeta rIn D u) := htruncated.1 ▸ huEdge.2
      exact False.elim (not_lt_of_ge htruncated.2.2 htop.2)
  exact hv.2.ne (hβ₀.symm.trans (tendsto_nhds_unique hlim hTop))

end CriticalCollapse.FrontierBP
