module

public import CriticalCollapse.Proofs.C3Fwd.ClosedComposition
public import CriticalCollapse.Proofs.GGGou2.Full

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set Filter Topology Goursat

/-- Graph node P53G-CONV, wave-equation passage (P52-GAPS L268–270):
uniform convergence of the values and both first coordinate fields of
positive-radius C1 wave solutions gives a C1 wave solution on the same
closed rectangle. The mixed equation is derived, including its endpoints;
no second derivative convergence or mixed-equation premise for the limit
is required. -/
theorem p53gConv_C1_wave_limit
    {a b T Λ ε₀ r₀ : ℝ} (hab : a < b) (hT : 0 < T)
    (hε₀ : 0 < ε₀) (hr₀ : 0 < r₀)
    {X A B : ℝ → ℝ × ℝ → ℝ × ℝ × ℝ}
    {x u v : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hsol : ∀ ε ∈ Ioo 0 ε₀, IsC1WaveSolution Λ a b 0 T (X ε) (A ε) (B ε))
    (hlower : ∀ ε ∈ Ioo 0 ε₀, ∀ p ∈ Icc a b ×ˢ Icc 0 T, r₀ ≤ (X ε p).1)
    (hX : TendstoUniformlyOn X x (𝓝[>] (0:ℝ)) (Icc a b ×ˢ Icc 0 T))
    (hA : TendstoUniformlyOn A u (𝓝[>] (0:ℝ)) (Icc a b ×ˢ Icc 0 T))
    (hB : TendstoUniformlyOn B v (𝓝[>] (0:ℝ)) (Icc a b ×ˢ Icc 0 T)) :
    IsC1WaveSolution Λ a b 0 T x u v ∧
      ∀ p ∈ Icc a b ×ˢ Icc 0 T, r₀ ≤ (x p).1 := by
  have hsmall : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioo 0 ε₀ := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hε₀).filter_mono nhdsWithin_le_nhds] with ε hε hεup
    exact ⟨hε,hεup⟩
  have hs (ε : ℝ) (hε : ε ∈ Ioo 0 ε₀) := hsol ε hε
  simp only [IsC1WaveSolution,uIcc_of_le hab.le,uIcc_of_le hT.le] at hs ⊢
  let Q := Icc a b ×ˢ Icc 0 T
  have hxc : ContinuousOn x Q := hX.continuousOn
    (hsmall.mono (fun ε hε => (hs ε hε).1)).frequently
  have huc : ContinuousOn u Q := hA.continuousOn
    (hsmall.mono (fun ε hε => (hs ε hε).2.1)).frequently
  have hvc : ContinuousOn v Q := hB.continuousOn
    (hsmall.mono (fun ε hε => (hs ε hε).2.2.1)).frequently
  have hlo : ∀ p ∈ Q, r₀ ≤ (x p).1 := by
    intro p hp
    exact le_of_tendsto_of_tendsto tendsto_const_nhds
      (continuous_fst.continuousAt.tendsto.comp (hX.tendsto_at hp))
      (hsmall.mono (fun ε hε => hlower ε hε p hp))
  have hpos : ∀ p ∈ Q, 0 < (x p).1 := fun p hp => hr₀.trans_le (hlo p hp)
  have hJ := hX.tendstoLocallyUniformlyOn.prodMk
    (hA.tendstoLocallyUniformlyOn.prodMk hB.tendstoLocallyUniformlyOn)
  have hF : TendstoUniformlyOn
      (fun ε p => waveF Λ (X ε p) (A ε p) (B ε p))
      (fun p => waveF Λ (x p) (u p) (v p)) (𝓝[>] (0:ℝ)) Q := by
    apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_Icc.prod isCompact_Icc)).mp
    apply p53gConv_continuous_composition
      (g := fun z => waveF Λ z.1 z.2.1 z.2.2) hJ
      (hxc.prodMk (huc.prodMk hvc))
    intro p hp
    change ContinuousAt (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      waveF Λ z.1 z.2.1 z.2.2) (x p,u p,v p)
    unfold waveF
    fun_prop (disch := exact mul_ne_zero (by norm_num) (hpos p hp).ne')
  have hFc : ContinuousOn (fun p => waveF Λ (x p) (u p) (v p)) Q :=
    (continuousOn_waveF Λ).comp (hxc.prodMk (huc.prodMk hvc))
      (fun p hp => (hpos p hp).ne')
  refine ⟨⟨hxc,huc,hvc,?_,?_,?_⟩,hlo⟩
  · intro p hp
    have hval := (hX.comp (fun s : ℝ => (s,p.2))).mono
      (show Icc a b ⊆ (fun s : ℝ => (s,p.2)) ⁻¹' Q from fun s hs => ⟨hs,hp.2⟩)
    have hder := (hA.comp (fun s : ℝ => (s,p.2))).mono
      (show Icc a b ⊆ (fun s : ℝ => (s,p.2)) ⁻¹' Q from fun s hs => ⟨hs,hp.2⟩)
    exact p53gConv_derivative_limit_on_interval hab hε₀
      (fun ε hε s hs' => (hs ε hε).2.2.2.1 (s,p.2) ⟨hs',hp.2⟩)
      hval hder (huc.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs => ⟨hs,hp.2⟩)) p.1 hp.1
  · intro p hp
    have hval := (hX.comp (fun t : ℝ => (p.1,t))).mono
      (show Icc 0 T ⊆ (fun t : ℝ => (p.1,t)) ⁻¹' Q from fun t ht => ⟨hp.1,ht⟩)
    have hder := (hB.comp (fun t : ℝ => (p.1,t))).mono
      (show Icc 0 T ⊆ (fun t : ℝ => (p.1,t)) ⁻¹' Q from fun t ht => ⟨hp.1,ht⟩)
    exact p53gConv_derivative_limit_on_interval hT hε₀
      (fun ε hε t ht => (hs ε hε).2.2.2.2.1 (p.1,t) ⟨hp.1,ht⟩)
      hval hder (hvc.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => ⟨hp.1,ht⟩)) p.2 hp.2
  · intro p hp
    have hval := (hA.comp (fun t : ℝ => (p.1,t))).mono
      (show Icc 0 T ⊆ (fun t : ℝ => (p.1,t)) ⁻¹' Q from fun t ht => ⟨hp.1,ht⟩)
    have hder := (hF.comp (fun t : ℝ => (p.1,t))).mono
      (show Icc 0 T ⊆ (fun t : ℝ => (p.1,t)) ⁻¹' Q from fun t ht => ⟨hp.1,ht⟩)
    exact p53gConv_derivative_limit_on_interval hT hε₀
      (fun ε hε t ht => (hs ε hε).2.2.2.2.2 (p.1,t) ⟨hp.1,ht⟩)
      hval hder (hFc.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => ⟨hp.1,ht⟩)) p.2 hp.2

end CriticalCollapse.C3Fwd
