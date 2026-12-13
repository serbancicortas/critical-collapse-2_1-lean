module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio2.ScalarSecond

@[expose] public section

namespace CriticalCollapse.B0ChainARecovery.Prio2

open Set Filter Topology

/-- Graph node P:main-proposition-region-ii#dV2-phi (arXiv v1 L.1799):
a continuous zero boundary trace on the actual strip gives the literal
one-variable V-to-zero limit; the approach eventually lies in the strip. -/
theorem trace_limit_of_zero_extension {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ}
    (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) (hΛ : Λ < 0) (hu : uIn < 0)
    {f : ℝ → ℝ} {T : ℝ × ℝ → ℝ}
    (hT : ContinuousOn T (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (eT : ∀ p ∈ regionIIV n c Λ uIn, T p = f p.2)
    (zT : ∀ p ∈ coneC0Minus uIn, T p = 0) :
    Tendsto f (𝓝[<] 0) (𝓝 0) := by
  have hcB := Phia285.canonicalParameter_bounds hn hc
  have hb : coordV n (vCurve c Λ uIn) < 0 := SmallB151.coordV_neg
    (Riixi300.xi_vCurve_neg_of_neg hcB.2.2 hΛ hu)
  have hmem : ∀ᶠ V in 𝓝[<] (0:ℝ), (uIn,V) ∈ regionIIV n c Λ uIn := by
    filter_upwards [Ioo_mem_nhdsLT hb] with V hV
    exact (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn (uIn,V)).2
      ⟨le_rfl,hu,hV.1.le,hV.2⟩
  have hmap : Tendsto (fun V : ℝ => (uIn,V)) (𝓝[<] 0)
      (𝓝[regionIIV n c Λ uIn ∪ coneC0Minus uIn] (uIn,0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,hmem.mono (fun V hV => Or.inl hV)⟩
    exact (continuous_const.prodMk continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hp : (uIn,0) ∈ coneC0Minus uIn := ⟨le_rfl,hu,rfl⟩
  have H := Tendsto.comp (hT (uIn,0) (Or.inr hp)) hmap
  rw [zT _ hp] at H
  apply H.congr'
  filter_upwards [hmem] with V hV
  exact eT (uIn,V) hV

end CriticalCollapse.B0ChainARecovery.Prio2
