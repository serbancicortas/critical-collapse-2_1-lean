module

public import Mathlib.Topology.TietzeExtension
public import CriticalCollapse.Proofs.NonColl.SeamJointTransport

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter MeasureTheory
open scoped Topology Interval

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, (2.4.1)).
On a swept patch with the actual commuted forcing on an open side,
a supplied interval-integrable C23 majorant on the active slices
controls the moving-boundary integrals. The continuous representative
supplies the limit, including at the matching-curve endpoint. -/
theorem seamC3S1_movingTransportWithMajorant
    {D S : Set (ℝ × ℝ)} {p : ℝ × ℝ} {a b e₀ : ℝ}
    {endpoint bound : ℝ → ℝ} {g : ℝ × ℝ → ℝ} {F : (ℝ × ℝ) → ℝ → ℝ}
    (hD : IsClosed D) (hg : ContinuousOn g D)
    (h₀ : a ≤ p.1 ∧ p.1 ≤ e₀ ∧ e₀ ≤ b)
    (he : Tendsto (fun q : ℝ × ℝ => endpoint q.2) (𝓝[S] p) (𝓝 e₀))
    (hrange : ∀ᶠ q in 𝓝[S] p, a ≤ q.1 ∧ q.1 ≤ endpoint q.2 ∧ endpoint q.2 ≤ b)
    (hSlice : ∀ᶠ q in 𝓝[S] p, ∀ s ∈ Icc q.1 (endpoint q.2),
      (s,q.2) ∈ D ∧ F q s = g (s,q.2))
    (hbound : ∀ᶠ q in 𝓝[S] p, ∀ s : ℝ,
      ‖(Ioc q.1 (endpoint q.2)).indicator (F q) s‖ ≤ bound s)
    (hboundInt : IntervalIntegrable bound volume a b)
    (hSeam : MapsTo (fun s : ℝ => (s,p.2)) (Icc p.1 e₀) D) :
    Tendsto (fun q => ∫ s in endpoint q.2..q.1, F q s)
      (𝓝[S] p) (𝓝 (∫ s in e₀..p.1, g (s,p.2))) := by
  let gD : C(D, ℝ) := ⟨fun q => g q, continuousOn_iff_continuous_domRestrict.mp hg⟩
  obtain ⟨G,hG⟩ := gD.exists_restrict_eq hD
  have hgEq : EqOn G g D := fun q hq => congrArg (fun f : C(D, ℝ) => f ⟨q,hq⟩) hG
  let Gs (q : ℝ × ℝ) (s : ℝ) := G (s,q.2)
  have hm : ∀ᶠ q in 𝓝[S] p, AEStronglyMeasurable
      ((Ioc q.1 (endpoint q.2)).indicator (Gs q)) (volume.restrict (Ι a b)) := by
    apply Eventually.of_forall
    intro q
    exact ((G.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (μ := volume.restrict (Ι a b))).indicator measurableSet_Ioc
  have hb : ∀ᶠ q in 𝓝[S] p, ∀ᵐ s ∂volume, s ∈ Ι a b →
      ‖(Ioc q.1 (endpoint q.2)).indicator (Gs q) s‖ ≤ bound s := by
    filter_upwards [hSlice,hbound] with q hq hbq
    apply Eventually.of_forall
    intro s _
    have hEq : (Ioc q.1 (endpoint q.2)).indicator (Gs q) s =
        (Ioc q.1 (endpoint q.2)).indicator (F q) s := by
      by_cases hs : s ∈ Ioc q.1 (endpoint q.2)
      · rw [indicator_of_mem hs,indicator_of_mem hs]
        obtain ⟨hmem,hForce⟩ := hq s (Ioc_subset_Icc_self hs)
        exact (hgEq hmem).trans hForce.symm
      · rw [indicator_of_notMem hs,indicator_of_notMem hs]
    rw [hEq]
    exact hbq s
  have hlim : ∀ᵐ s ∂volume, s ∈ Ioo p.1 e₀ →
      Tendsto (fun q => Gs q s) (𝓝[S] p) (𝓝 (g (s,p.2))) := by
    apply Eventually.of_forall
    intro s hs
    rw [← hgEq (hSeam (Ioo_subset_Icc_self hs))]
    exact (G.continuous.comp (continuous_const.prodMk continuous_snd)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hInt := seamC3S1_integralWithMovingSlice h₀
    (continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) he hrange hm hb
    hboundInt hlim
  apply hInt.congr'
  filter_upwards [hrange,hSlice] with q hq hs
  apply intervalIntegral.integral_congr
  intro s ht
  rw [uIcc_comm,uIcc_of_le hq.2.1] at ht
  exact (hgEq (hs s ht).1).trans (hs s ht).2.symm

end CriticalCollapse.NonColl
