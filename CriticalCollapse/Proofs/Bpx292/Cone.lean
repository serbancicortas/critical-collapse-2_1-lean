module

public import CriticalCollapse.Proofs.BpTsc.SegmentCalculus
public import Mathlib.Topology.Order.Monotone

@[expose] public section
namespace CriticalCollapse.Bpx292
open Set Filter Topology

/-- Graph node BP-CONE#m-nonincreasing: the
incoming mass identity and sign give antitonicity on the common outgoing
cone. Nonnegative mass gives a finite left limit, which bounds every value
from below. The open B0-NOTRAP predecessor is its full pointwise conclusion. -/
theorem bpCone_m_nonincreasing_of_inputs {Λ rIn vStar : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment 3 Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0) (hv : 0 < vStar)
    (hline : ∀ u ∈ Ico 0 vStar, (u, vStar) ∈ D)
    (B0_NOTRAP : ∀ p ∈ D, 0 < partialV D r p) :
    (∀ u ∈ Ico 0 vStar,
      partialU D (hawkingMass Λ D Ω2 r) (u, vStar) =
        -4 * (Ω2 (u, vStar))⁻¹ * partialV D r (u, vStar) * r (u, vStar) *
          (partialU D φ (u, vStar))^2 ∧
      partialU D (hawkingMass Λ D Ω2 r) (u, vStar) ≤ 0) ∧
    AntitoneOn (fun u => hawkingMass Λ D Ω2 r (u, vStar)) (Ico 0 vStar) ∧
    ∃ mStar : ℝ, Tendsto (fun u => hawkingMass Λ D Ω2 r (u, vStar)) (𝓝[<] vStar) (𝓝 mStar) ∧
      ∀ u ∈ Ico 0 vStar, mStar ≤ hawkingMass Λ D Ω2 r (u, vStar) := by
  have hsign : ∀ u ∈ Ico 0 vStar,
      partialU D (hawkingMass Λ D Ω2 r) (u, vStar) ≤ 0 := by
    intro u hu
    exact (BpMon4.gt08_massDerivativeSigns hd hΛ (hline u hu)).2.1
      (B0_NOTRAP _ (hline u hu)).le
  have hanti : AntitoneOn (fun u => hawkingMass Λ D Ω2 r (u, vStar)) (Ico 0 vStar) := by
    intro u hu u' hu' huu'
    apply BpTsc.incoming_le hd.2.2.2.2.2.1.2.1 (BpTsc.mass_regular hd) huu'
    · intro t ht
      exact hline t ⟨hu.1.trans ht.1, ht.2.trans_lt hu'.2⟩
    · intro t ht
      exact hsign t ⟨hu.1.trans ht.1, ht.2.trans_lt hu'.2⟩
  have hanti' := hanti.mono (Ioo_subset_Ico_self : Ioo 0 vStar ⊆ Ico 0 vStar)
  have hbdd : BddBelow ((fun u => hawkingMass Λ D Ω2 r (u, vStar)) '' Ioo 0 vStar) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact BpMon4.gt08_massNonnegative hd hΛ (hline u ⟨hu.1.le, hu.2⟩)
  have hlim := hanti'.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.mpr hv) hbdd
  refine ⟨?_, hanti, _, hlim, ?_⟩
  · intro u hu
    exact ⟨(Ident.w2_massPropagation hd.2.2.2.2.2.1 (hline u hu)
      (DoubleNull.mem_closure_interior_of_isDevelopment hd (hline u hu))).2, hsign u hu⟩
  · intro u hu
    apply le_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsLT hu.2] with t ht
    exact hanti hu ⟨hu.1.trans ht.1.le, ht.2⟩ ht.1.le

/-- Graph node BP-CONE: all four cone
clauses, with the finite mass limit supplied by its open predecessor. The
incoming monotonicity conclusion is proved above directly from landed results. -/
theorem bpCone_of_inputs {Λ rIn vStar : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment 3 Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0) (hv : 0 < vStar)
    (hline : ∀ u ∈ Ico 0 vStar, (u, vStar) ∈ D)
    (B0_NOTRAP : ∀ p ∈ D, 0 < partialV D r p)
    (BP_CONE_m_limit_one :
      (∀ u ∈ Ico 0 vStar, |hawkingMass Λ D Ω2 r (u, vStar) - 1| ≤
        4 * (Ω2 (u, vStar))⁻¹ * |partialU D r (u, vStar)| * partialV D r (u, vStar) +
          (-Λ) * r (u, vStar)^2) ∧
      Tendsto (fun u => hawkingMass Λ D Ω2 r (u, vStar)) (𝓝[<] vStar) (𝓝 1)) :
    ((∀ u ∈ Ico 0 vStar, 0 < r (u, vStar) ∧ r (u, vStar) ≤ (vStar - u) / 2) ∧
      Tendsto (fun u => r (u, vStar)) (𝓝[<] vStar) (𝓝 0)) ∧
    (∀ u ∈ Ico 0 vStar, partialU D r (u, vStar) < 0 ∧ 0 < partialV D r (u, vStar)) ∧
    (∀ u ∈ Ico 0 vStar, 1 ≤ hawkingMass Λ D Ω2 r (u, vStar)) ∧
    (∀ u ∈ Ico 0 vStar, hawkingMass Λ D Ω2 r (u, vStar) < 1 + (-Λ) * r (u, vStar)^2) := by
  have hrad : ∀ u ∈ Ico 0 vStar,
      0 < r (u, vStar) ∧ r (u, vStar) ≤ (vStar - u) / 2 := by
    intro u hu
    have hreg := hd.2.2.2.2.2.2.1 _ (hline u hu)
    refine ⟨lt_of_le_of_ne hreg.1 ?_, (BpMon4.gt08_radiusFlatBound hd hΛ (hline u hu)).2⟩
    intro he
    have hc : (u, vStar) ∈ centerLine := hreg.2.mp he.symm
    exact hu.2.ne hc
  have hr0 : Tendsto (fun u => r (u, vStar)) (𝓝[<] vStar) (𝓝 0) := by
    apply squeeze_zero' (g := fun u : ℝ => (vStar - u) / 2)
    · filter_upwards [Ioo_mem_nhdsLT hv] with u hu
      exact (hrad u ⟨hu.1.le, hu.2⟩).1.le
    · filter_upwards [Ioo_mem_nhdsLT hv] with u hu
      exact (hrad u ⟨hu.1.le, hu.2⟩).2
    · have hh : ContinuousAt (fun u : ℝ => (vStar - u) / 2) vStar := by fun_prop
      simpa using hh.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨-, -, mStar, hlim, hlow⟩ := bpCone_m_nonincreasing_of_inputs hd hΛ hv hline B0_NOTRAP
  have hmStar : mStar = 1 := tendsto_nhds_unique hlim BP_CONE_m_limit_one.2
  refine ⟨⟨hrad, hr0⟩, ?_, ?_, ?_⟩
  · intro u hu
    exact ⟨BpMon4.gt08_duRadiusNegative hd hΛ (hline u hu), B0_NOTRAP _ (hline u hu)⟩
  · simpa only [hmStar] using hlow
  · intro u hu
    have hp := hline u hu
    have hΩ := hd.2.2.2.2.2.1.2.2.2.2.2.1 _ hp
    have hdu := BpMon4.gt08_duRadiusNegative hd hΛ hp
    have hdv := B0_NOTRAP _ hp
    have hprod : 4 * (Ω2 (u, vStar))⁻¹ * partialU D r (u, vStar) * partialV D r (u, vStar) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hdu) hdv
    unfold hawkingMass
    linarith


/-- Graph node BP-CONE, complete source
interface: both open mass predecessors occur as their full source conclusions.
The monotonicity predecessor has an independent proof earlier in this module. -/
theorem bpCone_source_of_inputs {Λ rIn vStar : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment 3 Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0) (hv : 0 < vStar)
    (hline : ∀ u ∈ Ico 0 vStar, (u, vStar) ∈ D)
    (B0_NOTRAP : ∀ p ∈ D, 0 < partialV D r p)
    (BP_CONE_m_nonincreasing :
    (∀ u ∈ Ico 0 vStar,
      partialU D (hawkingMass Λ D Ω2 r) (u, vStar) =
        -4 * (Ω2 (u, vStar))⁻¹ * partialV D r (u, vStar) * r (u, vStar) *
          (partialU D φ (u, vStar))^2 ∧
      partialU D (hawkingMass Λ D Ω2 r) (u, vStar) ≤ 0) ∧
    AntitoneOn (fun u => hawkingMass Λ D Ω2 r (u, vStar)) (Ico 0 vStar) ∧
    ∃ mStar : ℝ, Tendsto (fun u => hawkingMass Λ D Ω2 r (u, vStar)) (𝓝[<] vStar) (𝓝 mStar) ∧
      ∀ u ∈ Ico 0 vStar, mStar ≤ hawkingMass Λ D Ω2 r (u, vStar))
    (BP_CONE_m_limit_one :
      (∀ u ∈ Ico 0 vStar, |hawkingMass Λ D Ω2 r (u, vStar) - 1| ≤
        4 * (Ω2 (u, vStar))⁻¹ * |partialU D r (u, vStar)| * partialV D r (u, vStar) +
          (-Λ) * r (u, vStar)^2) ∧
      Tendsto (fun u => hawkingMass Λ D Ω2 r (u, vStar)) (𝓝[<] vStar) (𝓝 1)) :
    ((∀ u ∈ Ico 0 vStar, 0 < r (u, vStar) ∧ r (u, vStar) ≤ (vStar - u) / 2) ∧
      Tendsto (fun u => r (u, vStar)) (𝓝[<] vStar) (𝓝 0)) ∧
    (∀ u ∈ Ico 0 vStar, partialU D r (u, vStar) < 0 ∧ 0 < partialV D r (u, vStar)) ∧
    (∀ u ∈ Ico 0 vStar, 1 ≤ hawkingMass Λ D Ω2 r (u, vStar)) ∧
    (∀ u ∈ Ico 0 vStar, hawkingMass Λ D Ω2 r (u, vStar) < 1 + (-Λ) * r (u, vStar)^2) := by
  clear BP_CONE_m_nonincreasing
  exact bpCone_of_inputs hd hΛ hv hline B0_NOTRAP BP_CONE_m_limit_one

end CriticalCollapse.Bpx292
