module

public import CriticalCollapse.Proofs.H4Glue.ExteriorBound

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set MeasureTheory Filter Topology

/-- Graph node H4-EXT (H4-CHECK L237–239): the positive power
bound for the second transport jet forces its trace at u=0 to vanish.
Its arbitrary value at u=0 is irrelevant to this one-sided limit. -/
theorem h4Ext_vanishing_of_power {u C p : ℝ} {G : ℝ → ℝ}
    (hu : u < 0) (hp : 0 < p)
    (hbound : ∀ x ∈ Ico u 0, |G x| ≤ C*|x|^p) :
    Tendsto G (𝓝[<] 0) (𝓝 0) := by
  have hb : ∀ᶠ x in 𝓝[<] (0:ℝ), |G x| ≤ C*|x|^p := by
    filter_upwards [Ioo_mem_nhdsLT hu] with x hx
    exact hbound x ⟨hx.1.le,hx.2⟩
  have hx : Tendsto (fun x : ℝ => |x|) (𝓝[<] 0) (𝓝 0) := by
    have hi : Tendsto (fun x : ℝ => x) (𝓝[<] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [abs_zero] using hi.abs
  have hh : Tendsto (fun x : ℝ => |x|^p) (𝓝[<] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne'] using hx.rpow_const (Or.inr hp.le)
  apply squeeze_zero_norm'
  · simpa only [Real.norm_eq_abs] using hb
  · simpa only [mul_zero] using tendsto_const_nhds.mul hh

/-- Graph node H4-EXT (H4-CHECK L237–240): integrate the second
transport identity back from its vanishing trace at u=0. Continuity and
the integrable source power bound suffice at the open endpoint. -/
theorem h4Ext_integral_from_endpoint {u C D p t : ℝ} {G q : ℝ → ℝ}
    (hu : u < 0) (hp : -1 < p) (ht : 0 < t) (hC : 0 ≤ C)
    (hG : ContinuousOn G (Ico u 0)) (hq : ContinuousOn q (Ico u 0))
    (htransport : ∀ x ∈ Ico u 0, HasDerivWithinAt G (-q x) (Ico u 0) x)
    (hGbound : ∀ x ∈ Ico u 0, |G x| ≤ D*|x|^t)
    (hqbound : ∀ x ∈ Ico u 0, |q x| ≤ C*|x|^p) :
    G u = ∫ x in u..0, q x := by
  have hvanish := h4Ext_vanishing_of_power hu ht hGbound
  have hqi := (h4Ext_integral_bound hu hp hC hq hqbound).1
  have hqi' : IntervalIntegrable q volume u 0 := by
    have hh := (IntervalIntegrable.iff_comp_neg).mp hqi
    simpa only [neg_neg,neg_zero] using hh.symm
  have hd : ∀ x ∈ Ioo u 0, HasDerivAt G (-q x) x := by
    intro x hx
    exact (htransport x ⟨hx.1.le,hx.2⟩).hasDerivAt
      (mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Ico_self)
  have hstart : Tendsto G (𝓝[>] u) (𝓝 (G u)) := by
    apply (hG u ⟨le_rfl,hu⟩).mono_left
    apply nhdsWithin_le_of_mem
    have hh : Iio (0:ℝ) ∈ 𝓝[>] u := mem_inf_of_left (Iio_mem_nhds hu)
    filter_upwards [self_mem_nhdsWithin,hh] with x hx hx0
    exact ⟨hx.le,hx0⟩
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hu hd hqi'.neg hstart hvanish
  rw [intervalIntegral.integral_neg] at hh
  linarith only [hh]

end CriticalCollapse.H4Glue
