module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.B0ChainA

open Set Filter Topology

/-- Graph node B0-JET#rigidity-induction,
constant-mode selection: a continuous trace with zero derivative and zero
left limit at the singular endpoint vanishes, including at the initial edge. -/
theorem jet_constantMode {a : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ico a 0))
    (hd : ∀ u ∈ Ioo a 0, HasDerivAt f 0 u)
    (hlim : Tendsto f (𝓝[<] 0) (𝓝 0)) :
    ∀ u ∈ Ico a 0, f u = 0 := by
  intro u hu
  have he : ∀ᶠ v in 𝓝[<] (0 : ℝ), f v = f u := by
    filter_upwards [Ioo_mem_nhdsLT hu.2] with v hv
    have hc : ContinuousOn f (Icc u v) :=
      hf.mono (fun s hs => ⟨hu.1.trans hs.1, hs.2.trans_lt hv.2⟩)
    obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hv.1 hc
      (fun s hs => hd s ⟨hu.1.trans_lt hs.1, hs.2.trans hv.2⟩)
    have hh := (eq_div_iff (sub_ne_zero.mpr hv.1.ne')).mp hξ
    linarith
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (he.mono fun _ h => h.symm)) hlim

/-- Graph node B0-JET#rigidity-induction,
scalar-mode selection: the homogeneous scalar equation conserves r*z^2.
The zero limit of r and z kills this mode without any extra asymptotic
coefficient or initial transverse-jet hypothesis. -/
theorem jet_scalarMode {a : ℝ} {r ru z zu : ℝ → ℝ}
    (hr : ContinuousOn r (Ico a 0)) (hz : ContinuousOn z (Ico a 0))
    (hrpos : ∀ u ∈ Ico a 0, 0 < r u)
    (hdr : ∀ u ∈ Ioo a 0, HasDerivAt r (ru u) u)
    (hdz : ∀ u ∈ Ioo a 0, HasDerivAt z (zu u) u)
    (hode : ∀ u ∈ Ioo a 0, 2 * r u * zu u + ru u * z u = 0)
    (hrlim : Tendsto r (𝓝[<] 0) (𝓝 0))
    (hzlim : Tendsto z (𝓝[<] 0) (𝓝 0)) :
    ∀ u ∈ Ico a 0, z u = 0 := by
  have hW : ∀ u ∈ Ico a 0, r u * z u ^ 2 = 0 := by
    apply jet_constantMode (f := fun u => r u * z u ^ 2) (hr.mul (hz.pow 2))
    · intro u hu
      convert (hdr u hu).mul ((hdz u hu).pow 2) using 1
      have hh := hode u hu
      dsimp only [Pi.pow_apply]
      norm_num only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
      nlinarith [mul_eq_zero_of_left hh (z u)]
    · simpa only [zero_mul] using hrlim.mul (hzlim.pow 2)
  intro u hu
  exact (sq_eq_zero_iff).mp ((mul_eq_zero.mp (hW u hu)).resolve_left (hrpos u hu).ne')

/-- Graph node B0-JET#rigidity-induction,
one full triangular step for the source difference traces after lower orders
agree. Radius is selected first, scalar second, log lapse third. This helper
does not assume any of the three equalities it concludes. -/
theorem jet_triangularStep {a : ℝ} {r ru φu R P L Pu Lu : ℝ → ℝ}
    (hr : ContinuousOn r (Ico a 0)) (hR : ContinuousOn R (Ico a 0))
    (hP : ContinuousOn P (Ico a 0)) (hL : ContinuousOn L (Ico a 0))
    (hrpos : ∀ u ∈ Ico a 0, 0 < r u)
    (hdr : ∀ u ∈ Ioo a 0, HasDerivAt r (ru u) u)
    (hdR : ∀ u ∈ Ioo a 0, HasDerivAt R 0 u)
    (hdP : ∀ u ∈ Ioo a 0, HasDerivAt P (Pu u) u)
    (hdL : ∀ u ∈ Ioo a 0, HasDerivAt L (Lu u) u)
    (hodeP : ∀ u ∈ Ioo a 0,
      2 * r u * Pu u + ru u * P u + φu u * R u = 0)
    (hodeL : ∀ u ∈ Ioo a 0, Lu u = -φu u * P u)
    (hrlim : Tendsto r (𝓝[<] 0) (𝓝 0))
    (hRlim : Tendsto R (𝓝[<] 0) (𝓝 0))
    (hPlim : Tendsto P (𝓝[<] 0) (𝓝 0))
    (hLlim : Tendsto L (𝓝[<] 0) (𝓝 0)) :
    (∀ u ∈ Ico a 0, R u = 0) ∧ (∀ u ∈ Ico a 0, P u = 0) ∧
      (∀ u ∈ Ico a 0, L u = 0) := by
  have hR0 := jet_constantMode hR hdR hRlim
  have hP0 : ∀ u ∈ Ico a 0, P u = 0 := by
    apply jet_scalarMode hr hP hrpos hdr hdP _ hrlim hPlim
    intro u hu
    simpa only [hR0 u ⟨hu.1.le, hu.2⟩, mul_zero, add_zero] using hodeP u hu
  have hL0 : ∀ u ∈ Ico a 0, L u = 0 := by
    apply jet_constantMode hL _ hLlim
    intro u hu
    have hh := hdL u hu
    rw [hodeL u hu, hP0 u ⟨hu.1.le, hu.2⟩, mul_zero] at hh
    exact hh
  exact ⟨hR0, hP0, hL0⟩

end CriticalCollapse.B0ChainA
