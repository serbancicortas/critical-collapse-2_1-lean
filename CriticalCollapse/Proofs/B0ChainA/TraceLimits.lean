module

public import CriticalCollapse.Proofs.B0ChainA.Regularity
public import CriticalCollapse.Proofs.Riid288.Main

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set Filter Topology B0 Elem

/-- Graph node B0-HYP51: a continuous
one-sided trace inherits a bound whose error tends to zero. The bound is
required only on actual Region II, with no artificial rectangular domain. -/
theorem hyp51_bound_at_cone {n : ℕ} (hn : 1 ≤ n) {Λ uIn u C B : ℝ}
    (hΛ : Λ < 0) (hu : u ∈ Ico uIn 0) {f : ℝ × ℝ → ℝ} {e : ℝ → ℝ}
    (hf : ContinuousOn f (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn))
    (he : Tendsto e (𝓝[<] 0) (𝓝 0))
    (hbound : ∀ V ∈ Ioo (b0VC n Λ u) 0, |f (u,V)| ≤ C * (B + e V)) :
    |f (u,0)| ≤ C * B := by
  have hVC : b0VC n Λ u < 0 := b0Vchart_neg (b0vC_neg n hΛ hu.2)
  have hmap : MapsTo (fun V => (u,V)) (Icc (b0VC n Λ u) 0)
      (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) := by
    intro V hV
    rcases lt_or_eq_of_le hV.2 with hV0 | rfl
    · exact Or.inl ((reg41_region_iff hn hΛ).2 ⟨hu.1,hu.2,hV.1,hV0⟩)
    · exact Or.inr ⟨hu.1,hu.2,rfl⟩
  have hc : ContinuousWithinAt (fun V => |f (u,V)|) (Icc (b0VC n Λ u) 0) 0 :=
    ((hf.comp (continuousOn_const.prodMk continuousOn_id) hmap) 0 ⟨hVC.le,le_rfl⟩).abs
  have hnh : Icc (b0VC n Λ u) 0 ∈ 𝓝[<] (0 : ℝ) := by
    filter_upwards [(eventually_gt_nhds hVC).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with V hV hV0
    exact ⟨hV.le,hV0.le⟩
  have ht : Tendsto (fun V => |f (u,V)|) (𝓝[<] 0) (𝓝 |f (u,0)|) :=
    hc.mono_of_mem_nhdsWithin hnh
  have hr : Tendsto (fun V => C * (B + e V)) (𝓝[<] 0) (𝓝 (C * B)) := by
    simpa only [add_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.add he)
  apply le_of_tendsto_of_tendsto ht hr
  filter_upwards [(eventually_gt_nhds hVC).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with V hV hV0
  exact hbound V ⟨hV,hV0⟩

/-- Graph node B0-HYP51: the singular matching-curve
factor has its exact power. This identity applies only for V nonzero, as needed
before taking the one-sided limit. -/
theorem hyp51_curve_power {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
    (s V : ℝ) (hV : V ≠ 0) :
    |V| ^ s * |uCurve (b0c n) Λ (-|V| ^ (2 * n))| ^ (-(1/2) : ℝ) =
      (Riid288.curveK (b0c n) Λ) ^ (1 / (2 * (b0c n ^ 2 + 2))) *
        |V| ^ (s - (n : ℝ) / (b0c n ^ 2 + 2)) := by
  have hc : 0 < b0c n ^ 2 := sq_pos_of_pos (b0Par_c_pos n hn)
  have hK := Riid288.curveK_pos (b0c n) hΛ
  have hv := abs_pos.mpr hV
  have huEq : |uCurve (b0c n) Λ (-|V| ^ (2 * n))| =
      (Riid288.curveK (b0c n) Λ) ^ (-(1 / (b0c n ^ 2 + 2))) *
        |V| ^ ((2 * (n : ℝ)) / (b0c n ^ 2 + 2)) := by
    rw [Riid288.uCurve_eq hc hΛ, abs_neg]
    rw [abs_of_pos (mul_pos (Real.rpow_pos_of_pos hK _) (Real.rpow_pos_of_pos
      (abs_pos.mpr (neg_ne_zero.mpr (pow_ne_zero _ hv.ne'))) _))]
    rw [abs_neg, abs_of_nonneg (pow_nonneg (abs_nonneg V) _),
      ← Real.rpow_natCast_mul (abs_nonneg V)]
    congr 2
    push_cast
    ring
  rw [huEq, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hK.le, ← Real.rpow_mul (abs_nonneg V)]
  rw [mul_left_comm, ← Real.rpow_add hv]
  have eK : -(1 / (b0c n ^ 2+2)) * (-(1/2 : ℝ)) = 1 / (2*(b0c n ^ 2+2)) := by field_simp
  have eV : s + (2*(n : ℝ)/(b0c n ^ 2+2)) * (-(1/2 : ℝ)) = s-(n : ℝ)/(b0c n ^ 2+2) := by ring
  rw [eK,eV]

/-- Graph node B0-HYP51: all three
matching-curve errors used by IN41 vanish. The worst exponent is already
positive at n=4; the limit is taken for the actual uCurve parametrization. -/
theorem hyp51_curve_errors_vanish {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∀ k : ℕ, k ≤ 2 →
      Tendsto (fun V : ℝ => |V| ^ ((n : ℝ) - k) *
        |uCurve (b0c n) Λ (-|V| ^ (2 * n))| ^ (-(1/2) : ℝ))
        (𝓝[<] 0) (𝓝 0) := by
  intro k hk
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hkR : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  have hq := (b0Par_c_sq_mem n hn).1.1
  have hden : 0 < b0c n ^ 2 + 2 := by positivity
  have hexp : 0 < (n : ℝ) - k - (n : ℝ) / (b0c n ^ 2 + 2) := by
    rw [sub_pos,div_lt_iff₀ hden]
    nlinarith
  have ht : Tendsto (fun V : ℝ => |V| ^ ((n : ℝ) - k - (n : ℝ) / (b0c n ^ 2 + 2)))
      (𝓝[<] 0) (𝓝 0) :=
    (show Tendsto (fun V : ℝ => |V|) (𝓝[<] 0) (𝓝 0) from
      by simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero hexp
  have hh := ht.const_mul ((Riid288.curveK (b0c n) Λ) ^ (1 / (2 * (b0c n ^ 2 + 2))))
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with V hV
  exact (hyp51_curve_power hn hΛ ((n : ℝ) - k) V (ne_of_lt hV)).symm

end CriticalCollapse.B0ChainA
