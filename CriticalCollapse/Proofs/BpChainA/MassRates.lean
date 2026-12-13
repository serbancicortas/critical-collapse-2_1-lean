module

public import CriticalCollapse.Proofs.BPIds2.Identities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section
namespace CriticalCollapse.BpChainA
open Set Filter Topology

/-- Graph node BP-CONE#m-limit-one, algebra step: the mass error is bounded by the two terms in the source. -/
theorem mass_error_bound {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hΛ : Λ ≤ 0) (hΩ : 0 < Ω2 p) :
    |hawkingMass Λ D Ω2 r p - 1| ≤
      4 * (Ω2 p)⁻¹ * |partialU D r p| * |partialV D r p| + (-Λ) * r p ^ 2 := by
  have he : hawkingMass Λ D Ω2 r p - 1 =
      4 * (Ω2 p)⁻¹ * partialU D r p * partialV D r p - Λ * r p ^ 2 := by
    unfold hawkingMass
    ring
  rw [he]
  calc
    |_ - _| ≤ |4 * (Ω2 p)⁻¹ * partialU D r p * partialV D r p| + |Λ * r p ^ 2| := abs_sub _ _
    _ = _ := by
      simp only [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4),
        abs_of_pos (inv_pos.mpr hΩ), abs_of_nonpos hΛ, abs_of_nonneg (sq_nonneg (r p))]

/-- Graph node BP-CONE#m-limit-one, rate cancellation: a lapse of order t^a and an outgoing derivative of order t^(a+2)
give a quadratic mass error. This is an analysis helper, not a node export. -/
theorem mass_rate_bound {Λ t C a : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hΛ : Λ ≤ 0) (ht : 0 < t) (hC : 0 < C) (hΩ : 0 < Ω2 p)
    (hΩlow : C⁻¹ * t ^ a ≤ Ω2 p)
    (hdu : |partialU D r p| ≤ C)
    (hdv : |partialV D r p| ≤ C * t ^ (a + 2))
    (hr : |r p| ≤ C * t) :
    |hawkingMass Λ D Ω2 r p - 1| ≤ (4 * C ^ 3 + (-Λ) * C ^ 2) * t ^ 2 := by
  have hy : 0 < t ^ a := Real.rpow_pos_of_pos ht a
  have hInv := one_div_le_one_div_of_le (mul_pos (inv_pos.mpr hC) hy) hΩlow
  simp only [one_div, mul_inv_rev, inv_inv] at hInv
  have hdv' : |partialV D r p| ≤ C * (t ^ a * t ^ 2) := by
    simpa only [Real.rpow_add ht, Real.rpow_two] using hdv
  have hprod : 4 * (Ω2 p)⁻¹ * |partialU D r p| * |partialV D r p| ≤ 4 * C ^ 3 * t ^ 2 := by
    calc
      _ ≤ 4 * ((t ^ a)⁻¹ * C) * C * (C * (t ^ a * t ^ 2)) := by gcongr
      _ = _ := by field_simp
  have hr2 : r p ^ 2 ≤ C ^ 2 * t ^ 2 := by
    have hh := mul_self_le_mul_self (abs_nonneg (r p)) hr
    simpa only [← sq, sq_abs, mul_pow] using hh
  calc
    _ ≤ 4 * (Ω2 p)⁻¹ * |partialU D r p| * |partialV D r p| + (-Λ) * r p ^ 2 := mass_error_bound hΛ hΩ
    _ ≤ 4 * C ^ 3 * t ^ 2 + (-Λ) * (C ^ 2 * t ^ 2) :=
      add_le_add hprod (mul_le_mul_of_nonneg_left hr2 (neg_nonneg.mpr hΛ))
    _ = _ := by ring


/-- Graph node BP-CONE#m-limit-one, paper-coordinate step (B0-IN51 at): all thirteen extension rows
are retained in the predecessor. Their H8-H10 clauses give a quadratic
mass error and the paper-coordinate mass limit. Model-coordinate transport
is a separate remaining obligation. -/
theorem mass_limit_paper_of_inputs {Λ uIn V0 c α κ C : ℝ}
    (hΛ : Λ ≤ 0) (huIn : uIn < 0) (hV0 : 0 ≤ V0) (hC : 0 < C)
    {Ω2 r φ Ωminus rminus φminus : ℝ × ℝ → ℝ}
    (B0_IN51 :
      IsDoubleNullSolution 3 Λ (Ico uIn 0 ×ˢ Icc 0 V0) Ω2 r φ ∧
      (∀ u ∈ Ico uIn 0,
        Ω2 (u, 0) = Ωminus (u, 0) ∧ r (u, 0) = rminus (u, 0) ∧ φ (u, 0) = φminus (u, 0)) ∧
      (∀ p ∈ (Ico uIn 0 ×ˢ Icc 0 V0),
            C⁻¹ * |Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C * |Real.log (-p.1)| ∧
            C⁻¹ * |p.1|⁻¹ ≤ |partialU (Ico uIn 0 ×ˢ Icc 0 V0) φ p| ∧ |partialU (Ico uIn 0 ×ˢ Icc 0 V0) φ p| ≤ C * |p.1|⁻¹ ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV (Ico uIn 0 ×ˢ Icc 0 V0))^[j] φ) p| ≤ C * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV (Ico uIn 0 ×ˢ Icc 0 V0))^[j - 1] (partialU (Ico uIn 0 ×ˢ Icc 0 V0) (partialV (Ico uIn 0 ×ˢ Icc 0 V0) φ))) p| ≤
                C * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1) - 1)) ∧
            |r p - -p.1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
            |partialU (Ico uIn 0 ×ˢ Icc 0 V0) r p + 1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 1) ∧
            |partialV (Ico uIn 0 ×ˢ Icc 0 V0) r p - κ / 2 * |p.1| ^ (c ^ 2 + 2)| ≤
              C * (|κ / 2 * |p.1| ^ (c ^ 2 + 2)| * |p.1| ^ (2 - α)) ∧
            (∀ i : ℕ, i ≤ 3 + 1 →
              |((partialV (Ico uIn 0 ×ˢ Icc 0 V0))^[i] r) p| ≤ C * |p.1| ^ ((i : ℝ) * (c ^ 2 + 1) + 1)) ∧
            |partialU (Ico uIn 0 ×ˢ Icc 0 V0) r p| ≤ C ∧
            (∀ i : ℕ, 1 ≤ i → i ≤ 3 + 1 →
              |((partialV (Ico uIn 0 ×ˢ Icc 0 V0))^[i - 1] (partialU (Ico uIn 0 ×ˢ Icc 0 V0) (partialV (Ico uIn 0 ×ˢ Icc 0 V0) r))) p| ≤
                C * |p.1| ^ ((i : ℝ) * (c ^ 2 + 1))) ∧
            C⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω2 p ∧ Ω2 p ≤ C * |p.1| ^ (c ^ 2) ∧
            |partialU (Ico uIn 0 ×ˢ Icc 0 V0) Ω2 p| ≤ C * |p.1| ^ (c ^ 2 - 1) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV (Ico uIn 0 ×ˢ Icc 0 V0))^[j] (fun q => Real.log (Ω2 q))) p| ≤ C * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV (Ico uIn 0 ×ˢ Icc 0 V0))^[j - 1] (partialU (Ico uIn 0 ×ˢ Icc 0 V0) (partialV (Ico uIn 0 ×ˢ Icc 0 V0) (fun q => Real.log (Ω2 q))))) p| ≤
                C * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1) - 1)))) :
    (∀ u ∈ Ico uIn 0,
      |hawkingMass Λ (Ico uIn 0 ×ˢ Icc 0 V0) Ω2 r (u, 0) - 1| ≤
        (4 * C ^ 3 + (-Λ) * C ^ 2) * |u| ^ 2) ∧
    Tendsto (fun u => hawkingMass Λ (Ico uIn 0 ×ˢ Icc 0 V0) Ω2 r (u, 0))
      (𝓝[<] 0) (𝓝 1) := by
  have hbound : ∀ u ∈ Ico uIn 0,
      |hawkingMass Λ (Ico uIn 0 ×ˢ Icc 0 V0) Ω2 r (u, 0) - 1| ≤
        (4 * C ^ 3 + (-Λ) * C ^ 2) * |u| ^ 2 := by
    intro u hu
    have hp : (u, (0 : ℝ)) ∈ Ico uIn 0 ×ˢ Icc 0 V0 := ⟨hu, le_rfl, hV0⟩
    rcases B0_IN51.2.2 (u, 0) hp with
      ⟨_, _, _, _, _, _, _, _, _, h8, h9, _, h10, _, _, _, _⟩
    have hr : |r (u, 0)| ≤ C * |u| := by
      simpa using h8 0 (by norm_num)
    have hv : |partialV (Ico uIn 0 ×ˢ Icc 0 V0) r (u, 0)| ≤ C * |u| ^ (c ^ 2 + 2) := by
      simpa only [Function.iterate_one, Nat.cast_one, one_mul, add_assoc, one_add_one_eq_two] using h8 1 (by norm_num)
    exact mass_rate_bound hΛ (abs_pos.mpr hu.2.ne) hC
      (B0_IN51.1.2.2.2.2.2.1 _ hp) h10 h9 hv hr
  refine ⟨hbound, ?_⟩
  have hzero : Tendsto (fun u : ℝ => |hawkingMass Λ (Ico uIn 0 ×ˢ Icc 0 V0) Ω2 r (u, 0) - 1|)
      (𝓝[<] 0) (𝓝 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
    · filter_upwards [Ioo_mem_nhdsLT huIn] with u hu
      exact hbound u ⟨hu.1.le, hu.2⟩
    · have hc : ContinuousAt (fun u : ℝ => (4 * C ^ 3 + (-Λ) * C ^ 2) * |u| ^ 2) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq] using hzero)

end CriticalCollapse.BpChainA
