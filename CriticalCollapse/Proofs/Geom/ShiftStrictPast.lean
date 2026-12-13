module

public import CriticalCollapse.Proofs.Geom.FirstSingular
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic

@[expose] public section

namespace CriticalCollapse
namespace Geom

open Metric

/-- step 4 (L.112-115): the shifted point. `x := z` if `z ≪ y`;
`x := (u_z - η, v_z)` if `u_z = u_y`; `x := (u_z, v_z - η)` otherwise (then `v_z = v_y`). -/
noncomputable def shiftPoint (y z : ℝ × ℝ) (η : ℝ) : ℝ × ℝ :=
  if z.1 < y.1 ∧ z.2 < y.2 then z else if z.1 = y.1 then (z.1 - η, z.2) else (z.1, z.2 - η)

/-- On a development, `∂_v r` (the within-`D` partial `partialV D r`) is continuous on `D`. -/
theorem continuousOn_partialV_r {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hD : IsDevelopment k Λ rIn φd D Ω2 r φ) :
    ContinuousOn (partialV D r) D := by
  obtain ⟨-, -, -, -, -, ⟨hk, hU, -, hr, -⟩, -⟩ := hD
  have h1 : ContinuousOn (fun p => fderivWithin ℝ r D p) D :=
    hr.continuousOn_fderivWithin hU (by exact_mod_cast (by omega : 1 ≤ k + 1))
  exact h1.clm_apply continuousOn_const

/-- Graph node SPB-TN#shift-to-strict-past: let `D` be a
development, `y ∈ T` off the centre with `u_y > 0`, and `z ∈ P(y) \ {y}` a point of `D` with
`∂_v r(z) < 0`. Then for all small `η > 0` the shifted point `x` (`x = z` if `z ≪ y`,
`x = (u_z - η, v_z)` if `u_z = u_y`, `x = (u_z, v_z - η)` if `v_z = v_y`) lies in `D`, has
`∂_v r(x) < 0`, and satisfies `x ≪ y`. -/
theorem spbTn_shiftToStrictPast {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hD : IsDevelopment k Λ rIn φd D Ω2 r φ)
    {y z : ℝ × ℝ} (hyT : y ∈ domainOfDependence rIn) (_hyΓ : y ∉ centerLine) (huy : 0 < y.1)
    (hz : z ∈ pastBox rIn y \ {y}) (hzD : z ∈ D) (hzr : partialV D r z < 0) :
    ∃ η₀ > 0, ∀ η : ℝ, 0 < η → η < η₀ →
      shiftPoint y z η ∈ D ∧ partialV D r (shiftPoint y z η) < 0 ∧
      (shiftPoint y z η).1 < y.1 ∧ (shiftPoint y z η).2 < y.2 := by
  have hcont := continuousOn_partialV_r hD
  obtain ⟨-, -, -, hpast, -⟩ := hD
  obtain ⟨⟨hzT, hz1, hz2⟩, hzy⟩ := hz
  have hzy' : z ≠ y := hzy
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp ((hcont z hzD) (Iio_mem_nhds hzr))
  have key : ∀ x, dist x z < ε → x ∈ D → partialV D r x < 0 := fun x hx hxD =>
    hball ⟨hx, hxD⟩
  by_cases hA : z.1 < y.1 ∧ z.2 < y.2
  · refine ⟨1, one_pos, fun η _ _ => ?_⟩
    rw [shiftPoint, ite_eq_left_of_eq_true _ _ (eq_true hA)]
    exact ⟨hzD, hzr, hA⟩
  · by_cases hB : z.1 = y.1
    · have hz2' : z.2 < y.2 := by
        rcases lt_or_eq_of_le hz2 with h | h
        · exact h
        · exact absurd (Prod.ext hB h) hzy'
      refine ⟨min ε z.1, lt_min hε (hB ▸ huy), fun η hη hηlt => ?_⟩
      have hη1 : η < ε := lt_of_lt_of_le hηlt (min_le_left _ _)
      have hη2 : η < z.1 := lt_of_lt_of_le hηlt (min_le_right _ _)
      rw [shiftPoint, ite_eq_right_of_eq_false _ _ (eq_false hA), ite_eq_left_of_eq_true _ _ (eq_true hB)]
      obtain ⟨h0, h1, h2⟩ := hzT
      have hxT : ((z.1 - η, z.2) : ℝ × ℝ) ∈ domainOfDependence rIn := by
        show 0 ≤ z.1 - η ∧ z.1 - η ≤ z.2 ∧ z.2 ≤ 2 * rIn
        exact ⟨by linarith, by linarith, h2⟩
      have hxD : ((z.1 - η, z.2) : ℝ × ℝ) ∈ D :=
        hpast z hzD _ hxT (show z.1 - η ≤ z.1 by linarith) le_rfl
      refine ⟨hxD, key _ ?_ hxD, show z.1 - η < y.1 by linarith, hz2'⟩
      rw [Prod.dist_eq]
      simp only [Real.dist_eq, sub_self, abs_zero]
      rw [show z.1 - η - z.1 = -η by ring, abs_neg, abs_of_pos hη]
      exact max_lt hη1 hε
    · have hz1' : z.1 < y.1 := lt_of_le_of_ne hz1 hB
      have hz2' : z.2 = y.2 := by
        by_contra h
        exact hA ⟨hz1', lt_of_le_of_ne hz2 h⟩
      obtain ⟨h0, h1, h2⟩ := hzT
      have hyy : y.1 ≤ y.2 := hyT.2.1
      have hgap : 0 < z.2 - z.1 := by linarith
      refine ⟨min ε (z.2 - z.1), lt_min hε hgap, fun η hη hηlt => ?_⟩
      have hη1 : η < ε := lt_of_lt_of_le hηlt (min_le_left _ _)
      have hη2 : η < z.2 - z.1 := lt_of_lt_of_le hηlt (min_le_right _ _)
      rw [shiftPoint, ite_eq_right_of_eq_false _ _ (eq_false hA), ite_eq_right_of_eq_false _ _ (eq_false hB)]
      have hxT : ((z.1, z.2 - η) : ℝ × ℝ) ∈ domainOfDependence rIn := by
        show 0 ≤ z.1 ∧ z.1 ≤ z.2 - η ∧ z.2 - η ≤ 2 * rIn
        exact ⟨h0, by linarith, by linarith⟩
      have hxD : ((z.1, z.2 - η) : ℝ × ℝ) ∈ D :=
        hpast z hzD _ hxT le_rfl (show z.2 - η ≤ z.2 by linarith)
      refine ⟨hxD, key _ ?_ hxD, hz1', show z.2 - η < y.2 by linarith⟩
      rw [Prod.dist_eq]
      simp only [Real.dist_eq, sub_self, abs_zero]
      rw [show z.2 - η - z.2 = -η by ring, abs_neg, abs_of_pos hη]
      exact max_lt hε hη1

end Geom
end CriticalCollapse
