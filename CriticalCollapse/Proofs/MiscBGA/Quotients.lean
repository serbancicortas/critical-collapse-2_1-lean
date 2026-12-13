module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.MiscBGA
open Set Filter Topology MeasureTheory

/-- Analytic helper for Graph node GT-CONT-N52:
a function vanishing at V=0 has the stated right quotient limit from its
one-sided derivative. No ambient derivative across the boundary is used. -/
theorem gtContN52_quotient_limit {f : ℝ → ℝ} {d : ℝ}
    (hf : f 0 = 0) (hd : HasDerivWithinAt f d (Ici 0) 0) :
    Tendsto (fun V => f V / V) (𝓝[>] 0) (𝓝 d) := by
  have he : Ici (0 : ℝ) \ {0} = Ioi 0 := by
    ext x
    simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff, mem_Ioi]
    exact ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2), fun h => ⟨h.le, h.ne'⟩⟩
  have h := hasDerivWithinAt_iff_tendsto_slope.mp hd
  rw [he] at h
  have hslope : slope f 0 = fun V => f V / V := by
    funext V
    simp only [slope_def_field, hf, sub_zero]
  rw [hslope] at h
  exact h

/-- Analytic helper for Graph node GT-CONT-N52 ( Q1/Q2):
absolute value and a nonzero fixed-u weight preserve the quotient limit. -/
theorem gtContN52_weightedQuotient_limit {f : ℝ → ℝ} {d w : ℝ}
    (hf : f 0 = 0) (hd : HasDerivWithinAt f d (Ici 0) 0) :
    Tendsto (fun V => |f V / V| / w) (𝓝[>] 0) (𝓝 (|d| / w)) :=
  (gtContN52_quotient_limit hf hd).abs.div_const w

/-- Analytic helper for Graph node GT-CONT-N52, top-order Q4
: an O(V) top derivative gives a normalized energy
bounded by C²V/3. Deriving the O(V) bound from the commuted equation remains
an independent obligation; it is not a premise of a claimed node theorem. -/
theorem gtContN52_topEnergy_bound {g : ℝ → ℝ} {V C : ℝ}
    (hV : 0 < V) (hC : 0 ≤ C) (hg : ContinuousOn g (Icc 0 V))
    (hbound : ∀ t ∈ Icc 0 V, |g t| ≤ C * t) :
    (∫ t in (0 : ℝ)..V, (g t) ^ 2) / V ^ 2 ≤ C ^ 2 * V / 3 := by
  have hgi : IntervalIntegrable (fun t => (g t) ^ 2) volume 0 V :=
    (hg.pow 2).intervalIntegrable_of_Icc hV.le
  have hpi : IntervalIntegrable (fun t : ℝ => (C * t) ^ 2) volume 0 V :=
    (by fun_prop : Continuous (fun t : ℝ => (C * t) ^ 2)).intervalIntegrable _ _
  have hle := intervalIntegral.integral_mono_on hV.le hgi hpi (fun t ht => by
    have ha := hbound t ht
    have hb : 0 ≤ C * t := mul_nonneg hC ht.1
    simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg (g t)) ha 2))
  have heq : (∫ t in (0 : ℝ)..V, (C * t) ^ 2) = C ^ 2 * V ^ 3 / 3 := by
    simp only [mul_pow, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  rw [heq] at hle
  rw [div_le_iff₀ (sq_pos_of_pos hV)]
  nlinarith

end CriticalCollapse.MiscBGA
