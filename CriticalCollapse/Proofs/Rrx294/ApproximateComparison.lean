module

public import CriticalCollapse.Proofs.Rrx294.ApproximateFields

@[expose] public section
namespace CriticalCollapse.Rrx294

/-- Graph node P:region-ii-epsilon-part-2-proposition#approximate-solution-strip
(arXiv v1 L.2714): the normalized reciprocal of the explicit positive approximate
gamma is exactly the displayed source weight. -/
theorem approximateSolutionStrip_normalizedGamma {Λ a uEnd u V : ℝ}
    {gEnd : ℝ → ℝ} (hu : u ≤ uEnd) (huEnd : uEnd < 0) :
    |u|^a / stripGammaA Λ a uEnd gEnd (u,V) =
      stripInvGammaWeight Λ a uEnd gEnd (u,V) := by
  have hN : 0 < |u|^a := Real.rpow_pos_of_pos (abs_pos.mpr (hu.trans_lt huEnd).ne) _
  unfold stripGammaA
  field_simp

/-- Graph node P:region-ii-epsilon-part-2-proposition#approximate-solution-strip
: the two quantitative approximate geometric
comparisons propagate from their outgoing data with epsilon-independent
coefficients. The source coefficient |Lambda|/(4(a+2)) is bounded using
3/4<=a<=1; no estimate on an actual field is assumed beyond this intermediate's
explicit outgoing-data comparisons. -/
theorem approximateSolutionStrip_weightComparison {Λ a uEnd u V B C : ℝ}
    {gEnd rVEnd : ℝ → ℝ} (hΛ : Λ < 0) (ha0 : (3/4 : ℝ) ≤ a) (ha1 : a ≤ 1)
    (hu : u ≤ uEnd) (huEnd : uEnd < 0) (hg : 0 < gEnd V) (hB : 0 ≤ B) (hC : 0 < C)
    (hlo : C⁻¹ * (|uEnd|^(a+2)+B) ≤ |uEnd|^a / gEnd V)
    (hhi : |uEnd|^a / gEnd V ≤ C * (|uEnd|^(a+2)+B))
    (hRlo : C⁻¹ * (|uEnd|^a / gEnd V) ≤ rVEnd V)
    (hRhi : rVEnd V ≤ C * (|uEnd|^a / gEnd V)) :
    min (|Λ|/12) C⁻¹ * (|u|^(a+2)+B) ≤ stripInvGammaWeight Λ a uEnd gEnd (u,V) ∧
    stripInvGammaWeight Λ a uEnd gEnd (u,V) ≤ max (|Λ|/11) C * (|u|^(a+2)+B) ∧
    C⁻¹ * stripInvGammaWeight Λ a uEnd gEnd (u,V) ≤ stripDvRA Λ a uEnd gEnd rVEnd (u,V) ∧
    stripDvRA Λ a uEnd gEnd rVEnd (u,V) ≤ C * stripInvGammaWeight Λ a uEnd gEnd (u,V) := by
  have ha : 0 ≤ a := by linarith
  have hκ : 0 < |Λ|/(4*(a+2)) := div_pos (abs_pos.mpr hΛ.ne) (by linarith)
  have hκlo : |Λ|/12 ≤ |Λ|/(4*(a+2)) :=
    div_le_div_of_nonneg_left (abs_nonneg _) (by linarith) (by linarith)
  have hκhi : |Λ|/(4*(a+2)) ≤ |Λ|/11 :=
    div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by linarith)
  have hu0 : u < 0 := hu.trans_lt huEnd
  have hTU : |uEnd| ≤ |u| := by rw [abs_of_neg huEnd,abs_of_neg hu0]; linarith
  have hpow := Real.rpow_le_rpow (abs_nonneg uEnd) hTU (show 0 ≤ a+2 by linarith)
  have ht0 : 0 ≤ |uEnd|^(a+2) := Real.rpow_nonneg (abs_nonneg _) _
  have htrans := rr651_transportComparison ht0 hpow hB hκ hC hlo hhi
  have hW : 0 ≤ |u|^(a+2)+B := by positivity
  have hmin := mul_le_mul_of_nonneg_right (min_le_min_right C⁻¹ hκlo) hW
  have hmax := mul_le_mul_of_nonneg_right (max_le_max_right C hκhi) hW
  have hD := (approximateSolutionStrip_gamma_pos (Λ := Λ) ha hu huEnd hg).1
  have hD0 : 0 < |uEnd|^a / gEnd V :=
    div_pos (Real.rpow_pos_of_pos (abs_pos.mpr huEnd.ne) _) hg
  have hR0 : C⁻¹ ≤ rVEnd V / (|uEnd|^a / gEnd V) := (le_div_iff₀ hD0).2 hRlo
  have hR1 : rVEnd V / (|uEnd|^a / gEnd V) ≤ C := (div_le_iff₀ hD0).2 hRhi
  refine ⟨hmin.trans htrans.1, htrans.2.trans hmax, ?_, ?_⟩
  · have hh := mul_le_mul_of_nonneg_right hR0 hD.le
    simpa only [stripDvRA, mul_div_assoc, div_mul_eq_mul_div, mul_comm, mul_left_comm, mul_assoc] using hh
  · have hh := mul_le_mul_of_nonneg_right hR1 hD.le
    simpa only [stripDvRA, mul_div_assoc, div_mul_eq_mul_div, mul_comm, mul_left_comm, mul_assoc] using hh

end CriticalCollapse.Rrx294
