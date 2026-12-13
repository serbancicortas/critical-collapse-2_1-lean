module

public import CriticalCollapse.Proofs.RrChainC.FirstStripComparison

@[expose] public section
namespace CriticalCollapse.RrChainC
open NCData Rrx294 RrChainA

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §§3.1, 5.3).
The real similarity index stays in the range used by the C23 transports,
and the cancellation error has a uniform integrability margin there. -/
theorem rr64b2Sides_realIndexMargins {n : ℕ} {c eps : ℝ}
    (hn : 4 ≤ n) (hc : c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)))
    (he : 0 ≤ eps) (he₁ : eps ≤ 1/3184) :
    let m := firstStripIndex c eps
    let a := (cEps c eps)^2
    (199/50 : ℝ) ≤ m ∧ m ≤ n ∧
    (1/2 : ℝ) ≤ m-2-2*m^2/(6*m-1) ∧
    (1/8 : ℝ) ≤ a*(a+1)-3/2 ∧ a*(a+1) < 2 := by
  intro m a
  have he16 : eps ≤ 1/16 := he₁.trans (by norm_num)
  obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn hc
  have hshift := rrP_parameterShifts hc₀ hc₁ he he16
  have ha : a < 1 := hshift.2.2.2.2.1.trans_lt hc₁
  have ha₀ : 174/199 ≤ a := by
    change 174/199 ≤ (cEps c eps)^2
    linarith only [hshift.2.2.1,hc₀,he₁]
  have hm₀ : (199/50 : ℝ) ≤ m := by
    change (199/50 : ℝ) ≤ 1/(2*(1-a))
    apply (le_div_iff₀ (by linarith only [ha])).2
    linarith only [ha₀]
  have hm₁ : m ≤ n := (rr64bW_indexBounds hn hc he he16).2.1
  refine ⟨hm₀,hm₁,?_,?_,?_⟩
  · have hden : 0 < 6*m-1 := by linarith only [hm₀]
    have hgap : 2*m^2/(6*m-1) ≤ m-5/2 := by
      apply (div_le_iff₀ hden).2
      nlinarith only [sq_nonneg (m-199/50),hm₀]
    linarith only [hgap]
  · nlinarith only [sq_nonneg (a-174/199),ha₀]
  · have hp : 0 < 1-a := sub_pos.mpr ha
    have hq : 0 < a+2 := by linarith only [ha₀]
    nlinarith only [mul_pos hp hq]

end CriticalCollapse.RrChainC
