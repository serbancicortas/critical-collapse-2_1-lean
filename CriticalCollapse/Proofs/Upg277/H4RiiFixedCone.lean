module

public import CriticalCollapse.Proofs.Upg277.H4RiiEnvelope

@[expose] public section
namespace CriticalCollapse.Upg277
open Set MeasureTheory CextO

/-- Graph node H4-RII#exponent-bookkeeping, fixed outgoing cone
(67): the complete numerical source-monomial
integral has a bound C_U*(1+V^min(0,beta(n))) for every fixed U=|u|.
The coefficient precedes the actual C-curve endpoint and V=|V|. -/
theorem h4Rii_fixedCone_monomial_bound (n c0 U : ℝ) (hn : 4 ≤ n)
    (hc0 : 0 < c0) (hU : 0 < U) :
    ∃ C_U : ℝ, 0 < C_U ∧ ∀ W V : ℝ, 0 < V → V ≤ 1 →
      c0*V^(4*n^2/(6*n-1)) ≤ W → W ≤ U →
      ((h4RiiMonomials n).map (fun m => V^m.2.1*W^m.2.2*(∫ x in W..U, x^m.1))).sum ≤
        C_U*(1+V^(min (0:ℝ) (h4RiiBeta n))) := by
  obtain ⟨C,hC,hbound⟩ := h4Rii_monomial_sum_bound n c0 hn hc0
  let K := ((h4RiiMonomials n).map (fun m => if 0 < m.1+1 then U^(m.1+1) else 1)).sum
  have hK : 0 ≤ K := List.sum_nonneg (fun x hx => by
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp hx
    split_ifs <;> positivity)
  let C_U := C*(1+K)
  have hCU : 0 < C_U := by dsimp [C_U]; positivity
  refine ⟨C_U,hCU,?_⟩
  intro W V hV hV1 hcurve hWU
  have hh := hbound U W V hV hV1 hcurve hWU
  have hp := Real.rpow_le_rpow_of_exponent_ge hV hV1 (min_le_right (0:ℝ) (h4RiiBeta n))
  have hv : 0 ≤ V^(min (0:ℝ) (h4RiiBeta n)) := by positivity
  calc _ ≤ C*(K+V^(h4RiiBeta n)) := hh
       _ ≤ C*(K+V^(min (0:ℝ) (h4RiiBeta n))) := by gcongr
       _ ≤ C*((1+K)*(1+V^(min (0:ℝ) (h4RiiBeta n)))) :=
         mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hK hv]) hC.le
       _ = C_U*(1+V^(min (0:ℝ) (h4RiiBeta n))) := by dsimp [C_U]; ring

/-- Graph nodes H4-RII / H4-GLUE (259–262):
for every integer n>=4 the numerical integral has the exact source
fourth-jet exponent alpha_n-1, including -9/23 at n=4 and zero for n>=5. -/
theorem h4Rii_fixedCone_source_bound {n : ℕ} (hn : 4 ≤ n) (c0 U : ℝ)
    (hc0 : 0 < c0) (hU : 0 < U) :
    ∃ C_U : ℝ, 0 < C_U ∧ ∀ W V : ℝ, 0 < V → V ≤ 1 →
      c0*V^(4*(n:ℝ)^2/(6*(n:ℝ)-1)) ≤ W → W ≤ U →
      ((h4RiiMonomials n).map (fun m => V^m.2.1*W^m.2.2*(∫ x in W..U, x^m.1))).sum ≤
        C_U*(1+V^(forwardHolderExponent n-1)) := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨C,hC,h⟩ := h4Rii_fixedCone_monomial_bound n c0 U hn' hc0 hU
  refine ⟨C,hC,?_⟩
  simpa only [h4Rii_source_exponent hn] using h

end CriticalCollapse.Upg277
