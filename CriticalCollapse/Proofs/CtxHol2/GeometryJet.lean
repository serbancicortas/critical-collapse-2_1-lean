module

public import CriticalCollapse.Proofs.CtxHol2.LowHolder

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set Metric

/-- The seven bounded low-order slots used for geometric forcing expressions:
radius, lapse, two scalar first derivatives, a log lapse derivative, a radius
derivative, and Lambda. Source:. -/
noncomputable def geometryOmegaValue (x : ScalarJet) : ℝ := -(x 2*x 3)+x 6/2*x 1

/-- The first-radius commuted forcing as a polynomial in the bounded slots.
Source:. -/
noncomputable def geometryRadiusFirstValue (x : ScalarJet) : ℝ := x 6/2*x 1*(x 4*x 0+x 5)

/-- The uncommuted radius forcing in the same low-order carrier.
Source:. -/
noncomputable def geometryRadiusValue (x : ScalarJet) : ℝ := x 6/2*x 1*x 0

/-- Graph node CTX-HOL: each geometric forcing
expression is C1 as a function of its low-order parameters. -/
theorem ctxHol_geometryValues_smooth :
    ContDiffOn ℝ 1 geometryOmegaValue positiveScalarJets ∧
    ContDiffOn ℝ 1 geometryRadiusFirstValue positiveScalarJets ∧
    ContDiffOn ℝ 1 geometryRadiusValue positiveScalarJets := by
  constructor
  · unfold geometryOmegaValue; fun_prop
  constructor
  · unfold geometryRadiusFirstValue; fun_prop
  · unfold geometryRadiusValue; fun_prop

/-- Graph node CTX-HOL: seven component bounds
and the positive radius slot imply membership in the common compact jet box.
The proof is abstract in the slots, avoiding expansion of PDE derivative terms. -/
theorem ctxHol_jet7_mem {r₀ k a b c d e f g : ℝ} (hk : 0 ≤ k) (hr : r₀ ≤ a)
    (ha : |a| ≤ k) (hb : |b| ≤ k) (hc : |c| ≤ k) (hd : |d| ≤ k)
    (he : |e| ≤ k) (hf : |f| ≤ k) (hg : |g| ≤ k) :
    (![a,b,c,d,e,f,g] : ScalarJet) ∈ scalarJetBox r₀ k := by
  refine ⟨mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg hk).mpr ?_),hr⟩
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he
  · exact hf
  · exact hg

/-- Graph node CTX-HOL: component pair bounds
combine without loss in the finite maximum norm of the low-order jet. -/
theorem ctxHol_jet7_pair {a b c d e f g a' b' c' d' e' f' g' D : ℝ} (hD : 0 ≤ D)
    (ha : |a-a'| ≤ D) (hb : |b-b'| ≤ D) (hc : |c-c'| ≤ D) (hd : |d-d'| ≤ D)
    (he : |e-e'| ≤ D) (hf : |f-f'| ≤ D) (hg : |g-g'| ≤ D) :
    ‖(![a,b,c,d,e,f,g] : ScalarJet)-![a',b',c',d',e',f',g']‖ ≤ D := by
  apply (pi_norm_le_iff_of_nonneg hD).mpr
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he
  · exact hf
  · exact hg

end CriticalCollapse.CtxHol
