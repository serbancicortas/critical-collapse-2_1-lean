module

public import CriticalCollapse.Proofs.Upg277.H4RiiSourceIntegral

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set Upg277

/-- The source monomial U^a |V|^b W^c of H4MG-CLOSE L31–45, L52–63.
The positive arguments are the physical absolute coordinates. -/
noncomputable def sourceMonomial (U V W : ℝ) (m : ℝ × ℝ × ℝ) : ℝ :=
  U^m.1*V^m.2.1*W^m.2.2

/-- Graph node H4-RII#exponent-bookkeeping, elementary positive
monomial comparison (H4MG-CLOSE L52): every listed physical monomial
is bounded by the sum of the 48 source monomials. -/
theorem h4Rii_single_monomial_le {n U V W : ℝ} {m : ℝ × ℝ × ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hm : m ∈ h4RiiMonomials n) :
    sourceMonomial U V W m ≤ ((h4RiiMonomials n).map (sourceMonomial U V W)).sum := by
  apply List.single_le_sum
  · intro x hx
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
    unfold sourceMonomial
    positivity
  · exact List.mem_map.mpr ⟨m,hm,rfl⟩

end CriticalCollapse.H4Glue
