module

public import CriticalCollapse.Proofs.Elem.B0Par

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set

/-- Source parameter identity in P66-BOOTSTRAP section 4.1 section 4: the binding eta restriction is 1/(2n).
The two equivalent restrictions are proved for the source-fixed q. -/
theorem source_eta_bound {n : ℕ} (hn : 4 ≤ n) {q η : ℝ}
    (hq : q = (2*(n : ℝ)-1)/(2*(n : ℝ))) :
    0 ≤ q ∧ q ≤ 1 ∧ (η ≤ 1/(2*(n : ℝ)) ↔ η ≤ 1-q) := by
  have hpar := (Elem.b0Par_c_sq_mem n hn).1
  have heq : q = Elem.b0c n^2 := hq.trans (Elem.b0c_sq_eq n hn).symm
  have hsub : 1-q = 1/(2*(n : ℝ)) := by
    rw [heq,Elem.b0Par_c_sq n hn]
    ring
  refine ⟨?_,?_,?_⟩
  · rw [heq]
    linarith [hpar.1]
  · rw [heq]
    exact hpar.2.le
  · rw [hsub]

end CriticalCollapse.P66ExtB
