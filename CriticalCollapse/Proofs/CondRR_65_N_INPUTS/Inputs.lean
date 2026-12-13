module

public import CriticalCollapse.Proofs.Skel.RR_65_N_INPUTS

public section

namespace CriticalCollapse.Cond

theorem RR_65_N_INPUTS_of_skel : Skel.RR65N.InputSpec := by
  intro D Ω r φ
  refine ⟨fun _ _ _ _ => rfl, ?_, fun _ _ _ _ _ _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
  intro p hp
  change (Real.exp (Real.log (Ω p)), r p, φ p) = _
  rw [Real.exp_log hp]

end CriticalCollapse.Cond
