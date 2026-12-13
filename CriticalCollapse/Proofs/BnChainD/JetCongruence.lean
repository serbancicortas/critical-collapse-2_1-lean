module

public import CriticalCollapse.Proofs.BnChainD.FiniteJets

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set

/-- Graph nodes BNC-05 and BNC-06:
the full ordered C2 jet depends only on the field on its carrier. -/
theorem bnc05_jet_congr {S : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (he : EqOn f g S) :
    EqOn (bnc05Jet S f) (bnc05Jet S g) S := by
  have hU : EqOn (partialU S f) (partialU S g) S := fun p hp => Calc.partialU_congr he hp
  have hV : EqOn (partialV S f) (partialV S g) S := fun p hp => Calc.partialV_congr he hp
  intro p hp
  funext j
  fin_cases j
  · exact he hp
  · exact hU hp
  · exact hV hp
  · exact Calc.partialU_congr hU hp
  · exact Calc.partialV_congr hU hp
  · exact Calc.partialU_congr hV hp
  · exact Calc.partialV_congr hV hp

/-- Graph node BNC-05: the complete
ordered jet vector of a classical C2 field is continuous on its carrier. -/
theorem bnc05_jet_continuous {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f S) : ContinuousOn (bnc05Jet S f) S := by
  have hU := Calc.contDiffOn_partialU hS hf
  have hV := Calc.contDiffOn_partialV hS hf
  apply continuousOn_pi.mpr
  intro j
  fin_cases j
  · exact hf.continuousOn
  · exact hU.continuousOn
  · exact hV.continuousOn
  · exact (Calc.contDiffOn_partialU hS hU).continuousOn
  · exact (Calc.contDiffOn_partialV hS hU).continuousOn
  · exact (Calc.contDiffOn_partialU hS hV).continuousOn
  · exact (Calc.contDiffOn_partialV hS hV).continuousOn

end CriticalCollapse.BnChainD
