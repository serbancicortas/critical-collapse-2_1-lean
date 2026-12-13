module

public import CriticalCollapse.Proofs.Elem.BN01

@[expose] public section
namespace CriticalCollapse.Upg277
open Set

/-- Graph node C3-D1 (502;
BN-01 L.91–99): the source epsilon_F=1/log_2(1/U_F) ensures
that the entire outgoing strip [u_epsilon,0] lies in |u|<=U_F.
The standing 0<U_F<1 is the R1F-U smallness range. -/
theorem c3D1_forward_cutoff {U ε : ℝ} (hU : 0 < U) (hU1 : U < 1)
    (hε : 0 < ε) (hεF : ε < 1/Real.logb 2 (1/U)) :
    |Elem.uEps ε| < U ∧ ∀ u ∈ Icc (Elem.uEps ε) 0, |u| ≤ U := by
  have hcut : ε < Elem.eps1 (-U) := by
    simpa only [Elem.eps1,abs_neg,abs_of_pos hU] using hεF
  have hbetween := (Elem.bn01_between_iff (neg_neg_of_pos hU) (by linarith) hε).mpr hcut
  have habs : |Elem.uEps ε| < U := by
    rw [abs_of_neg hbetween.2]
    linarith [hbetween.1]
  refine ⟨habs,?_⟩
  intro u hu
  rw [abs_of_nonpos hu.2]
  rw [abs_of_neg hbetween.2] at habs
  linarith [hu.1]

/-- Graph node C3-D1, exact restricted family quantifier
: the minimum cutoff supplies the
family range and R1F-U strip bound simultaneously. -/
theorem c3D1_forward_family_cutoff {U ε εfam : ℝ} (hU : 0 < U) (hU1 : U < 1)
    (hε : ε ∈ Ioo 0 (min εfam (1/Real.logb 2 (1/U)))) :
    ε ∈ Ioo 0 εfam ∧ |Elem.uEps ε| ≤ U ∧
      ∀ u ∈ Icc (Elem.uEps ε) 0, |u| ≤ U := by
  have hcut := c3D1_forward_cutoff hU hU1 hε.1 (lt_min_iff.mp hε.2).2
  exact ⟨⟨hε.1,(lt_min_iff.mp hε.2).1⟩,hcut.1.le,hcut.2⟩

end CriticalCollapse.Upg277
