module

public import CriticalCollapse.Proofs.Skel.BN_12
public import CriticalCollapse.Proofs.Skel.BN_13
import CriticalCollapse.Proofs.Gt21Fix188.Main
import CriticalCollapse.Proofs.GtCore148.GT19

@[expose] public section

namespace CriticalCollapse.Cond

open Set

set_option autoImplicit false

set_option linter.unusedVariables false in
/-- BN-12 is retained in the interface. The BN-13 skeleton takes its own
full-triangle development premise for the chosen family. -/
theorem BN_13_of_skel (h_BN_12 : Skel.BN_12) : Skel.BN_13 := by
  intro Λ rIn εFam family hDevelops lam hLam
  have hε : -lam ∈ Ioo 0 εFam :=
    ⟨neg_pos.mpr hLam.2, neg_lt.mp hLam.1⟩
  obtain ⟨ΩT, rT, φT, hT⟩ := hDevelops (-lam) hε
  rw [neg_neg] at hT
  have hUnionMaximal := (Gt21Fix188.gt21 ⟨domainOfDependence rIn, ΩT, rT, φT, hT⟩).2.1.1
  constructor
  · refine ⟨GtChain176.unionDomain 3 Λ rIn (family lam),
      fun p => (GtChain176.unionFields 3 Λ rIn (family lam) p).1,
      fun p => (GtChain176.unionFields 3 Λ rIn (family lam) p).2.1,
      fun p => (GtChain176.unionFields 3 Λ rIn (family lam) p).2.2,
      hUnionMaximal _ _ _ ?_⟩
    intro p hp
    exact Gt21Fix188.unionFields_eq_unionFields' hp
  · intro D Ω r φ hMax
    have hSub : D ⊆ domainOfDependence rIn := hMax.1.2.1
    have hAgree := (GtCore148.gt19 hMax.1).1 hT
    have hFields (p : ℝ × ℝ) (hp : p ∈ D) :
        r p = rT p ∧ Ω p = ΩT p ∧ φ p = φT p := by
      simpa only [GtMisc.fieldTuple, Prod.mk.injEq] using hAgree ⟨hp, hSub hp⟩
    refine Eq.symm (hMax.2 _ ΩT rT φT hT hSub ?_ ?_ ?_)
    · intro p hp
      exact (hFields p hp).2.1
    · intro p hp
      exact (hFields p hp).1
    · intro p hp
      exact (hFields p hp).2.2

end CriticalCollapse.Cond
