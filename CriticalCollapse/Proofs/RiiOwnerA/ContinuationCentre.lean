module

public import CriticalCollapse.Proofs.RiiOwnerA.ContinuationData

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set DoubleNull

/-- Graph nodes RII-BC and RII-SM (RII-MAIN-GAPS §6.4): agreement
with the RI solution preserves the centre gauge and trace on a larger
classical solution carrier. The outgoing centre derivative is transported
using the frozen within-domain restriction theorem. -/
theorem riiBc_centre_of_regionI {c Λ uIn : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ ΩI rI φI : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hSolI : IsDoubleNullSolution 2 Λ (regionI c Λ uIn) ΩI rI φI)
    (hDataI : HasCenterData (regionI c Λ uIn) (phiCenterLog c) ΩI rI φI)
    (hRID : regionI c Λ uIn ⊆ D)
    (heΩ : EqOn Ω ΩI (regionI c Λ uIn)) (her : EqOn r rI (regionI c Λ uIn))
    (heφ : EqOn φ φI (regionI c Λ uIn)) {t : ℝ}
    (ht : (t,t) ∈ regionI c Λ uIn) :
    r (t,t) = 0 ∧ partialV D r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t := by
  have H := hDataI.2 (t,t) ht rfl
  refine ⟨(her ht).trans ((hDataI.1 (t,t) ht).2.mpr rfl),?_,
    (heΩ ht).trans H.2.2.2.2.1,(heφ ht).trans H.2.1⟩
  have he := Model2.partialV_subset hRID hSolI.2.1 ht
    (hSol.2.2.2.1.differentiableOn (by norm_num) (t,t) (hRID ht))
  exact he.symm.trans ((partialV_congr her ht).trans H.1)

end CriticalCollapse.RiiOwnerA
