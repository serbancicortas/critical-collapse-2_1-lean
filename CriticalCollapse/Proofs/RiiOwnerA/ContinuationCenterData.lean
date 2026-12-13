module

public import CriticalCollapse.Proofs.RiiOwnerA.ContinuationCentre

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set DoubleNull

/-- Graph node RII-BC (RII-MAIN-GAPS §6.4): the glued continuation
inherits all source centre-data clauses, including normal first jets.
Positivity off the centre follows from the proved quarter-radius bound;
all first derivatives are transported from RI within the frozen carriers. -/
theorem riiBc_centerData_of_regionI {c Λ uIn : ℝ}
    {Ω r φ ΩI rI φI : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ
      {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0} Ω r φ)
    (hSolI : IsDoubleNullSolution 2 Λ (regionI c Λ uIn) ΩI rI φI)
    (hDataI : HasCenterData (regionI c Λ uIn) (phiCenterLog c) ΩI rI φI)
    (hRID : regionI c Λ uIn ⊆ {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0})
    (heΩ : EqOn Ω ΩI (regionI c Λ uIn)) (her : EqOn r rI (regionI c Λ uIn))
    (heφ : EqOn φ φI (regionI c Λ uIn))
    (hcurve : ∀ u ∈ Ico uIn 0, u < vCurve c Λ u)
    (hrad : ∀ p : ℝ × ℝ, uIn ≤ p.1 → p.1 ≤ p.2 → p.2 < 0 → (p.2-p.1)/4 ≤ r p) :
    HasCenterData {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      (phiCenterLog c) Ω r φ := by
  let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
  have hcentreRI (p : ℝ × ℝ) (hp : p ∈ D) (he : p.1 = p.2) : p ∈ regionI c Λ uIn :=
    ⟨hp.1,hp.2.1.trans_lt hp.2.2,hp.2.1,by
      have H := (hcurve p.1 ⟨hp.1,hp.2.1.trans_lt hp.2.2⟩).le
      exact he.symm.le.trans H⟩
  have hΩ := Riabc272.riaBc_firstDerivatives_agree hSolI.2.1 hRID (Subset.rfl)
    (hSol.2.2.1.of_le (by norm_num)) (hSolI.2.2.1.of_le (by norm_num)) heΩ
  have hr := Riabc272.riaBc_firstDerivatives_agree hSolI.2.1 hRID (Subset.rfl)
    (hSol.2.2.2.1.of_le (by norm_num)) (hSolI.2.2.2.1.of_le (by norm_num)) her
  have hφ := Riabc272.riaBc_firstDerivatives_agree hSolI.2.1 hRID (Subset.rfl)
    (hSol.2.2.2.2.1.of_le (by norm_num)) (hSolI.2.2.2.2.1.of_le (by norm_num)) heφ
  constructor
  · intro p hp
    have H := hrad p hp.1 hp.2.1 hp.2.2
    refine ⟨(by linarith [hp.2.1]),?_⟩
    constructor
    · intro hz
      change p.1 = p.2
      linarith [hp.2.1]
    · intro he
      have hpRI := hcentreRI p hp he
      exact (her hpRI).trans ((hDataI.1 p hpRI).2.mpr he)
  · intro p hp he
    have hpRI := hcentreRI p hp he
    have H := hDataI.2 p hpRI he
    simpa only [hΩ.1 hpRI,hΩ.2 hpRI,hr.2 hpRI,hφ.1 hpRI,hφ.2 hpRI,heΩ hpRI,heφ hpRI] using H

/-- Graph node RII-BC (RII-MAIN-GAPS §6.4): field agreement on a
fixed carrier transports the full frozen centre datum and all its jets. -/
theorem riiBc_centerData_congr {D : Set (ℝ × ℝ)} {a : ℝ → ℝ}
    {Ω r φ ΩI rI φI : ℝ × ℝ → ℝ}
    (heΩ : EqOn Ω ΩI D) (her : EqOn r rI D) (heφ : EqOn φ φI D)
    (hDataI : HasCenterData D a ΩI rI φI) : HasCenterData D a Ω r φ := by
  constructor
  · intro p hp
    simpa only [her hp] using hDataI.1 p hp
  · intro p hp he
    simpa only [heΩ hp,heφ hp,partialU_congr heΩ hp,partialV_congr heΩ hp,
      partialV_congr her hp,partialU_congr heφ hp,partialV_congr heφ hp] using hDataI.2 p hp he

end CriticalCollapse.RiiOwnerA
