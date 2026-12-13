module

public import CriticalCollapse.Proofs.Smr207.Step

@[expose] public section
namespace CriticalCollapse.Gt214
open Set LocRi191

/-- Graph node GT-23, Step 4 (using GT-19):
a positive-radius rectangle solution with the original edge traces agrees
with the development on their overlap. The development's RC condition
supplies its positive radius because the entire rectangle is off the centre. -/
theorem gt23_positive_step_overlap {k : ℕ} {Λ rIn u₁ U v₁ V g : ℝ}
    {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment k Λ rIn φd D Ω r φ) (hg : 0 < g) (hsep : U < v₁)
    (hST : Icc u₁ U ×ˢ Icc v₁ V ⊆ domainOfDependence rIn)
    (X : RectangleStep k Λ u₁ U v₁ V g Ω r φ) :
    EqOn Ω X.lapse (D ∩ (Icc u₁ U ×ˢ Icc v₁ V)) ∧
    EqOn r X.radius (D ∩ (Icc u₁ U ×ˢ Icc v₁ V)) ∧
    EqOn φ X.scalar (D ∩ (Icc u₁ U ×ˢ Icc v₁ V)) := by
  have heq : ∀ p ∈ D ∩ (Icc u₁ U ×ˢ Icc v₁ V),
      Ω p = X.lapse p ∧ r p = X.radius p ∧ φ p = X.scalar p := by
    intro p hp
    by_cases hu : u₁ = p.1
    · have hh := X.left p.2 hp.2.2
      simpa only [hu,Prod.mk.eta] using And.intro hh.1.symm
        (And.intro hh.2.1.symm hh.2.2.symm)
    by_cases hv : v₁ = p.2
    · have hh := X.bottom p.1 hp.2.1
      simpa only [hv,Prod.mk.eta] using And.intro hh.1.symm
        (And.intro hh.2.1.symm hh.2.2.symm)
    have hu' : u₁ < p.1 := lt_of_le_of_ne hp.2.1.1 hu
    have hv' : v₁ < p.2 := lt_of_le_of_ne hp.2.2.1 hv
    let Q := Icc u₁ p.1 ×ˢ Icc v₁ p.2
    have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hu').prod (uniqueDiffOn_Icc hv')
    have hQS : Q ⊆ Icc u₁ U ×ˢ Icc v₁ V := fun q hq =>
      ⟨⟨hq.1.1,hq.1.2.trans hp.2.1.2⟩,hq.2.1,hq.2.2.trans hp.2.2.2⟩
    have hQD : Q ⊆ D := fun q hq => hd.2.2.2.1 p hp.1 q (hST (hQS hq)) hq.1.2 hq.2.2
    have hsD := Model2.isDoubleNullSolution_mono hd.2.2.2.2.2.1 hQD hQ
    have hsX := Model2.isDoubleNullSolution_mono X.solution hQS hQ
    have hrD : ∀ q ∈ Q, 0 < r q := by
      intro q hq
      have hrc := hd.2.2.2.2.2.2.1 q (hQD hq)
      apply lt_of_le_of_ne hrc.1
      intro hz
      have hc : q ∈ centerLine := hrc.2.mp hz.symm
      change q.1 = q.2 at hc
      have hqs := hQS hq
      linarith [hqs.1.2,hqs.2.1]
    have hrX : ∀ q ∈ Q, 0 < X.radius q := fun q hq =>
      lt_of_lt_of_le (by linarith : 0 < g/2) (X.radiusLower q (hQS hq))
    have hh := Bnc181.bnc04_rectangle_eq hu hv hsD hsX
      (by simpa only [uIcc_of_le hu'.le,uIcc_of_le hv'.le] using (Subset.rfl : Q ⊆ Q))
      (fun q hq => hrD q (by simpa only [uIcc_of_le hu'.le,uIcc_of_le hv'.le] using hq))
      (fun q hq => hrX q (by simpa only [uIcc_of_le hu'.le,uIcc_of_le hv'.le] using hq))
      (fun v hvI => by
        have hvI' : v ∈ Icc v₁ V := by
          rw [uIcc_of_le hv'.le] at hvI
          exact ⟨hvI.1,hvI.2.trans hp.2.2.2⟩
        have hh := X.left v hvI'
        exact ⟨hh.1.symm,hh.2.1.symm,hh.2.2.symm⟩)
      (fun u huI => by
        have huI' : u ∈ Icc u₁ U := by
          rw [uIcc_of_le hu'.le] at huI
          exact ⟨huI.1,huI.2.trans hp.2.1.2⟩
        have hh := X.bottom u huI'
        exact ⟨hh.1.symm,hh.2.1.symm,hh.2.2.symm⟩)
    exact hh p (by simpa only [uIcc_of_le hu'.le,uIcc_of_le hv'.le] using
      (show p ∈ Q from ⟨⟨hp.2.1.1,le_rfl⟩,hp.2.2.1,le_rfl⟩))
  exact ⟨fun p hp => (heq p hp).1,fun p hp => (heq p hp).2.1,fun p hp => (heq p hp).2.2⟩

end CriticalCollapse.Gt214
