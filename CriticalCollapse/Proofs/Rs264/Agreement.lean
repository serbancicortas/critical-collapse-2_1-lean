module

public import CriticalCollapse.Proofs.Rs264.Normalized
public import CriticalCollapse.Proofs.GtCore148.GT19

@[expose] public section
namespace CriticalCollapse.Rs264
open Set DoubleNull CentreExt GtMisc GtCore148

/-- Graph node GT-CT-RS: GT-19 in the
actual local chart forces the restarted fields to agree with the old
development on their entire overlap, with the lapse factor restored. -/
theorem gtCtRs_agreement {Λ R a l b V : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ Ωn rn φn : ℝ × ℝ → ℝ}
    (hd : IsDevelopment 2 Λ R d D Ω r φ) (hl : 0 < l)
    (hS : ∀ v ∈ Icc a (a+l), (a,v) ∈ D)
    (hpos : ∀ v ∈ Icc a (a+l), 0 < partialV D r (a,v))
    (hab : a < b) (hbl : b ≤ a+l)
    (hreach : 2*r (a,b) ≤ V)
    (hnew : IsDevelopment 2 Λ (V/2) (coneDatum r φ a l)
      (centreTriangle 0 V) Ωn rn φn) :
    let h := fun v => 2*r (a,v)
    ∀ p ∈ D ∩ centreTriangle a b,
      Ωn (h p.1,h p.2) *
        (derivWithin h (Icc a (a+l)) p.1 * derivWithin h (Icc a (a+l)) p.2) = Ω p ∧
      rn (h p.1,h p.2) = r p ∧ φn (h p.1,h p.2) = φ p := by
  dsimp only
  let h := fun v => 2*r (a,v)
  let hi := Function.invFunOn h (Icc a (a+l))
  have hnorm := gtCtRs_normalizedDevelopment hd hl hS hpos hab hbl
  dsimp only at hnorm
  obtain ⟨hI,hzero,_,_,_⟩ := gtCtRs_coneChart hd hl hS hpos
  change IsIncrDiffeoOn 3 h hi (Icc a (a+l)) (h '' Icc a (a+l)) at hI
  change h a = 0 at hzero
  have hbox : centreTriangle a b ⊆ Icc a (a+l) ×ˢ Icc a (a+l) := fun p hp =>
    ⟨⟨hp.1,(hp.2.1.trans hp.2.2).trans hbl⟩,
      ⟨hp.1.trans hp.2.1,hp.2.2.trans hbl⟩⟩
  intro p hp
  have hpM : (h p.1,h p.2) ∈ centreTriangle 0 (h b) := by
    rw [← gtCtRs_chartTriangle hI hab hbl hzero]
    exact mem_image_of_mem _ hp.2
  have hpV : (h p.1,h p.2) ∈ centreTriangle 0 V :=
    ⟨hpM.1,hpM.2.1,hpM.2.2.trans hreach⟩
  have he := gt19_domainOfDependence hnorm hnew (R := r (a,b))
    (fun _ _ => rfl)
    (x := (h p.1,h p.2))
    ⟨⟨mem_image_of_mem _ hp,hpV⟩,hpM.2.2⟩
  change
    (r (hi (h p.1),hi (h p.2)),
      Ω (hi (h p.1),hi (h p.2)) /
      (derivWithin h (Icc a (a+l)) (hi (h p.1)) *
        derivWithin h (Icc a (a+l)) (hi (h p.2))),
      φ (hi (h p.1),hi (h p.2))) =
      (rn (h p.1,h p.2),Ωn (h p.1,h p.2),φn (h p.1,h p.2)) at he
  rw [hI.leftInvOn (hbox hp.2).1,hI.leftInvOn (hbox hp.2).2] at he
  simp only [Prod.mk.injEq] at he
  have hden := mul_ne_zero
    (hI.derivWithin_pos (by norm_num) (hbox hp.2).1).ne'
    (hI.derivWithin_pos (by norm_num) (hbox hp.2).2).ne'
  exact ⟨by rw [← he.2.1,div_mul_cancel₀ _ hden],he.1.symm,he.2.2.symm⟩

end CriticalCollapse.Rs264
