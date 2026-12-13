module

public import CriticalCollapse.Proofs.Gt14p2.CentreJets

@[expose] public section

namespace CriticalCollapse.GT14p2

open Set DoubleNull CentreExt

/-- Graph node GT-14p#constraints-and-rc:
a vanishing incoming partial makes a differentiable field constant on an incoming segment. -/
theorem gt14p_const_on_u_segment {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {a b v : ℝ}
    (hab : a ≤ b) (hf : DifferentiableOn ℝ f D)
    (hm : ∀ s ∈ Icc a b, (s,v) ∈ D)
    (hz : ∀ s ∈ Icc a b, partialU D f (s,v) = 0) : f (b,v) = f (a,v) := by
  rcases hab.eq_or_lt with he | he
  · subst b; rfl
  have hd : ∀ s ∈ Icc a b, HasDerivWithinAt (fun x => f (x,v)) 0 (Icc a b) s := by
    intro s hs
    have hl : HasDerivWithinAt (fun x : ℝ => (x,v)) ((1 : ℝ),(0 : ℝ)) (Icc a b) s :=
      (hasDerivWithinAt_id s _).prodMk (hasDerivWithinAt_const s _ v)
    have hc := (hf _ (hm s hs)).hasFDerivWithinAt.comp_hasDerivWithinAt s hl hm
    change HasDerivWithinAt (fun x => f (x,v)) (partialU D f (s,v)) (Icc a b) s at hc
    rwa [hz s hs] at hc
  exact constant_of_derivWithin_zero (fun s hs => (hd s hs).differentiableWithinAt)
    (fun s hs => (hd s ⟨hs.1, hs.2.le⟩).derivWithin (uniqueDiffOn_Icc he s ⟨hs.1, hs.2.le⟩))
    b (right_mem_Icc.mpr he.le)

/-- Graph node GT-14p#constraints-and-rc:
a vanishing outgoing partial makes a differentiable field constant on an outgoing segment. -/
theorem gt14p_const_on_v_segment {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {a b u : ℝ}
    (hab : a ≤ b) (hf : DifferentiableOn ℝ f D)
    (hm : ∀ s ∈ Icc a b, (u,s) ∈ D)
    (hz : ∀ s ∈ Icc a b, partialV D f (u,s) = 0) : f (u,b) = f (u,a) := by
  rcases hab.eq_or_lt with he | he
  · subst b; rfl
  have hd : ∀ s ∈ Icc a b, HasDerivWithinAt (fun x => f (u,x)) 0 (Icc a b) s := by
    intro s hs
    have hl : HasDerivWithinAt (fun x : ℝ => (u,x)) ((0 : ℝ),(1 : ℝ)) (Icc a b) s :=
      (hasDerivWithinAt_const s _ u).prodMk (hasDerivWithinAt_id s _)
    have hc := (hf _ (hm s hs)).hasFDerivWithinAt.comp_hasDerivWithinAt s hl hm
    change HasDerivWithinAt (fun x => f (u,x)) (partialV D f (u,s)) (Icc a b) s at hc
    rwa [hz s hs] at hc
  exact constant_of_derivWithin_zero (fun s hs => (hd s hs).differentiableWithinAt)
    (fun s hs => (hd s ⟨hs.1, hs.2.le⟩).derivWithin (uniqueDiffOn_Icc he s ⟨hs.1, hs.2.le⟩))
    b (right_mem_Icc.mpr he.le)

/-- Graph node GT-14p#constraints-and-rc, constraint and mass
clauses: centre data and the three wave equations imply both constraints on the whole triangle
and zero Hawking mass on Γ. -/
theorem gt14p_constraintsAndMass {a b Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hab : a < b) (h : GT03.IsDoubleNullWaveSystem Λ (centreTriangle a b) Ω2 r φ)
    (hd : CentreData a b Ω2 r φ F) :
    (∀ p ∈ centreTriangle a b,
      GT03.constraintU (centreTriangle a b) Ω2 r φ p = 0 ∧
      GT03.constraintV (centreTriangle a b) Ω2 r φ p = 0) ∧
    (∀ t ∈ Icc a b, hawkingMass Λ (centreTriangle a b) Ω2 r (t,t) = 0) := by
  refine ⟨?_, fun t ht => (gt14p_constraints_and_mass_on_centre hab h hd ht).2.2⟩
  intro p hp
  have hsegU : ∀ s ∈ Icc p.1 p.2, (s,p.2) ∈ centreTriangle a b :=
    fun s hs => ⟨hp.1.trans hs.1, hs.2, hp.2.2⟩
  have hsegV : ∀ s ∈ Icc p.1 p.2, (p.1,s) ∈ centreTriangle a b :=
    fun s hs => ⟨hp.1, hs.1, hs.2.trans hp.2.2⟩
  have hcU := gt14p_const_on_v_segment hp.2.1
    (fun q hq => GT03.differentiableWithinAt_constraintU h hq) hsegV
    (fun s hs => (GT14p.gt14p_constraintDerivativesOnCentreTriangle hab h (hsegV s hs)).2)
  have hcV := gt14p_const_on_u_segment hp.2.1
    (fun q hq => GT03.differentiableWithinAt_constraintV h hq) hsegU
    (fun s hs => (GT14p.gt14p_constraintDerivativesOnCentreTriangle hab h (hsegU s hs)).1)
  have hu0 := (gt14p_constraints_and_mass_on_centre hab h hd
    (show p.1 ∈ Icc a b from ⟨hp.1, hp.2.1.trans hp.2.2⟩)).1
  have hv0 := (gt14p_constraints_and_mass_on_centre hab h hd
    (show p.2 ∈ Icc a b from ⟨hp.1.trans hp.2.1, hp.2.2⟩)).2.1
  exact ⟨hcU.trans hu0, hcV.symm.trans hv0⟩

end CriticalCollapse.GT14p2
