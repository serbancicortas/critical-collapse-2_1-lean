module

public import CriticalCollapse.Proofs.NonColl.BackwardData
public import CriticalCollapse.Proofs.Geom.BPast
public import CriticalCollapse.Proofs.B0ChainA.SolutionPasting
public import CriticalCollapse.Proofs.CentreGauge2.Centre

@[expose] public section

namespace CriticalCollapse.NonColl

open Set C3xK Gt36Q.Gluing

/-- Graph node P:non-collapsing-data-definition (source L.2377):
the frozen normalized centre data imply the regular-centre input of
the landed gluing theorem. Radius positivity and zero mass are derived;
they need not be separately supplied for the prescribed centre data. -/
theorem nonCollapsingDataDefinition_regularCentre
    {D : Set (ℝ × ℝ)} {Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hc : HasCenterData D a Ω r φ) (hseg : BPIds2.HasCentreSegments D) :
    GluingRegularCentre Λ D Ω r := by
  have hn : Model2.IsCenterNormalized D r := by
    constructor
    · ext p
      exact and_congr_right (fun hp => (hc.1 p hp).2)
    · intro t ht
      exact (hc.2 (t,t) ht rfl).1
  refine ⟨fun t ht => (hc.1 (t,t) ht).2.mpr rfl,?_,?_⟩
  · intro p hp hlt
    have hz : r p ≠ 0 := fun he => hlt.ne ((hc.1 p hp).2.mp he)
    exact lt_of_le_of_ne (hc.1 p hp).1 (Ne.symm hz)
  · intro t ht
    exact (CentreGauge2.centreGauge_radiusAndMass hs.2.1
      (hs.2.2.2.1.differentiableOn (by norm_num)) hn hseg
      (fun s hs => (hc.2 (s,s) hs rfl).2.2.2.2.1) ht).2

/-- Graph node P:non-collapsing-data-definition (source L.2377):
backward/future agreement gives one actual classical solution of all
five double-null equations on the union, retaining the entire future
solution. The regular centres are obtained from the prescribed data;
the conclusion goes beyond a regularity-only pasting statement. -/
theorem nonCollapsingDataDefinition_agreementSolution
    {c ε Λ uEps b : ℝ} {DL DR : Set (ℝ × ℝ)}
    {ΩL rL φL ΩR rR φR : ℝ × ℝ → ℝ} {Ω2c rc φc aR : ℝ → ℝ}
    (G : BN09Geometry DL DR uEps b)
    (hB : IsBackwardSolution c ε Λ uEps DL ΩL rL φL Ω2c rc φc)
    (hF : IsDoubleNullSolution 3 Λ DR ΩR rR φR)
    (hcF : HasCenterData DR aR ΩR rR φR)
    (hconeL : ∀ v ∈ Icc uEps b, (uEps,v) ∈ DL)
    (hconeR : ∀ v ∈ Icc uEps b,
      ΩR (uEps,v) = Ω2c v ∧ rR (uEps,v) = rc v ∧ φR (uEps,v) = φc v) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (DL ∪ DR) Ω r φ ∧
      EqOn Ω ΩL DL ∧ EqOn Ω ΩR DR ∧ EqOn r rL DL ∧ EqOn r rR DR ∧
      EqOn φ φL DL ∧ EqOn φ φR DR := by
  obtain ⟨Ω,r,φ,hΩL,hΩR,hrL,hrR,hφL,hφR,hΩ,hr,hφ⟩ :=
    nonCollapsingDataDefinition_agreement G hB hF
      (nonCollapsingDataDefinition_regularCentre hB.1 hB.2.1 G.segmentsL)
      (nonCollapsingDataDefinition_regularCentre hF hcF G.segmentsR) hconeL hconeR
  exact ⟨Ω,r,φ,B0ChainA.glue_solution_of_field_agreement hB.1 hF
    ⟨hΩL,hrL,hφL⟩ ⟨hΩR,hrR,hφR⟩ hΩ hr hφ,hΩL,hΩR,hrL,hrR,hφL,hφR⟩

/-- Graph node P:non-collapsing-data-definition (source L.2377):
on the source truncated triangle the full gluing geometry is constructed
internally, including its vertex and endpoints. The fields solve the
Einstein-scalar equations on the complete triangle and agree everywhere
with the future solution on its triangle. Identifying a geometric MGHD
and the full future domain remains outside this finite-triangle lemma. -/
theorem nonCollapsingDataDefinition_triangularAgreement
    {c ε Λ uIn uEps b : ℝ}
    {ΩL rL φL ΩR rR φR : ℝ × ℝ → ℝ} {Ω2c rc φc aR : ℝ → ℝ}
    (hu : uIn < uEps) (hb : uEps < b)
    (hB : IsBackwardSolution c ε Λ uEps (Geom.kM uIn uEps b)
      ΩL rL φL Ω2c rc φc)
    (hF : IsDoubleNullSolution 3 Λ (CentreExt.centreTriangle uEps b) ΩR rR φR)
    (hcF : HasCenterData (CentreExt.centreTriangle uEps b) aR ΩR rR φR)
    (hconeR : ∀ v ∈ Icc uEps b,
      ΩR (uEps,v) = Ω2c v ∧ rR (uEps,v) = rc v ∧ φR (uEps,v) = φc v) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (CentreExt.centreTriangle uIn b) Ω r φ ∧
      EqOn Ω ΩL (Geom.kM uIn uEps b) ∧
      EqOn r rL (Geom.kM uIn uEps b) ∧
      EqOn φ φL (Geom.kM uIn uEps b) ∧
      EqOn Ω ΩR (CentreExt.centreTriangle uEps b) ∧
      EqOn r rR (CentreExt.centreTriangle uEps b) ∧
      EqOn φ φR (CentreExt.centreTriangle uEps b) := by
  have hleft : centreLeftPiece uIn uEps b = Geom.kM uIn uEps b := by
    ext p
    change (uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b) ∧ p.1 ≤ uEps ↔
      uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ p.1 ≤ p.2 ∧ p.2 ≤ b
    tauto
  obtain ⟨G⟩ := bn09_triangular_geometry hu hb
  rw [hleft] at G
  have hunion : Geom.kM uIn uEps b ∪ CentreExt.centreTriangle uEps b =
      CentreExt.centreTriangle uIn b := by
    ext p
    constructor
    · rintro (h | h)
      · exact ⟨h.1,h.2.2⟩
      · exact ⟨hu.le.trans h.1,h.2⟩
    · intro h
      by_cases hs : p.1 ≤ uEps
      · exact Or.inl ⟨h.1,hs,h.2⟩
      · exact Or.inr ⟨(lt_of_not_ge hs).le,h.2⟩
  obtain ⟨Ω,r,φ,hs,hΩL,hΩR,hrL,hrR,hφL,hφR⟩ :=
    nonCollapsingDataDefinition_agreementSolution G hB hF hcF
      (fun v hv => ⟨hu.le,le_rfl,hv⟩) hconeR
  exact ⟨Ω,r,φ,hunion ▸ hs,hΩL,hrL,hφL,hΩR,hrR,hφR⟩

end CriticalCollapse.NonColl
