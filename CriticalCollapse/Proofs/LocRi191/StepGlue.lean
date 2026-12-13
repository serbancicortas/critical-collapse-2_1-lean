module

public import CriticalCollapse.Proofs.LocRi191.StepCarrier
public import CriticalCollapse.Proofs.LocRi191.Gluing

@[expose] public section
namespace CriticalCollapse.LocRi191
open Set Filter Topology CentreExt

/--: the source extension domain formed by
adjoining the interior of a stepped rectangle to the original development.
The left and bottom edges are already in the original development. -/
def stepUnionDomain (D : Set (ℝ × ℝ)) (u₁ s v₁ v₂ : ℝ) : Set (ℝ × ℝ) :=
  D ∪ (Ioo u₁ s ×ˢ Ioo v₁ v₂)

/-- Graph node GT-23#stepping-bootstrap:
a stepped solution glues to the original development on the relatively open
past union. Agreement on overlaps is proved by GT-17, not assumed. -/
theorem gt23_step_glue_development {k : ℕ} {Λ rIn u₁ u₂ s v₁ v₂ : ℝ}
    {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω r φ) (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂)
    (hs : s ≤ u₂) (hRT : Icc u₁ u₂ ×ˢ Icc v₁ v₂ ⊆ domainOfDependence rIn)
    (hL : {u₁} ×ˢ Icc v₁ v₂ ⊆ D) (hB : Icc u₁ u₂ ×ˢ {v₁} ⊆ D)
    (hgap : 0 < sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D)))
    (X : RectangleStep k Λ u₁ s v₁ v₂
      (sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D))) Ω r φ) :
    ∃ Ω' r' φ' : ℝ × ℝ → ℝ,
      IsDevelopment k Λ rIn φd (stepUnionDomain D u₁ s v₁ v₂) Ω' r' φ' ∧
        EqOn Ω Ω' D ∧ EqOn r r' D ∧ EqOn φ φ' D := by
  classical
  let Q := Ioo u₁ s ×ˢ Ioo v₁ v₂
  let S := Icc u₁ s ×ˢ Icc v₁ v₂
  let E := stepUnionDomain D u₁ s v₁ v₂
  let Ω' := fun p => if p ∈ D then Ω p else X.lapse p
  let r' := fun p => if p ∈ D then r p else X.radius p
  let φ' := fun p => if p ∈ D then φ p else X.scalar p
  have hsep := gt23_rectangle_offCentre hdev hu hv hRT hB hgap
  have hQS : Q ⊆ S := fun p hp => ⟨⟨hp.1.1.le,hp.1.2.le⟩,hp.2.1.le,hp.2.2.le⟩
  have hQR : Q ⊆ Icc u₁ u₂ ×ˢ Icc v₁ v₂ := fun p hp =>
    ⟨⟨hp.1.1.le,hp.1.2.le.trans hs⟩,hp.2.1.le,hp.2.2.le⟩
  have hQT : Q ⊆ domainOfDependence rIn := fun p hp => hRT (hQR hp)
  have hDE : D ⊆ E := fun p hp => Or.inl hp
  have hQE : Q ⊆ E := fun p hp => Or.inr hp
  have hET : E ⊆ domainOfDependence rIn := fun p hp => hp.elim (fun hpD => hdev.2.1 hpD) (fun hpQ => hQT hpQ)
  have hQopen : IsOpen Q := isOpen_Ioo.prod isOpen_Ioo
  have hQoff : ∀ p ∈ Q, p ∉ centerLine := by
    intro p hp he
    change p.1 = p.2 at he
    linarith only [hp.1.2,hs,hsep,hp.2.1,he]
  have hov := gt23_step_overlap hdev hs hRT hgap X
  have heD : EqOn Ω' Ω D ∧ EqOn r' r D ∧ EqOn φ' φ D := by
    exact ⟨fun p hp => by simp only [Ω',ite_eq_left hp],
      fun p hp => by simp only [r',ite_eq_left hp],fun p hp => by simp only [φ',ite_eq_left hp]⟩
  have heS : EqOn Ω' X.lapse S ∧ EqOn r' X.radius S ∧ EqOn φ' X.scalar S := by
    have hh : ∀ p ∈ S, Ω' p = X.lapse p ∧ r' p = X.radius p ∧ φ' p = X.scalar p := by
      intro p hp
      by_cases hpD : p ∈ D
      · exact ⟨(heD.1 hpD).trans (hov.1 ⟨hpD,hp⟩),
          (heD.2.1 hpD).trans (hov.2.1 ⟨hpD,hp⟩),
          (heD.2.2 hpD).trans (hov.2.2 ⟨hpD,hp⟩)⟩
      · simp only [Ω',r',φ',ite_eq_right hpD,and_self]
    exact ⟨fun p hp => (hh p hp).1,fun p hp => (hh p hp).2.1,fun p hp => (hh p hp).2.2⟩
  obtain ⟨O,hO,hDO⟩ := hdev.2.2.1
  have hEO : E = (O ∪ Q) ∩ domainOfDependence rIn := by
    ext p
    constructor
    · intro hp
      rcases hp with hp | hp
      · exact ⟨Or.inl ((hDO ▸ hp).1),hdev.2.1 hp⟩
      · exact ⟨Or.inr hp,hQT hp⟩
    · rintro ⟨hp,hpT⟩
      rcases hp with hp | hp
      · exact Or.inl (hDO ▸ ⟨hp,hpT⟩)
      · exact Or.inr hp
  have hUE : UniqueDiffOn ℝ E := by
    rw [hEO,inter_comm]
    exact (uniqueDiffOn_centreTriangle (show 0 < 2*rIn by linarith only [hdev.1])).inter
      (hO.union hQopen)
  have hDgerm {p : ℝ × ℝ} (hp : p ∈ D) : D =ᶠ[𝓝 p] E := by
    have hpO : p ∈ O := (hDO ▸ hp).1
    apply CextO.set_germ_of_mem_nhdsWithin hDE
    apply mem_of_superset (inter_mem_nhdsWithin E (hO.mem_nhds hpO))
    rintro q ⟨hqE,hqO⟩
    rw [hDO]
    exact ⟨hqO,hET hqE⟩
  have hSgerm {p : ℝ × ℝ} (hp : p ∈ Q) : S =ᶠ[𝓝 p] E := by
    have hn := hQopen.mem_nhds hp
    filter_upwards [mem_of_superset hn hQS,mem_of_superset hn hQE] with q hqS hqE
    exact propext ⟨fun _ => hqE,fun _ => hqS⟩
  have hsol : IsDoubleNullSolution k Λ E Ω' r' φ' := by
    apply doubleNullSolution_of_local_models hdev.2.2.2.2.2.1.1 hUE
    intro p hp
    rcases hp with hp | hp
    · exact ⟨D,Ω,r,φ,hp,hdev.2.2.2.2.2.1,hDgerm hp,heD⟩
    · exact ⟨S,X.lapse,X.radius,X.scalar,hQS hp,X.solution,hSgerm hp,heS⟩
  have hpast : ∀ p ∈ E, ∀ q ∈ domainOfDependence rIn,
      q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ E := by
    intro p hp q hq hqu hqv
    rcases hp with hp | hp
    · exact Or.inl (hdev.2.2.2.1 p hp q hq hqu hqv)
    · by_cases huq : q.1 ≤ u₁
      · exact Or.inl (hdev.2.2.2.1 (u₁,v₂) (hL ⟨rfl,hv,le_rfl⟩) q hq huq
          (hqv.trans hp.2.2.le))
      by_cases hvq : q.2 ≤ v₁
      · exact Or.inl (hdev.2.2.2.1 (u₂,v₁) (hB ⟨⟨hu,le_rfl⟩,rfl⟩) q hq
          (hqu.trans (hp.1.2.le.trans hs)) hvq)
      · exact Or.inr ⟨⟨lt_of_not_ge huq,hqu.trans_lt hp.1.2⟩,
          lt_of_not_ge hvq,hqv.trans_lt hp.2.2⟩
  refine ⟨Ω',r',φ',⟨hdev.1,hET,⟨O ∪ Q,hO.union hQopen,hEO⟩,hpast,
    fun p hp => hDE (hdev.2.2.2.2.1 hp),hsol,?_,?_,?_⟩,heD.1.symm,heD.2.1.symm,heD.2.2.symm⟩
  · intro p hp
    rcases hp with hp | hp
    · rw [heD.2.1 hp]
      exact hdev.2.2.2.2.2.2.1 p hp
    · rw [heS.2.1 (hQS hp)]
      have hpos : 0 < X.radius p := lt_of_lt_of_le
        (by linarith only [hgap] : 0 < sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D))/2)
        (X.radiusLower p (hQS hp))
      exact ⟨hpos.le,iff_of_false hpos.ne' (hQoff p hp)⟩
  · intro p hp hΓ
    have hpD : p ∈ D := hp.elim id (fun hpQ => (hQoff p hpQ hΓ).elim)
    have hrg : r =ᶠ[𝓝[D] p] r' :=
      Filter.eventually_of_mem self_mem_nhdsWithin (fun q hq => (heD.2.1 hq).symm)
    rw [← CextO.hawkingMass_germ_eq (hDgerm hpD) (heD.1 hpD).symm hrg (heD.2.1 hpD).symm]
    exact hdev.2.2.2.2.2.2.2.1 p hpD hΓ
  · intro p hp
    have hpD := hdev.2.2.2.2.1 hp
    rw [heD.2.1 hpD,heD.2.2 hpD]
    exact hdev.2.2.2.2.2.2.2.2 p hp

/-- Graph node GT-23#stepping-bootstrap:
maximality places the interior of every admissible stepped rectangle in D,
and boosts its radius from r0/2 to the full source infimum r0. -/
theorem gt23_step_interior_in_maximal {k : ℕ} {Λ rIn u₁ u₂ s v₁ v₂ : ℝ}
    {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ rIn φd D Ω r φ)
    (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) (hs : s ≤ u₂)
    (hRT : Icc u₁ u₂ ×ˢ Icc v₁ v₂ ⊆ domainOfDependence rIn)
    (hL : {u₁} ×ˢ Icc v₁ v₂ ⊆ D) (hB : Icc u₁ u₂ ×ˢ {v₁} ⊆ D)
    (hgap : 0 < sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D)))
    (X : RectangleStep k Λ u₁ s v₁ v₂
      (sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D))) Ω r φ) :
    (Ioo u₁ s ×ˢ Ioo v₁ v₂) ⊆ D ∧
      ∀ p ∈ Ioo u₁ s ×ˢ Ioo v₁ v₂,
        sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D)) ≤ X.radius p := by
  obtain ⟨Ω',r',φ',hE,hΩ,hr,hφ⟩ := gt23_step_glue_development hmax.1 hu hv hs hRT hL hB hgap X
  have heq := hmax.2 _ Ω' r' φ' hE (fun p hp => Or.inl hp) hΩ hr hφ
  have hsub : (Ioo u₁ s ×ˢ Ioo v₁ v₂) ⊆ D := fun p hp => heq ▸ Or.inr hp
  have hb : BddBelow (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D)) := by
    refine ⟨0,?_⟩
    rintro x ⟨p,hp,rfl⟩
    exact (hmax.1.2.2.2.2.2.2.1 p hp.2).1
  have hov := gt23_step_overlap hmax.1 hs hRT hgap X
  refine ⟨hsub,fun p hp => ?_⟩
  have hpS : p ∈ Icc u₁ s ×ˢ Icc v₁ v₂ :=
    ⟨⟨hp.1.1.le,hp.1.2.le⟩,hp.2.1.le,hp.2.2.le⟩
  rw [← hov.2.1 ⟨hsub hp,hpS⟩]
  exact csInf_le hb ⟨p,⟨⟨⟨hp.1.1.le,hp.1.2.le.trans hs⟩,hp.2.1.le,hp.2.2.le⟩,hsub hp⟩,rfl⟩

/-- Graph node GT-23#stepping-bootstrap:
the improved radius bound extends to every edge of the closed stepped
rectangle by continuity. No endpoint lower bound is added as a premise. -/
theorem gt23_step_radius_boost {k : ℕ} {Λ rIn u₁ u₂ s v₁ v₂ : ℝ}
    {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ rIn φd D Ω r φ)
    (hu : u₁ < s) (hv : v₁ < v₂) (hs : s ≤ u₂)
    (hRT : Icc u₁ u₂ ×ˢ Icc v₁ v₂ ⊆ domainOfDependence rIn)
    (hL : {u₁} ×ˢ Icc v₁ v₂ ⊆ D) (hB : Icc u₁ u₂ ×ˢ {v₁} ⊆ D)
    (hgap : 0 < sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D)))
    (X : RectangleStep k Λ u₁ s v₁ v₂
      (sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D))) Ω r φ) :
    ∀ p ∈ Icc u₁ s ×ˢ Icc v₁ v₂,
      sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D)) ≤ X.radius p := by
  let S := Icc u₁ s ×ˢ Icc v₁ v₂
  let Q := Ioo u₁ s ×ˢ Ioo v₁ v₂
  let r₀ := sInf (r '' ((Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ D))
  have hh := gt23_step_interior_in_maximal hmax (hu.le.trans hs) hv.le hs hRT hL hB hgap X
  have hc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  let R : C(S,ℝ) := ⟨fun p => X.radius p,X.solution.2.2.2.1.continuousOn.domRestrict⟩
  obtain ⟨F,hF⟩ := R.exists_restrict_eq hc.isClosed
  have he : ∀ p ∈ S, F p = X.radius p := fun p hp =>
    congrArg (fun R : C(S,ℝ) => R ⟨p,hp⟩) hF
  have hQS : Q ⊆ S := fun p hp => ⟨⟨hp.1.1.le,hp.1.2.le⟩,hp.2.1.le,hp.2.2.le⟩
  have hclosed : IsClosed {p : ℝ × ℝ | r₀ ≤ F p} := isClosed_le continuous_const F.continuous
  have hbound : Q ⊆ {p : ℝ × ℝ | r₀ ≤ F p} := by
    intro p hp
    rw [mem_ofPred_eq,he p (hQS hp)]
    exact hh.2 p hp
  have hcl : closure Q = S := by
    rw [closure_prod_eq,closure_Ioo hu.ne,closure_Ioo hv.ne]
  have hb := closure_minimal hbound hclosed
  rw [hcl] at hb
  intro p hp
  rw [← he p hp]
  exact hb hp

end CriticalCollapse.LocRi191
