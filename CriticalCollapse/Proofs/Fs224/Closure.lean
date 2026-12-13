module

public import CriticalCollapse.Proofs.Fs224.Boundary

@[expose] public section
namespace CriticalCollapse.Fs224
open Set

/-- Graph node GT-26(d) (corrected by):
the part of the closure of a development on the centre is the closed diagonal
segment with times between zero and the supremum of the regular centre times. -/
theorem gt26d {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment k Λ R φd D Ω r φ) :
    closure D ∩ centerLine = (fun s : ℝ => (s,s)) '' Icc 0 (centreTime D) := by
  classical
  by_cases he : D = domainOfDependence R
  · have htimes : {s | (s,s) ∈ D} = Icc 0 (2*R) := by
      ext s
      constructor
      · intro hs
        have hsT := hd.2.1 hs
        exact ⟨hsT.1,hsT.2.2⟩
      · intro hs
        rw [he]
        exact ⟨hs.1,le_rfl,hs.2⟩
    have htime : centreTime D = 2*R := by
      unfold centreTime
      rw [htimes,csSup_Icc (by linarith [hd.1])]
    rw [htime,he,(Geom.isClosed_domainOfDependence R).closure_eq]
    ext x
    constructor
    · rintro ⟨hx,hxc⟩
      exact ⟨x.1,⟨hx.1,hx.2.1.trans hx.2.2⟩,Prod.ext rfl hxc⟩
    · rintro ⟨s,hs,rfl⟩
      exact ⟨⟨hs.1,le_rfl,hs.2⟩,rfl⟩
  · obtain ⟨ht0,htR,htimes,hendpoint⟩ := gt26_proper_centre hd he
    have hupper : D ⊆ {x : ℝ × ℝ | x.1 ≤ centreTime D} := by
      intro x hx
      have hxT := hd.2.1 hx
      have hdiag : (x.1,x.1) ∈ D := hd.2.2.2.1 x hx _
        ⟨hxT.1,le_rfl,hxT.2.1.trans hxT.2.2⟩ le_rfl hxT.2.1
      have hs : x.1 ∈ Ico 0 (centreTime D) := by
        rw [← htimes]
        exact hdiag
      exact hs.2.le
    have hclupper : closure D ⊆ {x : ℝ × ℝ | x.1 ≤ centreTime D} :=
      closure_minimal hupper (isClosed_le continuous_fst continuous_const)
    have hclT : closure D ⊆ domainOfDependence R :=
      closure_minimal hd.2.1 (Geom.isClosed_domainOfDependence R)
    have hb : (centreTime D,centreTime D) ∈ centerEndpoint D := by
      rw [hendpoint]
      exact mem_singleton _
    ext x
    constructor
    · rintro ⟨hxc,hxdiag⟩
      exact ⟨x.1,⟨(hclT hxc).1,hclupper hxc⟩,Prod.ext rfl hxdiag⟩
    · rintro ⟨s,hs,rfl⟩
      refine ⟨?_,rfl⟩
      rcases lt_or_eq_of_le hs.2 with hlt | heq
      · apply subset_closure
        have hh : s ∈ {t | (t,t) ∈ D} := by
          rw [htimes]
          exact ⟨hs.1,hlt⟩
        exact hh
      · rw [heq]
        exact closure_mono (inter_subset_left : D ∩ centerLine ⊆ D) hb.1

/-- Graph node GT-26 (clause (d) corrected by
): the regular centre alternatives, the equivalent criteria for a centre
endpoint, the maximal incoming segment and first singularity, the closed centre
segment, and the consequences when the endpoint is the top vertex. -/
theorem gt26 {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment k Λ R φd D Ω r φ) (hΛ : Λ < 0) :
    (D ∩ centerLine = (fun s : ℝ => (s,s)) '' Ico 0 (centreTime D) ∨
      D ∩ centerLine = centerLine ∩ domainOfDependence R) ∧
    ((D ≠ domainOfDependence R ↔ ¬ centerLine ∩ domainOfDependence R ⊆ D) ∧
      (D ≠ domainOfDependence R ↔ (centerEndpoint D).Nonempty)) ∧
    (IsMaximalDevelopment k Λ R φd D Ω r φ →
      (centreTime D,centreTime D) ∈ centerEndpoint D →
      (∀ u, 0 ≤ u → u < centreTime D → (u,centreTime D) ∈ D) ∧
        Geom.IsFirstSingularPoint R D (centreTime D,centreTime D)) ∧
    (closure D ∩ centerLine = (fun s : ℝ => (s,s)) '' Icc 0 (centreTime D)) ∧
    ((2*R,2*R) ∈ centerEndpoint D → centreTime D = 2*R ∧
      closure D \ D ⊆ domainOfDependence R ∩ {x | x.2 = 2*R}) := by
  have hab := gt26ab hd
  exact ⟨hab.1,⟨hab.2.1,hab.2.2⟩,fun hm hb => gt26c hm hΛ hb,
    gt26d hd,fun hb => gt26e hd hb⟩

end CriticalCollapse.Fs224
