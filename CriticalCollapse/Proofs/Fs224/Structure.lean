module

public import CriticalCollapse.Proofs.Fs224.Endpoint

@[expose] public section
namespace CriticalCollapse.Fs224
open Set

/--: t* is the supremum of the regular centre times. -/
noncomputable def centreTime (D : Set (ℝ × ℝ)) : ℝ := sSup {t | (t,t) ∈ D}

/-- Graph node GT-26(a,b): a proper development
has a unique missing centre endpoint and its regular centre times form [0,t*). -/
theorem gt26_proper_centre {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment k Λ R φd D Ω r φ) (hn : D ≠ domainOfDependence R) :
    0 < centreTime D ∧ centreTime D ≤ 2*R ∧
      {s | (s,s) ∈ D} = Ico 0 (centreTime D) ∧
      centerEndpoint D = {(centreTime D,centreTime D)} := by
  classical
  obtain ⟨U,hU,hDU⟩ := hd.2.2.1
  have hK : IsCompact ((domainOfDependence R \ D) ∩ centerLine) := by
    have he : (domainOfDependence R \ D) ∩ centerLine =
        (domainOfDependence R ∩ Uᶜ) ∩ centerLine := by
      ext x
      simp only [hDU,mem_sdiff,mem_inter_iff,mem_compl_iff]
      tauto
    rw [he]
    exact ((Geom.isCompact_domainOfDependence R).inter_right hU.isClosed_compl).inter_right
      (isClosed_eq continuous_fst continuous_snd)
  have hKne : ((domainOfDependence R \ D) ∩ centerLine).Nonempty := by
    have hh : ¬ centerLine ∩ domainOfDependence R ⊆ D :=
      fun hh => hn ((gt26_full_iff_centre hd).mpr hh)
    obtain ⟨x,hx,hxD⟩ := Set.not_subset.mp hh
    exact ⟨x,⟨hx.2,hxD⟩,hx.1⟩
  obtain ⟨x,⟨hxTD,hxc⟩,hmin⟩ := hK.exists_isMinOn hKne continuous_fst.continuousOn
  have hxe : x = (x.1,x.1) := Prod.ext rfl hxc.symm
  have htT : (x.1,x.1) ∈ domainOfDependence R := hxe ▸ hxTD.1
  have htD : (x.1,x.1) ∉ D := hxe ▸ hxTD.2
  have hdiag : ∀ s, 0 ≤ s → s < x.1 → (s,s) ∈ D := by
    intro s hs hst
    by_contra hsD
    have hh := hmin (show (s,s) ∈ (domainOfDependence R \ D) ∩ centerLine from
      ⟨⟨⟨hs,le_rfl,hst.le.trans htT.2.2⟩,hsD⟩,rfl⟩)
    exact (not_le_of_gt hst) hh
  have ht0 : 0 < x.1 := by
    rcases htT.1.eq_or_lt with hh | hh
    · exact False.elim (htD (hd.2.2.2.2.1 ⟨hh.symm,htT.1,htT.2.2⟩))
    · exact hh
  have htimes : {s | (s,s) ∈ D} = Ico 0 x.1 := by
    ext s
    constructor
    · intro hs
      have hsT := hd.2.1 hs
      refine ⟨hsT.1,?_⟩
      by_contra hh
      exact htD (hd.2.2.2.1 _ hs _ htT (le_of_not_gt hh) (le_of_not_gt hh))
    · intro hs
      exact hdiag s hs.1 hs.2
  have htime : centreTime D = x.1 := by
    unfold centreTime
    rw [htimes,csSup_Ico ht0]
  rw [htime]
  exact ⟨ht0,htT.2.2,htimes,endpoint_of_centreCut hd htT htD hdiag⟩

/-- Graph node GT-26(a,b): either the regular
centre is the half-open segment ending at t*, or the development contains the whole
centre; a proper development is equivalent both to a missing centre point and to
existence of a centre endpoint. -/
theorem gt26ab {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment k Λ R φd D Ω r φ) :
    (D ∩ centerLine = (fun s : ℝ => (s,s)) '' Ico 0 (centreTime D) ∨
      D ∩ centerLine = centerLine ∩ domainOfDependence R) ∧
    (D ≠ domainOfDependence R ↔ ¬ centerLine ∩ domainOfDependence R ⊆ D) ∧
    (D ≠ domainOfDependence R ↔ (centerEndpoint D).Nonempty) := by
  classical
  have hiff := not_congr (gt26_full_iff_centre hd)
  refine ⟨?_,hiff,?_⟩
  · by_cases he : D = domainOfDependence R
    · right
      rw [he,inter_comm]
    · left
      have ht := (gt26_proper_centre hd he).2.2.1
      ext x
      constructor
      · rintro ⟨hx,hxc⟩
        have hxe : x = (x.1,x.1) := Prod.ext rfl hxc.symm
        refine ⟨x.1,?_,hxe.symm⟩
        rw [← ht]
        exact hxe ▸ hx
      · rintro ⟨s,hs,rfl⟩
        exact ⟨by rwa [← ht] at hs,rfl⟩
  · constructor
    · intro hn
      rw [(gt26_proper_centre hd hn).2.2.2]
      exact singleton_nonempty _
    · rintro ⟨x,hx⟩ he
      have hc : IsClosed (D ∩ centerLine) := by
        rw [he]
        exact (Geom.isClosed_domainOfDependence R).inter
          (isClosed_eq continuous_fst continuous_snd)
      exact hx.2 (hc.closure_eq ▸ hx.1)

/-- Graph node GT-26(d), literal-contract obstruction:
without restricting the right side to the triangle, the displayed equality is false.
Every proposed endpoint time admits a negative diagonal point on the right side. -/
theorem gt26d_literal_obstruction {R t : ℝ} {D : Set (ℝ × ℝ)}
    (hD : D ⊆ domainOfDependence R) :
    closure D ∩ centerLine ≠ {x : ℝ × ℝ | x.1 = x.2 ∧ x.1 ≤ t} := by
  intro he
  let s := min (-1 : ℝ) (t-1)
  have hs0 : s < 0 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hst : s ≤ t := (min_le_right _ _).trans (by linarith)
  have hs : (s,s) ∈ closure D ∩ centerLine := by
    rw [he]
    exact ⟨rfl,hst⟩
  have hh := closure_minimal hD (Geom.isClosed_domainOfDependence R) hs.1
  exact (not_le_of_gt hs0) hh.1

end CriticalCollapse.Fs224
