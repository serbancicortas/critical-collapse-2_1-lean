module

public import CriticalCollapse.Proofs.Fs224.Structure
public import CriticalCollapse.Proofs.Fs224.FirstSingularity

@[expose] public section
namespace CriticalCollapse.Fs224
open Set

/-- Graph node GT-26(a,b), geometric ingredient:
the centre is regular strictly before its endpoint. -/
theorem centre_before_endpoint {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment k Λ R φd D Ω r φ) {t : ℝ}
    (hb : (t,t) ∈ centerEndpoint D) :
    (t,t) ∈ domainOfDependence R ∧ (t,t) ∉ D ∧
      (∀ s, 0 ≤ s → s < t → (s,s) ∈ D) := by
  have htT : (t,t) ∈ domainOfDependence R :=
    closure_minimal (fun _ hx => hd.2.1 hx.1) (Geom.isClosed_domainOfDependence R) hb.1
  have htD : (t,t) ∉ D := fun hh => hb.2 ⟨hh,rfl⟩
  refine ⟨htT, htD, ?_⟩
  intro s hs hst
  obtain ⟨x, hx, hdx⟩ := Metric.mem_closure_iff.mp hb.1 (t-s) (sub_pos.mpr hst)
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdx
  have hxx : x.1 = x.2 := hx.2
  have hsx : s ≤ x.1 := by
    have hh := (abs_lt.mp hdx.1).2
    dsimp only at hh
    linarith
  exact hd.2.2.2.1 x hx.1 (s,s) ⟨hs, le_rfl, hst.le.trans htT.2.2⟩ hsx
    (hxx ▸ hsx)

/-- Graph node GT-26(c), step 3: the outgoing
radius derivative is nonnegative at regular points with v at most the centre endpoint.
At v equal to the endpoint this follows by within-domain continuity. -/
theorem dv_nonneg_before_endpoint {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment k Λ R φd D Ω r φ) (hΛ : Λ < 0) {t : ℝ}
    (hb : (t,t) ∈ centerEndpoint D) {z : ℝ × ℝ} (hz : z ∈ D) (hzt : z.2 ≤ t) :
    0 ≤ partialV D r z := by
  obtain ⟨htT, htD, hdiag⟩ := centre_before_endpoint hd hb
  have hzT := hd.2.1 hz
  rcases lt_or_eq_of_le hzt with hlt | heq
  · exact le_trans (BpMon4.gt08_diagonalLowerBound hd hΛ hz
      (hdiag z.2 (hzT.1.trans hzT.2.1) hlt)).2.le
      (BpMon4.gt08_diagonalLowerBound hd hΛ hz
      (hdiag z.2 (hzT.1.trans hzT.2.1) hlt)).1
  · have hut : z.1 < t := by
      by_contra hn
      have he : z = (t,t) := Prod.ext (by linarith [hzT.2.1]) heq
      exact htD (he ▸ hz)
    have hseg : ∀ s ∈ Icc z.1 t, (z.1,s) ∈ D := by
      intro s hs
      exact hd.2.2.2.1 z hz _ ⟨hzT.1, hs.1, hs.2.trans htT.2.2⟩ le_rfl
        (heq ▸ hs.2)
    have sol := hd.2.2.2.2.2.1
    have hr2 : ContDiffOn ℝ 2 r D := sol.2.2.2.1.of_le (by
      have hk := sol.1; norm_cast; omega)
    have hcont : ContinuousOn (fun s => partialV D r (z.1,s)) (Icc z.1 t) :=
      (DoubleNull.contDiffOn_partialV (n := 1) hr2 sol.2.1).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn hseg
    have hcl : t ∈ closure (Ico z.1 t) := by
      rw [closure_Ico hut.ne]
      exact ⟨hut.le, le_rfl⟩
    have hh : 0 ≤ partialV D r (z.1,t) := by
      apply ContinuousWithinAt.closure_le hcl continuousWithinAt_const
        ((hcont t ⟨hut.le,le_rfl⟩).mono Ico_subset_Icc_self)
      intro s hs
      have hsD := hseg s ⟨hs.1,hs.2.le⟩
      have hg := BpMon4.gt08_diagonalLowerBound hd hΛ hsD
        (hdiag s (hzT.1.trans hs.1) hs.2)
      exact hg.2.le.trans hg.1
    simpa only [← heq, Prod.eta] using hh

/-- Graph node GT-26(c): for a maximal
development, the entire incoming segment before the centre endpoint lies in D,
and the endpoint is a first singularity. -/
theorem gt26c {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hm : IsMaximalDevelopment k Λ R φd D Ω r φ) (hΛ : Λ < 0) {t : ℝ}
    (hb : (t,t) ∈ centerEndpoint D) :
    (∀ u, 0 ≤ u → u < t → (u,t) ∈ D) ∧ Geom.IsFirstSingularPoint R D (t,t) := by
  have hd := hm.1
  obtain ⟨htT, htD, hdiag⟩ := centre_before_endpoint hd hb
  have hline : ∀ u, 0 ≤ u → u < t → (u,t) ∈ D := by
    intro u hu hut
    by_contra hn
    have hyT : (u,t) ∈ domainOfDependence R := ⟨hu,hut.le,htT.2.2⟩
    obtain ⟨-, -, ⟨x,hx⟩, hall⟩ := Geom.bpFsp_firstSingularPoint hd ⟨hyT,hn⟩
    obtain ⟨hxf,hxu,hxv⟩ := hall x hx
    have hxc := gt25a hm hΛ hxf (fun z hz =>
      dv_nonneg_before_endpoint hd hΛ hb (hxf.2 hz) (hz.1.2.2.trans hxv))
    have hxe : x = (x.1,x.1) := Prod.ext rfl hxc.symm
    exact hxf.1.2 (by
      rw [hxe]
      exact hdiag x.1 hxf.1.1.1 (hxu.trans_lt hut))
  refine ⟨hline, ⟨htT,htD⟩, ?_⟩
  rintro z ⟨⟨hzT,hzu,hzv⟩,hzp⟩
  have hzut : z.1 < t := by
    rcases lt_or_eq_of_le hzu with hh | hh
    · exact hh
    · exact False.elim (hzp (Prod.ext hh (by linarith [hzT.2.1])))
  exact hd.2.2.2.1 _ (hline z.1 hzT.1 hzut) z hzT le_rfl hzv

/-- Graph node GT-26(e): if the centre endpoint is
the top vertex, t* equals 2R and every missing closure point lies on the incoming edge. -/
theorem gt26e {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hb : (2*R,2*R) ∈ centerEndpoint D) :
    centreTime D = 2*R ∧
      closure D \ D ⊆ domainOfDependence R ∩ {x | x.2 = 2*R} := by
  have hn : D ≠ domainOfDependence R := (gt26ab hd).2.2.mpr ⟨_,hb⟩
  have he : (2*R,2*R) = (centreTime D,centreTime D) := by
    have hh := hb
    rw [(gt26_proper_centre hd hn).2.2.2] at hh
    exact hh
  refine ⟨(congrArg Prod.fst he).symm,?_⟩
  obtain ⟨-, -, hdiag⟩ := centre_before_endpoint hd hb
  rintro x ⟨hxc,hxD⟩
  have hxT := closure_minimal hd.2.1 (Geom.isClosed_domainOfDependence R) hxc
  refine ⟨hxT,?_⟩
  by_contra hn
  have hxlt : x.2 < 2*R := lt_of_le_of_ne hxT.2.2 hn
  exact hxD (hd.2.2.2.1 _ (hdiag x.2 (hxT.1.trans hxT.2.1) hxlt) x hxT
    hxT.2.1 le_rfl)

end CriticalCollapse.Fs224
