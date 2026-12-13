module

public import CriticalCollapse.Proofs.P66ExtA.NativeExteriorCoverage
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology DoubleNull Geom LocRi191

/-- A development that has attained its full exterior rectangle can be
restricted to a later incoming cone without changing its fields or data
on the retained rectangle. The restriction is itself maximal. -/
theorem exteriorDevelopment_restrict_incoming
    {a a' b W Λ : ℝ} (ha : a ≤ a') (hab : a' < b) (hW : 0 < W)
    {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 2 Λ (kR a b 0 W) (dataR a b 0 W) ∅ (fun _ => 0) Ωd rd φd)
    (hDomain : d.domain = kR a b 0 W) :
    ∃ e : BackwardDevelopment 2 Λ (kR a' b 0 W) (dataR a' b 0 W) ∅ (fun _ => 0) Ωd rd φd,
      IsMaximalBackwardDevelopment e ∧ e.domain = kR a' b 0 W ∧
      e.lapse = d.lapse ∧ e.radius = d.radius ∧ e.scalar = d.scalar := by
  let Q := kR a' b 0 W
  have hSub : Q ⊆ d.domain := by
    rw [hDomain]
    exact fun p hp => ⟨⟨ha.trans hp.1.1,hp.1.2⟩,hp.2⟩
  have hData : dataR a' b 0 W ⊆ dataR a b 0 W := by
    rintro p (hp | hp)
    · exact Or.inl hp
    · exact Or.inr ⟨⟨ha.trans hp.1.1,hp.1.2⟩,hp.2⟩
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hW)
  let e : BackwardDevelopment 2 Λ (kR a' b 0 W) (dataR a' b 0 W) ∅ (fun _ => 0) Ωd rd φd :=
    { domain := Q
      lapse := d.lapse
      radius := d.radius
      scalar := d.scalar
      sub := Subset.rfl
      relativeOpen := ⟨univ, isOpen_univ, (univ_inter Q).symm⟩
      past := ⟨Subset.rfl, fun _ _ _ hp _ => hp⟩
      contains := by
        rintro p (hp | hp)
        · exact ⟨⟨hp.1.symm ▸ hab.le,hp.1.le⟩,hp.2⟩
        · exact ⟨hp.1,hp.2.symm ▸ ⟨le_rfl,hW.le⟩⟩
      solution := Model2.isDoubleNullSolution_mono d.solution hSub hQ
      data := ⟨d.data.1.mono hData,d.data.2.1.mono hData,d.data.2.2.mono hData⟩
      positive := fun p hp => d.positive p (hSub hp)
      centre := fun _ hp => False.elim hp.2 }
  exact ⟨e,fun e' h _ _ _ => Subset.antisymm e'.sub h,rfl,rfl,rfl,rfl⟩

/-- An estimate uniform over the later incoming cones extends to the
original incoming boundary by continuity on the closed rectangle. -/
theorem exteriorComparison_extend_to_incoming
    {a b W : ℝ} (hab : a < b) {F G : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (kR a b 0 W)) (hG : ContinuousOn G (kR a b 0 W))
    (hLater : ∀ a' ∈ Ioo a b, ∀ p ∈ kR a' b 0 W, F p ≤ G p) :
    ∀ p ∈ kR a b 0 W, F p ≤ G p := by
  rintro ⟨u,w⟩ ⟨hu,hw⟩
  rcases hu.1.eq_or_lt with rfl | hlt
  · have hmap : MapsTo (fun x : ℝ => (x,w)) (Icc a b) (kR a b 0 W) :=
      fun _ hx => ⟨hx,hw⟩
    have hc : Continuous (fun x : ℝ => (x,w)) := continuous_id.prodMk continuous_const
    have ha : a ∈ Icc a b := ⟨le_rfl,hab.le⟩
    have hf := (hF.comp hc.continuousOn hmap a ha).mono
      (Ioo_subset_Icc_self : Ioo a b ⊆ Icc a b)
    have hg := (hG.comp hc.continuousOn hmap a ha).mono
      (Ioo_subset_Icc_self : Ioo a b ⊆ Icc a b)
    have hcl : a ∈ closure (Ioo a b) := by rwa [closure_Ioo hab.ne]
    exact ContinuousWithinAt.closure_le
      (f := fun x : ℝ => F (x,w)) (g := fun x : ℝ => G (x,w)) hcl hf hg
      (fun x hx => hLater x hx (x,w) ⟨⟨le_rfl,hx.2.le⟩,hw⟩)
  · let a' := min u ((a + b) / 2)
    have ha' : a' ∈ Ioo a b := by
      refine ⟨lt_min hlt (by linarith),?_⟩
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    exact hLater a' ha' (u,w) ⟨⟨min_le_left _ _,hu.2⟩,hw⟩

/-- The strict retained radius required by the comparison interfaces
is available on every later cone on which the background radius stays
positive and its incoming derivative is negative. -/
theorem exteriorRetainedRadius_on_later_cone
    {D : Set (ℝ × ℝ)} {a a' VFlat : ℝ} (ha : a < a')
    {r : ℝ × ℝ → ℝ} (hr : DifferentiableOn ℝ r D)
    (hSeg : MapsTo (fun u : ℝ => (u,VFlat)) (Icc a a') D)
    (hU : ∀ u ∈ Icc a a', partialU D r (u,VFlat) < 0)
    (hr' : 0 < r (a',VFlat)) :
    r (a',VFlat) ∈ Ioo 0 (r (a,VFlat)) := by
  have hmono : StrictAntiOn (fun u => r (u,VFlat)) (Icc a a') := by
    apply strictAntiOn_of_deriv_neg (convex_Icc a a')
      (hr.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hSeg)
    intro u hu
    change deriv (fun t => r (t,VFlat)) u < 0
    have hN : Icc a a' ∈ 𝓝 u := mem_of_superset (isOpen_interior.mem_nhds hu) interior_subset
    have hd := (hr (u,VFlat) (hSeg (interior_subset hu))).hasFDerivWithinAt.comp_hasDerivWithinAt u
      ((hasDerivWithinAt_id u (Icc a a')).prodMk (hasDerivWithinAt_const u (Icc a a') VFlat)) hSeg
    have hd' : derivWithin (fun t => r (t,VFlat)) (Icc a a') u = partialU D r (u,VFlat) :=
      hd.derivWithin (uniqueDiffWithinAt_of_mem_nhds hN)
    rw [← derivWithin_of_mem_nhds hN,hd']
    exact hU u (interior_subset hu)
  exact ⟨hr',hmono ⟨le_rfl,ha.le⟩ ⟨ha.le,le_rfl⟩ ha⟩

end CriticalCollapse.Cond
