module

public import CriticalCollapse.Proofs.CextO.TopTwoExtension
public import CriticalCollapse.Proofs.CextO.Closure

@[expose] public section

namespace CriticalCollapse.CextO

open Set Filter Topology CentreExt

/-- Graph node GT-CT-CEXT-O/route-pers-extension (CT L752): the scalar partial
extension argument is invariant under a linear coordinate chart, and its source
Holder bounds may therefore be used in the rho-t chart of GT-CT-X L675. -/
theorem extensions_of_uniformPartialComponents_in_chart
    (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    {T : Set (ℝ × ℝ)} {o : ℝ × ℝ} {ω r φ : ℝ × ℝ → ℝ}
    (hcpt : IsCompact T) (hconv : Convex ℝ T) (hconvD : Convex ℝ (T \ {o}))
    (hcl : closure (interior T) = T) (hoT : o ∈ T) (hoI : o ∉ interior T)
    (hUD : UniqueDiffOn ℝ (T \ {o})) (hUT : UniqueDiffOn ℝ T)
    (hω : ContDiffOn ℝ 2 ω (T \ {o})) (hr : ContDiffOn ℝ 3 r (T \ {o}))
    (hφ : ContDiffOn ℝ 2 φ (T \ {o}))
    (huφ : ∀ i : Fin 3, UniformContinuousOn (secondPartials (e ⁻¹' (T \ {o})) (φ ∘ e) i) (e ⁻¹' (T \ {o})))
    (huω : ∀ i : Fin 3, UniformContinuousOn (secondPartials (e ⁻¹' (T \ {o})) (ω ∘ e) i) (e ⁻¹' (T \ {o})))
    (hur : ∀ i : Fin 4, UniformContinuousOn (thirdPartials (e ⁻¹' (T \ {o})) (r ∘ e) i) (e ⁻¹' (T \ {o}))) :
    ∃ ω' r' φ' : ℝ × ℝ → ℝ,
      EqOn ω' ω (T \ {o}) ∧ EqOn r' r (T \ {o}) ∧ EqOn φ' φ (T \ {o}) ∧
      ContDiffOn ℝ 2 ω' T ∧ ContDiffOn ℝ 3 r' T ∧ ContDiffOn ℝ 2 φ' T := by
  have hInt (S : Set (ℝ × ℝ)) : e ⁻¹' interior S = interior (e ⁻¹' S) := by
    simpa only [ContinuousLinearEquiv.coe_toHomeomorph] using e.toHomeomorph.preimage_interior S
  have hCl (S : Set (ℝ × ℝ)) : e ⁻¹' closure S = closure (e ⁻¹' S) := by
    simpa only [ContinuousLinearEquiv.coe_toHomeomorph] using e.toHomeomorph.preimage_closure S
  let Tc := e ⁻¹' T
  let oc := e.symm o
  have heD : Tc \ {oc} = e ⁻¹' (T \ {o}) := by
    ext p
    constructor
    · intro hp
      refine ⟨hp.1, ?_⟩
      intro he
      apply hp.2
      exact e.injective (he.trans (e.apply_symm_apply o).symm)
    · intro hp
      refine ⟨hp.1, ?_⟩
      intro he
      apply hp.2
      have heq : p = oc := he
      change e p = o
      rw [heq]
      exact e.apply_symm_apply o
  have hclc : closure (interior Tc) = Tc := by
    dsimp [Tc]
    rw [← hInt, ← hCl, hcl]
  have hoc : oc ∈ Tc := by simpa [Tc, oc] using hoT
  have hocI : oc ∉ interior Tc := by
    intro h
    have h' : e oc ∈ interior T := by
      change oc ∈ e ⁻¹' interior T
      rw [hInt]
      exact h
    exact hoI (by simpa [oc] using h')
  have hcptc : IsCompact Tc := by
    simpa only [ContinuousLinearEquiv.coe_toHomeomorph] using (e.toHomeomorph.isCompact_preimage.mpr hcpt)
  have hUDc : UniqueDiffOn ℝ (Tc \ {oc}) := by
    rw [heD]
    exact e.uniqueDiffOn_preimage_iff.mpr hUD
  have hconvcD : Convex ℝ (Tc \ {oc}) := by
    rw [heD]
    exact hconvD.linear_preimage e.toLinearMap
  have hωc : ContDiffOn ℝ 2 (ω ∘ e) (Tc \ {oc}) := by
    rw [heD]
    exact hω.comp e.contDiff.contDiffOn (fun p hp => hp)
  have hrc : ContDiffOn ℝ 3 (r ∘ e) (Tc \ {oc}) := by
    rw [heD]
    exact hr.comp e.contDiff.contDiffOn (fun p hp => hp)
  have hφc : ContDiffOn ℝ 2 (φ ∘ e) (Tc \ {oc}) := by
    rw [heD]
    exact hφ.comp e.contDiff.contDiffOn (fun p hp => hp)
  obtain ⟨ωc, rc, φc, eω, er, eφ, hω', hr', hφ'⟩ := extensions_of_uniformPartialComponents
    hcptc (hconv.linear_preimage e.toLinearMap)
    hconvcD hclc hoc hocI hUDc (e.uniqueDiffOn_preimage_iff.mpr hUT) hωc hrc hφc
    (by simpa only [heD] using huφ) (by simpa only [heD] using huω) (by simpa only [heD] using hur)
  have hmap : MapsTo e.symm T Tc := fun p hp => by simpa [Tc] using hp
  have hmapD : MapsTo e.symm (T \ {o}) (Tc \ {oc}) := by
    intro p hp
    rw [heD]
    simpa only [mem_preimage, e.apply_symm_apply] using hp
  refine ⟨ωc ∘ e.symm, rc ∘ e.symm, φc ∘ e.symm, ?_, ?_, ?_,
    hω'.comp e.symm.contDiff.contDiffOn hmap,
    hr'.comp e.symm.contDiff.contDiffOn hmap,
    hφ'.comp e.symm.contDiff.contDiffOn hmap⟩
  · intro p hp
    simpa only [Function.comp_apply, e.apply_symm_apply] using eω (hmapD hp)
  · intro p hp
    simpa only [Function.comp_apply, e.apply_symm_apply] using er (hmapD hp)
  · intro p hp
    simpa only [Function.comp_apply, e.apply_symm_apply] using eφ (hmapD hp)

/-- Graph node GT-CT-CEXT-O/route-pers-extension (CT L752): the scalar partial
extension argument is invariant under a linear coordinate chart, and its source
Holder bounds may therefore be used in the rho-t chart of GT-CT-X L675. -/
theorem extensions_of_topTwo_in_chart
    (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    {T : Set (ℝ × ℝ)} {o : ℝ × ℝ} {ω r φ : ℝ × ℝ → ℝ} {α : ℝ}
    (hcpt : IsCompact T) (hconv : Convex ℝ T) (hconvD : Convex ℝ (T \ {o}))
    (hcl : closure (interior T) = T) (hoT : o ∈ T) (hoI : o ∉ interior T)
    (hUD : UniqueDiffOn ℝ (T \ {o})) (hUT : UniqueDiffOn ℝ T)
    (hω : ContDiffOn ℝ 2 ω (T \ {o})) (hr : ContDiffOn ℝ 3 r (T \ {o}))
    (hφ : ContDiffOn ℝ 2 φ (T \ {o})) (hα : 1 / 2 < α)
    (htop : topTwo α (e ⁻¹' (T \ {o})) (ω ∘ e) (r ∘ e) (φ ∘ e) < ⊤) :
    ∃ ω' r' φ' : ℝ × ℝ → ℝ,
      EqOn ω' ω (T \ {o}) ∧ EqOn r' r (T \ {o}) ∧ EqOn φ' φ (T \ {o}) ∧
      ContDiffOn ℝ 2 ω' T ∧ ContDiffOn ℝ 3 r' T ∧ ContDiffOn ℝ 2 φ' T := by
  have hInt (S : Set (ℝ × ℝ)) : e ⁻¹' interior S = interior (e ⁻¹' S) := by
    simpa only [ContinuousLinearEquiv.coe_toHomeomorph] using e.toHomeomorph.preimage_interior S
  have hCl (S : Set (ℝ × ℝ)) : e ⁻¹' closure S = closure (e ⁻¹' S) := by
    simpa only [ContinuousLinearEquiv.coe_toHomeomorph] using e.toHomeomorph.preimage_closure S
  let Tc := e ⁻¹' T
  let oc := e.symm o
  have heD : Tc \ {oc} = e ⁻¹' (T \ {o}) := by
    ext p
    constructor
    · intro hp
      refine ⟨hp.1, ?_⟩
      intro he
      apply hp.2
      exact e.injective (he.trans (e.apply_symm_apply o).symm)
    · intro hp
      refine ⟨hp.1, ?_⟩
      intro he
      apply hp.2
      have heq : p = oc := he
      change e p = o
      rw [heq]
      exact e.apply_symm_apply o
  have hclc : closure (interior Tc) = Tc := by
    dsimp [Tc]
    rw [← hInt, ← hCl, hcl]
  have hoc : oc ∈ Tc := by simpa [Tc, oc] using hoT
  have hocI : oc ∉ interior Tc := by
    intro h
    have h' : e oc ∈ interior T := by
      change oc ∈ e ⁻¹' interior T
      rw [hInt]
      exact h
    exact hoI (by simpa [oc] using h')
  have hcptc : IsCompact Tc := by
    simpa only [ContinuousLinearEquiv.coe_toHomeomorph] using (e.toHomeomorph.isCompact_preimage.mpr hcpt)
  have hUDc : UniqueDiffOn ℝ (Tc \ {oc}) := by
    rw [heD]
    exact e.uniqueDiffOn_preimage_iff.mpr hUD
  have hconvcD : Convex ℝ (Tc \ {oc}) := by
    rw [heD]
    exact hconvD.linear_preimage e.toLinearMap
  have hωc : ContDiffOn ℝ 2 (ω ∘ e) (Tc \ {oc}) := by
    rw [heD]
    exact hω.comp e.contDiff.contDiffOn (fun p hp => hp)
  have hrc : ContDiffOn ℝ 3 (r ∘ e) (Tc \ {oc}) := by
    rw [heD]
    exact hr.comp e.contDiff.contDiffOn (fun p hp => hp)
  have hφc : ContDiffOn ℝ 2 (φ ∘ e) (Tc \ {oc}) := by
    rw [heD]
    exact hφ.comp e.contDiff.contDiffOn (fun p hp => hp)
  have htopc : topTwo α (Tc \ {oc}) (ω ∘ e) (r ∘ e) (φ ∘ e) < ⊤ := by
    rwa [heD]
  obtain ⟨ωc, rc, φc, eω, er, eφ, hω', hr', hφ'⟩ := extensions_of_topTwo
    hcptc (hconv.linear_preimage e.toLinearMap)
    hconvcD hclc hoc hocI hUDc (e.uniqueDiffOn_preimage_iff.mpr hUT) hωc hrc hφc hα htopc
  have hmap : MapsTo e.symm T Tc := fun p hp => by simpa [Tc] using hp
  have hmapD : MapsTo e.symm (T \ {o}) (Tc \ {oc}) := by
    intro p hp
    rw [heD]
    simpa only [mem_preimage, e.apply_symm_apply] using hp
  refine ⟨ωc ∘ e.symm, rc ∘ e.symm, φc ∘ e.symm, ?_, ?_, ?_,
    hω'.comp e.symm.contDiff.contDiffOn hmap,
    hr'.comp e.symm.contDiff.contDiffOn hmap,
    hφ'.comp e.symm.contDiff.contDiffOn hmap⟩
  · intro p hp
    simpa only [Function.comp_apply, e.apply_symm_apply] using eω (hmapD hp)
  · intro p hp
    simpa only [Function.comp_apply, e.apply_symm_apply] using er (hmapD hp)
  · intro p hp
    simpa only [Function.comp_apply, e.apply_symm_apply] using eφ (hmapD hp)

/-- Graph node GT-CT-CEXT-O/route-pers-extension (CT L752-753): finite source
 topTwo on all Delta_o in the rho-t chart produces the complete C2 development
 extension. Passing CTX-PERS's shrinking-triangle bounds to this carrier remains
 an explicit preceding step; no global ContDiff assumption is made. -/
theorem gtCtCextO_of_topTwo {Λ R α : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (ho : topVertex R ∉ D) (hfill : puncturedTriangle R ⊆ D) (hα : 1 / 2 < α)
    (htop : topTwo α (rhoTDomain D) (pullbackRhoT (fun p => Real.log (Ω p)))
      (pullbackRhoT r) (pullbackRhoT φ) < ⊤) :
    ∃ Ω' r' φ' : ℝ × ℝ → ℝ,
      EqOn Ω' Ω D ∧ EqOn r' r D ∧ EqOn φ' φ D ∧
      IsDevelopment 2 Λ R d (domainOfDependence R) Ω' r' φ' := by
  have hD := gtCtCextO_domain_eq hdev ho hfill
  subst D
  have hUT : UniqueDiffOn ℝ (domainOfDependence R) :=
    uniqueDiffOn_centreTriangle (a := 0) (b := 2 * R) (by linarith [hdev.1])
  have hoT : topVertex R ∈ domainOfDependence R :=
    ⟨by dsimp [topVertex]; linarith [hdev.1], le_rfl, le_rfl⟩
  obtain ⟨_, hUD, hΩD, hrD, hφD, hposD, _⟩ := hdev.2.2.2.2.2.1
  have hωD := hΩD.log (fun p hp => (hposD p hp).ne')
  have htopc : topTwo α (rhoTInvEquiv ⁻¹' puncturedTriangle R)
      ((fun p => Real.log (Ω p)) ∘ rhoTInvEquiv) (r ∘ rhoTInvEquiv) (φ ∘ rhoTInvEquiv) < ⊤ := by
    simpa only [coe_rhoTInvEquiv, rhoTDomain, pullbackRhoT] using htop
  obtain ⟨ω', r', φ', eω, er, eφ, hω', hr', hφ'⟩ := extensions_of_topTwo_in_chart rhoTInvEquiv
    (isCompact_triangle R) (convex_centreTriangle 0 (2 * R)) (convex_puncturedTriangle R)
    (closure_interior_triangle hdev.1) hoT (top_not_mem_interior R) hUD hUT hωD hrD hφD hα htopc
  let Ω' : ℝ × ℝ → ℝ := fun p => Real.exp (ω' p)
  have eΩ : EqOn Ω' Ω (puncturedTriangle R) := by
    intro p hp
    change Real.exp (ω' p) = Ω p
    rw [eω hp, Real.exp_log (hposD p hp)]
  exact ⟨Ω', r', φ', eΩ, er, eφ,
    gtCtCextO_of_regularExtensions hdev ho hfill eΩ er eφ hω'.exp hr' hφ'
      (fun _ _ => Real.exp_pos _)⟩

end CriticalCollapse.CextO
