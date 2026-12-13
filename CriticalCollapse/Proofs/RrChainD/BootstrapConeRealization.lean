module

public import CriticalCollapse.Proofs.RrChainD.GChartSolution

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Rrx294 GammaCe

/-- Definition 6.1 and STRIP2-CLOSE §4.6. A closed-strip solution with
the prescribed three outgoing traces realizes the exterior-data carrier
on the negative cone. Its background fields and coordinate overlap are
unchanged, and its outgoing quotient agrees with the prescribed one. -/
theorem strip2G_realizeClosedStripCone {uIn t eps Λ v VC V0 : ℝ}
    {D : NonCollapsingInteriorData t eps Λ}
    (E : NonCollapsingExteriorData D v VC V0)
    (hVC : VC < 0) (hV0 : 0 ≤ V0)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (strip2 uIn t VC) Ω r φ)
    (hu : uIn ≤ t)
    (hΩ : ∀ V ∈ Icc VC 0, Ω (t,V) = E.OmegaEpsSq (t,V))
    (hr : ∀ V ∈ Icc VC 0, r (t,V) = E.radiusEps (t,V))
    (hφ : ∀ V ∈ Icc VC 0, φ (t,V) = E.phiEps (t,V)) :
    ∃ E' : NonCollapsingExteriorData D v VC 0,
      E'.domain = E.domain ∧ E'.OmegaSq = E.OmegaSq ∧ E'.radius = E.radius ∧ E'.phi = E.phi ∧
      E'.domainEps = strip2 uIn t VC ∧ E'.OmegaEpsSq = Ω ∧ E'.radiusEps = r ∧ E'.phiEps = φ ∧
      ∀ V ∈ Icc VC 0,
        E'.OmegaEpsSq (t,V)/partialV E'.domainEps E'.radiusEps (t,V) =
          E.OmegaEpsSq (t,V)/partialV E.domainEps E.radiusEps (t,V) := by
  have hSub : Icc VC 0 ⊆ Icc VC V0 := Icc_subset_Icc le_rfl hV0
  have hCone (V : ℝ) (hV : V ∈ Icc VC 0) : (t,V) ∈ strip2 uIn t VC := ⟨hu,le_rfl,hV⟩
  have hRad (V : ℝ) (hV : V ∈ Icc VC 0) :
      partialV (strip2 uIn t VC) r (t,V) = partialV E.domainEps E.radiusEps (t,V) := by
    exact (partialV_eq_of_scaled_cone_data hVC
      (fun x hx => E.coneEps x (hSub hx)) hCone
      (E.solutionEps.2.2.2.1.differentiableOn (by norm_num))
      (hsol.2.2.2.1.differentiableOn (by norm_num))
      (c := 1) (fun x hx => by rw [one_mul]; exact hr x hx) hV).trans (one_mul _)
  have hSeam : VC ∈ Icc VC 0 := ⟨le_rfl,hVC.le⟩
  let E' : NonCollapsingExteriorData D v VC 0 :=
    { E with
      domainEps := strip2 uIn t VC
      OmegaEpsSq := Ω
      radiusEps := r
      phiEps := φ
      hVCV0 := hVC
      solutionEps := hsol
      cone := fun x hx => E.cone x (hSub hx)
      coneEps := hCone
      radius_data := fun x hx => (hr x hx).trans (E.radius_data x (hSub hx))
      scalar_data := fun x hx => (hφ x hx).trans (E.scalar_data x (hSub hx))
      dRadius_pos := fun x hx => E.dRadius_pos x (hSub hx)
      matchOmegaEps := (hΩ VC hSeam).trans E.matchOmegaEps
      matchRadiusEps := (hRad VC hSeam).trans E.matchRadiusEps }
  exact ⟨E',rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun x hx => by
    change Ω (t,x)/partialV (strip2 uIn t VC) r (t,x) = _
    rw [hΩ x hx,hRad x hx]⟩

end CriticalCollapse.RrChainD
