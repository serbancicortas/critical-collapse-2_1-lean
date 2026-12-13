module

public import CriticalCollapse.Proofs.RrChainD.BootstrapConeRealization

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set GammaCe Rrx294

/-- STRIP2-G source identification (Definition 6.1, source L.2322–2328;
STRIP2-CLOSE §4.6). Two actual C3 solutions with the same radius and
scalar values on a closed outgoing segment have the same lapse there
when their lapse normalizations agree at its left endpoint. Frozen
derivatives may use different source domains. -/
theorem strip2G_outgoingLapse_unique {P Q : Set (ℝ × ℝ)}
    {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ} {Λ t a b : ℝ}
    (hab : a < b)
    (hP : IsDoubleNullSolution 3 Λ P Ω r φ)
    (hQ : IsDoubleNullSolution 3 Λ Q Ω' r' φ')
    (hConeP : ∀ V ∈ Icc a b, (t,V) ∈ P)
    (hConeQ : ∀ V ∈ Icc a b, (t,V) ∈ Q)
    (hr : ∀ V ∈ Icc a b, r (t,V) = r' (t,V))
    (hφ : ∀ V ∈ Icc a b, φ (t,V) = φ' (t,V))
    (hrV : ∀ V ∈ Icc a b, 0 < partialV Q r' (t,V))
    (hΩ : Ω (t,a) = Ω' (t,a)) :
    ∀ V ∈ Icc a b, Ω (t,V) = Ω' (t,V) := by
  have rEq (V : ℝ) (hV : V ∈ Icc a b) :
      partialV P r (t,V) = partialV Q r' (t,V) := by
    simpa only [one_mul] using partialV_eq_of_scaled_cone_data hab hConeQ hConeP
      (hQ.2.2.2.1.differentiableOn (by norm_num))
      (hP.2.2.2.1.differentiableOn (by norm_num))
      (c := 1) (fun x hx => by rw [one_mul]; exact hr x hx) hV
  have φEq (V : ℝ) (hV : V ∈ Icc a b) :
      partialV P φ (t,V) = partialV Q φ' (t,V) := by
    simpa only [one_mul] using partialV_eq_of_scaled_cone_data hab hConeQ hConeP
      (hQ.2.2.2.2.1.differentiableOn (by norm_num))
      (hP.2.2.2.2.1.differentiableOn (by norm_num))
      (c := 1) (fun x hx => by rw [one_mul]; exact hφ x hx) hV
  have rPos (V : ℝ) (hV : V ∈ Icc a b) : 0 < partialV P r (t,V) := by
    rw [rEq V hV]
    exact hrV V hV
  let f := fun V => Real.log (Ω (t,V)/partialV P r (t,V))
  let g := fun V => Real.log (Ω' (t,V)/partialV Q r' (t,V))
  have df (V : ℝ) (hV : V ∈ Icc a b) : HasDerivWithinAt f
      (r' (t,V)*(partialV Q φ' (t,V))^2/partialV Q r' (t,V)) (Icc a b) V := by
    have h := solution_logGamma_derivative hP hConeP rPos hV
    rw [hr V hV,rEq V hV,φEq V hV] at h
    exact h
  have dg (V : ℝ) (hV : V ∈ Icc a b) : HasDerivWithinAt g
      (r' (t,V)*(partialV Q φ' (t,V))^2/partialV Q r' (t,V)) (Icc a b) V :=
    solution_logGamma_derivative hQ hConeQ hrV hV
  have hbase : f a = g a := by
    dsimp [f,g]
    rw [hΩ,rEq a ⟨le_rfl,hab.le⟩]
  have hLogs : ∀ V ∈ Icc a b, f V = g V :=
    eq_of_has_deriv_right_eq
      (fun V hV => (df V (Ico_subset_Icc_self hV)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hV))
      (fun V hV => (dg V (Ico_subset_Icc_self hV)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hV))
      (fun V hV => (df V hV).continuousWithinAt)
      (fun V hV => (dg V hV).continuousWithinAt) hbase
  intro V hV
  have hEq := hLogs V hV
  dsimp [f,g] at hEq
  have hO := hP.2.2.2.2.2.1 (t,V) (hConeP V hV)
  have hO' := hQ.2.2.2.2.2.1 (t,V) (hConeQ V hV)
  have hquot : Ω (t,V)/partialV P r (t,V) =
      Ω' (t,V)/partialV Q r' (t,V) :=
    Real.log_injOn_pos (div_pos hO (rPos V hV)) (div_pos hO' (hrV V hV)) hEq
  rw [rEq V hV] at hquot
  exact (div_left_inj' (hrV V hV).ne').mp hquot

/-- STRIP2-G source identification (Definition 6.1, L.2322–2328).
The prescribed unchanged radius, scaled scalar and one corner lapse
normalization give all three perturbed outgoing traces on the closed
negative interval, including both endpoints. -/
theorem strip2G_prescribedOutgoingTrace {uIn t eps Λ v VC V0 : ℝ}
    {D : NonCollapsingInteriorData t eps Λ}
    (E : NonCollapsingExteriorData D v VC V0)
    (hVC : VC < 0) (hV0 : 0 ≤ V0) (hu : uIn ≤ t)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (strip2 uIn t VC) Ω r φ)
    (hr : ∀ V ∈ Icc VC 0, r (t,V) = E.radius (t,V))
    (hφ : ∀ V ∈ Icc VC 0, φ (t,V) = (1-eps)*E.phi (t,V))
    (hΩ : Ω (t,VC) = E.OmegaEpsSq (t,VC)) :
    ∀ V ∈ Icc VC 0,
      Ω (t,V) = E.OmegaEpsSq (t,V) ∧
      r (t,V) = E.radiusEps (t,V) ∧
      φ (t,V) = E.phiEps (t,V) := by
  have hSub : Icc VC 0 ⊆ Icc VC V0 := Icc_subset_Icc le_rfl hV0
  have hCone (V : ℝ) (hV : V ∈ Icc VC 0) : (t,V) ∈ strip2 uIn t VC :=
    ⟨hu,le_rfl,hV⟩
  have rEq (V : ℝ) (hV : V ∈ Icc VC 0) : r (t,V) = E.radiusEps (t,V) :=
    (hr V hV).trans (E.radius_data V (hSub hV)).symm
  have φEq (V : ℝ) (hV : V ∈ Icc VC 0) : φ (t,V) = E.phiEps (t,V) :=
    (hφ V hV).trans (E.scalar_data V (hSub hV)).symm
  have OEq := strip2G_outgoingLapse_unique hVC hsol E.solutionEps hCone
    (fun V hV => E.coneEps V (hSub hV)) rEq φEq
    (fun V hV => by rw [E.dRadius_eq (hSub hV)]; exact E.dRadius_pos V (hSub hV)) hΩ
  exact fun V hV => ⟨OEq V hV,rEq V hV,φEq V hV⟩

/-- STRIP2-G source realization (Definition 6.1, L.2322–2328 and
STRIP2-CLOSE §4.6). The C3 strip solution and the prescribed radius,
scaled scalar and corner normalization realize the exterior-data carrier.
The whole outgoing lapse trace is deduced from the field equations. -/
theorem strip2G_realizePrescribedClosedStripCone {uIn t eps Λ v VC V0 : ℝ}
    {D : NonCollapsingInteriorData t eps Λ}
    (E : NonCollapsingExteriorData D v VC V0)
    (hVC : VC < 0) (hV0 : 0 ≤ V0)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (strip2 uIn t VC) Ω r φ)
    (hu : uIn ≤ t)
    (hr : ∀ V ∈ Icc VC 0, r (t,V) = E.radius (t,V))
    (hφ : ∀ V ∈ Icc VC 0, φ (t,V) = (1-eps)*E.phi (t,V))
    (hΩ : Ω (t,VC) = E.OmegaEpsSq (t,VC)) :
    ∃ E' : NonCollapsingExteriorData D v VC 0,
      E'.domain = E.domain ∧ E'.OmegaSq = E.OmegaSq ∧ E'.radius = E.radius ∧ E'.phi = E.phi ∧
      E'.domainEps = strip2 uIn t VC ∧ E'.OmegaEpsSq = Ω ∧ E'.radiusEps = r ∧ E'.phiEps = φ ∧
      ∀ V ∈ Icc VC 0,
        E'.OmegaEpsSq (t,V)/partialV E'.domainEps E'.radiusEps (t,V) =
          E.OmegaEpsSq (t,V)/partialV E.domainEps E.radiusEps (t,V) := by
  have hTrace := strip2G_prescribedOutgoingTrace E hVC hV0 hu hsol hr hφ hΩ
  exact strip2G_realizeClosedStripCone E hVC hV0 hsol hu
    (fun V hV => (hTrace V hV).1)
    (fun V hV => (hTrace V hV).2.1)
    (fun V hV => (hTrace V hV).2.2)

end CriticalCollapse.RrChainD
