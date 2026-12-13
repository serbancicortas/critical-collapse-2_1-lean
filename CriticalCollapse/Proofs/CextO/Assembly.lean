module

public import CriticalCollapse.Proofs.CextO.ChartExtension
public import CriticalCollapse.Proofs.CextO.PersistenceBounds
public import CriticalCollapse.Proofs.YClass.Defs

@[expose] public section

namespace CriticalCollapse.CextO

open Set Filter Topology CentreExt

/-- Graph node GT-CT-CEXT-O/route-pers-extension (CT L752-753): the T2
clause of CTX-PERS(i), stated on the source's truncated triangles, suffices for the
complete C2 development extension. The final incoming edge is reached inside this
proof through persistence_uniformContinuous_components. -/
theorem gtCtCextO_of_persistence {Λ R α : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (ho : topVertex R ∉ D) (hfill : puncturedTriangle R ⊆ D) (hα : 1 / 2 < α)
    (hP : PersistenceTopTwoBound α R (fun p => Real.log (Ω p)) r φ) :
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
  obtain ⟨huφ, huω, hur⟩ := persistence_uniformContinuous_components hdev.1 hα hUD hωD hrD hφD hP
  have heφ : ∀ i : Fin 3, UniformContinuousOn
      (secondPartials (rhoTInvEquiv ⁻¹' puncturedTriangle R) (φ ∘ rhoTInvEquiv) i)
      (rhoTInvEquiv ⁻¹' puncturedTriangle R) := by
    simpa only [coe_rhoTInvEquiv, rhoTDomain, pullbackRhoT] using huφ
  have heω : ∀ i : Fin 3, UniformContinuousOn
      (secondPartials (rhoTInvEquiv ⁻¹' puncturedTriangle R)
        ((fun p => Real.log (Ω p)) ∘ rhoTInvEquiv) i)
      (rhoTInvEquiv ⁻¹' puncturedTriangle R) := by
    simpa only [coe_rhoTInvEquiv, rhoTDomain, pullbackRhoT] using huω
  have her : ∀ i : Fin 4, UniformContinuousOn
      (thirdPartials (rhoTInvEquiv ⁻¹' puncturedTriangle R) (r ∘ rhoTInvEquiv) i)
      (rhoTInvEquiv ⁻¹' puncturedTriangle R) := by
    simpa only [coe_rhoTInvEquiv, rhoTDomain, pullbackRhoT] using hur
  obtain ⟨ω', r', φ', eω, er, eφ, hω', hr', hφ'⟩ := extensions_of_uniformPartialComponents_in_chart rhoTInvEquiv
    (isCompact_triangle R) (convex_centreTriangle 0 (2 * R)) (convex_puncturedTriangle R)
    (closure_interior_triangle hdev.1) hoT (top_not_mem_interior R) hUD hUT hωD hrD hφD heφ heω her
  let Ω' : ℝ × ℝ → ℝ := fun p => Real.exp (ω' p)
  have eΩ : EqOn Ω' Ω (puncturedTriangle R) := by
    intro p hp
    change Real.exp (ω' p) = Ω p
    rw [eω hp, Real.exp_log (hposD p hp)]
  exact ⟨Ω', r', φ', eΩ, er, eφ,
    gtCtCextO_of_regularExtensions hdev ho hfill eΩ er eφ hω'.exp hr' hφ'
      (fun _ _ => Real.exp_pos _)⟩

/-- Graph node GT-CT-CEXT-O (CT L751-753): under exactly the
owner's source hypotheses, and conditional on the T2 conclusion of predecessor
CTX-PERS(i), the fields extend in the classical C2 development class to the full
closed T. This exports agreement, development, T=D union {o}, r(o)=0 and m(o)=0.
The source data bound and (K) are inputs to the missing persistence producer, and
are not silently replaced by extra regularity assumptions. -/
theorem gtCtCextO_of_inputs
    (Λ α R M K : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ)
    (_hΛ : Λ < 0) (hα : 1 / 2 < α ∧ α < 1) (hR : 0 < R) (_hM : 0 ≤ M)
    (_hd : YClass.MemY α R d) (_hdNorm : YClass.yNorm α R d ≤ M)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (ho : topVertex R ∉ D) (hfill : puncturedTriangle R ⊆ D)
    (_hK : ∀ p ∈ puncturedTriangle R,
      |partialU D φ p| + |partialV D φ p| ≤ K ∧
      K⁻¹ ≤ Ω p ∧ Ω p ≤ K ∧
      K⁻¹ ≤ partialV D r p ∧ partialV D r p ≤ K ∧
      K⁻¹ ≤ -partialU D r p ∧ -partialU D r p ≤ K)
    (hP : PersistenceTopTwoBound α R (fun p => Real.log (Ω p)) r φ) :
    ∃ Ω' r' φ' : ℝ × ℝ → ℝ,
      EqOn Ω' Ω D ∧ EqOn r' r D ∧ EqOn φ' φ D ∧
      IsDevelopment 2 Λ R d (domainOfDependence R) Ω' r' φ' ∧
      domainOfDependence R = D ∪ {topVertex R} ∧
      r' (topVertex R) = 0 ∧ hawkingMass Λ (domainOfDependence R) Ω' r' (topVertex R) = 0 := by
  obtain ⟨Ω', r', φ', eΩ, er, eφ, hdev'⟩ := gtCtCextO_of_persistence hdev ho hfill hα.1 hP
  have hoT : topVertex R ∈ domainOfDependence R :=
    ⟨by dsimp [topVertex]; linarith, le_rfl, le_rfl⟩
  refine ⟨Ω', r', φ', eΩ, er, eφ, hdev', ?_, ?_, ?_⟩
  · rw [gtCtCextO_domain_eq hdev ho hfill]
    exact (gtCtCextO_union_vertex hR).symm
  · exact (hdev'.2.2.2.2.2.2.1 _ hoT).2.mpr rfl
  · exact hdev'.2.2.2.2.2.2.2.1 _ hoT rfl

end CriticalCollapse.CextO
