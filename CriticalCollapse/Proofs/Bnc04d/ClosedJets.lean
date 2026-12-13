module

public import CriticalCollapse.Proofs.Bnc04c.Localization
public import CriticalCollapse.Proofs.Bnc04c.BoundedCarrier

@[expose] public section

namespace CriticalCollapse.Bnc04d

open Set Filter Topology Bnc04b Bnc04c Ode4

/-- Graph node BNC09-04, : calculus
on the compact closed quadrant, including its corner and one-sided edges. -/
theorem bnc0904_closed_calculus (uEdge : ℝ) {η : ℝ} (hη : 0 < η) :
    UniqueDiffOn ℝ (bncQuadrant uEdge η) ∧ IsCompact (bncQuadrant uEdge η) := by
  have hI : (Icc (uEdge-η) uEdge).Nontrivial :=
    ⟨uEdge-η,⟨le_rfl,by linarith⟩,uEdge,⟨by linarith,le_rfl⟩,by linarith⟩
  have hJ : (Icc uEdge (uEdge+η)).Nontrivial :=
    ⟨uEdge,⟨le_rfl,by linarith⟩,uEdge+η,⟨by linarith,le_rfl⟩,by linarith⟩
  exact ⟨(bn08_rectangle_calculus ordConnected_Icc ordConnected_Icc hI hJ).1,
    isCompact_Icc.prod isCompact_Icc⟩

/-- Graph node BNC09-04, : continuity on the
closed quadrant gives qualitative boundedness on its punctured part.
No numerical bound is imposed or used in the resolvent constant. -/
theorem bnc0904_closed_bounded {uEdge η : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (bncQuadrant uEdge η)) :
    Memℓp (fun p : bncPuncturedQuadrant uEdge η => f p) ⊤ := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf
  exact (bnc0904_boundedFields_iff _).mpr ⟨C,fun p => by simpa using hC p p.property.1⟩

/-- Graph node BNC09-04, : actual third
jets of a closed-C3 scalar belong to the source Banach carrier. -/
theorem bnc0904_actual_jet_bounded {uEdge η : ℝ} (hη : 0 < η)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 3 φ (bncQuadrant uEdge η)) :
    Memℓp (fun p : bncPuncturedQuadrant uEdge η =>
      (transportJets (bncQuadrant uEdge η) φ).1 p) ⊤ ∧
    Memℓp (fun p : bncPuncturedQuadrant uEdge η =>
      (transportJets (bncQuadrant uEdge η) φ).2.1 p) ⊤ ∧
    Memℓp (fun p : bncPuncturedQuadrant uEdge η =>
      (transportJets (bncQuadrant uEdge η) φ).2.2.1 p) ⊤ ∧
    Memℓp (fun p : bncPuncturedQuadrant uEdge η =>
      (transportJets (bncQuadrant uEdge η) φ).2.2.2 p) ⊤ := by
  obtain ⟨h2,h3,h1,h0⟩ := bnc0904_transportJets_continuous
    (bnc0904_closed_calculus uEdge hη).1 hφ
  exact ⟨bnc0904_closed_bounded h2,bnc0904_closed_bounded h3,
    bnc0904_closed_bounded h1,bnc0904_closed_bounded h0⟩

/-- The actual third jet, ordered ((T2,T3),(T1,T0)) for the block system
of; all derivatives are within the closed quadrant. -/
noncomputable def actualJet {uEdge η : ℝ} (hη : 0 < η)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 3 φ (bncQuadrant uEdge η)) :
    (QuadrantFields uEdge η × QuadrantFields uEdge η) ×
      (QuadrantFields uEdge η × QuadrantFields uEdge η) :=
  let H := bnc0904_actual_jet_bounded hη hφ
  ((⟨_,H.1⟩,⟨_,H.2.1⟩),(⟨_,H.2.2.1⟩,⟨_,H.2.2.2⟩))

/-- Graph node BNC09-04, : the actual
three lower-order sources are bounded by closed-C3 regularity alone. -/
theorem bnc0904_actual_sources_bounded {uEdge η : ℝ} (hη : 0 < η)
    {r φ : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 3 r (bncQuadrant uEdge η))
    (hφ : ContDiffOn ℝ 3 φ (bncQuadrant uEdge η)) :
    Memℓp (fun p : bncPuncturedQuadrant uEdge η => thirdSource02 (bncQuadrant uEdge η) r φ p) ⊤ ∧
    Memℓp (fun p : bncPuncturedQuadrant uEdge η => thirdSource11 (bncQuadrant uEdge η) r φ p) ⊤ ∧
    Memℓp (fun p : bncPuncturedQuadrant uEdge η => thirdSource20 (bncQuadrant uEdge η) r φ p) ⊤ := by
  obtain ⟨h02,h11,h20⟩ := bnc0904_sources_continuous (bnc0904_closed_calculus uEdge hη).1 hr hφ
  exact ⟨bnc0904_closed_bounded h02,bnc0904_closed_bounded h11,bnc0904_closed_bounded h20⟩

/-- Graph node BNC09-04, : puncturing a
closed-C3 solution preserves the wave equation in the frozen derivatives. -/
theorem bnc0904_wave_puncture {uEdge η : ℝ} (hη : 0 < η)
    {r φ : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 3 r (bncQuadrant uEdge η))
    (hφ : ContDiffOn ℝ 3 φ (bncQuadrant uEdge η))
    (hWave : ∀ p ∈ bncPuncturedQuadrant uEdge η,
      2*r p*partialU (bncQuadrant uEdge η) (partialV (bncQuadrant uEdge η) φ) p +
      partialU (bncQuadrant uEdge η) r p*partialV (bncQuadrant uEdge η) φ p +
      partialV (bncQuadrant uEdge η) r p*partialU (bncQuadrant uEdge η) φ p = 0) :
    ∀ p ∈ bncPuncturedQuadrant uEdge η,
      2*r p*partialU (bncPuncturedQuadrant uEdge η) (partialV (bncPuncturedQuadrant uEdge η) φ) p +
      partialU (bncPuncturedQuadrant uEdge η) r p*partialV (bncPuncturedQuadrant uEdge η) φ p +
      partialV (bncPuncturedQuadrant uEdge η) r p*partialU (bncPuncturedQuadrant uEdge η) φ p = 0 := by
  have hsub : bncPuncturedQuadrant uEdge η ⊆ bncQuadrant uEdge η := sdiff_subset
  have hS := (bnc0904_punctured_calculus uEdge hη).1
  have hD := (bnc0904_closed_calculus uEdge hη).1
  have h1r := bnc0904_first_subset hsub hS (hr.differentiableOn (by norm_num))
  have h1φ := bnc0904_first_subset hsub hS (hφ.differentiableOn (by norm_num))
  have h2φ := bnc0904_second_subset hsub hS hD (hφ.of_le (by norm_num))
  intro p hp
  change 2*r p*jetPartial _ (1,0) (jetPartial _ (0,1) φ) p +
    jetPartial _ (1,0) r p*jetPartial _ (0,1) φ p +
    jetPartial _ (0,1) r p*jetPartial _ (1,0) φ p = 0
  rw [h2φ (1,0) (0,1) hp,h1r (1,0) hp,h1φ (0,1) hp,h1r (0,1) hp,h1φ (1,0) hp]
  exact hWave p hp

/-- Graph node BNC09-04, : local transports
of closed-domain jets on any nondegenerate punctured rectangle. The
closed-domain wave equation is required only away from the corner. -/
theorem bnc0904_closed_transport_patch {uEdge η : ℝ} (hη : 0 < η)
    {I J : Set ℝ} {r φ : ℝ × ℝ → ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected) (hIn : I.Nontrivial) (hJn : J.Nontrivial)
    (hsub : I ×ˢ J ⊆ bncPuncturedQuadrant uEdge η)
    (hr : ContDiffOn ℝ 3 r (bncQuadrant uEdge η))
    (hφ : ContDiffOn ℝ 3 φ (bncQuadrant uEdge η))
    (hrpos : ∀ p ∈ bncPuncturedQuadrant uEdge η, 0 < r p)
    (hWave : ∀ p ∈ bncPuncturedQuadrant uEdge η,
      2*r p*partialU (bncQuadrant uEdge η) (partialV (bncQuadrant uEdge η) φ) p +
      partialU (bncQuadrant uEdge η) r p*partialV (bncQuadrant uEdge η) φ p +
      partialV (bncQuadrant uEdge η) r p*partialU (bncQuadrant uEdge η) φ p = 0)
    {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    TransportAt (bncQuadrant uEdge η) r φ I J p := by
  let S := bncPuncturedQuadrant uEdge η
  let D := bncQuadrant uEdge η
  have hs : S ⊆ D := sdiff_subset
  have hS := (bnc0904_punctured_calculus uEdge hη).1
  have hD := (bnc0904_closed_calculus uEdge hη).1
  have eU : EqOn (partialU S r) (partialU D r) S :=
    bnc0904_first_subset hs hS (hr.differentiableOn (by norm_num)) (1,0)
  have eV : EqOn (partialV S r) (partialV D r) S :=
    bnc0904_first_subset hs hS (hr.differentiableOn (by norm_num)) (0,1)
  obtain ⟨e2,e3,e1,e0⟩ := bnc0904_transportJets_subset hs hS hD hφ
  obtain ⟨s02,s11,s20⟩ := bnc0904_sources_subset hs hS hD hr hφ
  obtain ⟨t2,t3,t1,t0⟩ := bnc0904_transport_on_patch hI hJ hIn hJn hS hsub
    (hr.mono hs) (hφ.mono hs) hrpos (bnc0904_wave_puncture hη hr hφ hWave) hp
  have hpS := hsub hp
  dsimp only [transportJets] at e2 e3 e1 e0
  dsimp only [TransportAt]
  rw [eU hpS,eV hpS,e2 hpS,e3 hpS,s02 hpS] at t2 t3
  rw [eU hpS,eV hpS,e2 hpS,e1 hpS,s11 hpS] at t1
  rw [eU hpS,eV hpS,e1 hpS,e0 hpS,s20 hpS] at t0
  exact ⟨t2.congr_of_mem (fun v hv => (e2 (x := (p.1,v)) (hsub ⟨hp.1,hv⟩)).symm) hp.2,
    t3.congr_of_mem (fun u hu => (e3 (x := (u,p.2)) (hsub ⟨hu,hp.2⟩)).symm) hp.1,
    t1.congr_of_mem (fun v hv => (e1 (x := (p.1,v)) (hsub ⟨hp.1,hv⟩)).symm) hp.2,
    t0.congr_of_mem (fun v hv => (e0 (x := (p.1,v)) (hsub ⟨hp.1,hv⟩)).symm) hp.2⟩

end CriticalCollapse.Bnc04d
