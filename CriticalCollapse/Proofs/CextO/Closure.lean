module

public import CriticalCollapse.Proofs.CextO.Geometry
public import CriticalCollapse.Proofs.CextO.Locality

@[expose] public section

namespace CriticalCollapse.CextO

open Set Filter Topology DoubleNull CentreExt

/-- Graph node GT-CT-CEXT-O/route-pers-extension (CT L753): all five equations
pass to a dense closed carrier once the extended fields have classical C2 regularity
and positive lapse. The displayed derivatives remain within that carrier. -/
theorem doubleNullSystemAt_of_dense {Λ : ℝ} {D T : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hDT : D ⊆ T) (hdense : T ⊆ closure D)
    (hU : UniqueDiffOn ℝ T)
    (hΩ : ContDiffOn ℝ 2 Ω T) (hr : ContDiffOn ℝ 2 r T) (hφ : ContDiffOn ℝ 2 φ T)
    (hpos : ∀ p ∈ T, 0 < Ω p)
    (heq : ∀ p ∈ D, Model2.DoubleNullSystemAt Λ T Ω r φ p) :
    ∀ p ∈ T, Model2.DoubleNullSystemAt Λ T Ω r φ p := by
  have extend (f g : ℝ × ℝ → ℝ) (hf : ContinuousOn f T) (hg : ContinuousOn g T)
      (he : EqOn f g D) : EqOn f g T :=
    he.of_subset_closure hf hg hDT hdense
  have hPU {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f T) :
      ContinuousOn (partialU T f) T := (contDiffOn_partialU (n := 1) hf hU).continuousOn
  have hPV {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f T) :
      ContinuousOn (partialV T f) T := (contDiffOn_partialV (n := 1) hf hU).continuousOn
  have hPUV {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f T) :
      ContinuousOn (partialU T (partialV T f)) T :=
    (contDiffOn_partialU (n := 0) (contDiffOn_partialV (n := 1) hf hU) hU).continuousOn
  have hlog : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) T :=
    hΩ.log (fun q hq => (hpos q hq).ne')
  have hinv : ContDiffOn ℝ 1 (fun q => (Ω q)⁻¹) T :=
    (hΩ.of_le (by norm_num)).inv (fun q hq => (hpos q hq).ne')
  have hfluxU : ContDiffOn ℝ 1 (fun q => (Ω q)⁻¹ * partialU T r q) T :=
    hinv.mul (contDiffOn_partialU (n := 1) hr hU)
  have hfluxV : ContDiffOn ℝ 1 (fun q => (Ω q)⁻¹ * partialV T r q) T :=
    hinv.mul (contDiffOn_partialV (n := 1) hr hU)
  have e1 := extend (fun p => 2 * r p * partialU T (partialV T φ) p)
    (fun p => -partialU T r p * partialV T φ p - partialV T r p * partialU T φ p)
    ((continuousOn_const.mul hr.continuousOn).mul (hPUV hφ))
    (((hPU hr).neg.mul (hPV hφ)).sub ((hPV hr).mul (hPU hφ)))
    (fun p hp => (heq p hp).1)
  have e2 := extend (fun p => 2 * partialU T (partialV T r) p)
    (fun p => Λ * Ω p * r p)
    (continuousOn_const.mul (hPUV hr))
    ((continuousOn_const.mul hΩ.continuousOn).mul hr.continuousOn)
    (fun p hp => (heq p hp).2.1)
  have e3 := extend (fun p => 2 * partialU T (partialV T (fun q => Real.log (Ω q))) p)
    (fun p => -2 * partialU T φ p * partialV T φ p + Λ * Ω p)
    (continuousOn_const.mul (hPUV hlog))
    (((continuousOn_const.mul (hPU hφ)).mul (hPV hφ)).add
      (continuousOn_const.mul hΩ.continuousOn))
    (fun p hp => (heq p hp).2.2.1)
  have e4 := extend (partialU T (fun q => (Ω q)⁻¹ * partialU T r q))
    (fun p => -(Ω p)⁻¹ * r p * partialU T φ p ^ 2)
    ((contDiffOn_partialU (n := 0) hfluxU hU).continuousOn)
    ((hinv.continuousOn.neg.mul hr.continuousOn).mul ((hPU hφ).pow 2))
    (fun p hp => (heq p hp).2.2.2.1)
  have e5 := extend (partialV T (fun q => (Ω q)⁻¹ * partialV T r q))
    (fun p => -(Ω p)⁻¹ * r p * partialV T φ p ^ 2)
    ((contDiffOn_partialV (n := 0) hfluxV hU).continuousOn)
    ((hinv.continuousOn.neg.mul hr.continuousOn).mul ((hPV hφ).pow 2))
    (fun p hp => (heq p hp).2.2.2.2)
  exact fun p hp => ⟨e1 hp, e2 hp, e3 hp, e4 hp, e5 hp⟩

/-- Graph node GT-CT-CEXT-O/route-pers-extension (CT L753): Hawking mass is continuous
for the extended C2 fields with positive lapse, including the missing centre point. -/
theorem continuousOn_hawkingMass {Λ : ℝ} {T : Set (ℝ × ℝ)} {Ω r : ℝ × ℝ → ℝ}
    (hU : UniqueDiffOn ℝ T) (hΩ : ContDiffOn ℝ 2 Ω T) (hr : ContDiffOn ℝ 2 r T)
    (hpos : ∀ p ∈ T, 0 < Ω p) : ContinuousOn (hawkingMass Λ T Ω r) T := by
  have hinv := hΩ.continuousOn.inv₀ (fun q hq => (hpos q hq).ne')
  exact (((((continuousOn_const.mul hinv).mul
    (contDiffOn_partialU (n := 1) hr hU).continuousOn).mul
    (contDiffOn_partialV (n := 1) hr hU).continuousOn).sub
    (continuousOn_const.mul (hr.continuousOn.pow 2))).add continuousOn_const)

/-- Graph node GT-CT-CEXT-O/route-pers-extension (CT L752-753): regular extensions
of the fields yield a development on the whole closed T. The equations, zero centre
radius and zero centre mass are proved at o by density, rather than assumed there. -/
theorem gtCtCextO_of_regularExtensions {Λ R : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (ho : topVertex R ∉ D) (hfill : puncturedTriangle R ⊆ D)
    (eΩ : EqOn Ω' Ω D) (er : EqOn r' r D) (eφ : EqOn φ' φ D)
    (hΩ : ContDiffOn ℝ 2 Ω' (domainOfDependence R))
    (hr : ContDiffOn ℝ 3 r' (domainOfDependence R))
    (hφ : ContDiffOn ℝ 2 φ' (domainOfDependence R))
    (hpos : ∀ p ∈ domainOfDependence R, 0 < Ω' p) :
    IsDevelopment 2 Λ R d (domainOfDependence R) Ω' r' φ' := by
  have hD := gtCtCextO_domain_eq hdev ho hfill
  subst D
  let T := domainOfDependence R
  let D := puncturedTriangle R
  have hDT : D ⊆ T := sdiff_subset
  have hUT : UniqueDiffOn ℝ T := uniqueDiffOn_centreTriangle (a := 0) (b := 2 * R) (by linarith [hdev.1])
  have hoT : topVertex R ∈ T := ⟨by dsimp [topVertex]; linarith [hdev.1], le_rfl, le_rfl⟩
  have hoDC := top_mem_closure_punctured_center hdev.1
  have hdense : T ⊆ closure D := by
    intro p hp
    by_cases he : p = topVertex R
    · subst p; exact closure_mono inter_subset_left hoDC
    · exact subset_closure ⟨hp, he⟩
  have hloc : ∀ p ∈ D, D =ᶠ[𝓝 p] T := fun p hp =>
    set_germ_of_mem_nhdsWithin hDT (gtCtCextO_punctured_mem_nhdsWithin hp.2)
  have heqD : ∀ p ∈ D, Model2.DoubleNullSystemAt Λ T Ω' r' φ' p := by
    intro p hp
    apply doubleNullSystemAt_germ (hloc p hp)
      eΩ.symm.eventuallyEq_nhdsWithin er.symm.eventuallyEq_nhdsWithin eφ.symm.eventuallyEq_nhdsWithin
      (eΩ hp).symm (er hp).symm (eφ hp).symm
    exact Model2.doubleNullSystemAt_iff.mpr (hdev.2.2.2.2.2.1.2.2.2.2.2.2 p hp)
  have heqT := doubleNullSystemAt_of_dense hDT hdense hUT hΩ (hr.of_le (by norm_num)) hφ hpos heqD
  have hr0D : EqOn r' (fun _ => 0) (D ∩ centerLine) := by
    intro p hp
    rw [er hp.1]
    exact (hdev.2.2.2.2.2.2.1 p hp.1).2.mpr hp.2
  have hr0 : r' (topVertex R) = 0 :=
    hr0D.of_subset_closure (hr.continuousOn.mono inter_subset_left) continuousOn_const
      (fun _ hp => ⟨hDT hp.1, subset_closure hp⟩) inter_subset_right ⟨hoT, hoDC⟩
  have hmD : EqOn (hawkingMass Λ T Ω' r') (fun _ => 0) (D ∩ centerLine) := by
    intro p hp
    rw [← hawkingMass_germ_eq (hloc p hp.1) (eΩ hp.1).symm
      er.symm.eventuallyEq_nhdsWithin (er hp.1).symm]
    exact hdev.2.2.2.2.2.2.2.1 p hp.1 hp.2
  have hm0 : hawkingMass Λ T Ω' r' (topVertex R) = 0 :=
    hmD.of_subset_closure ((continuousOn_hawkingMass hUT hΩ (hr.of_le (by norm_num)) hpos).mono
      inter_subset_left) continuousOn_const
      (fun _ hp => ⟨hDT hp.1, subset_closure hp⟩) inter_subset_right ⟨hoT, hoDC⟩
  refine ⟨hdev.1, Subset.rfl, ⟨univ, isOpen_univ, (univ_inter T).symm⟩,
    (fun _ _ _ hq _ _ => hq), (fun p hp => hDT (hdev.2.2.2.2.1 hp)),
    ⟨by norm_num, hUT, hΩ, hr, hφ, hpos, fun p hp => Model2.doubleNullSystemAt_iff.mp (heqT p hp)⟩,
    ?_, ?_, ?_⟩
  · intro p hp
    by_cases he : p = topVertex R
    · subst p
      exact ⟨by rw [hr0], ⟨fun _ => rfl, fun _ => hr0⟩⟩
    · rw [er ⟨hp, he⟩]
      exact hdev.2.2.2.2.2.2.1 p ⟨hp, he⟩
  · intro p hp hpΓ
    by_cases he : p = topVertex R
    · simpa only [he] using hm0
    · exact hmD ⟨⟨hp, he⟩, hpΓ⟩
  · intro p hp
    rw [er (hdev.2.2.2.2.1 hp), eφ (hdev.2.2.2.2.1 hp)]
    exact hdev.2.2.2.2.2.2.2.2 p hp

end CriticalCollapse.CextO
