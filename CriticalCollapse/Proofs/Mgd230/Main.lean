module

public import CriticalCollapse.Proofs.Mgd230.Tangent
public import CriticalCollapse.Proofs.Mgd230.Truncated
public import CriticalCollapse.Proofs.Mgd230.Width

@[expose] public section
namespace CriticalCollapse.Mgd230
open Set

/-- Graph node MG-DOMAIN (MASS-GAP L303–308; WCC2 L936–983): on a
punctured centre triangle as supplied by MG-CENTRE-REDUCTION, incoming
generators are constant-`v` lines; interior generators reach the regular centre before the missing endpoint;
the outer generator has a half-open parameter interval; the Bondi domain and its
truncations have the displayed radial fibres; and the normalized time width is at
most twice the initial outer radius. All times in the Bondi image are normalized
by `u_B`, as stipulated at MASS-GAP L275. Triangle inclusion and the missing
endpoint are the MG-CENTRE-REDUCTION clauses; outgoing positivity is the
MG-BONDI-GAUGE hypothesis. -/
theorem mgDomain {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment k Λ R φd D Ω r φ) (hΛ : Λ < 0)
    {a : ℝ} (hDp : Mg155.deltaP a ⊆ D)
    (hv : ∀ q ∈ Mg155.deltaP a, 0 < partialV D r q) (hp : (a,a) ∉ D)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) :
    (∀ r₀ (hr : r₀ ∈ Icc 0 (r (u₀,a))),
      chi hd hDp hv hu r₀ hr (Mg155.uB D r u₀)
        (generatorTimes_start hd hDp hv hu hr) = (Mg155.uB D r u₀,r₀) ∧
      ∀ t (ht : t ∈ Icc u₀ (generatorV hd hDp hv hu r₀ hr) ∩ Iio a),
        chi hd hDp hv hu r₀ hr (Mg155.uB D r t) ⟨t,ht,rfl⟩ =
          (Mg155.uB D r t,r (t,generatorV hd hDp hv hu r₀ hr))) ∧
    (∀ r₀ (hr : r₀ ∈ Ico 0 (r (u₀,a))), ∃ v ∈ Ico u₀ a,
      generatorV hd hDp hv hu r₀ ⟨hr.1,hr.2.le⟩ = v ∧
      generatorTimes hd hDp hv hu r₀ ⟨hr.1,hr.2.le⟩ =
        Icc (Mg155.uB D r u₀) (Mg155.uB D r v) ∧
      (∃ hs : Mg155.uB D r v ∈ generatorTimes hd hDp hv hu r₀ ⟨hr.1,hr.2.le⟩,
        chi hd hDp hv hu r₀ ⟨hr.1,hr.2.le⟩ (Mg155.uB D r v) hs =
          (Mg155.uB D r v,0)) ∧
      Mg155.uB D r v < Mg155.uB D r a) ∧
    (generatorV hd hDp hv hu (r (u₀,a)) (outerInitialRadius_mem hd hDp hu) = a ∧
      generatorTimes hd hDp hv hu (r (u₀,a)) (outerInitialRadius_mem hd hDp hu) =
        Ico (Mg155.uB D r u₀) (Mg155.uB D r a) ∧
      {t : ℝ | u₀ ≤ t ∧ (t,a) ∈ D} = Ico u₀ a ∧
      ∀ t ∈ Ico u₀ a, ∃ hs : Mg155.uB D r t ∈
          generatorTimes hd hDp hv hu (r (u₀,a)) (outerInitialRadius_mem hd hDp hu),
        chi hd hDp hv hu (r (u₀,a)) (outerInitialRadius_mem hd hDp hu)
          (Mg155.uB D r t) hs = (Mg155.uB D r t,r (t,a)) ∧ 0 < r (t,a)) ∧
    bondiDomain D r u₀ a =
      {q | ∃ hq : q.1 ∈ Mg155.uB D r '' Ico 0 a,
        Mg155.uB D r u₀ ≤ q.1 ∧ q.1 < Mg155.uB D r a ∧
        0 ≤ q.2 ∧ q.2 ≤ outerRadius D r a q.1 hq} ∧
    (∀ r₁ (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a))), ∀ u₁ : ℝ, u₀ < u₁ → u₁ < a →
      u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩ →
      truncatedDomain D r u₀ u₁ (generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩) =
        {q | ∃ hs : q.1 ∈ generatorTimes hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩,
          Mg155.uB D r u₀ ≤ q.1 ∧ q.1 ≤ Mg155.uB D r u₁ ∧
          0 ≤ q.2 ∧ q.2 ≤ (chi hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩ q.1 hs).2}) ∧
    Mg155.uB D r a - Mg155.uB D r u₀ ≤ 2 * r (u₀,a) := by
  have houter := mgDomain_outerGenerator hd hΛ hDp hv hu
  refine ⟨?_,fun r₀ hr => mgDomain_interiorGenerator hd hΛ hDp hv hu hr,
    ⟨houter.1,houter.2.1,outerLine_domain hd hDp hu hp,houter.2.2⟩,
    mgDomain_image hd hΛ hDp hv hu,?_,mgDomain_timeWidth hd hΛ hDp hu⟩
  · intro r₀ hr
    refine ⟨chi_start hd hΛ hDp hv hu hr,?_⟩
    intro t ht
    have hs := generatorV_spec hd hDp hv hu hr
    exact chi_on_line hd hΛ hDp hv hu hr
      ⟨hu.1.trans ht.1.1,ht.1.2.trans hs.1.2⟩ _
  · intro r₁ hr₁ u₁ h01 h1a h1v
    exact mgDomain_truncatedAtRadius hd hΛ hDp hv hu hr₁ h01 h1a h1v


/-- Graph node MG-DOMAIN (MASS-GAP L303–308; WCC2 L936–983): in the
MG-FIRST/MG-CENTRE-REDUCTION setting, incoming generators are constant-`v`
lines; interior generators reach the regular centre before the missing endpoint;
the outer generator has a half-open parameter interval; the Bondi domain and its
truncations have the displayed radial fibres; and the normalized time width is at
most twice the initial outer radius. All times in the Bondi image are normalized
by `u_B`, as stipulated at MASS-GAP L275. -/
theorem mgDomain_fromFirstSingularity {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ R φd D Ω r φ) (hΛ : Λ < 0)
    {ρ₀ : ℝ} (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    {a vp : ℝ}
    (haFirst : IsLeast {u | ∃ v, (u,v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2*ρ₀}} a)
    (hvFirst : IsLeast {v | (a,v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2*ρ₀}} vp)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) :
    let hd := hmax.1
    let hcentre := Fs224.mgCentreReduction hmax hΛ hρ hm haFirst hvFirst
    let hDp : Mg155.deltaP a ⊆ D := fun _ hq => (hcentre.2.2.2.1 hq).1
    let hv : ∀ q ∈ Mg155.deltaP a, 0 < partialV D r q := fun q hq =>
      ((Mg155.mgReg_regularRegion hΛ hd hρ hm).2.2 q
        (hcentre.2.2.2.1 hq).1 (hcentre.2.2.2.1 hq).2).1
    (∀ r₀ (hr : r₀ ∈ Icc 0 (r (u₀,a))),
      chi hd hDp hv hu r₀ hr (Mg155.uB D r u₀)
        (generatorTimes_start hd hDp hv hu hr) = (Mg155.uB D r u₀,r₀) ∧
      ∀ t (ht : t ∈ Icc u₀ (generatorV hd hDp hv hu r₀ hr) ∩ Iio a),
        chi hd hDp hv hu r₀ hr (Mg155.uB D r t) ⟨t,ht,rfl⟩ =
          (Mg155.uB D r t,r (t,generatorV hd hDp hv hu r₀ hr))) ∧
    (∀ r₀ (hr : r₀ ∈ Ico 0 (r (u₀,a))), ∃ v ∈ Ico u₀ a,
      generatorV hd hDp hv hu r₀ ⟨hr.1,hr.2.le⟩ = v ∧
      generatorTimes hd hDp hv hu r₀ ⟨hr.1,hr.2.le⟩ =
        Icc (Mg155.uB D r u₀) (Mg155.uB D r v) ∧
      (∃ hs : Mg155.uB D r v ∈ generatorTimes hd hDp hv hu r₀ ⟨hr.1,hr.2.le⟩,
        chi hd hDp hv hu r₀ ⟨hr.1,hr.2.le⟩ (Mg155.uB D r v) hs =
          (Mg155.uB D r v,0)) ∧
      Mg155.uB D r v < Mg155.uB D r a) ∧
    (generatorV hd hDp hv hu (r (u₀,a)) (outerInitialRadius_mem hd hDp hu) = a ∧
      generatorTimes hd hDp hv hu (r (u₀,a)) (outerInitialRadius_mem hd hDp hu) =
        Ico (Mg155.uB D r u₀) (Mg155.uB D r a) ∧
      {t : ℝ | u₀ ≤ t ∧ (t,a) ∈ D} = Ico u₀ a ∧
      ∀ t ∈ Ico u₀ a, ∃ hs : Mg155.uB D r t ∈
          generatorTimes hd hDp hv hu (r (u₀,a)) (outerInitialRadius_mem hd hDp hu),
        chi hd hDp hv hu (r (u₀,a)) (outerInitialRadius_mem hd hDp hu)
          (Mg155.uB D r t) hs = (Mg155.uB D r t,r (t,a)) ∧ 0 < r (t,a)) ∧
    bondiDomain D r u₀ a =
      {q | ∃ hq : q.1 ∈ Mg155.uB D r '' Ico 0 a,
        Mg155.uB D r u₀ ≤ q.1 ∧ q.1 < Mg155.uB D r a ∧
        0 ≤ q.2 ∧ q.2 ≤ outerRadius D r a q.1 hq} ∧
    (∀ r₁ (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a))), ∀ u₁ : ℝ, u₀ < u₁ → u₁ < a →
      u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩ →
      truncatedDomain D r u₀ u₁ (generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩) =
        {q | ∃ hs : q.1 ∈ generatorTimes hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩,
          Mg155.uB D r u₀ ≤ q.1 ∧ q.1 ≤ Mg155.uB D r u₁ ∧
          0 ≤ q.2 ∧ q.2 ≤ (chi hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩ q.1 hs).2}) ∧
    Mg155.uB D r a - Mg155.uB D r u₀ ≤ 2 * r (u₀,a) := by
  have hd := hmax.1
  have hcentre := Fs224.mgCentreReduction hmax hΛ hρ hm haFirst hvFirst
  have hDp : Mg155.deltaP a ⊆ D := fun _ hq => (hcentre.2.2.2.1 hq).1
  have hv : ∀ q ∈ Mg155.deltaP a, 0 < partialV D r q := by
    intro q hq
    have hq' := hcentre.2.2.2.1 hq
    exact ((Mg155.mgReg_regularRegion hΛ hd hρ hm).2.2 q hq'.1 hq'.2).1
  exact mgDomain hd hΛ hDp hv hcentre.2.2.1 hu

end CriticalCollapse.Mgd230
