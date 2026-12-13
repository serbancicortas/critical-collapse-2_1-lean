module

public import CriticalCollapse.Proofs.Mgd230.Generators

@[expose] public section
namespace CriticalCollapse.Mgd230
open Set

/-- Graph node MG-DOMAIN (WCC2 L977–983): the truncated domain is also
the union of incoming generators with initial radius at most r₁, stopped at the
final outgoing slice. Membership in generatorTimes handles the outer generator
without assigning a centre-arrival time to the missing endpoint. -/
theorem mgDomain_truncatedGeneratorImage {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment k Λ R φd D Ω r φ) (hΛ : Λ < 0)
    {a : ℝ} (hDp : Mg155.deltaP a ⊆ D)
    (hv : ∀ q ∈ Mg155.deltaP a, 0 < partialV D r q)
    {u₀ r₁ u₁ : ℝ} (hu : u₀ ∈ Ico 0 a)
    (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a))) (h01 : u₀ < u₁) (h1a : u₁ < a)
    (h1v : u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩) :
    truncatedDomain D r u₀ u₁ (generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩) =
      {q | ∃ r₀, ∃ hr₀ : r₀ ∈ Icc 0 r₁, ∃ s,
        ∃ hs : s ∈ generatorTimes hd hDp hv hu r₀ ⟨hr₀.1,hr₀.2.trans hr₁.2⟩,
        s ≤ Mg155.uB D r u₁ ∧
          chi hd hDp hv hu r₀ ⟨hr₀.1,hr₀.2.trans hr₁.2⟩ s hs = q} := by
  have ha : 0 ≤ a := hu.1.trans hu.2.le
  have hm := uB_strictMono hd hDp hΛ ha
  have hrad := radius_slice_strictMono hd hDp hv hu
  have hv₁ := generatorV_spec hd hDp hv hu ⟨hr₁.1.le,hr₁.2⟩
  have hu₁ : u₁ ∈ Icc 0 a := ⟨hu.1.trans h01.le,h1v.trans hv₁.1.2⟩
  ext q
  constructor
  · rintro ⟨⟨t,v⟩,ht,rfl⟩
    have htI : t ∈ Ico 0 a := ⟨hu.1.trans ht.1,ht.2.1.trans_lt h1a⟩
    have hvI : v ∈ Icc u₀ a := ⟨ht.1.trans ht.2.2.1,ht.2.2.2.trans hv₁.1.2⟩
    have hrange : r (u₀,v) ∈ Icc 0 (r (u₀,generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩)) := by
      rw [← radius_cut_image hd hDp hv hu hv₁.1]
      exact ⟨v,⟨hvI.1,ht.2.2.2⟩,rfl⟩
    rw [hv₁.2] at hrange
    have heV : generatorV hd hDp hv hu (r (u₀,v))
        ⟨hrange.1,hrange.2.trans hr₁.2⟩ = v :=
      generatorV_radius hd hDp hv hu hvI _
    have hs : Mg155.uB D r t ∈ generatorTimes hd hDp hv hu (r (u₀,v))
        ⟨hrange.1,hrange.2.trans hr₁.2⟩ := by
      refine ⟨t,?_,rfl⟩
      rw [heV]
      exact ⟨⟨ht.1,ht.2.2.1⟩,htI.2⟩
    refine ⟨r (u₀,v),hrange,Mg155.uB D r t,hs,
      hm.monotoneOn ⟨htI.1,htI.2.le⟩ hu₁ ht.2.1,?_⟩
    exact (chi_on_line hd hΛ hDp hv hu ⟨hrange.1,hrange.2.trans hr₁.2⟩
      ⟨htI.1,htI.2.le⟩ hs).trans
        (congrArg (fun z => (Mg155.uB D r t,r (t,z))) heV)
  · rintro ⟨r₀,hr₀,s,hs,hs1,heq⟩
    obtain ⟨t,ht,rfl⟩ := hs
    have hv₀ := generatorV_spec hd hDp hv hu ⟨hr₀.1,hr₀.2.trans hr₁.2⟩
    have htI : t ∈ Ico 0 a := ⟨hu.1.trans ht.1.1,ht.2⟩
    have ht1 : t ≤ u₁ := by
      by_contra hh
      exact (not_lt_of_ge hs1) (hm hu₁ ⟨htI.1,htI.2.le⟩ (not_le.mp hh))
    have hv01 : generatorV hd hDp hv hu r₀ ⟨hr₀.1,hr₀.2.trans hr₁.2⟩ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩ := by
      by_contra hh
      have hlt := hrad hv₁.1 hv₀.1 (not_le.mp hh)
      dsimp only at hlt
      rw [hv₁.2,hv₀.2] at hlt
      exact (not_lt_of_ge hr₀.2) hlt
    have heLine := chi_on_line hd hΛ hDp hv hu (r₀ := r₀)
      ⟨hr₀.1,hr₀.2.trans hr₁.2⟩ ⟨htI.1,htI.2.le⟩ ⟨t,ht,rfl⟩
    rw [heLine] at heq
    rw [← heq]
    exact ⟨(t,generatorV hd hDp hv hu r₀ ⟨hr₀.1,hr₀.2.trans hr₁.2⟩),⟨ht.1.1,ht1,ht.1.2,hv01⟩,rfl⟩

end CriticalCollapse.Mgd230
