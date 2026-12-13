module

public import CriticalCollapse.Proofs.Mgi284.GeneratorChart
public import CriticalCollapse.Proofs.Mgi284.H2EnergyCarrier

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-PSIp#sharp-constants`, MASS-GAP L1134: a generator
labelled by its actual radius on any base slice is the same fixed-v line. -/
theorem mgPsiPrime_generator_fixedV {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a u₀ t v : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
    (hu : u₀ ∈ Ico 0 a) (ht : t ∈ Ico u₀ a) (htv : t ≤ v) (hva : v ≤ a) :
    generatorRadius hd hDp hv hu (uB D r t) (r (u₀,v)) = r (t,v) := by
  have hvI : v ∈ Icc u₀ a := ⟨ht.1.trans htv,hva⟩
  have hm := (radius_slice_strictMono hd hDp hv hu).monotoneOn
  have hx : r (u₀,v) ∈ Icc (r (u₀,t)) (r (u₀,a)) :=
    ⟨hm ⟨ht.1,ht.2.le⟩ hvI htv,hm hvI ⟨hu.2.le,le_rfl⟩ hva⟩
  have hn : 0 ≤ r (u₀,v) := (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu hvI)).1
  have hInv := sliceInverse_spec hd hDp hv hu ⟨hn,hx.2⟩
  have he : sliceInverse r u₀ a (r (u₀,v)) = v :=
    (radius_slice_strictMono hd hDp hv hu).injOn hInv.1 hvI hInv.2
  rw [generatorRadius_eq hd hΛ hDp hv hu ht hx,he]

/-- Graph node `MG-PSIp#sharp-constants`, MASS-GAP L1134: the H2 generator
flux is integrable on each compact physical generator segment, including arrival. -/
theorem mgPsiPrime_generator_flux_integrable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a)))
    {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
    (h1v : u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩) :
    let U := bondiImage D r a
    let nw := nullDerivative U (bondiGamBar D r a) (bondiW D r φ a)
    let rad := fun s => generatorRadius hd hDp hv hu s r₁
    IntervalIntegrable (fun s => 2 * rad s * nw (s,rad s) ^ 2) volume (uB D r u₀) (uB D r u₁) := by
  dsimp only
  let U := bondiImage D r a
  let rad := fun s => generatorRadius hd hDp hv hu s r₁
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hmono := uB_strictMono hd hDp hΛ ha.le
  have hs01 := hmono.monotoneOn ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans h01,h1a.le⟩ h01
  have hR := generatorRadius_slice_facts hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
  have hcurve : ContinuousOn (fun s => (s,rad s)) (Icc (uB D r u₀) (uB D r u₁)) :=
    continuousOn_id.prodMk hR.2
  have hsec : MapsTo (fun s => (s,rad s)) (Icc (uB D r u₀) (uB D r u₁)) U := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    let v := generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩
    have hV := generatorV_spec hd hDp hv hu ⟨hr₁.1.le,hr₁.2⟩
    refine ⟨(t,v),mem_deltaP_iff.mpr ⟨hu.1.trans ht.1,ht.2.trans h1v,hV.1.2,ht.2.trans_lt h1a⟩,?_⟩
    change (uB D r t,r (t,v)) = (uB D r t,rad (uB D r t))
    exact Prod.ext rfl ((hR.1 t ht).1.symm)
  have hn := (Mgh2292.fullBondi_partials_continuousOn hΛ hd ha hDp hv).2.2.1
  exact ((continuousOn_const.mul hR.2).mul ((hn.comp hcurve hsec).pow 2)).intervalIntegrable_of_Icc hs01

end CriticalCollapse.Mgi284
