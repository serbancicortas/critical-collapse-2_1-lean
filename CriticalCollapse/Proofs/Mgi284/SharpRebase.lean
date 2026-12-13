module

public import CriticalCollapse.Proofs.Mgi284.SharpGenerator

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-PSIp#sharp-constants`, MASS-GAP L1134: rebasing a
fixed-v generator splits its H2 energy into the prefix flux and its energy
based at the later cone. The flux integrals are proved integrable. -/
theorem mgPsiPrime_energy_rebase {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ u₀ u₂ t v : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    (hu : u₀ ∈ Ico 0 a) (hu₂ : u₂ ∈ Ico 0 a) (h02 : u₀ ≤ u₂)
    (ht : t ∈ Ico u₂ a) (htv : t ≤ v) (hva : v ≤ a) (h2v : u₂ < v) :
    let U := bondiImage D r a
    let w := bondiW D r φ a
    let gb := bondiGamBar D r a
    let rad0 := fun s label => generatorRadius hd hDp hv hu s label
    let rad2 := fun s label => generatorRadius hd hDp hv hu₂ s label
    mgH2TruncationEnergy U w gb (uB D r u₀) rad0 (uB D r t) (r (u₀,v)) =
      (∫ s in (uB D r u₀)..(uB D r u₂),
        2 * rad0 s (r (u₀,v)) * nullDerivative U gb w (s,rad0 s (r (u₀,v))) ^ 2) +
      mgH2TruncationEnergy U w gb (uB D r u₂) rad2 (uB D r t) (r (u₂,v)) := by
  dsimp only
  let U := bondiImage D r a
  let w := bondiW D r φ a
  let gb := bondiGamBar D r a
  let f0 := fun s => 2 * generatorRadius hd hDp hv hu s (r (u₀,v)) *
    nullDerivative U gb w (s,generatorRadius hd hDp hv hu s (r (u₀,v))) ^ 2
  let f2 := fun s => 2 * generatorRadius hd hDp hv hu₂ s (r (u₂,v)) *
    nullDerivative U gb w (s,generatorRadius hd hDp hv hu₂ s (r (u₂,v))) ^ 2
  let s0 := uB D r u₀
  let s2 := uB D r u₂
  let st := uB D r t
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hmono := uB_strictMono hd hDp hΛ ha.le
  have ht0 : t ∈ Ico u₀ a := ⟨h02.trans ht.1,ht.2⟩
  have hvI : v ∈ Icc u₀ a := ⟨h02.trans h2v.le,hva⟩
  have hz : r (u₀,u₀) = 0 := (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨le_rfl,hu.2.le⟩)).2.mpr rfl
  have hr0 : r (u₀,v) ∈ Ioc 0 (r (u₀,a)) := by
    refine ⟨?_,(radius_slice_strictMono hd hDp hv hu).monotoneOn hvI ⟨hu.2.le,le_rfl⟩ hva⟩
    simpa only [hz] using radius_slice_strictMono hd hDp hv hu ⟨le_rfl,hu.2.le⟩ hvI (h02.trans_lt h2v)
  have h0tv : t ≤ generatorV hd hDp hv hu (r (u₀,v)) ⟨hr0.1.le,hr0.2⟩ := by
    rw [generatorV_radius hd hDp hv hu hvI ⟨hr0.1.le,hr0.2⟩]; exact htv
  have hi : IntervalIntegrable f0 volume s0 st :=
    mgPsiPrime_generator_flux_integrable hΛ hd hρ₀ hm hDp hv ha2 hu hr0 ht0.1 ht.2 h0tv
  have hs02 : s0 ≤ s2 := hmono.monotoneOn ⟨hu.1,hu.2.le⟩ ⟨hu₂.1,hu₂.2.le⟩ h02
  have hs2t : s2 ≤ st := hmono.monotoneOn ⟨hu₂.1,hu₂.2.le⟩ ⟨hu₂.1.trans ht.1,ht.2.le⟩ ht.1
  have hs0t : s0 ≤ st := hs02.trans hs2t
  have hi02 : IntervalIntegrable f0 volume s0 s2 := hi.mono_set (by
    rw [uIcc_of_le hs02,uIcc_of_le hs0t]; exact Icc_subset_Icc le_rfl hs2t)
  have hi2t : IntervalIntegrable f0 volume s2 st := hi.mono_set (by
    rw [uIcc_of_le hs2t,uIcc_of_le hs0t]; exact Icc_subset_Icc hs02 le_rfl)
  have hlate : (∫ s in s2..st, f0 s) = ∫ s in s2..st, f2 s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hs2t] at hs
    obtain ⟨t',ht',rfl⟩ := uB_exists_time hd hΛ hDp hv hu₂ ht.1 ht.2 hs
    have hrold := mgPsiPrime_generator_fixedV hΛ hd hDp hv hu
      (show t' ∈ Ico u₀ a from ⟨h02.trans ht'.1,ht'.2.trans_lt ht.2⟩) (ht'.2.trans htv) hva
    have hrnew := mgPsiPrime_generator_fixedV hΛ hd hDp hv hu₂
      (show t' ∈ Ico u₂ a from ⟨ht'.1,ht'.2.trans_lt ht.2⟩) (ht'.2.trans htv) hva
    dsimp only [f0,f2]
    rw [hrold,hrnew]
  have hfinal0 := mgPsiPrime_generator_fixedV hΛ hd hDp hv hu ht0 htv hva
  have hfinal2 := mgPsiPrime_generator_fixedV hΛ hd hDp hv hu₂ ht htv hva
  dsimp only [mgH2TruncationEnergy]
  rw [hfinal0,hfinal2]
  change _ + (∫ s in s0..st, f0 s) = (∫ s in s0..s2, f0 s) + (_ + ∫ s in s2..st, f2 s)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi02 hi2t,hlate]
  ring

end CriticalCollapse.Mgi284
