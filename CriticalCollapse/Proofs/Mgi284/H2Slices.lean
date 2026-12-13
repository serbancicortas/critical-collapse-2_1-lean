module

public import CriticalCollapse.Proofs.Mgi284.H2EnergyAbsorbed

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2`, MASS-GAP L523–525: the full radial slice energy
is uniformly bounded by 1.0001 I0, with every truncation inequality discharged.
This explicit slice export also supplies MG-PSIp's sharp-constants consumer. -/
theorem mgH2_slice_bound_of_inputs {k : ℕ} {Λ R A At : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) (hA : 0 < A) (hAt : 0 < At)
    (himp : ∀ q ∈ bondiDomain D r u₀ a,
      |q.2 ^ (1 - (1 / 100 : ℝ) / 2) * bondiX D r φ a q| ≤ (A + At) / 30 ∧
        (A + At) / 30 ≤ A + At)
    (hibulk : IntegrableOn (fun q : ℝ × ℝ => q.2 ^ (-(1 / 100 : ℝ)) *
      (partialV (bondiImage D r a) (bondiPsi D r φ a) q ^ 2 / q.2 +
        bondiPsi D r φ a q ^ 2 / q.2 ^ 3)) (bondiDomain D r u₀ a) volume)
    (hebulk : sSup ((fun t => ∫ y in (0 : ℝ)..r (t,a), y ^ (-(1 / 100 : ℝ)) *
      partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r t,y) ^ 2) '' Ico u₀ a) +
      (∫ q in bondiDomain D r u₀ a, q.2 ^ (-(1 / 100 : ℝ)) *
        (partialV (bondiImage D r a) (bondiPsi D r φ a) q ^ 2 / q.2 +
          bondiPsi D r φ a q ^ 2 / q.2 ^ 3)) ≤ (A ^ 2 + At ^ 2) / 50)
    (hS1 : r (u₀,a) ≤ (1 - Elem.dataMass Λ R φd ρ₀) ^ 3 / (2000 * (1 + |Λ|)))
    (hS2 : (|Λ| / (1 - Elem.dataMass Λ R φd ρ₀) * (A + At + 1) ^ 2 /
      Real.sqrt (1 / 100 : ℝ)) * r (u₀,a) ≤ 1 / 2000)
 :
    let U := bondiImage D r a
    let w := bondiW D r φ a
    let I0 := ∫ y in (0 : ℝ)..r (u₀,a), y * partialV U w (uB D r u₀,y) ^ 2
    ∀ t ∈ Ico u₀ a,
      (∫ y in (0 : ℝ)..r (t,a), y * partialV U w (uB D r t,y) ^ 2) ≤
        (10001 / 10000 : ℝ) * I0 := by
  dsimp only
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hm' := uB_strictMono hd hDp hΛ ha.le
  have hrs : 0 < r (u₀,a) := by
    have hz : r (u₀,u₀) = 0 := (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨le_rfl,hu.2.le⟩)).2.mpr rfl
    simpa only [hz] using (radius_slice_strictMono hd hDp hv hu ⟨le_rfl,hu.2.le⟩ ⟨hu.2.le,le_rfl⟩ hu.2)
  have hrstar : r (u₀,a) ∈ Ioc 0 (r (u₀,a)) := ⟨hrs,le_rfl⟩
  intro t ht
  have htv : t ≤ generatorV hd hDp hv hu (r (u₀,a)) ⟨hrstar.1.le,hrstar.2⟩ := by
    rw [generatorV_outer hd hDp hv hu]; exact ht.2.le
  have hab := mgH2_energy_absorbed_of_inputs hΛ hd hf hρ₀ hm hDp hv ha2 hu hA hAt
    himp hibulk hebulk hS1 hS2 hrstar ht.1 ht.2 htv
  have hsl := mgH2_slice_le_supEnergy_model hΛ hd hρ₀ hm hDp hv ha2 hu hrstar ht.1 ht.2 htv
  have hs := hm'.monotoneOn ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans ht.1,ht.2.le⟩ ht.1
  have hr : 0 ≤ r (t,a) := (hd.2.2.2.2.2.2.1 _ (slice_mem hDp
    ⟨hu.1.trans ht.1,ht.2⟩ ⟨ht.2.le,le_rfl⟩)).1
  have hbound := hsl.2 (uB D r t) ⟨hs,le_rfl⟩ (r (t,a))
    ⟨hr,(generatorRadius_outer' hΛ hd hDp hv hu ht.1 ht.2 ⟨ht.1,le_rfl⟩).ge⟩
  exact hbound.trans (hab.1.trans hab.2)

end CriticalCollapse.Mgi284
