module

public import CriticalCollapse.Proofs.Mgi284.SharpUnweightedBulk
public import CriticalCollapse.Proofs.Mgi284.SharpSliceSup
public import CriticalCollapse.Proofs.Mgi284.Improved

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-PSIp#sharp-constants`, MASS-GAP L1134: the full-cone
H1 and improved H1 slice families are bounded, and both actual bulk densities
are integrable. The tail estimates are derived from the original source data. -/
theorem mgPsiPrime_global_h1_finite_dev {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a)
    {δ : ℝ} (hδ : δ = 1 - Elem.dataMass Λ R φd ρ₀)
    (hS1 : r (u₀,a) ≤ δ ^ 3 / (2000 * (1 + |Λ|)))
    {A At : ℝ} (hA : 0 < A) (hAt : 0 < At)
    (hinit : sSup ((fun y => bondiX D r φ a (uB D r u₀,y) ^ 2) '' Icc 0 (r (u₀,a))) +
      (∫ y in (0 : ℝ)..r (u₀,a), partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r u₀,y) ^ 2) ≤ A ^ 2 / 1000)
    (hinitw : (∫ y in (0 : ℝ)..r (u₀,a), y ^ (-(1 / 100 : ℝ)) *
      partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r u₀,y) ^ 2) ≤ At ^ 2 / 1000)
    :
    let ρ : ℝ := 1 / 100
    let U := bondiImage D r a
    let ps := bondiPsi D r φ a
    let S := fun t => ∫ y in (0 : ℝ)..r (t,a), partialV U ps (uB D r t,y) ^ 2
    let Sw := fun t => ∫ y in (0 : ℝ)..r (t,a), y ^ (-ρ) * partialV U ps (uB D r t,y) ^ 2
    let F := fun q : ℝ × ℝ => partialV U ps q ^ 2 / q.2 + ps q ^ 2 / q.2 ^ 3
    let Fw := fun q => q.2 ^ (-ρ) * F q
    IntegrableOn F (bondiDomain D r 0 a) volume ∧
      IntegrableOn Fw (bondiDomain D r 0 a) volume ∧
      BddAbove (S '' Ico 0 a) ∧ BddAbove (Sw '' Ico 0 a) := by
  dsimp only
  let ρ : ℝ := 1 / 100
  let U := bondiImage D r a
  let ps := bondiPsi D r φ a
  let S := fun t => ∫ y in (0 : ℝ)..r (t,a), partialV U ps (uB D r t,y) ^ 2
  let Sw := fun t => ∫ y in (0 : ℝ)..r (t,a), y ^ (-ρ) * partialV U ps (uB D r t,y) ^ 2
  let Fw := fun q : ℝ × ℝ => q.2 ^ (-ρ) * (partialV U ps q ^ 2 / q.2 + ps q ^ 2 / q.2 ^ 3)
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hw := mgH1Imp_dev hΛ hd hf hρ₀ hm hDp hv ha2 hu hδ hS1 hA hAt hinit hinitw
  have hfullw := mgPsiPrime_weighted_bulk_global_of_inputs hΛ hd hρ₀ hm hDp hv ha2 hu hw.2.1
  have hfull0 := mgPsiPrime_unweighted_bulk_of_weighted hΛ hd hρ₀ hm ha hDp hv ha2 hfullw
  have hSc : ContinuousOn (fun q => partialV U ps q ^ 2) U := by
    simpa only [neg_zero,Real.rpow_zero,one_mul] using
      mgH1Imp_weightedJet_continuousOn (ρ := 0) hΛ hd ha hDp hv (by norm_num)
  have hSwc := mgH1Imp_weightedJet_continuousOn (ρ := ρ) hΛ hd ha hDp hv (by norm_num [ρ])
  have hboot := Mgh1b296.mgH1Bootstrap_dev hΛ hd hf hρ₀ hm hDp hv ha2 hu hδ hS1 hA hinit
  have hSb := mgPsiPrime_slice_sup_bdd_of_tail hΛ hd hDp hv hu hSc
    (fun t ht => (hboot.2.1 t ht).1)
  have hSwtail : ∀ t ∈ Ico u₀ a, Sw t ≤ At ^ 2 / 1000 + (13 / 10000000 : ℝ) * A ^ 2 := by
    intro t ht
    have hfin := mgH1Imp_finite_energy hΛ hd hf hρ₀ hm hDp hv ha2 hu hδ hS1 hA hAt hinit hinitw ht.1 ht.2
    have hs := (uB_strictMono hd hDp hΛ ha.le).monotoneOn
      ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans ht.1,ht.2.le⟩ ht.1
    have hn : 0 ≤ ∫ s in (uB D r u₀)..(uB D r t),
        ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s (r (u₀,a)), Fw (s,y) := by
      apply intervalIntegral.integral_nonneg hs
      intro s hs
      obtain ⟨t',ht',rfl⟩ := uB_exists_time hd hΛ hDp hv hu ht.1 ht.2 hs
      rw [generatorRadius_outer' hΛ hd hDp hv hu ht.1 ht.2 ht']
      have hr := (hd.2.2.2.2.2.2.1 (t',a) (hDp (mem_deltaP_iff.mpr
        ⟨hu.1.trans ht'.1,(ht'.2.trans_lt ht.2).le,le_rfl,ht'.2.trans_lt ht.2⟩))).1
      exact intervalIntegral.integral_nonneg hr (fun y hy => by
        have hy0 : 0 ≤ y := hy.1
        dsimp only [Fw]; positivity)
    change Sw t + _ ≤ _ at hfin
    linarith only [hfin,hn]
  have hSwb := mgPsiPrime_slice_sup_bdd_of_tail hΛ hd hDp hv hu hSwc hSwtail
  exact ⟨hfull0,hfullw,hSb,hSwb⟩

end CriticalCollapse.Mgi284
