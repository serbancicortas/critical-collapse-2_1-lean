module

public import CriticalCollapse.Proofs.Mgi284.ConeRestriction

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2#shrink-2`, MASS-GAP L469: for every later cone,
the full MG-H1-IMP conclusions persist with the original fixed A,Ã. -/
theorem mgH2_imp_inherited_dev {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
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
    {u₂ : ℝ} (hu₂ : u₂ ∈ Ico u₀ a)
    :
    let ρ : ℝ := 1 / 100
    let U := bondiImage D r a
    let ps := bondiPsi D r φ a
    let X := bondiX D r φ a
    let S := fun t => ∫ y in (0 : ℝ)..r (t,a), y ^ (-ρ) * partialV U ps (uB D r t,y) ^ 2
    let F := fun q : ℝ × ℝ => q.2 ^ (-ρ) * (partialV U ps q ^ 2 / q.2 + ps q ^ 2 / q.2 ^ 3)
    (∀ q ∈ bondiDomain D r u₂ a,
      |q.2 ^ (1 - ρ / 2) * X q| ≤ (A + At) / 30 ∧ (A + At) / 30 ≤ A + At) ∧
    IntegrableOn F (bondiDomain D r u₂ a) volume ∧
    sSup (S '' Ico u₂ a) + (∫ q in bondiDomain D r u₂ a, F q) ≤ (A ^ 2 + At ^ 2) / 50 ∧
    (A ^ 2 + At ^ 2) / 50 ≤ A ^ 2 + At ^ 2 := by
  dsimp only
  let ρ : ℝ := 1 / 100
  let U := bondiImage D r a
  let ps := bondiPsi D r φ a
  let S := fun t => ∫ y in (0 : ℝ)..r (t,a), y ^ (-ρ) * partialV U ps (uB D r t,y) ^ 2
  let F := fun q : ℝ × ℝ => q.2 ^ (-ρ) * (partialV U ps q ^ 2 / q.2 + ps q ^ 2 / q.2 ^ 3)
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hw := mgH1Imp_dev hΛ hd hf hρ₀ hm hDp hv ha2 hu hδ hS1 hA hAt hinit hinitw
  have hsub : bondiDomain D r u₂ a ⊆ bondiDomain D r u₀ a := by
    rintro _ ⟨p,hp,rfl⟩; exact ⟨p,⟨hu₂.1.trans hp.1,hp.2⟩,rfl⟩
  have hFnn : ∀ q ∈ bondiDomain D r u₀ a, 0 ≤ F q := by
    rintro _ ⟨p,hp,rfl⟩
    have hr := (hd.2.2.2.2.2.2.1 p (hDp (mem_deltaP_iff.mpr
      ⟨hu.1.trans hp.1,hp.2.1,hp.2.2.1,hp.2.2.2⟩))).1
    dsimp only [F]; positivity
  have hSb : BddAbove (S '' Ico u₀ a) := by
    refine ⟨At ^ 2 / 1000 + (13 / 10000000 : ℝ) * A ^ 2,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    have hfin := mgH1Imp_finite_energy hΛ hd hf hρ₀ hm hDp hv ha2 hu hδ hS1 hA hAt hinit hinitw ht.1 ht.2
    have hs := (uB_strictMono hd hDp hΛ ha.le).monotoneOn
      ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans ht.1,ht.2.le⟩ ht.1
    have hn : 0 ≤ ∫ s in (uB D r u₀)..(uB D r t),
        ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s (r (u₀,a)), F (s,y) := by
      apply intervalIntegral.integral_nonneg hs
      intro s hs
      obtain ⟨t',ht',rfl⟩ := uB_exists_time hd hΛ hDp hv hu ht.1 ht.2 hs
      rw [generatorRadius_outer' hΛ hd hDp hv hu ht.1 ht.2 ht']
      have hr := (hd.2.2.2.2.2.2.1 (t',a) (hDp (mem_deltaP_iff.mpr
        ⟨hu.1.trans ht'.1,(ht'.2.trans_lt ht.2).le,le_rfl,ht'.2.trans_lt ht.2⟩))).1
      exact intervalIntegral.integral_nonneg hr (fun y hy => by
        have hy0 : 0 ≤ y := hy.1
        dsimp only [F]; positivity)
    change S t + _ ≤ _ at hfin
    linarith only [hfin,hn]
  have hrw := mgH2_energy_restrict hΛ hd hDp hu hu₂ hw.2.1 hFnn hSb
  exact ⟨(fun q hq => hw.1 q (hsub hq)),hrw.1,hrw.2.trans hw.2.2.1,hw.2.2.2⟩

end CriticalCollapse.Mgi284
