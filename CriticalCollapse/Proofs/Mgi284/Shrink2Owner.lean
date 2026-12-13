module

public import CriticalCollapse.Proofs.Mgi284.ConeRestriction

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2#shrink-2`: after the
original cone and its A,Ã are fixed, choose a later cone satisfying S2.
All MG-H1 and MG-H1-IMP scalar and bulk conclusions persist on that cone with
the same constants, and the source W r* bound holds. -/
theorem mgH2Shrink2 {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ R φd D Ω r φ) (hΛ : Λ < 0)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    {a vp : ℝ}
    (haFirst : IsLeast {u | ∃ v, (u, v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀}} a)
    (hvFirst : IsLeast {v | (a, v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀}} vp)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a)
    {δ : ℝ} (hδ : δ = 1 - Elem.dataMass Λ R φd ρ₀)
    (hS1 : r (u₀, a) ≤ δ ^ 3 / (2000 * (1 + |Λ|)))
    {A At : ℝ} (hA : 0 < A) (hAt : 0 < At)
    (hinit : sSup ((fun y => bondiX D r φ a (uB D r u₀, y) ^ 2) '' Icc 0 (r (u₀, a))) +
        ∫ y in (0 : ℝ)..r (u₀, a), partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r u₀, y) ^ 2 ≤
      A ^ 2 / 1000)
    (hinitw : (∫ y in (0 : ℝ)..r (u₀,a), y ^ (-(1 / 100 : ℝ)) *
      partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r u₀,y) ^ 2) ≤ At ^ 2 / 1000) :
    let ρ : ℝ := 1 / 100
    let U := bondiImage D r a
    let ps := bondiPsi D r φ a
    let X := bondiX D r φ a
    let S := fun t => ∫ y in (0 : ℝ)..r (t,a), partialV U ps (uB D r t,y) ^ 2
    let Sw := fun t => ∫ y in (0 : ℝ)..r (t,a), y ^ (-ρ) * partialV U ps (uB D r t,y) ^ 2
    let F := fun q : ℝ × ℝ => partialV U ps q ^ 2 / q.2 + ps q ^ 2 / q.2 ^ 3
    let Fw := fun q => q.2 ^ (-ρ) * F q
    ∃ u₂ ∈ Ico u₀ a,
      r (u₂,a) ≤ δ ^ 2 * ρ / (2000 * (1 + |Λ|) * (A + At + 1) ^ 2) ∧
      (∀ q ∈ bondiDomain D r u₂ a,
        |q.2 * X q| ≤ (34 / 1000 : ℝ) * A ∧ (34 / 1000 : ℝ) * A ≤ A / 2 ∧ |q.2 * X q| ≤ A / 2) ∧
      IntegrableOn F (bondiDomain D r u₂ a) volume ∧
      sSup (S '' Ico u₂ a) + (∫ q in bondiDomain D r u₂ a, F q) ≤ A ^ 2 / 5 ∧
      (∀ q ∈ bondiDomain D r u₂ a,
        |q.2 ^ (1 - ρ / 2) * X q| ≤ (A + At) / 30 ∧ (A + At) / 30 ≤ A + At) ∧
      IntegrableOn Fw (bondiDomain D r u₂ a) volume ∧
      sSup (Sw '' Ico u₂ a) + (∫ q in bondiDomain D r u₂ a, Fw q) ≤ (A ^ 2 + At ^ 2) / 50 ∧
      (A ^ 2 + At ^ 2) / 50 ≤ A ^ 2 + At ^ 2 ∧
      (|Λ| * (A + At + 1) ^ 2 / (δ * Real.sqrt ρ)) * r (u₂,a) ≤ δ * Real.sqrt ρ / 2000 ∧
      δ * Real.sqrt ρ / 2000 ≤ 1 / 2000 := by
  dsimp only
  let ρ : ℝ := 1 / 100
  let U := bondiImage D r a
  let ps := bondiPsi D r φ a
  let X := bondiX D r φ a
  let S := fun t => ∫ y in (0 : ℝ)..r (t,a), partialV U ps (uB D r t,y) ^ 2
  let Sw := fun t => ∫ y in (0 : ℝ)..r (t,a), y ^ (-ρ) * partialV U ps (uB D r t,y) ^ 2
  let F := fun q : ℝ × ℝ => partialV U ps q ^ 2 / q.2 + ps q ^ 2 / q.2 ^ 3
  let Fw := fun q => q.2 ^ (-ρ) * F q
  have hd := hmax.1
  have hc := Fs224.mgCentreReduction hmax hΛ hρ₀ hm haFirst hvFirst
  have hDp : deltaP a ⊆ D := fun _ hq => (hc.2.2.2.1 hq).1
  have hv : ∀ q ∈ deltaP a, 0 < partialV D r q := fun q hq =>
    ((mgReg_regularRegion hΛ hd hρ₀ hm).2.2 q (hc.2.2.2.1 hq).1 (hc.2.2.2.1 hq).2).1
  have ha2 : a ≤ 2 * ρ₀ := hc.2.2.2.2.1
  have ha : 0 < a := hu.1.trans_lt hu.2
  obtain ⟨u₂,hu₂,hchoice⟩ := mgH2Shrink2_choice hmax hΛ hρ₀ hm haFirst hvFirst hu hδ hA hAt
  have hS2 := hchoice u₂ ⟨le_rfl,hu₂.2⟩
  have h1 := Mgh1o297.mgH1 hmax hΛ hf hρ₀ hm haFirst hvFirst hu hδ hS1 hA hinit
  have hw := mgH1Imp hmax hΛ hf hρ₀ hm haFirst hvFirst hu hδ hS1 hA hAt hinit hinitw
  have hsub : bondiDomain D r u₂ a ⊆ bondiDomain D r u₀ a := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨p,⟨hu₂.1.trans hp.1,hp.2⟩,rfl⟩
  have hrad : ∀ q ∈ bondiDomain D r u₀ a, 0 ≤ q.2 := by
    rintro _ ⟨p,hp,rfl⟩
    exact (hd.2.2.2.2.2.2.1 p (hDp (mem_deltaP_iff.mpr
      ⟨hu.1.trans hp.1,hp.2.1,hp.2.2.1,hp.2.2.2⟩))).1
  have hFn : ∀ q ∈ bondiDomain D r u₀ a, 0 ≤ F q := by
    intro q hq
    have hh := hrad q hq
    dsimp only [F]
    positivity
  have hFwn : ∀ q ∈ bondiDomain D r u₀ a, 0 ≤ Fw q := fun q hq =>
    mul_nonneg (Real.rpow_nonneg (hrad q hq) (-ρ)) (hFn q hq)
  have hSb : BddAbove (S '' Ico u₀ a) := by
    refine ⟨(11 / 10000 : ℝ) * A ^ 2,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact ((Mgh1b296.mgH1Bootstrap_dev hΛ hd hf hρ₀ hm hDp hv ha2 hu hδ hS1 hA hinit).2.1 t ht).1
  have hSwb : BddAbove (Sw '' Ico u₀ a) := by
    refine ⟨At ^ 2 / 1000 + (13 / 10000000 : ℝ) * A ^ 2,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    have hfin := mgH1Imp_finite_energy hΛ hd hf hρ₀ hm hDp hv ha2 hu hδ hS1 hA hAt hinit hinitw ht.1 ht.2
    have hs := (uB_strictMono hd hDp hΛ ha.le).monotoneOn
      ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans ht.1,ht.2.le⟩ ht.1
    have hn : 0 ≤ ∫ s in (uB D r u₀)..(uB D r t),
        ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s (r (u₀,a)), Fw (s,y) := by
      refine intervalIntegral.integral_nonneg hs (fun s hs => ?_)
      obtain ⟨t',ht',rfl⟩ := uB_exists_time hd hΛ hDp hv hu ht.1 ht.2 hs
      rw [generatorRadius_outer' hΛ hd hDp hv hu ht.1 ht.2 ht']
      have hr : 0 ≤ r (t',a) := (hd.2.2.2.2.2.2.1 _
        (slice_mem hDp ⟨hu.1.trans ht'.1,ht'.2.trans_lt ht.2⟩ ⟨(ht'.2.trans_lt ht.2).le,le_rfl⟩)).1
      exact intervalIntegral.integral_nonneg hr (fun y hy => by
        have hy0 : 0 ≤ y := hy.1
        dsimp only [Fw,F]
        positivity)
    change Sw t + _ ≤ _ at hfin
    linarith only [hfin,hn]
  have hr1 := mgH2_energy_restrict hΛ hd hDp hu hu₂ h1.2.1 hFn hSb
  have hrw := mgH2_energy_restrict hΛ hd hDp hu hu₂ hw.2.1 hFwn hSwb
  exact ⟨u₂,hu₂,hS2.1,(fun q hq => h1.1 q (hsub hq)),hr1.1,hr1.2.trans h1.2.2,
    (fun q hq => hw.1 q (hsub hq)),hrw.1,hrw.2.trans hw.2.2.1,hw.2.2.2,hS2.2⟩

end CriticalCollapse.Mgi284
