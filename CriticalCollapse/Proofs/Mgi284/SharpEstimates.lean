module

public import CriticalCollapse.Proofs.Mgi284.SharpConsumer
public import CriticalCollapse.Proofs.Mgi284.SharpEnergy
public import CriticalCollapse.Proofs.Mgi284.SharpEnlarge

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-PSIp#sharp-constants`, MASS-GAP L1134: a common choice
of solution-dependent sharp constants gives all global H1/weighted-H1 scalar and
energy estimates and all H2 full-slice estimates. This states the estimates
directly, with the original numerical constants and no additional premise. -/
theorem mgPsiPrime_sharp_estimates {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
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
    let U := bondiImage D r a
    let ps := bondiPsi D r φ a
    let X := bondiX D r φ a
    let w := bondiW D r φ a
    let gb := bondiGamBar D r a
    let S := fun t => ∫ y in (0 : ℝ)..r (t,a), partialV U ps (uB D r t,y) ^ 2
    let Sw := fun t => ∫ y in (0 : ℝ)..r (t,a), y ^ (-(1 / 100 : ℝ)) * partialV U ps (uB D r t,y) ^ 2
    let F := fun q : ℝ × ℝ => partialV U ps q ^ 2 / q.2 + ps q ^ 2 / q.2 ^ 3
    let Fw := fun q => q.2 ^ (-(1 / 100 : ℝ)) * F q
    ∃ Asharp ≥ A, ∃ Atsharp ≥ At, ∃ Esharp > 0, ∃ Ssharp > 0,
      0 < Asharp ∧ 0 < Atsharp ∧
      (∀ q ∈ bondiDomain D r 0 a,
        |q.2 * X q| ≤ (34 / 1000 : ℝ) * Asharp ∧ (34 / 1000 : ℝ) * Asharp ≤ Asharp / 2 ∧
          |q.2 * X q| ≤ Asharp / 2) ∧
      IntegrableOn F (bondiDomain D r 0 a) volume ∧
      sSup (S '' Ico 0 a) + (∫ q in bondiDomain D r 0 a, F q) ≤ Asharp ^ 2 / 5 ∧
      (∀ q ∈ bondiDomain D r 0 a,
        |q.2 ^ (1 - (1 / 100 : ℝ) / 2) * X q| ≤ (Asharp + Atsharp) / 30 ∧
          (Asharp + Atsharp) / 30 ≤ Asharp + Atsharp) ∧
      IntegrableOn Fw (bondiDomain D r 0 a) volume ∧
      sSup (Sw '' Ico 0 a) + (∫ q in bondiDomain D r 0 a, Fw q) ≤ (Asharp ^ 2 + Atsharp ^ 2) / 50 ∧
      (Asharp ^ 2 + Atsharp ^ 2) / 50 ≤ Asharp ^ 2 + Atsharp ^ 2 ∧
      (∀ t ∈ Ico 0 a,
        (∫ y in (0 : ℝ)..r (t,a), y * partialV U w (uB D r t,y) ^ 2) ≤ Esharp ^ 2 ∧
        (∫ y in (0 : ℝ)..r (t,a), (w (uB D r t,y) - gb (uB D r t,y) * X (uB D r t,y)) ^ 2 / y) ≤ Esharp ^ 2 ∧
        (∫ y in (0 : ℝ)..r (t,a), y * partialV U X (uB D r t,y) ^ 2) ≤ Ssharp) ∧
      (∀ q ∈ bondiDomain D r 0 a, 0 < q.2 →
        |X q| ≤ (Asharp + Atsharp) * q.2 ^ (-1 + (1 / 100 : ℝ) / 2)) := by
  dsimp only
  let hd := hmax.1
  have hc := Fs224.mgCentreReduction hmax hΛ hρ₀ hm haFirst hvFirst
  have hDp : deltaP a ⊆ D := fun _ hq => (hc.2.2.2.1 hq).1
  have hv : ∀ q ∈ deltaP a, 0 < partialV D r q := fun q hq =>
    ((mgReg_regularRegion hΛ hd hρ₀ hm).2.2 q (hc.2.2.2.1 hq).1 (hc.2.2.2.1 hq).2).1
  have ha2 : a ≤ 2 * ρ₀ := hc.2.2.2.2.1
  obtain ⟨Ac,hAc,Atc,hAtc,Ec,hEc,Sc,hSc,hAc0,hAtc0,hpt,hoff,hens⟩ :=
    mgPsiPrime_sharp_consumer_constants hmax hΛ hf hρ₀ hm haFirst hvFirst hu hδ hS1 hA hAt hinit hinitw
  have hfinite := mgPsiPrime_global_h1_finite_dev hΛ hd hf hρ₀ hm hDp hv ha2 hu hδ hS1 hA hAt hinit hinitw
  let U := bondiImage D r a
  let ps := bondiPsi D r φ a
  let S := fun t => ∫ y in (0 : ℝ)..r (t,a), partialV U ps (uB D r t,y) ^ 2
  let Sw := fun t => ∫ y in (0 : ℝ)..r (t,a), y ^ (-(1 / 100 : ℝ)) * partialV U ps (uB D r t,y) ^ 2
  let F := fun q : ℝ × ℝ => partialV U ps q ^ 2 / q.2 + ps q ^ 2 / q.2 ^ 3
  let Fw := fun q => q.2 ^ (-(1 / 100 : ℝ)) * F q
  let C := sSup (S '' Ico 0 a) + ∫ q in bondiDomain D r 0 a, F q
  let Cw := sSup (Sw '' Ico 0 a) + ∫ q in bondiDomain D r 0 a, Fw q
  obtain ⟨As,hAs,Ats,hAts,hAs0,hAts0,hlin,hhalf,hw,hwsum,hC,hCw,henergy⟩ :=
    mgPsiPrime_sharp_enlarge (C := C) (Cw := Cw) hAc0 hAtc0
  have hH1 : ∀ q ∈ bondiDomain D r 0 a,
      |q.2 * bondiX D r φ a q| ≤ (34 / 1000 : ℝ) * As ∧ (34 / 1000 : ℝ) * As ≤ As / 2 ∧
        |q.2 * bondiX D r φ a q| ≤ As / 2 := by
    intro q hq
    exact ⟨(hpt q hq).1.trans hlin,hhalf,((hpt q hq).1.trans hlin).trans hhalf⟩
  have hIMP : ∀ q ∈ bondiDomain D r 0 a,
      |q.2 ^ (1 - (1 / 100 : ℝ) / 2) * bondiX D r φ a q| ≤ (As + Ats) / 30 ∧ (As + Ats) / 30 ≤ As + Ats :=
    fun q hq => ⟨(hpt q hq).2.trans hw,hwsum⟩
  refine ⟨As,hAc.trans hAs,Ats,hAtc.trans hAts,Ec,hEc,Sc,hSc,hAs0,hAts0,
    hH1,hfinite.1,hC,hIMP,hfinite.2.1,hCw,henergy,hens,?_⟩
  intro q hq hpos
  exact (hoff q hq hpos).trans
    (mul_le_mul_of_nonneg_right (add_le_add hAs hAts) (Real.rpow_nonneg hpos.le _))

end CriticalCollapse.Mgi284
