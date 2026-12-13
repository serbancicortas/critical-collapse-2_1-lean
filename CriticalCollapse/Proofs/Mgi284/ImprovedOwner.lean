module

public import CriticalCollapse.Proofs.Mgi284.Improved

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H1-IMP` (WCC2 Proposition 3.2):
the improved scalar and weighted energy estimates in the maximal-development
first-singularity setting, with A and Ã fixed at the original initial cone.
The conclusion is stated directly in source order. -/
theorem mgH1Imp {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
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
    let S := fun t => ∫ y in (0 : ℝ)..r (t,a), y ^ (-ρ) * partialV U ps (uB D r t,y) ^ 2
    let F := fun q : ℝ × ℝ => q.2 ^ (-ρ) * (partialV U ps q ^ 2 / q.2 + ps q ^ 2 / q.2 ^ 3)
    (∀ q ∈ bondiDomain D r u₀ a,
      |q.2 ^ (1 - ρ / 2) * X q| ≤ (A + At) / 30 ∧ (A + At) / 30 ≤ A + At) ∧
    IntegrableOn F (bondiDomain D r u₀ a) volume ∧
    sSup (S '' Ico u₀ a) + (∫ q in bondiDomain D r u₀ a, F q) ≤ (A ^ 2 + At ^ 2) / 50 ∧
    (A ^ 2 + At ^ 2) / 50 ≤ A ^ 2 + At ^ 2 := by
  have hd := hmax.1
  have hcentre := Fs224.mgCentreReduction hmax hΛ hρ₀ hm haFirst hvFirst
  have hDp : deltaP a ⊆ D := fun _ hq => (hcentre.2.2.2.1 hq).1
  have hv : ∀ q ∈ deltaP a, 0 < partialV D r q := fun q hq =>
    ((mgReg_regularRegion hΛ hd hρ₀ hm).2.2 q
      (hcentre.2.2.2.1 hq).1 (hcentre.2.2.2.1 hq).2).1
  exact mgH1Imp_dev hΛ hd hf hρ₀ hm hDp hv hcentre.2.2.2.2.1 hu hδ hS1 hA hAt hinit hinitw

end CriticalCollapse.Mgi284
