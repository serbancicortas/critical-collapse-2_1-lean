module

public import CriticalCollapse.Proofs.Mgi284.SharpFlux4
public import CriticalCollapse.Proofs.Mgi284.H2FullEnergy
public import CriticalCollapse.Proofs.Mgi284.Shrink2Owner

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-PSIp#sharp-constants`, MASS-GAP L1134: the complete
global H2 energy image, including generator flux based at time zero, is bounded.
The tail energy bound and compact-prefix finiteness are both derived. -/
theorem mgPsiPrime_global_h2_finite4 {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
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
    let hd := hmax.1
    let hc := Fs224.mgCentreReduction hmax hΛ hρ₀ hm haFirst hvFirst
    let hDp : deltaP a ⊆ D := fun _ hq => (hc.2.2.2.1 hq).1
    let hv : ∀ q ∈ deltaP a, 0 < partialV D r q := fun q hq =>
      ((mgReg_regularRegion hΛ hd hρ₀ hm).2.2 q (hc.2.2.2.1 hq).1 (hc.2.2.2.1 hq).2).1
    let hzero : (0 : ℝ) ∈ Ico 0 a := ⟨le_rfl,hu.1.trans_lt hu.2⟩
    BddAbove ((fun p : ℝ × ℝ => mgH2TruncationEnergy (bondiImage D r a)
      (bondiW D r φ a) (bondiGamBar D r a) (uB D r 0)
      (fun s label => generatorRadius hd hDp hv hzero s label) p.1 p.2) ''
      (⋃ t ∈ Ico 0 a, mgH2TruncationFamily (uB D r 0) (uB D r t)
        (r (0,a)) (generatorEndTime D r 0 a))) := by
  let hd := hmax.1
  have hc := Fs224.mgCentreReduction hmax hΛ hρ₀ hm haFirst hvFirst
  have hDp : deltaP a ⊆ D := fun _ hq => (hc.2.2.2.1 hq).1
  have hv : ∀ q ∈ deltaP a, 0 < partialV D r q := fun q hq =>
    ((mgReg_regularRegion hΛ hd hρ₀ hm).2.2 q (hc.2.2.2.1 hq).1 (hc.2.2.2.1 hq).2).1
  have ha2 : a ≤ 2 * ρ₀ := hc.2.2.2.2.1
  obtain ⟨u₂,hu₂,_hS2,_hpt,_hi,_he,himp,hibulk,hebulk,_hnum,hWr,hδsqrt⟩ :=
    mgH2Shrink2 hmax hΛ hf hρ₀ hm haFirst hvFirst hu hδ hS1 hA hAt hinit hinitw
  have hu₂0 : u₂ ∈ Ico 0 a := ⟨hu.1.trans hu₂.1,hu₂.2⟩
  have hrad := radius_decreasing hd hΛ hDp hv hu hρ₀ hm ha2 hu₂ hu₂.2.le le_rfl
  have hS1₂ : r (u₂,a) ≤ (1 - Elem.dataMass Λ R φd ρ₀) ^ 3 / (2000 * (1 + |Λ|)) := by
    rw [← hδ]; exact hrad.trans hS1
  have hS2small : (|Λ| / (1 - Elem.dataMass Λ R φd ρ₀) * (A + At + 1) ^ 2 /
      Real.sqrt (1 / 100 : ℝ)) * r (u₂,a) ≤ 1 / 2000 := by
    have hh := hWr.trans hδsqrt
    rw [hδ] at hh
    (convert hh using 1; simp only [div_eq_mul_inv,mul_inv_rev]; ring)
  have htail := (mgH2_full_energy_of_inputs hΛ hd hf hρ₀ hm hDp hv ha2 hu₂0 hA hAt
    himp hibulk hebulk hS1₂ hS2small).1
  exact mgPsiPrime_h2_family_rebase_bdd4 hΛ hd hρ₀ hm hDp hv ha2
    (show (0 : ℝ) ∈ Ico 0 a from ⟨le_rfl,hu.1.trans_lt hu.2⟩) hu₂0 hu₂0.1 htail

end CriticalCollapse.Mgi284
