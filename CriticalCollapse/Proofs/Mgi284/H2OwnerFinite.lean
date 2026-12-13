module

public import CriticalCollapse.Proofs.Mgi284.H2Global
public import CriticalCollapse.Proofs.Mgi284.H2FullEnergy
public import CriticalCollapse.Proofs.Mgi284.Shrink2Owner

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2`, MASS-GAP L463–530: with A,Ã fixed on the original
S1 cone, choose the S2 cone and prove H2a, H2b, H2c for its actual global
slice-plus-flux energy. The global energy image is explicitly bounded, and no error, coefficient,
finiteness or energy bound is assumed. -/
theorem mgH2_finite {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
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
    ∃ (u₂ : ℝ) (hu₂ : u₂ ∈ Ico u₀ a),
      r (u₂,a) ≤ δ ^ 2 * (1 / 100 : ℝ) / (2000 * (1 + |Λ|) * (A + At + 1) ^ 2) ∧
      let hu₂0 : u₂ ∈ Ico 0 a := ⟨hu.1.trans hu₂.1,hu₂.2⟩
      let U := bondiImage D r a
      let w := bondiW D r φ a
      let X := bondiX D r φ a
      let gb := bondiGamBar D r a
      let s0 := uB D r u₂
      let rad := fun s label => generatorRadius hd hDp hv hu₂0 s label
      let K := ⋃ t ∈ Ico u₂ a, mgH2TruncationFamily s0 (uB D r t)
        (r (u₂,a)) (generatorEndTime D r u₂ a)
      let E2 := mgH2SupEnergySq U w gb s0 rad K
      let I0 := ∫ y in (0 : ℝ)..r (u₂,a), y * partialV U w (s0,y) ^ 2
      let H := fun t => ∫ y in (0 : ℝ)..r (t,a), (w (uB D r t,y) - gb (uB D r t,y) * X (uB D r t,y)) ^ 2 / y
      let S2 := fun t => ∫ y in (0 : ℝ)..r (t,a), y * partialV U X (uB D r t,y) ^ 2
      BddAbove ((fun p : ℝ × ℝ => mgH2TruncationEnergy U w gb s0 rad p.1 p.2) '' K) ∧
      E2 ≤ (10001 / 10000 : ℝ) * I0 ∧
        sSup (H '' Ico u₂ a) ≤ E2 ∧ sSup (S2 '' Ico u₂ a) ≤ 10 * I0 + 1 := by
  dsimp only
  let hd := hmax.1
  have hc := Fs224.mgCentreReduction hmax hΛ hρ₀ hm haFirst hvFirst
  have hDp : deltaP a ⊆ D := fun _ hq => (hc.2.2.2.1 hq).1
  have hv : ∀ q ∈ deltaP a, 0 < partialV D r q := fun q hq =>
    ((mgReg_regularRegion hΛ hd hρ₀ hm).2.2 q (hc.2.2.2.1 hq).1 (hc.2.2.2.1 hq).2).1
  have ha2 : a ≤ 2 * ρ₀ := hc.2.2.2.2.1
  obtain ⟨u₂,hu₂,hS2,_hpt,_hi,_he,himp,hibulk,hebulk,_hnum,hWr,hδsqrt⟩ :=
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
  refine ⟨u₂,hu₂,hS2,?_⟩
  exact ⟨(mgH2_full_energy_of_inputs hΛ hd hf hρ₀ hm hDp hv ha2 hu₂0 hA hAt
      himp hibulk hebulk hS1₂ hS2small).1,
    mgH2_global_of_inputs hΛ hd hf hρ₀ hm hDp hv ha2 hu₂0 hA hAt himp hibulk hebulk hS1₂ hS2small⟩

end CriticalCollapse.Mgi284
