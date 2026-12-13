module

public import CriticalCollapse.Proofs.Mgi284.SharpEstimates
public import CriticalCollapse.Proofs.Mgi284.SharpFluxOwner4

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-PSIp#sharp-constants`, MASS-GAP L1134: choose one set
of global sharp constants on the whole cone, preserving every H1/IMP estimate,
all H2 slice bounds, and boundedness and control of the actual combined H2 energy
based at time zero. Constants depend on the solution and are fixed before u. -/
theorem mgPsiPrimeSharpConstants_complete {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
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
    let U := bondiImage D r a
    let ps := bondiPsi D r φ a
    let X := bondiX D r φ a
    let w := bondiW D r φ a
    let gb := bondiGamBar D r a
    let S := fun t => ∫ y in (0 : ℝ)..r (t,a), partialV U ps (uB D r t,y) ^ 2
    let Sw := fun t => ∫ y in (0 : ℝ)..r (t,a), y ^ (-(1 / 100 : ℝ)) * partialV U ps (uB D r t,y) ^ 2
    let F := fun q : ℝ × ℝ => partialV U ps q ^ 2 / q.2 + ps q ^ 2 / q.2 ^ 3
    let Fw := fun q => q.2 ^ (-(1 / 100 : ℝ)) * F q
    let H := fun t => ∫ y in (0 : ℝ)..r (t,a), (w (uB D r t,y) - gb (uB D r t,y) * X (uB D r t,y)) ^ 2 / y
    let S2 := fun t => ∫ y in (0 : ℝ)..r (t,a), y * partialV U X (uB D r t,y) ^ 2
    let rad := fun s label => generatorRadius hd hDp hv hzero s label
    let K := ⋃ t ∈ Ico 0 a, mgH2TruncationFamily (uB D r 0) (uB D r t) (r (0,a)) (generatorEndTime D r 0 a)
    let Eglobal := mgH2SupEnergySq U w gb (uB D r 0) rad K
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
      BddAbove ((fun p : ℝ × ℝ => mgH2TruncationEnergy U w gb (uB D r 0) rad p.1 p.2) '' K) ∧
      Eglobal ≤ Esharp ^ 2 ∧ sSup (H '' Ico 0 a) ≤ Esharp ^ 2 ∧ sSup (S2 '' Ico 0 a) ≤ Ssharp ∧
      (∀ q ∈ bondiDomain D r 0 a, 0 < q.2 →
        |X q| ≤ (Asharp + Atsharp) * q.2 ^ (-1 + (1 / 100 : ℝ) / 2)) := by
  dsimp only
  let hd := hmax.1
  have hc := Fs224.mgCentreReduction hmax hΛ hρ₀ hm haFirst hvFirst
  have hDp : deltaP a ⊆ D := fun _ hq => (hc.2.2.2.1 hq).1
  have hv : ∀ q ∈ deltaP a, 0 < partialV D r q := fun q hq =>
    ((mgReg_regularRegion hΛ hd hρ₀ hm).2.2 q (hc.2.2.2.1 hq).1 (hc.2.2.2.1 hq).2).1
  have hzero : (0 : ℝ) ∈ Ico 0 a := ⟨le_rfl,hu.1.trans_lt hu.2⟩
  let U := bondiImage D r a
  let w := bondiW D r φ a
  let X := bondiX D r φ a
  let gb := bondiGamBar D r a
  let rad := fun s label => generatorRadius hd hDp hv hzero s label
  let K := ⋃ t ∈ Ico 0 a, mgH2TruncationFamily (uB D r 0) (uB D r t) (r (0,a)) (generatorEndTime D r 0 a)
  let Eglobal := mgH2SupEnergySq U w gb (uB D r 0) rad K
  obtain ⟨As,hAs,Ats,hAts,Ec,hEc,Sc,hSc,hAs0,hAts0,hH1,hi0,hC,hIMP,hiw,hCw,henergy,hens,hoff⟩ :=
    mgPsiPrime_sharp_estimates hmax hΛ hf hρ₀ hm haFirst hvFirst hu hδ hS1 hA hAt hinit hinitw
  have hbdd := mgPsiPrime_global_h2_finite4 hmax hΛ hf hρ₀ hm haFirst hvFirst hu hδ hS1 hA hAt hinit hinitw
  obtain ⟨M,hM⟩ := hbdd
  have hsup : Eglobal ≤ max 0 M := Real.sSup_le (fun _ hx => (hM hx).trans (le_max_right 0 M)) (le_max_left 0 M)
  let Ef := Real.sqrt (max 0 M) + 1
  let Es := max Ec Ef
  have hEf : 0 < Ef := by dsimp only [Ef]; linarith only [Real.sqrt_nonneg (max 0 M)]
  have hEs : 0 < Es := hEc.trans_le (le_max_left _ _)
  have hEcSq : Ec ^ 2 ≤ Es ^ 2 := pow_le_pow_left₀ hEc.le (le_max_left _ _) 2
  have hEfSq : Ef ^ 2 ≤ Es ^ 2 := pow_le_pow_left₀ hEf.le (le_max_right _ _) 2
  have hMsq : max 0 M ≤ Ef ^ 2 := by
    have hh := Real.sq_sqrt (le_max_left 0 M)
    have hn := Real.sqrt_nonneg (max 0 M)
    dsimp only [Ef]; nlinarith only [hh,hn]
  have hEg : Eglobal ≤ Es ^ 2 := hsup.trans (hMsq.trans hEfSq)
  have hnew : ∀ t ∈ Ico 0 a,
      (∫ y in (0 : ℝ)..r (t,a), y * partialV U w (uB D r t,y) ^ 2) ≤ Es ^ 2 ∧
      (∫ y in (0 : ℝ)..r (t,a), (w (uB D r t,y) - gb (uB D r t,y) * X (uB D r t,y)) ^ 2 / y) ≤ Es ^ 2 ∧
      (∫ y in (0 : ℝ)..r (t,a), y * partialV U X (uB D r t,y) ^ 2) ≤ Sc :=
    fun t ht => ⟨(hens t ht).1.trans hEcSq,(hens t ht).2.1.trans hEcSq,(hens t ht).2.2⟩
  have hHsup : sSup ((fun t => ∫ y in (0 : ℝ)..r (t,a),
      (w (uB D r t,y) - gb (uB D r t,y) * X (uB D r t,y)) ^ 2 / y) '' Ico 0 a) ≤ Es ^ 2 :=
    Real.sSup_le (by rintro _ ⟨t,ht,rfl⟩; exact (hnew t ht).2.1) (sq_nonneg Es)
  have hSsup : sSup ((fun t => ∫ y in (0 : ℝ)..r (t,a), y * partialV U X (uB D r t,y) ^ 2) '' Ico 0 a) ≤ Sc :=
    Real.sSup_le (by rintro _ ⟨t,ht,rfl⟩; exact (hnew t ht).2.2) hSc.le
  exact ⟨As,hAs,Ats,hAts,Es,hEs,Sc,hSc,hAs0,hAts0,hH1,hi0,hC,hIMP,hiw,hCw,henergy,
    hnew,⟨M,hM⟩,hEg,hHsup,hSsup,hoff⟩

end CriticalCollapse.Mgi284
