module

public import CriticalCollapse.Proofs.MgEndA.H2SharpComplete
public import CriticalCollapse.Proofs.Mgi284.H2EnergyCarrier
public import CriticalCollapse.Proofs.Mgi284.H2SliceEnergy
public import CriticalCollapse.Proofs.Mgh1290.HardyIbp

@[expose] public section
namespace CriticalCollapse.MgEndA
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290 Mgi284

/-- Graph node MG-H2#h2bc: finite
actual H2a on the full subtruncation family gives H2b and both H2c
bounds, with eta <= 1/1000 under inherited S1. Both slice images are
explicitly bounded, with pointwise bounds for every source slice (landing audit fix). Hardy, the scalar
identity, and the geometric weighted bound are proved internally. -/
theorem mgH2_h2bc_complete {k : ℕ} {Λ R δ : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2*ρ₀)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) (hδ : δ = 1 - Elem.dataMass Λ R φd ρ₀)
    (hS1 : r (u₀,a) ≤ δ^3 / (2000*(1+|Λ|)))
    (H2a :
      let U := bondiImage D r a
      let w := bondiW D r φ a
      let gb := bondiGamBar D r a
      let s0 := uB D r u₀
      let rad := fun s label => generatorRadius hd hDp hv hu s label
      let K := ⋃ t ∈ Ico u₀ a, mgH2TruncationFamily s0 (uB D r t)
        (r (u₀,a)) (generatorEndTime D r u₀ a)
      let E2 := mgH2SupEnergySq U w gb s0 rad K
      let I0 := ∫ y in (0 : ℝ)..r (u₀,a), y * partialV U w (s0,y)^2
      BddAbove ((fun p : ℝ × ℝ => mgH2TruncationEnergy U w gb s0 rad p.1 p.2) '' K) ∧
      E2 ≤ (10001/10000 : ℝ)*I0) :
    let U := bondiImage D r a
    let w := bondiW D r φ a
    let X := bondiX D r φ a
    let gb := bondiGamBar D r a
    let s0 := uB D r u₀
    let rad := fun s label => generatorRadius hd hDp hv hu s label
    let K := ⋃ t ∈ Ico u₀ a, mgH2TruncationFamily s0 (uB D r t)
      (r (u₀,a)) (generatorEndTime D r u₀ a)
    let E2 := mgH2SupEnergySq U w gb s0 rad K
    let I0 := ∫ y in (0 : ℝ)..r (u₀,a), y * partialV U w (s0,y)^2
    let H := fun t => ∫ y in (0 : ℝ)..r (t,a),
      (w (uB D r t,y) - gb (uB D r t,y)*X (uB D r t,y))^2/y
    let S2 := fun t => ∫ y in (0 : ℝ)..r (t,a), y * partialV U X (uB D r t,y)^2
    let eta := 2*|Λ| * r (u₀,a)/δ^(3/2 : ℝ)
    BddAbove (H '' Ico u₀ a) ∧ sSup (H '' Ico u₀ a) ≤ E2 ∧
      BddAbove (S2 '' Ico u₀ a) ∧ sSup (S2 '' Ico u₀ a) ≤ (3*Real.sqrt E2+eta)^2 ∧
      (∀ t ∈ Ico u₀ a, H t ≤ E2 ∧ S2 t ≤ (3*Real.sqrt E2+eta)^2) ∧
      (3*Real.sqrt E2+eta)^2 ≤ 10*I0+1 ∧ eta ≤ 1/1000 ∧
      (∀ t ∈ Ico u₀ a,
        (∫ y in (0 : ℝ)..r (t,a), y * partialV U w (uB D r t,y)^2) ≤ E2) := by
  dsimp only
  let U := bondiImage D r a
  let w := bondiW D r φ a
  let gb := bondiGamBar D r a
  let s0 := uB D r u₀
  let rs := r (u₀,a)
  let rad := fun s label => generatorRadius hd hDp hv hu s label
  let K := ⋃ t ∈ Ico u₀ a, mgH2TruncationFamily s0 (uB D r t)
    rs (generatorEndTime D r u₀ a)
  let E2 := mgH2SupEnergySq U w gb s0 rad K
  let I0 := ∫ y in (0 : ℝ)..rs, y * partialV U w (s0,y) ^ 2
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hm' := uB_strictMono hd hDp hΛ ha.le
  have hrs : 0 < rs := by
    have hz : r (u₀,u₀) = 0 := (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨le_rfl,hu.2.le⟩)).2.mpr rfl
    simpa only [hz] using (radius_slice_strictMono hd hDp hv hu ⟨le_rfl,hu.2.le⟩ ⟨hu.2.le,le_rfl⟩ hu.2)
  have hrstar : rs ∈ Ioc 0 (r (u₀,a)) := ⟨hrs,le_rfl⟩
  have hout : ∀ t ∈ Ico u₀ a, t ≤ generatorV hd hDp hv hu rs ⟨hrstar.1.le,hrstar.2⟩ := by
    intro t ht; rw [generatorV_outer hd hDp hv hu]; exact ht.2.le
  have hbdd := H2a.1
  have hend : generatorEndTime D r u₀ a rs = uB D r a := by
    dsimp only [generatorEndTime]
    rw [← generatorV_eq_sliceInverse hd hDp hv hu ⟨hrstar.1.le,hrstar.2⟩,
      generatorV_outer hd hDp hv hu]
  have hpfull : ∀ t ∈ Ico u₀ a, (uB D r t,rs) ∈ K := by
    intro t ht
    apply mem_iUnion₂.mpr
    refine ⟨t,ht,⟨⟨⟨?_,le_rfl⟩,⟨hrs.le,le_rfl⟩⟩,?_⟩⟩
    · exact hm'.monotoneOn ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans ht.1,ht.2.le⟩ ht.1
    change uB D r t ≤ generatorEndTime D r u₀ a rs
    rw [hend]
    exact hm'.monotoneOn ⟨hu.1.trans ht.1,ht.2.le⟩ ⟨ha.le,le_rfl⟩ ht.2.le
  have hslice : ∀ t ∈ Ico u₀ a,
      (∫ y in (0 : ℝ)..r (t,a), y * partialV U w (uB D r t,y) ^ 2) ≤ E2 := by
    intro t ht
    have hval : mgH2TruncationEnergy U w gb s0 rad (uB D r t) rs ≤ E2 :=
      le_csSup hbdd ⟨(uB D r t,rs),hpfull t ht,rfl⟩
    have hs := hm'.monotoneOn ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans ht.1,ht.2.le⟩ ht.1
    have hR := generatorRadius_slice_facts hΛ hρ₀ hm hd hDp hv ha2 hu hrstar ht.1 ht.2 (hout t ht)
    have hflux : 0 ≤ ∫ s in s0..(uB D r t), 2 * rad s rs * nullDerivative U gb w (s,rad s rs) ^ 2 := by
      apply intervalIntegral.integral_nonneg hs
      intro s hs
      obtain ⟨t',ht',rfl⟩ := uB_exists_time hd hΛ hDp hv hu ht.1 ht.2 hs
      exact mul_nonneg (mul_nonneg (by norm_num) (hR.1 t' ht').2.1) (sq_nonneg _)
    dsimp only [mgH2TruncationEnergy] at hval
    have houter : rad (uB D r t) rs = r (t,a) :=
      generatorRadius_outer' hΛ hd hDp hv hu ht.1 ht.2 ⟨ht.1,le_rfl⟩
    rw [houter] at hval
    linarith only [hval,hflux]
  have hI0 : 0 ≤ I0 := intervalIntegral.integral_nonneg hrs.le
    (fun y hy => mul_nonneg hy.1 (sq_nonneg _))
  have hEn : 0 ≤ E2 := hI0.trans (hslice u₀ ⟨le_rfl,hu.2⟩)
  have hE : (Real.sqrt E2)^2 = E2 := Real.sq_sqrt hEn
  have hbc := mgH2_h2bc_complete_of_sliceBounds hΛ hd hρ₀ hm ha ha2 hDp hv hu hδ hS1 rfl
    (Real.sqrt_nonneg E2) (by simpa only [hE] using H2a.2)
    (by simpa only [hE] using hslice)
  rw [hE] at hbc
  obtain ⟨hH,hHsup,hS,hSsup,hpoint,hclose,heta⟩ := hbc
  exact ⟨hH,hHsup,hS,hSsup,hpoint,hclose,heta,hslice⟩

end CriticalCollapse.MgEndA
