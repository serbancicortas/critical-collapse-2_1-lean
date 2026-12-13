module

public import CriticalCollapse.Proofs.Mgi284.H2SliceEnergy
public import CriticalCollapse.Proofs.Mgi284.WeightedFubini

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2#coeff-kappa`, MASS-GAP L504: generator-flux bulk bound.
The landed volume form satisfies the stronger upper bound v≤1. -/
theorem mgH2_bulk_nw_model {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a)))
    {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
    (h1v : u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩) :
    let U := bondiImage D r a
    let w := bondiW D r φ a
    let gb := bondiGamBar D r a
    let s0 := uB D r u₀
    let s1 := uB D r u₁
    let rad := fun s label => generatorRadius hd hDp hv hu s label
    let K := mgH2TruncationFamily s0 s1 r₁ (generatorEndTime D r u₀ a)
    let E2 := mgH2SupEnergySq U w gb s0 rad K
    (∫ s in s0..s1, ∫ y in (0 : ℝ)..rad s r₁, y * nullDerivative U gb w (s,y) ^ 2) ≤
      r (u₀,a) * E2 := by
  dsimp only
  let U := bondiImage D r a
  let w := bondiW D r φ a
  let gb := bondiGamBar D r a
  let s0 := uB D r u₀
  let s1 := uB D r u₁
  let rad := fun s label => generatorRadius hd hDp hv hu s label
  let K := mgH2TruncationFamily s0 s1 r₁ (generatorEndTime D r u₀ a)
  let E2 := mgH2SupEnergySq U w gb s0 rad K
  let F := fun q : ℝ × ℝ => q.2 * nullDerivative U gb w q ^ 2
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hm' := uB_strictMono hd hDp hΛ ha.le
  have hs01 : s0 ≤ s1 := hm'.monotoneOn ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans h01,h1a.le⟩ h01
  have hEn := (mgH2_slice_le_supEnergy_model hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v).1
  have hbdd := mgH2_supEnergy_finite_model hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v
  have hnw := (Mgh2292.fullBondi_partials_continuousOn hΛ hd ha hDp hv).2.2.1
  have hFc : ContinuousOn F U := continuousOn_snd.mul (hnw.pow 2)
  have hfub := mgH1Imp_weighted_fubini hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v (ρ := 0) (by norm_num) hFc
  simp only [neg_zero,Real.rpow_zero,one_mul] at hfub
  rw [← hfub.2]
  have hi := hfub.1
  have hbound : ∀ x ∈ Icc 0 r₁,
      (∫ s in s0..min (generatorEndTime D r u₀ a x) s1,
        F (s,rad s x) * volumeForm hd hDp hv hu s x) ≤ E2 := by
    intro x hx
    let e := min (generatorEndTime D r u₀ a x) s1
    have hx' : x ∈ Icc 0 (r (u₀,a)) := ⟨hx.1,hx.2.trans hr₁.2⟩
    have hV := sliceInverse_spec hd hDp hv hu hx'
    have hse : s0 ≤ e := le_min
      (hm'.monotoneOn ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans hV.1.1,hV.1.2⟩ hV.1.1) hs01
    let Om : Set (ℝ × ℝ) := (Icc 0 r₁ ×ˢ Icc s0 s1) ∩
      {p | p.2 ≤ generatorEndTime D r u₀ a p.1}
    obtain ⟨_,hchart,hvol⟩ := mgH1Imp_generator_chart hΛ hd hDp hv hu hr₁ h01 h1a
    have hmap : MapsTo (fun s : ℝ => (x,s)) (Icc s0 e) Om :=
      fun s hs => ⟨⟨hx,hs.1,hs.2.trans (min_le_right _ _)⟩,hs.2.trans (min_le_left _ _)⟩
    have hsec : MapsTo (fun s : ℝ => (s,rad s x)) (Icc s0 e) U := by
      intro s hs
      obtain ⟨p,hp,he⟩ := Mgi257.generatorPoint_mem_truncatedDomain hd hΛ hDp hv hu hr₁ h01 h1a hx hs
      exact ⟨p,mem_deltaP_iff.mpr ⟨hu.1.trans hp.1,hp.2.2.1,
        hp.2.2.2.trans (sliceInverse_spec hd hDp hv hu ⟨hr₁.1.le,hr₁.2⟩).1.2,
        hp.2.1.trans_lt h1a⟩,he⟩
    have hrc := (hchart.comp (continuousOn_const.prodMk continuousOn_id) hmap).snd
    have hnc := hnw.comp (hchart.comp (continuousOn_const.prodMk continuousOn_id) hmap) hsec
    have hvc := hvol.comp (continuousOn_const.prodMk continuousOn_id) hmap
    have hfi : IntervalIntegrable (fun s => rad s x * nullDerivative U gb w (s,rad s x) ^ 2 * volumeForm hd hDp hv hu s x) volume s0 e :=
      ((hrc.mul (hnc.pow 2)).mul hvc).intervalIntegrable_of_Icc hse
    have hgi : IntervalIntegrable (fun s => 2 * rad s x * nullDerivative U gb w (s,rad s x) ^ 2) volume s0 e :=
      ((continuousOn_const.mul hrc).mul (hnc.pow 2)).intervalIntegrable_of_Icc hse
    have hrad : ∀ s ∈ Icc s0 e, 0 ≤ rad s x := by
      intro s hs
      obtain ⟨p,hp,he⟩ := hsec hs
      have hr := congrArg Prod.snd he
      change r p = rad s x at hr
      rw [← hr]
      exact (hd.2.2.2.2.2.2.1 p (hDp hp)).1
    have hh := intervalIntegral.integral_mono_on hse hfi hgi (fun s hs => ?_)
    swap
    · obtain ⟨t,ht,hts⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a
        ⟨hs.1,hs.2.trans (min_le_right _ _)⟩
      have htI : t ∈ Ico u₀ a := ⟨ht.1,ht.2.trans_lt h1a⟩
      have hcut : r (u₀,t) ≤ x := (endTime_le_iff hd hΛ hDp hv hu htI hx').mp
        (by rw [hts]; exact hs.2.trans (min_le_left _ _))
      have htv : t ≤ generatorV hd hDp hv hu x hx' := by
        rw [← (generatorV_spec hd hDp hv hu hx').2] at hcut
        exact (radius_slice_strictMono hd hDp hv hu).le_iff_le ⟨ht.1,htI.2.le⟩
          (generatorV_spec hd hDp hv hu hx').1 |>.mp hcut
      have hst : s ∈ generatorTimes hd hDp hv hu x hx' := ⟨t,⟨⟨ht.1,htv⟩,htI.2⟩,hts⟩
      have hvb := (volumeForm_bounds hd hΛ hDp hv hu hρ₀ hm ha2 hx' ha hst).2.1
      have hm := mul_le_mul_of_nonneg_left (hvb.trans (by norm_num : (1 : ℝ) ≤ 2))
        (mul_nonneg (hrad s hs) (sq_nonneg (nullDerivative U gb w (s,rad s x))))
      nlinarith only [hm]
    have he : mgH2TruncationEnergy U w gb s0 rad e x ≤ E2 :=
      le_csSup hbdd ⟨(e,x),⟨⟨⟨hse,min_le_right _ _⟩,hx⟩,(show e ≤ generatorEndTime D r u₀ a x from min_le_left _ _)⟩,rfl⟩
    have hn : 0 ≤ ∫ y in (0 : ℝ)..rad e x, y * partialV U w (e,y) ^ 2 :=
      intervalIntegral.integral_nonneg (hrad e ⟨hse,le_rfl⟩) (fun y hy => mul_nonneg hy.1 (sq_nonneg _))
    unfold mgH2TruncationEnergy at he
    exact hh.trans (by linarith only [he,hn])
  have hh := intervalIntegral.integral_mono_on hr₁.1.le hi (intervalIntegrable_const (c := E2)) hbound
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hr₁.2 hEn)

end CriticalCollapse.Mgi284
