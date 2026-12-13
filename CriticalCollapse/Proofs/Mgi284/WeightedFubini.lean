module

public import CriticalCollapse.Proofs.Mgi284.GeneratorChart
public import CriticalCollapse.Proofs.Mgi284.WeightedStoppedSlice

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H1-IMP#weighted-energy` (MG-VOL#iterated,
WCC2 L1028–1033): signed generator Fubini for r⁻ρ times a continuous factor.
Both iterated real integrals are integrable, including centre arrival. -/
theorem mgH1Imp_weighted_fubini {k : ℕ} {Λ R ρ : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hρ₀ : ρ₀ ∈ Ioc 0 R) (hmass : Elem.dataMass Λ R φd ρ₀ < 1)
    (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a)))
    {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
    (h1v : u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩)
    (hρ : ρ < 1) {G : ℝ × ℝ → ℝ} (hG : ContinuousOn G (bondiImage D r a)) :
    let E := fun q : ℝ × ℝ => q.2 ^ (-ρ) * G q
    IntervalIntegrable (fun x => ∫ s in (uB D r u₀)..
      (min (generatorEndTime D r u₀ a x) (uB D r u₁)),
        E (s,generatorRadius hd hDp hv hu s x) * volumeForm hd hDp hv hu s x) volume 0 r₁ ∧
    (∫ x in (0 : ℝ)..r₁, ∫ s in (uB D r u₀)..
      (min (generatorEndTime D r u₀ a x) (uB D r u₁)),
        E (s,generatorRadius hd hDp hv hu s x) * volumeForm hd hDp hv hu s x) =
      ∫ s in (uB D r u₀)..(uB D r u₁),
        ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, E (s,y) := by
  classical
  intro E
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hm := uB_strictMono hd hDp hΛ ha.le
  let s0 := uB D r u₀
  let s1 := uB D r u₁
  have hs01 : s0 ≤ s1 := hm.monotoneOn ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans h01,h1a.le⟩ h01
  let Om : Set (ℝ × ℝ) := (Icc 0 r₁ ×ˢ Icc s0 s1) ∩
    {p | p.2 ≤ generatorEndTime D r u₀ a p.1}
  let F := fun x s => E (s,generatorRadius hd hDp hv hu s x) * volumeForm hd hDp hv hu s x
  let Q := fun x s => Om.indicator (fun p => F p.1 p.2) (x,s)
  obtain ⟨hK,hchart,hvol⟩ := mgH1Imp_generator_chart hΛ hd hDp hv hu hr₁ h01 h1a
  change IsCompact Om at hK
  have hchartU : ∀ p ∈ Om, (p.2,generatorRadius hd hDp hv hu p.2 p.1) ∈ bondiImage D r a := by
    rintro ⟨x,s⟩ ⟨⟨hx,hs⟩,he⟩
    obtain ⟨p,hp,hpeq⟩ := Mgi257.generatorPoint_mem_truncatedDomain hd hΛ hDp hv hu hr₁ h01 h1a hx
      ⟨hs.1,le_min he hs.2⟩
    exact ⟨p,mem_deltaP_iff.mpr ⟨hu.1.trans hp.1,hp.2.2.1,
      hp.2.2.2.trans (sliceInverse_spec hd hDp hv hu ⟨hr₁.1.le,hr₁.2⟩).1.2,
      hp.2.1.trans_lt h1a⟩,hpeq⟩
  have hGc := hG.comp hchart hchartU
  have mR : Measurable (Om.piecewise (fun p : ℝ × ℝ => generatorRadius hd hDp hv hu p.2 p.1) (fun _ => 0)) :=
    ContinuousOn.measurable_piecewise hchart.snd continuousOn_const hK.measurableSet
  have mG : Measurable (Om.piecewise (fun p : ℝ × ℝ => G (p.2,generatorRadius hd hDp hv hu p.2 p.1)) (fun _ => 0)) :=
    ContinuousOn.measurable_piecewise hGc continuousOn_const hK.measurableSet
  have mV : Measurable (Om.piecewise (fun p : ℝ × ℝ => volumeForm hd hDp hv hu p.2 p.1) (fun _ => 0)) :=
    ContinuousOn.measurable_piecewise hvol continuousOn_const hK.measurableSet
  have hQmeas : Measurable (Function.uncurry Q) := by
    have mm := ((mR.pow (measurable_const (a := (-ρ : ℝ)))).mul mG).mul mV
    convert mm.indicator hK.measurableSet using 1
    funext p
    by_cases hp : p ∈ Om
    · simp only [Function.uncurry,Q,F,E,Pi.mul_apply,indicator_of_mem hp,piecewise_eq_of_mem _ _ _ hp]
    · simp only [Function.uncurry,Q,indicator_of_notMem hp]
  have hnormeq : ∀ q ∈ bondiImage D r a, 0 < q.2 → ‖E q‖ = q.2 ^ (-ρ) * ‖G q‖ := by
    intro q _ hq
    dsimp only [E]
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hq.le (-ρ))]
  have hnormi := weighted_slice_integral_intervalIntegrable hΛ hρ₀ hmass hd hDp hv ha2 hu hr₁ h01 h1a h1v
    hρ hG.norm hnormeq
  have hslices : ∀ s ∈ Icc s0 s1,
      Integrable (fun x => Q x s) (volume.restrict (Icc 0 r₁)) ∧
      (∫ x in Icc 0 r₁, ‖Q x s‖) =
        ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, ‖E (s,y)‖ := by
    intro s hs
    obtain ⟨t,ht,hts⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    have htI : t ∈ Ico u₀ a := ⟨ht.1,ht.2.trans_lt h1a⟩
    have htV : t ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩ := ht.2.trans h1v
    have hc : r (u₀,t) ≤ r₁ := by
      have hV := generatorV_spec hd hDp hv hu ⟨hr₁.1.le,hr₁.2⟩
      rw [← hV.2]
      exact (radius_slice_strictMono hd hDp hv hu).monotoneOn ⟨ht.1,htI.2.le⟩ hV.1 htV
    have hfi := weighted_fixed_slice_intervalIntegrable hΛ hρ₀ hmass hd hDp hv ha2 hu hr₁ h01 h1a h1v
      hρ hG (fun _ _ _ => rfl) ht
    have hqi := mgH1Imp_stopped_slice hΛ hd hDp hv hu htI hc hr₁.2 (fun y => E (uB D r t,y)) hfi
    have hqni := mgH1Imp_stopped_slice hΛ hd hDp hv hu htI hc hr₁.2 (fun y => ‖E (uB D r t,y)‖) hfi.norm
    have heq : ∀ x ∈ Icc 0 r₁, Q x s =
        if uB D r t ≤ generatorEndTime D r u₀ a x then
          E (uB D r t,generatorRadius hd hDp hv hu (uB D r t) x) *
            volumeForm hd hDp hv hu (uB D r t) x else 0 := by
      intro x hx
      by_cases he : s ≤ generatorEndTime D r u₀ a x
      · have hp : (x,s) ∈ Om := ⟨⟨hx,hs⟩,he⟩
        simp only [Q,indicator_of_mem hp,F,hts,ite_eq_left he]
      · have hp : (x,s) ∉ Om := fun hp => he hp.2
        simp only [Q,indicator_of_notMem hp,hts,ite_eq_right he]
    have hneq : ∀ x ∈ Icc 0 r₁, ‖Q x s‖ =
        if uB D r t ≤ generatorEndTime D r u₀ a x then
          ‖E (uB D r t,generatorRadius hd hDp hv hu (uB D r t) x)‖ *
            volumeForm hd hDp hv hu (uB D r t) x else 0 := by
      intro x hx
      rw [heq x hx]
      split_ifs with hh
      · have hcx := (endTime_le_iff hd hΛ hDp hv hu htI ⟨hx.1,hx.2.trans hr₁.2⟩).mp hh
        simp only [norm_mul,Real.norm_eq_abs,abs_of_pos (volumeForm_pos_at hd hΛ hDp hv hu htI ⟨hcx,hx.2.trans hr₁.2⟩)]
      · exact norm_zero
    refine ⟨?_,?_⟩
    · apply (intervalIntegrable_iff_integrableOn_Icc_of_le hr₁.1.le).mp
      exact hqi.1.congr_uIoo (fun x hx => by
        rw [uIoo_of_le hr₁.1.le] at hx
        exact (heq x ⟨hx.1.le,hx.2.le⟩).symm)
    · rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hr₁.1.le]
      rw [intervalIntegral.integral_congr (fun x hx => hneq x (by rwa [uIcc_of_le hr₁.1.le] at hx))]
      simpa only [hts] using hqni.2
  have hQint : Integrable (Function.uncurry Q)
      ((volume.restrict (Icc 0 r₁)).prod (volume.restrict (Icc s0 s1))) := by
    apply (integrable_prod_iff' hQmeas.aestronglyMeasurable).mpr
    refine ⟨ae_restrict_of_forall_mem measurableSet_Icc (fun s hs => (hslices s hs).1),?_⟩
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hs01).mp hnormi).congr_fun
      (fun s hs => (hslices s hs).2.symm) measurableSet_Icc
  have hvertical : ∀ x ∈ Icc 0 r₁, (∫ s in Icc s0 s1, Q x s) =
      ∫ s in s0..min (generatorEndTime D r u₀ a x) s1, F x s := by
    intro x hx
    have hVx := sliceInverse_spec hd hDp hv hu ⟨hx.1,hx.2.trans hr₁.2⟩
    have hmin : s0 ≤ min (generatorEndTime D r u₀ a x) s1 := by
      refine le_min ?_ hs01
      exact hm.monotoneOn ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans hVx.1.1,hVx.1.2⟩ hVx.1.1
    have heq : ∀ s ∈ Icc s0 s1, Q x s = (Iic (generatorEndTime D r u₀ a x)).indicator (F x) s := by
      intro s hs
      by_cases he : s ≤ generatorEndTime D r u₀ a x
      · have hp : (x,s) ∈ Om := ⟨⟨hx,hs⟩,he⟩
        simp only [Q,indicator_of_mem hp,indicator_of_mem (show s ∈ Iic _ from he)]
      · have hp : (x,s) ∉ Om := fun hp => he hp.2
        simp only [Q,indicator_of_notMem hp,indicator_of_notMem (show s ∉ Iic _ from he)]
    rw [setIntegral_congr_fun measurableSet_Icc heq,setIntegral_indicator measurableSet_Iic]
    have hh : Icc s0 s1 ∩ Iic (generatorEndTime D r u₀ a x) =
        Icc s0 (min (generatorEndTime D r u₀ a x) s1) := by
      ext s; simp only [mem_inter_iff,mem_Icc,mem_Iic,le_min_iff]; tauto
    rw [hh,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hmin]
  refine ⟨?_,?_⟩
  · apply (intervalIntegrable_iff_integrableOn_Icc_of_le hr₁.1.le).mpr
    exact hQint.integral_prod_left.congr (ae_restrict_of_forall_mem measurableSet_Icc (fun x hx => hvertical x hx))
  · rw [intervalIntegral.integral_of_le hr₁.1.le,← integral_Icc_eq_integral_Ioc]
    rw [← setIntegral_congr_fun measurableSet_Icc hvertical]
    rw [integral_integral_swap hQint]
    rw [intervalIntegral.integral_of_le hs01,← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc (fun s hs => ?_)
    obtain ⟨t,ht,hts⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    have htI : t ∈ Ico u₀ a := ⟨ht.1,ht.2.trans_lt h1a⟩
    have hc : r (u₀,t) ≤ r₁ := by
      have hV := generatorV_spec hd hDp hv hu ⟨hr₁.1.le,hr₁.2⟩
      rw [← hV.2]
      exact (radius_slice_strictMono hd hDp hv hu).monotoneOn ⟨ht.1,htI.2.le⟩ hV.1 (ht.2.trans h1v)
    have hfi := weighted_fixed_slice_intervalIntegrable hΛ hρ₀ hmass hd hDp hv ha2 hu hr₁ h01 h1a h1v
      hρ hG (fun _ _ _ => rfl) ht
    have hh := (mgH1Imp_stopped_slice hΛ hd hDp hv hu htI hc hr₁.2 (fun y => E (uB D r t,y)) hfi).2
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hr₁.1.le]
    rw [← hts] at hs ⊢
    rw [← hh]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hr₁.1.le] at hx
    by_cases he : uB D r t ≤ generatorEndTime D r u₀ a x
    · have hp : (x,uB D r t) ∈ Om := ⟨⟨hx,hs⟩,he⟩
      simp only [Q,indicator_of_mem hp,F,ite_eq_left he]
    · have hp : (x,uB D r t) ∉ Om := fun hp => he hp.2
      simp only [Q,indicator_of_notMem hp,ite_eq_right he]

end CriticalCollapse.Mgi284
