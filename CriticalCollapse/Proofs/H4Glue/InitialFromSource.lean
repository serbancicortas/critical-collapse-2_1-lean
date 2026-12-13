module

public import CriticalCollapse.Proofs.H4Glue.InitialJets
public import CriticalCollapse.Proofs.H4Glue.BackgroundSmooth

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.H4Glue
open Set

/-- Graph node H4-RII, R1F-INIT instantiation (H4-CHECK L169;
REGION-I-FOURTH L296–306): the landed full initial theorem supplies
both native and transformed matching jets of the actual centre-data
solution. Its constant precedes the source cone and all fields. The
RI endpoint and RII boundary derivatives are identified through the
same smooth background; no initial-jet estimate is a hypothesis. -/
theorem h4Rii_initial_from_centerData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    let hc := (Elem.b0Par_c_sq_mem n hn).2 (Elem.b0Par_c_sq_mem n hn).1
    let UF := R1fu287.r1fU_UF Λ hΛ (Elem.b0c n) hc.1 hc.2
    ∃ A > 0, ∀ uin ∈ Ico (-UF) 0,
    ∀ Ω r φ Ωuv ruv φuv : ℝ × ℝ → ℝ,
    (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (B0.b0D uin) Ωuv ruv φuv) →
    HasCenterData (B0.b0D uin) (phiCenterLog (Elem.b0c n)) Ωuv ruv φuv →
    (∀ q ∈ B0.b0D uin,
      r (B0.toUV n q)=ruv q ∧ φ (B0.toUV n q)=φuv q ∧
      Ω (B0.toUV n q)=2*(n:ℝ)*|B0.b0Vchart n q.2|^(2*(n:ℝ)-1)*Ωuv q) →
    (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ
      (B0.toUV n '' B0.regionII n Λ uin) Ω r φ) →
    (∀ t ∈ Ico uin 0, ∀ k : ℕ, k ≤ 3 →
      |((partialV (B0.b0D uin))^[k]
        (fun p => Real.sqrt (ruv p)*partialV (B0.b0D uin) φuv p))
        (t,Elem.b0vC n Λ t)| ≤ A*|Elem.b0vC n Λ t|^(-(1/2:ℝ)-(k:ℝ))) ∧
    (∀ V : ℝ, V < 0 → uCurve (Elem.b0c n) Λ (-|V|^(2*n)) ∈ Ico uin 0 →
      |((partialV (B0.toUV n '' B0.regionII n Λ uin))^[3]
        (fun p => Real.sqrt (r p)*partialV (B0.toUV n '' B0.regionII n Λ uin) φ p))
        (uCurve (Elem.b0c n) Λ (-|V|^(2*n)),V)| ≤ A*|V|^((n:ℝ)-4)) := by
  intro hc UF
  obtain ⟨A,hA,HA⟩ := Remainder.r1fInit n hn Λ hΛ
  refine ⟨A,hA,?_⟩
  intro uin hcut Ω r φ Ωuv ruv φuv hsoluv hdata hchart hsolV
  let RI := regionI (Elem.b0c n) Λ uin
  let D := B0.toUV n '' B0.regionII n Λ uin
  have hn1 : 1 ≤ n := by omega
  have hRI : UniqueDiffOn ℝ RI := R1fu287.regionI_uniqueDiffOn hΛ hc.1 hc.2 hcut.2
    (R1fu287.r1fU_mem_prop31Thresholds hΛ hc.1 hc.2 hcut).2.2.2.1
  have hRIsub : RI ⊆ B0.b0D uin := by
    intro p hp
    have hgeom := Remainder.init_cone_geometry hΛ hc.1 hc.2 hcut ⟨hp.1,hp.2.1⟩
    exact ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt hgeom.2.2.1⟩
  have hRIeq := Model2.isDoubleNullSolution_mono (hsoluv 2 (by omega)) hRIsub hRI
  have hRIdata := R1fu287.hasCenterData_mono (hsoluv 2 (by omega)) hdata hRIsub hRI
  have HI := HA (Elem.b0c n) hc.1 hc.2 (Elem.b0c_sq_eq n hn)
    uin hcut Ωuv ruv φuv hRIeq hRIdata
  have hr3 := (hsoluv 4 (by omega)).2.2.2.1.of_le (by norm_num : (3:WithTop ℕ∞) ≤ 5)
  have hφ4 := (hsoluv 4 (by omega)).2.2.2.2.1
  have hposuv : ∀ p ∈ B0.b0D uin, p.1 < p.2 → 0 < ruv p := by
    intro p hp hlt
    have hd := hdata.1 p hp
    exact lt_of_le_of_ne hd.1 (fun he => hlt.ne (hd.2.mp he.symm))
  have hsmooth := h4Area_background_smooth_chart hn hsoluv hchart
  have hslicemap (t : ℝ) (ht : t ∈ Ico uin 0) :
      MapsTo (fun V => (t,V)) (Ioo (B0.b0VGamma n t) 0)
        (B0.toUV n '' B0.b0D uin) := by
    rw [B0.toUV_image_b0D hn1]
    exact fun V hV => ⟨ht.1,ht.2,hV.1.le,hV.2⟩
  have hposs (t : ℝ) (ht : t ∈ Ico uin 0) :
      ∀ V ∈ Ioo (B0.b0VGamma n t) 0, 0 < r (t,V) := by
    intro V hV
    have hpre : t < B0.b0vOfV n V := by
      apply (B0.b0Vchart_lt_iff hn1 ht.2 (B0.b0vOfV_neg hV.2)).mp
      rw [B0.b0Vchart_b0vOfV hn1 hV.2]
      exact hV.1
    have hq : (t,B0.b0vOfV n V) ∈ B0.b0D uin :=
      ⟨ht.1,hpre.le,B0.b0vOfV_neg hV.2⟩
    have he := (hchart _ hq).1
    change r (t,B0.b0Vchart n (B0.b0vOfV n V)) = _ at he
    rw [B0.b0Vchart_b0vOfV hn1 hV.2] at he
    rw [he]
    exact hposuv _ hq hpre
  have hposD : ∀ p ∈ D, 0 < r p := by
    intro p hp
    obtain ⟨huin,hu,hVC,hV⟩ := (B0.reg41_region_iff hn1 hΛ).1 hp
    have hg := Remainder.init_cone_geometry hΛ hc.1 hc.2 hcut ⟨huin,hu⟩
    have hC : B0.b0VGamma n p.1 < B0.b0VC n Λ p.1 := by
      change B0.b0Vchart n p.1 < B0.b0Vchart n (Elem.b0vC n Λ p.1)
      rw [← h4Rii_vCurve_eq_b0vC hn]
      exact (B0.b0Vchart_lt_iff hn1 hu hg.2.2.1).mpr hg.2.1
    exact hposs p.1 ⟨huin,hu⟩ p.2 ⟨hC.trans_le hVC,hV⟩
  refine ⟨?_,?_⟩
  · intro t ht k hk
    have hg := Remainder.init_cone_geometry hΛ hc.1 hc.2 hcut ht
    have he := h4Rii_productV_subset hRIsub hRI (hsoluv 4 (by omega)).2.1
      (isOpen_lt continuous_fst continuous_snd) hr3 hφ4
      (fun p hp => hposuv p hp.1 hp.2) hg.1 hg.2.1 k hk
    rw [← h4Rii_vCurve_eq_b0vC hn,← he]
    exact (HI t ht).1 k hk
  · intro V hV ht
    let t := uCurve (Elem.b0c n) Λ (-|V|^(2*n))
    have ht' : t ∈ Ico uin 0 := ht
    let vC := vCurve (Elem.b0c n) Λ t
    have hg := Remainder.init_cone_geometry hΛ hc.1 hc.2 hcut ht'
    have hC : B0.b0Vchart n vC = V := by
      have hh := SmallB151.VC_uC n hn1
        (show Elem.b0c n^2 ≠ 0 by have := Elem.b0Par_c_pos n hn; positivity) hΛ.ne hV.le
      exact hh
    let s := (t+vC)/2
    let I := Icc (B0.b0Vchart n s) (B0.b0Vchart n vC)
    have hst : s < vC := by dsimp [s,vC]; linarith only [hg.2.1]
    have hts : t < s := by dsimp [s,vC]; linarith only [hg.2.1]
    obtain ⟨hs0,hsC,hC0,hpoly,hI,hmap⟩ := Remainder.init_chart_interval n hn hst hg.2.2.1
    have hVI : V ∈ I := ⟨hsC.le.trans_eq hC,hC.ge⟩
    have hIO : I ⊆ Ioo (B0.b0VGamma n t) 0 := by
      intro W hW
      refine ⟨?_,hW.2.trans_lt hC0⟩
      exact ((B0.b0Vchart_lt_iff hn1 ht'.2 hs0).mpr hts).trans_le hW.1
    have hepoly (W : ℝ) : -(W^(2*n)) = B0.b0vOfV n W := by
      dsimp only [B0.b0vOfV]
      rw [show 2*(n:ℝ)=((2*n:ℕ):ℝ) by push_cast; ring,
        Real.rpow_natCast,pow_abs_two_mul]
    have heq : EqOn (fun W => φuv (t,-(W^(2*n)))) (fun W => φ (t,W)) I := by
      intro W hW
      have hpre := hmap hW
      have hq : (t,-(W^(2*n))) ∈ B0.b0D uin :=
        ⟨ht'.1,hts.le.trans hpre.1,hpre.2.trans_lt hg.2.2.1⟩
      have he := (hchart _ hq).2.1
      change φ (t,B0.b0Vchart n (-(W^(2*n)))) = _ at he
      rw [hepoly,B0.b0Vchart_b0vOfV hn1 (hIO hW).2] at he
      simpa only [← hepoly] using he.symm
    have her : ∀ W ∈ I, ruv (t,-(W^(2*n))) = r (t,W) := by
      intro W hW
      have hpre := hmap hW
      have he := (hchart (t,-(W^(2*n)))
        ⟨ht'.1,hts.le.trans hpre.1,hpre.2.trans_lt hg.2.2.1⟩).1
      change r (t,B0.b0Vchart n (-(W^(2*n)))) = _ at he
      rw [hepoly,B0.b0Vchart_b0vOfV hn1 (hIO hW).2] at he
      simpa only [← hepoly] using he.symm
    have hleft := (HI t ht').2
    change |iteratedDerivWithin 3
      (fun W => Real.sqrt (ruv (t,-(W^(2*n))))*
        derivWithin (fun Z => φuv (t,-(Z^(2*n)))) I W) I (B0.b0Vchart n vC)| ≤ _ at hleft
    rw [hC] at hleft
    have hprod : EqOn
      (fun W => Real.sqrt (ruv (t,-(W^(2*n))))*
        derivWithin (fun Z => φuv (t,-(Z^(2*n)))) I W)
      (fun W => Real.sqrt (r (t,W))*derivWithin (fun Z => φ (t,Z)) I W) I := by
      intro W hW
      dsimp only
      rw [her W hW,derivWithin_congr heq (heq hW)]
    rw [iteratedDerivWithin_congr hprod hVI] at hleft
    have hrs : ContDiffOn ℝ 3 (fun W => r (t,W)) (Ioo (B0.b0VGamma n t) 0) :=
      (hsmooth.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) (hslicemap t ht')).of_le (by simp)
    have hφs : ContDiffOn ℝ 4 (fun W => φ (t,W)) (Ioo (B0.b0VGamma n t) 0) :=
      (hsmooth.2.2.comp (contDiffOn_const.prodMk contDiffOn_id) (hslicemap t ht')).of_le (by simp)
    rw [h4Rii_product_slice_eq isOpen_Ioo hIO hI hrs hφs (hposs t ht') hVI] at hleft
    let J := Icc V (V/2)
    have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc (by linarith only [hV])
    have hJO : J ⊆ Ioo (B0.b0VGamma n t) 0 := by
      intro W hW
      exact ⟨(hIO hVI).1.trans_le hW.1,hW.2.trans_lt (by linarith only [hV])⟩
    have hmapD : ∀ W ∈ J, (t,W) ∈ D := by
      intro W hW
      apply (B0.reg41_region_iff hn1 hΛ).mpr
      refine ⟨ht'.1,ht'.2,?_,(hJO hW).2⟩
      change B0.b0Vchart n (Elem.b0vC n Λ t) ≤ W
      rw [← h4Rii_vCurve_eq_b0vC hn,hC]
      exact hW.1
    have hVJ : V ∈ J := ⟨le_rfl,by linarith only [hV]⟩
    rw [h4Rii_transport_trace (hsolV 4 (by omega)).2.1 hJ
      ((hsolV 4 (by omega)).2.2.2.1.of_le (by norm_num : (3:WithTop ℕ∞) ≤ 5))
      (hsolV 4 (by omega)).2.2.2.2.1 hposD hmapD hVJ,
      h4Rii_product_slice_eq isOpen_Ioo hJO hJ hrs hφs (hposs t ht') hVJ]
    exact hleft

end CriticalCollapse.H4Glue
