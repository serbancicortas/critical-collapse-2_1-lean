module

public import CriticalCollapse.Proofs.MiscBGB.BackgroundClosedChart
public import CriticalCollapse.Proofs.MiscBGB.ClosedSlopeCalculus
public import CriticalCollapse.Proofs.MiscBGB.SecondStripBackgroundII

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set Filter Topology B0 Elem NCData

/-- S2-K20 one-sided limit on the closed common chart
(BDFAM-CLOSE section 2.6): a continuous field inherits a constant
upper bound along an approaching negative outgoing segment. -/
theorem source_cone_trace_le {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {u Vmin B : ℝ} (hVmin : Vmin < 0)
    (hmap : MapsTo (fun V => (u,V)) (Icc Vmin 0) D)
    (hf : ContinuousOn f D) (hBound : ∀ V ∈ Ioo Vmin 0, f (u,V) ≤ B) :
    f (u,0) ≤ B := by
  have hI : Icc Vmin 0 ∈ 𝓝[<] (0 : ℝ) := by
    filter_upwards [(eventually_gt_nhds hVmin).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with V hV hV0
    exact ⟨hV.le,hV0.le⟩
  have ht : Tendsto (fun V => f (u,V)) (𝓝[<] 0) (𝓝 (f (u,0))) :=
    ((hf.comp (continuousOn_const.prodMk continuousOn_id) hmap) 0
      ⟨hVmin.le,le_rfl⟩).mono_of_mem_nhdsWithin hI
  apply le_of_tendsto ht
  filter_upwards [(eventually_gt_nhds hVmin).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with V hV hV0
  exact hBound V ⟨hV,hV0⟩

/-- S2-K20 background cone endpoint (BDFAM-CLOSE section 2.6):
the very same background in its closed common chart has the sharp
slopes at V=0, with the same coefficient as on the negative Region II
portion of strip 2. The source REG41 extension, positive radial
denominator, and continuous within-domain slopes are derived internally. -/
theorem bgCommon_secondStrip_cone_slopes {n : ℕ} (hn : 4 ≤ n)
    {Lambda : ℝ} (hLambda : Lambda < 0) :
    ∃ U > 0, U ≤ 1 ∧ U ≤ bgSourceCutoff hn hLambda ∧
    ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
      let D := B0.toUV n '' B0.b0D uIn
      let Dclosed := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧
        B0.b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0}
      ∃ O r phi : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 Lambda Dclosed O r phi ∧
        EqOn O (bgCommonLapse hn hLambda uIn) D ∧
        EqOn r (bgCommonRadius hn hLambda uIn) D ∧
        EqOn phi (bgCommonScalar hn hLambda uIn) D ∧
        ∀ eps u : ℝ, 0 < eps → eps ≤ 1 / 16 → u ∈ Icc uIn (Elem.uEps eps) →
          (∀ q : KFamily,
            |partialV Dclosed (q.value Dclosed O r phi) (u,0)| ≤ C * |u| ^ (-12 : ℝ) ∧
            |partialV Dclosed (q.value Dclosed O r phi) (u,0)| ≤ C * |u| ^ (-20 : ℝ) ∧
            |partialV Dclosed (q.value Dclosed O r phi) (u,0)| ≤ C * |u| ^ (-100 : ℝ)) ∧
          |partialV Dclosed (KFamily.value .radialNull Dclosed O r phi) (u,0)| ≤ C * |u| ^ (-8 : ℝ) := by
  obtain ⟨UX,hUX,hUX1,hUXS,HX⟩ := bgCommon_closed_chart_solution hn hLambda
  obtain ⟨UR,hUR,_,_,HR⟩ := bgCommon_radial_positive hn hLambda
  obtain ⟨US,hUS,_,_,C,hC,HS⟩ := bgCommon_secondStrip_regionII_slopes hn hLambda
  let U := min UX (min UR US)
  have hU : 0 < U := lt_min hUX (lt_min hUR hUS)
  have hUX' : U ≤ UX := min_le_left _ _
  have hUR' : U ≤ UR := (min_le_right _ _).trans (min_le_left _ _)
  have hUS' : U ≤ US := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨U,hU,hUX'.trans hUX1,hUX'.trans hUXS,C,hC,?_⟩
  intro uIn huIn D Dclosed
  have huX : uIn ∈ Ico (-UX) 0 := ⟨by linarith only [huIn.1,hUX'],huIn.2⟩
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith only [huIn.1,hUR'],huIn.2⟩
  have huS : uIn ∈ Ico (-US) 0 := ⟨by linarith only [huIn.1,hUS'],huIn.2⟩
  have huBg : uIn ∈ Ico (-bgSourceCutoff hn hLambda) 0 :=
    ⟨by linarith only [huX.1,hUXS],huIn.2⟩
  obtain ⟨O,r,phi,hSol,hEqO,hEqr,hEqphi⟩ := HX uIn huX
  have hNeg := bgSource_common_chart_solution hn hLambda uIn huBg 3 (by norm_num)
  have hn1 : 1 ≤ n := by omega
  have hD : D = {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧
      B0.b0VGamma n p.1 ≤ p.2 ∧ p.2 < 0} := B0.toUV_image_b0D hn1 uIn
  have hsub : D ⊆ Dclosed := by
    rw [hD]
    exact fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.le⟩
  have hEqV : EqOn (partialV Dclosed r) (partialV D (bgCommonRadius hn hLambda uIn)) D := by
    intro p hp
    exact (Model2.partialV_subset hsub hNeg.2.1 hp
      (hSol.2.2.2.1.differentiableOn (by norm_num) p (hsub hp))).symm.trans
      (Calc.partialV_congr hEqr hp)
  have hRV : ∀ u ∈ Ico uIn 0, ∀ V ∈ Icc (B0.b0VC n Lambda u) 0,
      (u,V) ∈ Dclosed := by
    intro u hu V hV
    rcases lt_or_eq_of_le hV.2 with hV0 | rfl
    · have hp : (u,V) ∈ B0.toUV n '' B0.regionII n Lambda uIn :=
        (B0.reg41_region_iff hn1 hLambda).2 ⟨hu.1,hu.2,hV.1,hV0⟩
      exact hsub (Set.image_mono (bgSource_regionII_subset hn hLambda uIn huBg) hp)
    · exact ⟨hu.1,hu.2,(B0.b0Vchart_neg hu.2).le,le_rfl⟩
  have hrv : ∀ p ∈ Dclosed, 0 < partialV Dclosed r p := by
    intro p hp
    rcases hp.2.2.2.lt_or_eq with hneg | hzero
    · have hpD : p ∈ D := hD.symm ▸
        (show p ∈ {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 < 0 ∧
          B0.b0VGamma n z.1 ≤ z.2 ∧ z.2 < 0} from ⟨hp.1,hp.2.1,hp.2.2.1,hneg⟩)
      exact (hEqV hpD).symm ▸ HR uIn huR p hpD
    · let u := p.1
      have hu : u ∈ Ico uIn 0 := ⟨hp.1,hp.2.1⟩
      have hvc := B0.b0Vchart_neg (n := n) (B0.b0vC_neg n hLambda hu.2)
      have hDiff : ContinuousOn (fun z => -partialV Dclosed r z) Dclosed :=
        (Calc.contDiffOn_partialV (n := 3) hSol.2.1 hSol.2.2.2.1).continuousOn.neg
      let K := (bgSourceCoefficient hn hLambda)⁻¹ * |u|^(b0c n^2+2)
      have hK : 0 < K := mul_pos (inv_pos.mpr (bgSourceCoefficient_pos hn hLambda))
        (Real.rpow_pos_of_pos (abs_pos.mpr hu.2.ne) _)
      have hBound : ∀ V ∈ Ioo (B0.b0VC n Lambda u) 0,
          -partialV Dclosed r (u,V) ≤ -K := by
        intro V hV
        have hpR : (u,V) ∈ B0.toUV n '' B0.regionII n Lambda uIn :=
          (B0.reg41_region_iff hn1 hLambda).2 ⟨hu.1,hu.2,hV.1.le,hV.2⟩
        have hpD : (u,V) ∈ D := Set.image_mono (bgSource_regionII_subset hn hLambda uIn huBg) hpR
        have hrow := ((bgSource_spec hn hLambda uIn huBg).2.1.2.2.2.2.2.1 _ hpR).2.2.1
        have hle : K ≤ _ := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
          (Real.rpow_nonneg (abs_nonneg V) (2*(n:ℝ)-1)))
          (inv_nonneg.mpr (bgSourceCoefficient_pos hn hLambda).le)).trans hrow
        rw [hEqV hpD,(bgCommon_regionII_partials hn hLambda uIn huBg _ hpR).2.1]
        exact neg_le_neg hle
      have hTrace := source_cone_trace_le hvc (hRV u hu) hDiff hBound
      have hpEq : p = (u,0) := Prod.ext rfl hzero
      rw [hpEq]
      exact hK.trans_le (neg_le_neg_iff.mp hTrace)
  have hFamily (q : KFamily) :=
    kFamily_closed_slope hSol.2.1 hNeg.2.1 hsub hEqO hEqr hEqphi
      hSol.2.2.1 hSol.2.2.2.1 hSol.2.2.2.2.1 (fun p hp => (hrv p hp).ne') q
  refine ⟨O,r,phi,hSol,hEqO,hEqr,hEqphi,?_⟩
  intro eps u he he16 hu
  have hu0 : u ∈ Ico uIn 0 := ⟨hu.1,hu.2.trans_lt (Elem.uEps_neg he)⟩
  have hce : cEps (b0c n) eps ≠ 0 :=
    mul_ne_zero (by linarith only [he16]) (b0Par_c_pos n hn).ne'
  let vE := vCurveEps (b0c n) Lambda eps (Elem.uEps eps)
  have hvE : vE < 0 := vCurveEps_neg (b0c n) Lambda eps _ hLambda hce (Elem.uEps_neg he)
  let Vmin := max (B0.b0VC n Lambda u) (B0.b0Vchart n vE)
  have hVmin : Vmin < 0 := max_lt (B0.b0Vchart_neg (B0.b0vC_neg n hLambda hu0.2))
    (B0.b0Vchart_neg hvE)
  have hMap : MapsTo (fun V => (u,V)) (Icc Vmin 0) Dclosed :=
    fun V hV => hRV u hu0 V ⟨(le_max_left _ _).trans hV.1,hV.2⟩
  have hrow (V : ℝ) (hV : V ∈ Ioo Vmin 0) :
      (∀ q : KFamily,
        |partialV Dclosed (q.value Dclosed O r phi) (u,V)| ≤ C * |u| ^ (-12 : ℝ) ∧
        |partialV Dclosed (q.value Dclosed O r phi) (u,V)| ≤ C * |u| ^ (-20 : ℝ) ∧
        |partialV Dclosed (q.value Dclosed O r phi) (u,V)| ≤ C * |u| ^ (-100 : ℝ)) ∧
      |partialV Dclosed (KFamily.value .radialNull Dclosed O r phi) (u,V)| ≤ C * |u| ^ (-8 : ℝ) := by
    let v := B0.b0vOfV n V
    have hv : v < 0 := B0.b0vOfV_neg hV.2
    have hChart : B0.b0Vchart n v = V := B0.b0Vchart_b0vOfV hn1 hV.2
    have hvc : B0.b0VC n Lambda u ≤ V := (le_max_left _ _).trans hV.1.le
    have hCurve : b0vC n Lambda u ≤ v :=
      (B0.b0Vchart_le_iff hn1 (B0.b0vC_neg n hLambda hu0.2) hv).1 (hChart ▸ hvc)
    have hVE : B0.b0Vchart n vE ≤ V := (le_max_right _ _).trans hV.1.le
    have hvE' : vE ≤ v := (B0.b0Vchart_le_iff hn1 hvE hv).1 (hChart ▸ hVE)
    have hpR : (u,v) ∈ B0.regionII n Lambda uIn := ⟨hu.1,hu0.2,hCurve,hv⟩
    have hIn : B0.toUV n (u,v) ∈ D :=
      ⟨(u,v),bgSource_regionII_subset hn hLambda uIn huBg hpR,rfl⟩
    have hpD : (u,V) ∈ D := by simpa only [B0.toUV,hChart] using hIn
    have hh := HS eps uIn he he16 huS u v hu hvE' hpR
    change (∀ q : KFamily, _) ∧ _ at hh
    have hEq (q : KFamily) := (hFamily q).2 hpD
    have heq : B0.toUV n (u,v) = (u,V) := Prod.ext rfl hChart
    rw [heq] at hh
    exact ⟨fun q => (hEq q).symm ▸ hh.1 q,(hEq .radialNull).symm ▸ hh.2⟩
  refine ⟨fun q => ⟨?_,?_,?_⟩,?_⟩
  · exact source_cone_trace_le hVmin hMap (hFamily q).1.abs (fun V hV => (hrow V hV).1 q |>.1)
  · exact source_cone_trace_le hVmin hMap (hFamily q).1.abs (fun V hV => (hrow V hV).1 q |>.2.1)
  · exact source_cone_trace_le hVmin hMap (hFamily q).1.abs (fun V hV => (hrow V hV).1 q |>.2.2)
  · exact source_cone_trace_le hVmin hMap (hFamily .radialNull).1.abs (fun V hV => (hrow V hV).2)

end CriticalCollapse.MiscBGB
