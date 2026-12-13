module

public import CriticalCollapse.Proofs.MiscBGB.SecondStripConeSlope
public import CriticalCollapse.Proofs.MiscBGB.SecondStripBackgroundI
public import CriticalCollapse.Proofs.MiscBGB.FirstStripCurveSize

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set Filter Topology B0 Elem NCData

/-- S2-K20 background half (BDFAM-CLOSE section 2.6): all sharp
Bondi slopes hold on the entire physical second strip, including its
Region I portion and its cone endpoint, for one selected closed
background and one coefficient before the cone and epsilon. -/
theorem bgCommon_secondStrip_slopes {n : ℕ} (hn : 4 ≤ n)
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
        ∀ eps u v : ℝ, 0 < eps → eps ≤ 1 / 16 → u ∈ Icc uIn (Elem.uEps eps) →
          vCurveEps (b0c n) Lambda eps (Elem.uEps eps) ≤ v → v ≤ 0 →
          let P := B0.toUV n (u,v)
          (∀ q : KFamily,
            |partialV Dclosed (q.value Dclosed O r phi) P| ≤ C * |u| ^ (-12 : ℝ) ∧
            |partialV Dclosed (q.value Dclosed O r phi) P| ≤ C * |u| ^ (-20 : ℝ) ∧
            |partialV Dclosed (q.value Dclosed O r phi) P| ≤ C * |u| ^ (-100 : ℝ)) ∧
          |partialV Dclosed (KFamily.value .radialNull Dclosed O r phi) P| ≤ C * |u| ^ (-8 : ℝ) := by
  obtain ⟨UX,hUX,hUX1,hUXS,CE,hCE,HX⟩ := bgCommon_secondStrip_cone_slopes hn hLambda
  obtain ⟨UR,hUR,_,_,HR⟩ := bgCommon_radial_positive hn hLambda
  obtain ⟨US,hUS,_,_,C,hC,HS⟩ := bgCommon_secondStrip_regionII_slopes hn hLambda
  obtain ⟨B,hB,HB⟩ := secondStrip_uniform_source_width hn (b0Par_c_sq n hn) hLambda
  obtain ⟨UI,hUI,_,_,CI,hCI,HI⟩ := bgCommon_regionI_slopes hn hLambda hB
  obtain ⟨UW,hUW,_,HW⟩ := epsilon_curve_sixth hn (b0Par_c_sq n hn) hLambda
  let U := min (min UX (min UR US)) (min UI UW)
  have hU : 0 < U := lt_min (lt_min hUX (lt_min hUR hUS)) (lt_min hUI hUW)
  have hX : U ≤ min UX (min UR US) := min_le_left _ _
  have hY : U ≤ min UI UW := min_le_right _ _
  have hUX' : U ≤ UX := hX.trans (min_le_left _ _)
  have hUR' : U ≤ UR := hX.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUS' : U ≤ US := hX.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hUI' : U ≤ UI := hY.trans (min_le_left _ _)
  have hUW' : U ≤ UW := hY.trans (min_le_right _ _)
  let C' := C + CI + CE
  have hC' : 0 < C' := add_pos (add_pos hC hCI) hCE
  have hC1 : C ≤ C' := by dsimp [C']; linarith
  have hC2 : CI ≤ C' := by dsimp [C']; linarith
  have hC3 : CE ≤ C' := by dsimp [C']; linarith
  refine ⟨U,hU,hUX'.trans hUX1,hUX'.trans hUXS,C',hC',?_⟩
  intro uIn huIn D Dclosed
  have huX : uIn ∈ Ico (-UX) 0 := ⟨by linarith only [huIn.1,hUX'],huIn.2⟩
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith only [huIn.1,hUR'],huIn.2⟩
  have huS : uIn ∈ Ico (-US) 0 := ⟨by linarith only [huIn.1,hUS'],huIn.2⟩
  have huBg : uIn ∈ Ico (-bgSourceCutoff hn hLambda) 0 :=
    ⟨by linarith only [huX.1,hUXS],huIn.2⟩
  obtain ⟨O,r,phi,hSol,hEqO,hEqr,hEqphi,hCone⟩ := HX uIn huX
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
      have hvc := B0.b0Vchart_neg (n := n) (b0vC_neg n hLambda hu.2)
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
  intro eps u v he he16 hu hvE' hv P
  have hu0 : u ∈ Ico uIn 0 := ⟨hu.1,hu.2.trans_lt (Elem.uEps_neg he)⟩
  have hup := abs_pos.mpr hu0.2.ne
  have hu1 : |u| ≤ 1 := by
    rw [abs_of_neg hu0.2]
    linarith only [hu.1,huX.1,hUX1]
  have widen {x A e : ℝ} (hA : A ≤ C') (hx : x ≤ A*|u|^e) : x ≤ C'*|u|^e :=
    hx.trans (mul_le_mul_of_nonneg_right hA (by positivity))
  rcases hv.lt_or_eq with hvn | hv0
  · have huSix := HW eps uIn (Elem.uEps eps) he he16
        (by rw [abs_of_neg huIn.2]; linarith only [huIn.1,hUW'])
        ⟨hu.1.trans hu.2,le_rfl⟩
    have hvSix : |v| ≤ |u|/6 := by
      have hvE0 : vCurveEps (b0c n) Lambda eps (Elem.uEps eps) < 0 :=
        hvE'.trans_lt hvn
      rw [abs_of_neg hvE0,abs_of_neg (Elem.uEps_neg he)] at huSix
      rw [abs_of_neg hvn,abs_of_neg hu0.2]
      linarith only [huSix,hu.2,hvE']
    have huv : u ≤ v := by
      rw [abs_of_neg hvn,abs_of_neg hu0.2] at hvSix
      linarith only [hvSix,hu0.2]
    have hp : P ∈ D := ⟨(u,v),⟨hu.1,huv,hvn⟩,rfl⟩
    rcases le_total v (b0vC n Lambda u) with hlo | hlo
    · have hI : (u,v) ∈ B0.regionI n Lambda uIn := ⟨hu.1,hu0.2,huv,hlo⟩
      have hc : 0 < b0c n ^ 2 := sq_pos_of_pos (b0Par_c_pos n hn)
      have hexp : 1 + alphaC (b0c n) / b0c n ^ 2 = b0c n ^ 2 + 2 := by
        rw [alphaC,mul_div_cancel_left₀ _ hc.ne']
        ring
      have hreg : B0.regionI n Lambda uIn = CriticalCollapse.regionI (b0c n) Lambda uIn := by
        simp only [B0.regionI,CriticalCollapse.regionI,b0vC,b0K,b0z,zC,hexp,neg_mul]
      rw [hreg,Ria279.regionI_eq_regionK hc] at hI
      have hK := u9Bg_original_subset hLambda hI
      have huI : uIn ∈ Ico (-UI) 0 := ⟨by linarith only [huIn.1,hUI'],huIn.2⟩
      have hw := HB eps u v he he16 hu.2 hvn hvE'
      have hSl := HI uIn huI (u,v) hK hvSix hw
      refine ⟨fun q => ?_,?_⟩
      · have hh := widen hC2 ((hFamily q).2 hp ▸ hSl.1 q)
        exact ⟨hh,s2K20_weakenPowers hup hu1 hC'.le hh⟩
      · exact widen hC2 ((hFamily .radialNull).2 hp ▸ hSl.2)
    · have hII : (u,v) ∈ B0.regionII n Lambda uIn := ⟨hu.1,hu0.2,hlo,hvn⟩
      have hh := HS eps uIn he he16 huS u v hu hvE' hII
      refine ⟨fun q => ⟨?_,?_,?_⟩,?_⟩
      · exact widen hC1 ((hFamily q).2 hp ▸ (hh.1 q).1)
      · exact widen hC1 ((hFamily q).2 hp ▸ (hh.1 q).2.1)
      · exact widen hC1 ((hFamily q).2 hp ▸ (hh.1 q).2.2)
      · exact widen hC1 ((hFamily .radialNull).2 hp ▸ hh.2)
  have hP : P = (u,0) := by
    change (u,B0.b0Vchart n v) = (u,0)
    have hnR : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hne : (1/(2*(n:ℝ))) ≠ 0 := by positivity
    rw [hv0,B0.b0Vchart,abs_zero,Real.zero_rpow hne,neg_zero]
  rw [hP]
  have hh := hCone eps u he he16 hu
  exact ⟨fun q => ⟨widen hC3 (hh.1 q).1,widen hC3 (hh.1 q).2.1,
    widen hC3 (hh.1 q).2.2⟩,widen hC3 hh.2⟩

end CriticalCollapse.MiscBGB
