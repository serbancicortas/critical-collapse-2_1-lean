module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripSourceSlice
public import CriticalCollapse.Proofs.MiscBGB.FirstStripDomain
public import CriticalCollapse.Proofs.MiscBGB.FirstStripBackground
public import CriticalCollapse.Proofs.MiscBGB.FirstStripBackgroundWeight

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set Gt36 B0 Elem NCData

/-- IIF-GAM background restriction (II-F-CLOSE sections 2.1 and 5):
the landed first-strip background, true radial positivity, width,
and W majorant hold with the derivatives taken on the same first
strip used by the epsilon difference operator. -/
theorem iifGam_background_on_source_strip {n : ℕ} (hn : 4 ≤ n)
    {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U E A Z : ℝ, 0 < U ∧ U ≤ 1 ∧ 0 < E ∧ E ≤ 1/16 ∧ 0 < A ∧ 0 < Z ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ eps, 0 < eps → eps ≤ E → uIn < Elem.uEps eps →
      let S := firstStripCommonDomain n (b0c n) Λ eps uIn
      let O := bgCommonLapse hn hΛ uIn
      let r := bgCommonRadius hn hΛ uIn
      let φ := bgCommonScalar hn hΛ uIn
      IsDoubleNullSolution 2 Λ S O r φ ∧
      S ⊆ closure (interior S) ∧
      ∀ p ∈ S,
        p.1 ≤ Elem.uEps eps ∧ p.2 < 0 ∧
        0 < |p.1| ∧ |p.1| ≤ 1 ∧ 0 < |p.2| ∧ |p.2| ≤ 1 ∧
        |p.2| ≤ Z * |p.1|^((b0c n^2+2)/(2*(n:ℝ))) ∧
        |p.1|/3 ≤ r p ∧ 0 < partialV S r p ∧
        bondiGamma S O r p * r p / partialV S r p ≤
          A * |p.1|^(b0c n^2+1) / (|p.1|^(b0c n^2+2)+|p.2|^(2*(n:ℝ)-1))^2 ∧
        |partialV S φ p| ≤ A * (|p.2|^((n:ℝ)-1)*|p.1|^(-1/2:ℝ)+|p.1|^(b0c n^2+1)) := by
  obtain ⟨UB,hUB,_,_,EB,hEB,_,CB,hCB,HB⟩ := iifBg hn hΛ
  obtain ⟨UW,hUW,_,_,EW,hEW,_,CW,hCW,HW⟩ := iifBg_firstStrip_W_bound hn hΛ
  obtain ⟨UG,EG,Z,_,_,hUG,hUG1,hUGS,hEG,hEG16,hZ,_,_,HG⟩ := firstStrip_actual_slice_geometry hn hΛ
  let U := min UG (min UB UW)
  let E := min EG (min EB EW)
  let A := CB+CW
  have hU : 0 < U := lt_min hUG (lt_min hUB hUW)
  have hE : 0 < E := lt_min hEG (lt_min hEB hEW)
  have hU1 : U ≤ 1 := (min_le_left _ _).trans hUG1
  have hE16 : E ≤ 1/16 := (min_le_left _ _).trans hEG16
  refine ⟨U,E,A,Z,hU,hU1,hE,hE16,add_pos hCB hCW,hZ,?_⟩
  intro uIn huIn eps he heE huStrict S O r φ
  have member {T : ℝ} (hT : U ≤ T) : uIn ∈ Ico (-T) 0 :=
    ⟨by linarith only [hT,huIn.1],huIn.2⟩
  have huG := member (min_le_left UG (min UB UW))
  have huB := member ((min_le_right UG (min UB UW)).trans (min_le_left UB UW))
  have huW := member ((min_le_right UG (min UB UW)).trans (min_le_right UB UW))
  have huS := member ((min_le_left UG (min UB UW)).trans hUGS)
  have heG := heE.trans (min_le_left EG (min EB EW))
  have heB := heE.trans ((min_le_right EG (min EB EW)).trans (min_le_left EB EW))
  have heW := heE.trans ((min_le_right EG (min EB EW)).trans (min_le_right EB EW))
  have he16 := heE.trans hE16
  have hgeom := firstStripCommonDomain_geometry hn (b0Par_c_sq n hn) hΛ he he16 huStrict
  let D := B0.toUV n '' B0.b0D uIn
  have hBg := bgSource_common_chart_solution hn hΛ uIn huS 2 le_rfl
  have hce : cEps (b0c n) eps ≠ 0 := mul_ne_zero (by linarith only [he16]) (b0Par_c_pos n hn).ne'
  have hvE := vCurveEps_neg (b0c n) Λ eps _ hΛ hce (Elem.uEps_neg he)
  have hAt (u v : ℝ) (hu : u ∈ Icc uIn (Elem.uEps eps))
      (hlo : vCurveEps (b0c n) Λ eps u ≤ v)
      (hhi : v ≤ vCurveEps (b0c n) Λ eps (Elem.uEps eps)) :=
    HG eps uIn u v he heG huG hu hlo hhi
  have hInc : S ⊆ D := by
    rintro _ ⟨⟨u,v⟩,h,rfl⟩
    have hg := hAt u v h.1 h.2.1 h.2.2
    have hv := B0.b0Vchart_neg (n := n) (h.2.2.trans_lt hvE)
    have hh := (hg.2.2.2.2.2.2.2.2 _ ⟨le_rfl,hg.2.2.2.1⟩).1
    simpa only [B0.toUV,abs_of_neg hv,neg_neg] using hh
  refine ⟨Model2.isDoubleNullSolution_mono hBg hInc hgeom.1,hgeom.2,?_⟩
  rintro _ ⟨⟨u,v⟩,h,rfl⟩
  let p := B0.toUV n (u,v)
  have hp : p ∈ S := ⟨(u,v),h,rfl⟩
  have hg := hAt u v h.1 h.2.1 h.2.2
  have hb := (HB eps uIn he heB huB).1 u v h.1 h.2.1 h.2.2
  have hw := HW eps uIn he heW huW u v h.1 h.2.1 h.2.2
  have hv := B0.b0Vchart_neg (n := n) (h.2.2.trans_lt hvE)
  have hRV : partialV S r p = partialV D r p :=
    Model2.partialV_subset hInc hgeom.1 hp
      (hBg.2.2.2.1.differentiableOn (by norm_num) p (hInc hp))
  have hPV : partialV S φ p = partialV D φ p :=
    Model2.partialV_subset hInc hgeom.1 hp
      (hBg.2.2.2.2.1.differentiableOn (by norm_num) p (hInc hp))
  have hPos := (hg.2.2.2.2.2.2.2.2 _ ⟨le_rfl,hg.2.2.2.1⟩).2.2
  have hV := hg.2.2.2.1.trans hg.2.2.2.2.1
  have hWidth := hg.2.2.2.1.trans hg.2.2.2.2.2.2.1
  refine ⟨h.1.2,hv,hg.1,hg.2.1,hg.2.2.1,hV,hWidth,hb.1,?_,?_,?_⟩
  · rw [show partialV S r (B0.toUV n (u,v)) = _ from hRV]
    rw [abs_of_neg hv,neg_neg] at hPos
    exact hPos
  · change bondiGamma S O r p * r p / partialV S r p ≤ _
    unfold bondiGamma
    rw [hRV]
    exact hw.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCB.le) (by positivity)) (by positivity))
  · change |partialV S φ p| ≤ _
    rw [hPV]
    exact hb.2.2.2.2.2.2.2.2.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCW.le) (by positivity))

end CriticalCollapse.MiscBGB
