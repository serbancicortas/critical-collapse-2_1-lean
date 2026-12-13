module

public import CriticalCollapse.Proofs.Prio15.PowerChart
public import CriticalCollapse.Model.DomainOfDependence

@[expose] public section

namespace CriticalCollapse.Prio15
open Set Filter Topology B0 Elem DoubleNull

/-- Analytic helper for Graph node GT-35:
the actual centre chart maps [a,0) onto [V_Gamma(a),0). -/
theorem gt35_centreChart_image {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : a < 0) :
    b0VGamma n '' Ico a 0 = Ico (b0VGamma n a) 0 := by
  have hp := chartExp_pos hn
  have hc : Continuous (b0VGamma n) :=
    (continuous_abs.rpow_const (fun _ => Or.inr hp.le)).neg
  have hz : b0VGamma n 0 = 0 := by
    change -(|(0 : ℝ)| ^ (1 / (2 * (n : ℝ)))) = 0
    rw [abs_zero, Real.zero_rpow hp.ne', neg_zero]
  have hm : StrictMonoOn (b0VGamma n) (Icc a 0) := by
    intro s hs t ht hst
    by_cases ht0 : t = 0
    · rw [ht0, hz]
      exact b0Vchart_neg (by simpa [ht0] using hst)
    · exact (b0Vchart_lt_iff hn (hst.trans_le ht.2) (lt_of_le_of_ne ht.2 ht0)).mpr hst
  simpa only [hz] using hc.continuousOn.image_Ico_of_strictMonoOn ha.le hm

/-- Analytic helper for Graph node GT-35:
from C4 and H'>0 on the entire closed cone, both actual model coordinates
are C4 diffeomorphisms, with the exact closed and half-open ranges. -/
theorem gt35_coordinateDiffeomorphisms {n : ℕ} (hn : 4 ≤ n) {a b : ℝ}
    (ha : a < 0) (hb : 0 < b) {H : ℝ → ℝ}
    (hH : ContDiffOn ℝ 4 H (Icc (b0VGamma n a) b))
    (hpos : ∀ V ∈ Icc (b0VGamma n a) b,
      0 < derivWithin H (Icc (b0VGamma n a) b) V)
    (hvertex : H (b0VGamma n a) = 0) :
    let J := Icc (b0VGamma n a) b
    let f : ℝ → ℝ := fun s => H (b0VGamma n s)
    IsIncrDiffeoOn 4 H (Function.invFunOn H J) J (Icc 0 (H b)) ∧
    IsIncrDiffeoOn 4 f (Function.invFunOn f (Ico a 0)) (Ico a 0) (Ico 0 (H 0)) ∧
    0 < H 0 ∧ H 0 < H b := by
  intro J f
  have hGa : b0VGamma n a < 0 := b0Vchart_neg ha
  have hlen : b0VGamma n a < b := hGa.trans hb
  have hdH := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos
    ordConnected_Icc
    ⟨_, left_mem_Icc.mpr hlen.le, _, right_mem_Icc.mpr hlen.le, hlen.ne⟩
    hH (by norm_num) hpos
  have hHimage : H '' J = Icc 0 (H b) := by
    simpa only [hvertex] using
      hH.continuousOn.image_Icc_of_monotoneOn hlen.le hdH.strictMonoOn.monotoneOn
  have h0J : (0 : ℝ) ∈ J := ⟨hGa.le, hb.le⟩
  have hGJ : b0VGamma n a ∈ J := left_mem_Icc.mpr hlen.le
  have hbJ : b ∈ J := right_mem_Icc.mpr hlen.le
  have ht0 : 0 < H 0 := by
    simpa only [hvertex] using hdH.strictMonoOn hGJ h0J hGa
  have htb : H 0 < H b := hdH.strictMonoOn h0J hbJ hb
  have hf := gt35_negativeCoordinate hn ha hb hH
  have hmaps := gt35_centreChart_mapsTo (n := n) (a := a) (by omega) hb.le
  have hdf := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos
    ordConnected_Ico
    ⟨a, ⟨le_rfl, ha⟩, a / 2, ⟨by linarith, by linarith⟩, by linarith⟩
    hf.1 (by norm_num) (fun s hs => by
      rw [hf.2 s hs]
      exact mul_pos (hpos _ (hmaps hs)) (mul_pos (by positivity)
        (Real.rpow_pos_of_pos (abs_pos.mpr hs.2.ne) _)))
  have hfimage : f '' Ico a 0 = Ico 0 (H 0) := by
    change (H ∘ b0VGamma n) '' Ico a 0 = _
    rw [image_comp, gt35_centreChart_image (by omega) ha]
    have hc : ContinuousOn H (Icc (b0VGamma n a) 0) :=
      hH.continuousOn.mono (fun _ hs => ⟨hs.1, hs.2.trans hb.le⟩)
    simpa only [hvertex] using hc.image_Ico_of_strictMonoOn hGa.le
      (hdH.strictMonoOn.mono (fun _ hs => ⟨hs.1, hs.2.trans hb.le⟩))
  rw [hHimage] at hdH
  change IsIncrDiffeoOn 4 f _ _ (f '' Ico a 0) at hdf
  rw [hfimage] at hdf
  exact ⟨hdH, hdf, ht0, htb⟩

/-- Analytic helper for Graph node GT-35:
the actual mixed-chart domain maps onto the whole model triangle truncated
only by u_model<t0, with t0=H(0) and 2r_in=H(b). -/
theorem gt35_modelDomain {n : ℕ} (hn : 4 ≤ n) {a b : ℝ}
    (ha : a < 0) (hb : 0 < b) {H : ℝ → ℝ}
    (hH : ContDiffOn ℝ 4 H (Icc (b0VGamma n a) b))
    (hpos : ∀ V ∈ Icc (b0VGamma n a) b,
      0 < derivWithin H (Icc (b0VGamma n a) b) V)
    (hvertex : H (b0VGamma n a) = 0) :
    (fun q : ℝ × ℝ => (H (b0VGamma n q.1), H q.2)) '' b0P n a b =
      {p ∈ domainOfDependence (H b / 2) | p.1 < H 0} := by
  obtain ⟨hdH, hdf, -, -⟩ := gt35_coordinateDiffeomorphisms hn ha hb hH hpos hvertex
  have hmaps := gt35_centreChart_mapsTo (n := n) (a := a) (by omega) hb.le
  have hJ : ∀ q ∈ b0P n a b, q.2 ∈ Icc (b0VGamma n a) b := by
    intro q hq
    exact ⟨(hmaps ⟨hq.1, hq.2.1⟩).1.trans hq.2.2.1, hq.2.2.2⟩
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hqI : q.1 ∈ Ico a 0 := ⟨hq.1, hq.2.1⟩
    have hfq := hdf.mapsTo hqI
    have hHq := hdH.mapsTo (hJ q hq)
    refine ⟨⟨hfq.1, ?_, ?_⟩, hfq.2⟩
    · exact hdH.strictMonoOn.monotoneOn (hmaps hqI) (hJ q hq) hq.2.2.1
    · change H q.2 ≤ 2 * (H b / 2)
      linarith [hHq.2]
  · rintro ⟨hpT, hpt⟩
    have hpI : p.1 ∈ Ico 0 (H 0) := ⟨hpT.1, hpt⟩
    have hpJ : p.2 ∈ Icc 0 (H b) := ⟨hpT.1.trans hpT.2.1, by
      have h := hpT.2.2
      change p.2 ≤ 2 * (H b / 2) at h
      linarith⟩
    let u := Function.invFunOn (fun s => H (b0VGamma n s)) (Ico a 0) p.1
    let V := Function.invFunOn H (Icc (b0VGamma n a) b) p.2
    have hu := hdf.mapsTo_inv hpI
    have hV := hdH.mapsTo_inv hpJ
    have hfu := hdf.rightInvOn hpI
    have hHV := hdH.rightInvOn hpJ
    change H (b0VGamma n u) = p.1 at hfu
    change H V = p.2 at hHV
    refine ⟨(u, V), ⟨hu.1, hu.2, ?_, hV.2⟩, ?_⟩
    · apply (hdH.strictMonoOn.le_iff_le (hmaps hu) hV).mp
      rw [hfu, hHV]
      exact hpT.2.1
    · exact Prod.ext hfu hHV

end CriticalCollapse.Prio15
