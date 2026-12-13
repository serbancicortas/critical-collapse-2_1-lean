module

public import CriticalCollapse.Proofs.Rii283.CurveInputs
public import CriticalCollapse.Proofs.Rii283.BoundaryControl

@[expose] public section

namespace CriticalCollapse.Prio12
open Set
open scoped ContDiff

/-- RR-64-A (B2), RR-64A-CLOSE §2.2. The actual closed Region I
matching curve supplies C¹ scalar and weighted outgoing traces in
their respective coordinates. -/
theorem rr64A_closedCurveTraces {c Λ uIn t : ℝ} (hc : c ≠ 0) (hΛ : Λ < 0)
    (hut : uIn ≤ t) (ht : t < 0) {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D) (hφ : ContDiffOn ℝ 2 φ D)
    (hcurve : ∀ u ∈ Icc uIn t, (u,vCurve c Λ u) ∈ D ∧
      0 < r (u,vCurve c Λ u) ∧ 0 < partialV D r (u,vCurve c Λ u)) :
    let θC := fun v => Real.sqrt (r (uCurve c Λ v,v)) *
      partialV D φ (uCurve c Λ v,v) / partialV D r (uCurve c Λ v,v)
    let φC := fun u => φ (u,vCurve c Λ u)
    ContDiffOn ℝ 1 θC (Icc (vCurve c Λ uIn) (vCurve c Λ t)) ∧
    ContDiffOn ℝ 1 φC (Icc uIn t) := by
  intro θC φC
  have hc0 := sq_pos_of_ne_zero hc
  have hK := Riid288.curveK_pos c hΛ
  have hmono : StrictMonoOn (vCurve c Λ) (Iio 0) := by
    intro x hx y hy hxy
    rw [Riid288.vCurve_eq hc0,Riid288.vCurve_eq hc0,abs_of_neg hx,abs_of_neg hy]
    exact neg_lt_neg (mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow (neg_nonneg.mpr hy.le) (neg_lt_neg hxy)
        (by positivity : 0 < c^2+2)) hK)
  have hvEnd : vCurve c Λ t < 0 := by
    rw [Riid288.vCurve_eq hc0]
    exact neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) _))
  have hvc : ContDiffOn ℝ 1 (vCurve c Λ) (Iio 0) := by
    apply (XiOde.sourceCurve_C1 (Riid288.curveK c Λ) c).congr
    intro u hu
    rw [Riid288.vCurve_eq hc0]
    simp [XiOde.sourceCurve,abs_of_neg hu]
  have huc : ContDiffOn ℝ 1 (uCurve c Λ) (Iio 0) := by
    have ha : ContDiffOn ℝ ∞ (fun v : ℝ => |v|) (Iio 0) :=
      contDiffOn_id.neg.congr (fun v hv => abs_of_neg hv)
    have hK' := RiiX2.curveK_pos (q := c^2) (abs_pos.mpr hΛ.ne)
    have hnz : ∀ v ∈ Iio (0 : ℝ), |v| ≠ 0 := fun v hv => abs_ne_zero.mpr hv.ne
    have hh : ContDiffOn ℝ 1 (RiiX2.curveU |Λ| (c^2)) (Iio 0) :=
      (((ha.div_const _).rpow_const_of_ne (fun v hv => div_ne_zero (hnz v hv) hK'.ne')).neg).of_le
        (by simp)
    exact hh.congr (fun v hv => Mixed204.uCurve_eq_curveU hΛ.ne hc0 hv)
  have hmap (v : ℝ) (hv : v ∈ Icc (vCurve c Λ uIn) (vCurve c Λ t)) :
      (uCurve c Λ v,v) ∈ D ∧ 0 < r (uCurve c Λ v,v) ∧ 0 < partialV D r (uCurve c Λ v,v) := by
    have hv0 := hv.2.trans_lt hvEnd
    have hu : uCurve c Λ v < 0 := by
      rw [Riid288.uCurve_eq hc0 hΛ]
      exact neg_neg_of_pos (mul_pos (Real.rpow_pos_of_pos hK _)
        (Real.rpow_pos_of_pos (abs_pos.mpr hv0.ne) _))
    have heq := Riid288.vCurve_uCurve hc0 hΛ hv0
    have hlo : uIn ≤ uCurve c Λ v := by
      by_contra! h
      have huIn : uIn < 0 := hut.trans_lt ht
      exact (not_lt_of_ge hv.1) (heq ▸ hmono hu huIn h)
    have hhi : uCurve c Λ v ≤ t := by
      by_contra! h
      exact (not_lt_of_ge hv.2) (heq ▸ hmono ht hu h)
    simpa only [heq] using hcurve (uCurve c Λ v) ⟨hlo,hhi⟩
  have hpair : ContDiffOn ℝ 1 (fun v => (uCurve c Λ v,v))
      (Icc (vCurve c Λ uIn) (vCurve c Λ t)) :=
    (huc.mono fun _ hv => hv.2.trans_lt hvEnd).prodMk contDiffOn_id
  have hmapV : MapsTo (fun v => (uCurve c Λ v,v)) (Icc (vCurve c Λ uIn) (vCurve c Λ t)) D :=
    fun v hv => (hmap v hv).1
  have hrv := DoubleNull.contDiffOn_partialV (n := 1) hr hD
  have hφv := DoubleNull.contDiffOn_partialV (n := 1) hφ hD
  refine ⟨((((hr.of_le (by norm_num)).comp hpair hmapV).sqrt
    (fun v hv => (hmap v hv).2.1.ne')).mul (hφv.comp hpair hmapV)).div
      (hrv.comp hpair hmapV) (fun v hv => (hmap v hv).2.2.ne'),?_⟩
  exact (hφ.of_le (by norm_num)).comp
    (contDiffOn_id.prodMk (hvc.mono fun _ hu => hu.2.trans_lt ht))
    (fun u hu => (hcurve u hu).1)

end CriticalCollapse.Prio12
