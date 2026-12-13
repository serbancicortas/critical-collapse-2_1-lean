module

public import CriticalCollapse.Proofs.Rii283.CurveInputs
public import CriticalCollapse.Proofs.Riixi300.RiiXi

@[expose] public section
namespace CriticalCollapse.RrChainC

open Set Riid288 Riixi300
open scoped ContDiff

/-- RR-64-B1, RR64B-CLOSE §3.1. The approximate scalar's two
matching traces have the needed regularity on the entire clipped
curve. Their differentiability at the outgoing endpoint uses only
the within-domain derivatives of the given solution. -/
theorem rr64b1_clippedTraceRegularity {d Λ uIn t : ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : d ≠ 0) (hΛ : Λ < 0) (hIn : uIn ≤ t) (ht : t < 0)
    (hSol : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hRows : ∀ u ∈ Icc uIn t,
      let z := (u,vCurve d Λ u)
      z ∈ D ∧ 0 < r z ∧ 0 < partialV D r z) :
    let S := Icc uIn t
    let J := Icc (vCurve d Λ uIn) (vCurve d Λ t)
    let Θ := fun v => Real.sqrt (r (uCurve d Λ v,v)) *
      partialV D φ (uCurve d Λ v,v) / partialV D r (uCurve d Λ v,v)
    let Φ := fun u => φ (u,vCurve d Λ u)
    ContDiffOn ℝ 1 Θ J ∧ ContDiffOn ℝ 2 Φ S := by
  intro S J Θ Φ
  have hd₂ := sq_pos_of_ne_zero hd
  have hK := RiiX2.curveK_pos (q := d^2) (abs_pos.mpr hΛ.ne)
  have hvneg : vCurve d Λ t < 0 := by
    rw [vCurve_eq hd₂]
    exact neg_neg_of_pos (mul_pos (curveK_pos d hΛ)
      (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) _))
  have hv (v : ℝ) (hv : v ∈ J) : v < 0 := hv.2.trans_lt hvneg
  have hvc : ContDiffOn ℝ 2 (vCurve d Λ) S := by
    have ha : ContDiffOn ℝ 2 (fun u : ℝ => |u|) S :=
      contDiffOn_id.neg.congr (fun u hu => abs_of_neg (hu.2.trans_lt ht))
    have hpow : ContDiffOn ℝ 2 (fun u => -(curveK d Λ * |u|^(d^2+2))) S :=
      (contDiffOn_const.mul (ha.rpow_const_of_ne
        (fun u hu => abs_ne_zero.mpr (hu.2.trans_lt ht).ne))).neg
    exact hpow.congr (fun u _ => vCurve_eq hd₂ u)
  have huc : ContDiffOn ℝ 1 (uCurve d Λ) J := by
    have ha : ContDiffOn ℝ ∞ (fun v : ℝ => |v|) J :=
      contDiffOn_id.neg.congr (fun v hv' => abs_of_neg (hv v hv'))
    have hnz : ∀ v ∈ J, |v| ≠ 0 := fun v hv' => abs_ne_zero.mpr (hv v hv').ne
    have hh : ContDiffOn ℝ 1 (RiiX2.curveU |Λ| (d ^ 2)) J :=
      (((ha.div_const _).rpow_const_of_ne
        (fun v hv' => div_ne_zero (hnz v hv') hK.ne')).neg).of_le (by simp)
    exact hh.congr (fun v hv' => Mixed204.uCurve_eq_curveU hΛ.ne hd₂ (hv v hv'))
  have hCurveV (v : ℝ) (hv' : v ∈ J) :
      (uCurve d Λ v,v) ∈ D ∧ 0 < r (uCurve d Λ v,v) ∧
        0 < partialV D r (uCurve d Λ v,v) := by
    have huv : uCurve d Λ v ∈ S := by
      have hlo := (xi_vCurve_le_iff_le_uCurve hd hΛ (hIn.trans_lt ht) (hv v hv')).mp hv'.1
      have hhi : uCurve d Λ v ≤ t := by
        by_contra! h
        have hrev := (xi_vCurve_le_iff_le_uCurve hd hΛ ht (hv v hv')).mpr h.le
        rw [hv'.2.antisymm hrev,uCurve_vCurve hd₂ hΛ ht] at h
        exact (lt_irrefl _) h
      exact ⟨hlo,hhi⟩
    simpa only [vCurve_uCurve hd₂ hΛ (hv v hv')] using hRows (uCurve d Λ v) huv
  have hPairV : ContDiffOn ℝ 1 (fun v => (uCurve d Λ v,v)) J :=
    huc.prodMk contDiffOn_id
  have hmV : MapsTo (fun v => (uCurve d Λ v,v)) J D :=
    fun v hv' => (hCurveV v hv').1
  have hr : ContDiffOn ℝ 1 r D := hSol.2.2.2.1.of_le (by norm_num)
  have hrV : ContDiffOn ℝ 1 (partialV D r) D :=
    DoubleNull.contDiffOn_partialV (hSol.2.2.2.1.of_le (by norm_num)) hSol.2.1
  have hφV : ContDiffOn ℝ 1 (partialV D φ) D :=
    DoubleNull.contDiffOn_partialV hSol.2.2.2.2.1 hSol.2.1
  refine ⟨((((hr.comp hPairV hmV).sqrt (fun v hv' => (hCurveV v hv').2.1.ne')).mul
    (hφV.comp hPairV hmV)).div (hrV.comp hPairV hmV)
      (fun v hv' => (hCurveV v hv').2.2.ne')),?_⟩
  exact hSol.2.2.2.2.1.comp (contDiffOn_id.prodMk hvc) (fun u hu => (hRows u hu).1)

end CriticalCollapse.RrChainC
