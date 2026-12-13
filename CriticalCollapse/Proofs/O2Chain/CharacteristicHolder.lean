module

public import CriticalCollapse.Proofs.O2Chain.CharacteristicMeasure

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph node O2-MJ (RR-O2 §4.3, T2/T3): weighted Cauchy--Schwarz
on the actual characteristic region, retaining the source horizontal power
and arbitrary nonnegative vertical Jacobian. All L2 and integrability facts
follow from continuity on that compact region. -/
theorem o2Mj_characteristicHolder {c Λ a v q : ℝ}
    (hc : 0 < c ^ 2) (hΛ : Λ < 0) (ha : a < 0) (hv : v < 0)
    (f h : ℝ × ℝ → ℝ) (j : ℝ → ℝ)
    (hf : ContinuousOn f (characteristicRegion c Λ a v))
    (hh : ContinuousOn h (characteristicRegion c Λ a v))
    (hj : ContinuousOn j (Icc (vCurve c Λ a) v))
    (hj0 : ∀ t ∈ Icc (vCurve c Λ a) v, 0 ≤ j t) :
    (∫ s in Icc a (uCurve c Λ v), ∫ t in Icc (vCurve c Λ s) v,
      j t * |f (s, t) * h (s, t)|) ≤
      Real.sqrt (∫ s in Icc a (uCurve c Λ v), ∫ t in Icc (vCurve c Λ s) v,
        j t * |s| ^ q * f (s, t) ^ 2) *
      Real.sqrt (∫ s in Icc a (uCurve c Λ v), ∫ t in Icc (vCurve c Λ s) v,
        j t * |s| ^ (-q) * h (s, t) ^ 2) := by
  let R := characteristicRegion c Λ a v
  let μ := (volume.prod volume).restrict R
  have hRc : IsCompact R := o2Mj_characteristicCompact hc hΛ ha hv
  have hb : uCurve c Λ v < 0 := by
    rw [Riid288.uCurve_eq hc hΛ]
    exact neg_neg_of_pos (mul_pos
      (Real.rpow_pos_of_pos (Riid288.curveK_pos c hΛ) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _))
  have hs0 (p : ℝ × ℝ) (hp : p ∈ R) : 0 < |p.1| :=
    abs_pos.mpr (hp.2.1.trans_lt hb).ne
  have hmap : MapsTo Prod.snd R (Icc (vCurve c Λ a) v) := by
    intro p hp
    have hlo := (o2Mj_curveMonotone hc hΛ).monotoneOn ha.le
      (hp.2.1.trans_lt hb).le hp.1
    exact ⟨hlo.trans hp.2.2.1, hp.2.2.2⟩
  have hJ : ContinuousOn (fun p : ℝ × ℝ => j p.2) R :=
    hj.comp continuous_snd.continuousOn hmap
  have hW (d : ℝ) : ContinuousOn (fun p : ℝ × ℝ => |p.1| ^ d) R :=
    continuous_fst.abs.continuousOn.rpow_const (fun p hp => Or.inl (hs0 p hp).ne')
  let F := fun p : ℝ × ℝ => Real.sqrt (j p.2) * f p
  let H := fun p : ℝ × ℝ => Real.sqrt (j p.2) * h p
  have hF : ContinuousOn F R := hJ.sqrt.mul hf
  have hH : ContinuousOn H R := hJ.sqrt.mul hh
  have hFd : ContinuousOn (fun p => F p / Real.sqrt (|p.1| ^ (-q))) R :=
    hF.div (hW _).sqrt
      (fun p hp => (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (hs0 p hp) _)).ne')
  have hHm : ContinuousOn (fun p => Real.sqrt (|p.1| ^ (-q)) * H p) R :=
    (hW _).sqrt.mul hH
  have hFL : MemLp (fun p => F p / Real.sqrt (|p.1| ^ (-q))) 2 μ :=
    (memLp_two_iff_integrable_sq (hFd.integrableOn_compact hRc).aestronglyMeasurable).mpr
      ((hFd.pow 2).integrableOn_compact hRc)
  have hHL : MemLp (fun p => Real.sqrt (|p.1| ^ (-q)) * H p) 2 μ :=
    (memLp_two_iff_integrable_sq (hHm.integrableOn_compact hRc).aestronglyMeasurable).mpr
      ((hHm.pow 2).integrableOn_compact hRc)
  have hcs := o2Mj_mixedEnergy (μ := μ)
    (by filter_upwards [ae_restrict_mem hRc.measurableSet] with p hp
        exact Real.rpow_pos_of_pos (hs0 p hp) (-q)) hFL hHL
  have heqP : (∫ p, |F p * H p| ∂μ) = ∫ p, j p.2 * |f p * h p| ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hRc.measurableSet] with p hp
    have heq : F p * H p = j p.2 * (f p * h p) := by
      dsimp [F, H]
      calc
        _ = (Real.sqrt (j p.2)) ^ 2 * (f p * h p) := by ring
        _ = _ := by rw [Real.sq_sqrt (hj0 p.2 (hmap hp))]
    rw [heq, abs_mul, abs_of_nonneg (hj0 p.2 (hmap hp))]
  have heqF : (∫ p, F p ^ 2 / |p.1| ^ (-q) ∂μ) =
      ∫ p, j p.2 * |p.1| ^ q * f p ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hRc.measurableSet] with p hp
    dsimp [F]
    rw [mul_pow, Real.sq_sqrt (hj0 p.2 (hmap hp)),
      Real.rpow_neg (abs_nonneg _), div_inv_eq_mul]
    ring
  have heqH : (∫ p, |p.1| ^ (-q) * H p ^ 2 ∂μ) =
      ∫ p, j p.2 * |p.1| ^ (-q) * h p ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hRc.measurableSet] with p hp
    dsimp [H]
    rw [mul_pow, Real.sq_sqrt (hj0 p.2 (hmap hp))]
    ring
  rw [heqP, heqF, heqH] at hcs
  have hP : ContinuousOn (fun p => j p.2 * |f p * h p|) R := hJ.mul (hf.mul hh).abs
  have hE : ContinuousOn (fun p => j p.2 * |p.1| ^ q * f p ^ 2) R :=
    (hJ.mul (hW q)).mul (hf.pow 2)
  have hD : ContinuousOn (fun p => j p.2 * |p.1| ^ (-q) * h p ^ 2) R :=
    (hJ.mul (hW (-q))).mul (hh.pow 2)
  change (∫ p in R, _ ∂(volume.prod volume)) ≤
    Real.sqrt (∫ p in R, _ ∂(volume.prod volume)) *
      Real.sqrt (∫ p in R, _ ∂(volume.prod volume)) at hcs
  rw [o2Mj_characteristicIntegral hc hΛ ha hv _ hP,
    o2Mj_characteristicIntegral hc hΛ ha hv _ hE,
    o2Mj_characteristicIntegral hc hΛ ha hv _ hD] at hcs
  exact hcs

end CriticalCollapse.O2Chain
