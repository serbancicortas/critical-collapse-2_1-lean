module

public import CriticalCollapse.Proofs.O2Chain.ChartProducts
public import CriticalCollapse.Proofs.O2Chain.CharacteristicDual

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph node O2-MJ (RR-O2 §4.3): integrate the exact scalar T1--T4
decomposition on the true characteristic region. Continuity there supplies
all four integrability statements. The bounded chart factor is retained as
one common coefficient in the three energy terms. -/
theorem o2Mj_scalarTriangle {c Λ a v ε K : ℝ}
    (hc : 0 < c ^ 2) (hΛ : Λ < 0) (ha : a < 0) (hv : v < 0)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hK : 0 ≤ K)
    (u w f g : ℝ × ℝ → ℝ) (lam j : ℝ → ℝ)
    (hu : ContinuousOn u (characteristicRegion c Λ a v))
    (hw : ContinuousOn w (characteristicRegion c Λ a v))
    (hf : ContinuousOn f (characteristicRegion c Λ a v))
    (hg : ContinuousOn g (characteristicRegion c Λ a v))
    (hlam : ContinuousOn lam (Icc (vCurve c Λ a) v))
    (hj : ContinuousOn j (Icc (vCurve c Λ a) v))
    (hj0 : ∀ t ∈ Icc (vCurve c Λ a) v, 0 ≤ j t)
    (hbound : ∀ t ∈ Icc (vCurve c Λ a) v, 0 ≤ lam t ∧ lam t ≤ K) :
    (∫ s in Icc a (uCurve c Λ v), ∫ t in Icc (vCurve c Λ s) v,
      j t * |(lam t * (1 - ε) ^ 2 - 1) * u (s, t) * w (s, t) +
        lam t * ((1 - ε) * u (s, t) * f (s, t) +
          (1 - ε) * g (s, t) * w (s, t) + g (s, t) * f (s, t))|) ≤
      (∫ s in Icc a (uCurve c Λ v), ∫ t in Icc (vCurve c Λ s) v,
        j t * |(lam t * (1 - ε) ^ 2 - 1) * u (s, t) * w (s, t)|) +
      K * (∫ s in Icc a (uCurve c Λ v), ∫ t in Icc (vCurve c Λ s) v,
        j t * |f (s, t) * u (s, t)|) +
      K * (∫ s in Icc a (uCurve c Λ v), ∫ t in Icc (vCurve c Λ s) v,
        j t * |g (s, t) * w (s, t)|) +
      K * (∫ s in Icc a (uCurve c Λ v), ∫ t in Icc (vCurve c Λ s) v,
        j t * |f (s, t) * g (s, t)|) := by
  let R := characteristicRegion c Λ a v
  let μ := (volume.prod volume).restrict R
  have hRc : IsCompact R := o2Mj_characteristicCompact hc hΛ ha hv
  have hb := o2Mj_characteristicEndpoint hc hΛ hv
  have hmap : MapsTo Prod.snd R (Icc (vCurve c Λ a) v) := by
    intro p hp
    exact ⟨((o2Mj_curveMonotone hc hΛ).monotoneOn ha.le
      (hp.2.1.trans_lt hb).le hp.1).trans hp.2.2.1, hp.2.2.2⟩
  have hJ : ContinuousOn (fun p : ℝ × ℝ => j p.2) R :=
    hj.comp continuous_snd.continuousOn hmap
  have hL : ContinuousOn (fun p : ℝ × ℝ => lam p.2) R :=
    hlam.comp continuous_snd.continuousOn hmap
  let t1 := fun p : ℝ × ℝ => j p.2 * |(lam p.2 * (1 - ε) ^ 2 - 1) * u p * w p|
  let t2 := fun p : ℝ × ℝ => j p.2 * |f p * u p|
  let t3 := fun p : ℝ × ℝ => j p.2 * |g p * w p|
  let t4 := fun p : ℝ × ℝ => j p.2 * |f p * g p|
  let total := fun p : ℝ × ℝ => j p.2 *
    |(lam p.2 * (1 - ε) ^ 2 - 1) * u p * w p +
      lam p.2 * ((1 - ε) * u p * f p + (1 - ε) * g p * w p + g p * f p)|
  have ht1 : ContinuousOn t1 R := hJ.mul ((((hL.mul_const _).sub continuousOn_const).mul hu).mul hw).abs
  have ht2 : ContinuousOn t2 R := hJ.mul (hf.mul hu).abs
  have ht3 : ContinuousOn t3 R := hJ.mul (hg.mul hw).abs
  have ht4 : ContinuousOn t4 R := hJ.mul (hf.mul hg).abs
  have htotal : ContinuousOn total R := hJ.mul
    (((((hL.mul_const _).sub continuousOn_const).mul hu).mul hw).add
      (hL.mul ((((hu.const_mul _).mul hf).add ((hg.const_mul _).mul hw)).add (hg.mul hf)))).abs
  have hpoint (p : ℝ × ℝ) (hp : p ∈ R) :
      total p ≤ t1 p + K * t2 p + K * t3 p + K * t4 p := by
    have hjp := hj0 p.2 (hmap hp)
    obtain ⟨hl0, hlK⟩ := hbound p.2 (hmap hp)
    have h1 : |1 - ε| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    have hlin (x : ℝ) : |lam p.2 * ((1 - ε) * x)| ≤ K * |x| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hl0]
      exact mul_le_mul hlK (mul_le_of_le_one_left (abs_nonneg x) h1)
        (by positivity) hK
    have hmix : |lam p.2 * (g p * f p)| ≤ K * |f p * g p| := by
      rw [abs_mul, abs_of_nonneg hl0, mul_comm (g p) (f p)]
      exact mul_le_mul_of_nonneg_right hlK (abs_nonneg _)
    have hp2 : |lam p.2 * ((1 - ε) * u p * f p)| ≤ K * |f p * u p| := by
      convert hlin (f p * u p) using 1 <;> congr 1 <;> ring
    have hp3 : |lam p.2 * ((1 - ε) * g p * w p)| ≤ K * |g p * w p| := by
      convert hlin (g p * w p) using 1 <;> congr 1 <;> ring
    have hsum := add_le_add (add_le_add hp2 hp3) hmix
    have htri : |(lam p.2 * (1 - ε) ^ 2 - 1) * u p * w p +
        lam p.2 * ((1 - ε) * u p * f p + (1 - ε) * g p * w p + g p * f p)| ≤
        |(lam p.2 * (1 - ε) ^ 2 - 1) * u p * w p| +
          K * |f p * u p| + K * |g p * w p| + K * |f p * g p| := by
      calc
        _ ≤ |(lam p.2 * (1 - ε) ^ 2 - 1) * u p * w p| +
            |lam p.2 * ((1 - ε) * u p * f p + (1 - ε) * g p * w p + g p * f p)| := abs_add_le _ _
        _ ≤ _ := by
          rw [mul_add, mul_add]
          have ht := (abs_add_le (lam p.2 * ((1 - ε) * u p * f p) +
            lam p.2 * ((1 - ε) * g p * w p)) (lam p.2 * (g p * f p))).trans
              (add_le_add (abs_add_le _ _) le_rfl)
          linarith only [ht, hsum]
    have hm := mul_le_mul_of_nonneg_left htri hjp
    convert hm using 1 <;> dsimp [total, t1, t2, t3, t4] <;> ring
  have hsumc := ((ht1.add (ht2.const_mul K)).add (ht3.const_mul K)).add (ht4.const_mul K)
  have hi := integral_mono_ae (μ := μ) (htotal.integrableOn_compact hRc) (hsumc.integrableOn_compact hRc)
    (by filter_upwards [ae_restrict_mem hRc.measurableSet] with p hp; exact hpoint p hp)
  change (∫ p, total p ∂μ) ≤ ∫ p, t1 p + K * t2 p + K * t3 p + K * t4 p ∂μ at hi
  have hi1 : Integrable t1 μ := ht1.integrableOn_compact hRc
  have hi2 : Integrable (fun p => K * t2 p) μ := (ht2.const_mul K).integrableOn_compact hRc
  have hi3 : Integrable (fun p => K * t3 p) μ := (ht3.const_mul K).integrableOn_compact hRc
  have hi4 : Integrable (fun p => K * t4 p) μ := (ht4.const_mul K).integrableOn_compact hRc
  have hi12 : Integrable (fun p => t1 p + K * t2 p) μ := hi1.add hi2
  have hi123 : Integrable (fun p => t1 p + K * t2 p + K * t3 p) μ := hi12.add hi3
  rw [integral_add hi123 hi4, integral_add hi12 hi3, integral_add hi1 hi2,
    integral_const_mul, integral_const_mul, integral_const_mul] at hi
  change (∫ p in R, total p ∂(volume.prod volume)) ≤
    (∫ p in R, t1 p ∂(volume.prod volume)) + K * (∫ p in R, t2 p ∂(volume.prod volume)) +
      K * (∫ p in R, t3 p ∂(volume.prod volume)) + K * (∫ p in R, t4 p ∂(volume.prod volume)) at hi
  rw [o2Mj_characteristicIntegral hc hΛ ha hv total htotal,
    o2Mj_characteristicIntegral hc hΛ ha hv t1 ht1,
    o2Mj_characteristicIntegral hc hΛ ha hv t2 ht2,
    o2Mj_characteristicIntegral hc hΛ ha hv t3 ht3,
    o2Mj_characteristicIntegral hc hΛ ha hv t4 ht4] at hi
  exact hi

end CriticalCollapse.O2Chain
