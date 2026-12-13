module

public import CriticalCollapse.Proofs.O2Chain.CharacteristicExchange
public import CriticalCollapse.Proofs.O2Chain.EnergyMargins

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph node O2-MJ (RR-O2 §4.3): the source characteristic region
is the measurable subgraph inside its enclosing rectangle. -/
theorem o2Mj_characteristicRegion_eq {c Λ a v : ℝ}
    (hc : 0 < c ^ 2) (hΛ : Λ < 0) (ha : a < 0) (hv : v < 0) :
    characteristicRegion c Λ a v = {p : ℝ × ℝ | vCurve c Λ p.1 ≤ p.2} ∩
      (Icc a (uCurve c Λ v) ×ˢ Icc (vCurve c Λ a) v) := by
  have hK := Riid288.curveK_pos c hΛ
  have hb : uCurve c Λ v < 0 := by
    rw [Riid288.uCurve_eq hc hΛ]
    exact neg_neg_of_pos (mul_pos (Real.rpow_pos_of_pos hK _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _))
  ext p
  constructor
  · rintro ⟨hpa, hpb, hpt, hpv⟩
    have hlo : vCurve c Λ a ≤ vCurve c Λ p.1 :=
      (o2Mj_curveMonotone hc hΛ).monotoneOn ha.le (hpb.trans_lt hb).le hpa
    exact ⟨hpt, ⟨hpa, hpb⟩, ⟨hlo.trans hpt, hpv⟩⟩
  · rintro ⟨hHp, hsp, htp⟩
    exact ⟨hsp.1, hsp.2, hHp, htp.2⟩

/-- Graph node O2-MJ (RR-O2 §4.3): the genuine characteristic region
is compact, so all continuous source energy integrands are integrable. -/
theorem o2Mj_characteristicCompact {c Λ a v : ℝ}
    (hc : 0 < c ^ 2) (hΛ : Λ < 0) (ha : a < 0) (hv : v < 0) :
    IsCompact (characteristicRegion c Λ a v) := by
  have hg : Continuous (vCurve c Λ) := by
    have heq : vCurve c Λ = fun s => -(Riid288.curveK c Λ * |s| ^ (c ^ 2 + 2)) :=
      funext (Riid288.vCurve_eq hc)
    rw [heq]
    exact (continuous_const.mul ((Real.continuous_rpow_const (by positivity)).comp continuous_abs)).neg
  rw [o2Mj_characteristicRegion_eq hc hΛ ha hv]
  exact (isCompact_Icc.prod isCompact_Icc).inter_left
    (isClosed_le (hg.comp continuous_fst) continuous_snd)

/-- Graph node O2-MJ (RR-O2 §4.3): product-measure and iterated
integrals agree on the actual characteristic domain. Only source-domain
continuity is required; values outside that domain are immaterial. -/
theorem o2Mj_characteristicIntegral {c Λ a v : ℝ}
    (hc : 0 < c ^ 2) (hΛ : Λ < 0) (ha : a < 0) (hv : v < 0)
    (f : ℝ × ℝ → ℝ) (hf : ContinuousOn f (characteristicRegion c Λ a v)) :
    (∫ p in characteristicRegion c Λ a v, f p ∂(volume.prod volume)) =
      ∫ s in Icc a (uCurve c Λ v), ∫ t in Icc (vCurve c Λ s) v, f (s, t) := by
  let H : Set (ℝ × ℝ) := {p | vCurve c Λ p.1 ≤ p.2}
  have hg : Continuous (vCurve c Λ) := by
    have heq : vCurve c Λ = fun s => -(Riid288.curveK c Λ * |s| ^ (c ^ 2 + 2)) :=
      funext (Riid288.vCurve_eq hc)
    rw [heq]
    exact (continuous_const.mul ((Real.continuous_rpow_const (by positivity)).comp continuous_abs)).neg
  have hH : MeasurableSet H :=
    measurableSet_le (hg.measurable.comp measurable_fst) measurable_snd
  have hi : IntegrableOn (H.indicator f) (Icc a (uCurve c Λ v) ×ˢ Icc (vCurve c Λ a) v)
      (volume.prod volume) := by
    apply (integrableOn_indicator_iff hH).mpr
    rw [← o2Mj_characteristicRegion_eq hc hΛ ha hv]
    exact hf.integrableOn_compact (o2Mj_characteristicCompact hc hΛ ha hv)
  have hK := Riid288.curveK_pos c hΛ
  have hb : uCurve c Λ v < 0 := by
    rw [Riid288.uCurve_eq hc hΛ]
    exact neg_neg_of_pos (mul_pos (Real.rpow_pos_of_pos hK _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _))
  calc
    _ = ∫ p in Icc a (uCurve c Λ v) ×ˢ Icc (vCurve c Λ a) v,
        H.indicator f p ∂(volume.prod volume) := by
      rw [setIntegral_indicator hH, inter_comm, ← o2Mj_characteristicRegion_eq hc hΛ ha hv]
    _ = ∫ s in Icc a (uCurve c Λ v), ∫ t in Icc (vCurve c Λ a) v,
        H.indicator f (s, t) := setIntegral_prod _ hi
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro s hs
      have hs0 : s < 0 := hs.2.trans_lt hb
      have hlo : vCurve c Λ a ≤ vCurve c Λ s :=
        (o2Mj_curveMonotone hc hΛ).monotoneOn ha.le hs0.le hs.1
      have hset : Icc (vCurve c Λ a) v ∩ Ici (vCurve c Λ s) = Icc (vCurve c Λ s) v := by
        ext t
        simp only [mem_inter_iff, mem_Icc, mem_Ici]
        constructor
        · rintro ⟨⟨_, htv⟩, hst⟩; exact ⟨hst, htv⟩
        · rintro ⟨hst, htv⟩; exact ⟨⟨hlo.trans hst, htv⟩, hst⟩
      change (∫ t in Icc (vCurve c Λ a) v,
        (Ici (vCurve c Λ s)).indicator (fun t => f (s, t)) t) = _
      rw [setIntegral_indicator measurableSet_Ici, hset]

/-- Graph node O2-MJ (RR-O2 §4.3, T4): the source mixed product
on the actual characteristic domain is bounded using exactly the B1 and B2
energies. The B1 edge term is retained. Fubini, L2 membership, and the extra
|a|^(1-q) weight are all proved, including for the background V Jacobian j.
This is a source-energy application, not a replacement predecessor premise. -/
theorem o2Mj_characteristicMixedEnergy {c Λ a v q E1 E2 : ℝ}
    (hc : 0 < c ^ 2) (hΛ : Λ < 0) (ha : a < 0) (hv : v < 0)
    (hstart : vCurve c Λ a ≤ v) (hq : q ≤ 1)
    (f g : ℝ × ℝ → ℝ) (j : ℝ → ℝ)
    (hf : ContinuousOn f (characteristicRegion c Λ a v))
    (hg : ContinuousOn g (characteristicRegion c Λ a v))
    (hj : ContinuousOn j (Icc (vCurve c Λ a) v))
    (hj0 : ∀ t ∈ Icc (vCurve c Λ a) v, 0 ≤ j t)
    (hB1 : (∫ t in Icc (vCurve c Λ a) v, j t * f (a, t) ^ 2) +
      (∫ s in Icc a (uCurve c Λ v), ∫ t in Icc (vCurve c Λ s) v,
        j t * f (s, t) ^ 2 / |s|) ≤ E1)
    (hB2 : ∀ t ∈ Icc (vCurve c Λ a) v,
      (∫ s in Icc a (uCurve c Λ t), |s| ^ q * g (s, t) ^ 2) ≤ E2) :
    (∫ s in Icc a (uCurve c Λ v), ∫ t in Icc (vCurve c Λ s) v,
      j t * |f (s, t) * g (s, t)|) ≤
      Real.sqrt E1 * Real.sqrt (|a| ^ (1 - q) * E2 * ∫ t in Icc (vCurve c Λ a) v, j t) := by
  let R := characteristicRegion c Λ a v
  let μ := (volume.prod volume).restrict R
  have hRc : IsCompact R := o2Mj_characteristicCompact hc hΛ ha hv
  have hRm : MeasurableSet R := hRc.measurableSet
  have hK := Riid288.curveK_pos c hΛ
  have hb : uCurve c Λ v < 0 := by
    rw [Riid288.uCurve_eq hc hΛ]
    exact neg_neg_of_pos (mul_pos (Real.rpow_pos_of_pos hK _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _))
  have hs0 (p : ℝ × ℝ) (hp : p ∈ R) : 0 < |p.1| :=
    abs_pos.mpr (hp.2.1.trans_lt hb).ne
  have hmap : MapsTo Prod.snd R (Icc (vCurve c Λ a) v) := by
    intro p hp
    have hlo := (o2Mj_curveMonotone hc hΛ).monotoneOn ha.le (hp.2.1.trans_lt hb).le hp.1
    exact ⟨hlo.trans hp.2.2.1, hp.2.2.2⟩
  have hJ : ContinuousOn (fun p : ℝ × ℝ => j p.2) R := hj.comp continuous_snd.continuousOn hmap
  have hW : ContinuousOn (fun p : ℝ × ℝ => |p.1|) R := continuous_fst.abs.continuousOn
  have hSQ := hW.sqrt
  let F := fun p : ℝ × ℝ => Real.sqrt (j p.2) * f p
  let G := fun p : ℝ × ℝ => Real.sqrt (j p.2) * g p
  have hF : ContinuousOn F R := hJ.sqrt.mul hf
  have hG : ContinuousOn G R := hJ.sqrt.mul hg
  have hFdiv : ContinuousOn (fun p => F p / Real.sqrt |p.1|) R :=
    hF.div hSQ (fun p hp => (Real.sqrt_pos.mpr (hs0 p hp)).ne')
  have hGmul : ContinuousOn (fun p => Real.sqrt |p.1| * G p) R := hSQ.mul hG
  have hFL : MemLp (fun p => F p / Real.sqrt |p.1|) 2 μ :=
    (memLp_two_iff_integrable_sq (hFdiv.integrableOn_compact hRc).aestronglyMeasurable).mpr
      ((hFdiv.pow 2).integrableOn_compact hRc)
  have hGL : MemLp (fun p => Real.sqrt |p.1| * G p) 2 μ :=
    (memLp_two_iff_integrable_sq (hGmul.integrableOn_compact hRc).aestronglyMeasurable).mpr
      ((hGmul.pow 2).integrableOn_compact hRc)
  have hcs := o2Mj_mixedEnergy (μ := μ)
    (by filter_upwards [ae_restrict_mem hRm] with p hp; exact hs0 p hp) hFL hGL
  have hprod : (∫ p, |F p * G p| ∂μ) = ∫ p, j p.2 * |f p * g p| ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hRm] with p hp
    have hjp := hj0 p.2 (hmap hp)
    have heq : F p * G p = j p.2 * (f p * g p) := by
      dsimp [F, G]
      calc
        _ = (Real.sqrt (j p.2)) ^ 2 * (f p * g p) := by ring
        _ = _ := by rw [Real.sq_sqrt hjp]
    rw [heq, abs_mul, abs_of_nonneg hjp]
  have hfirst : (∫ p, F p ^ 2 / |p.1| ∂μ) = ∫ p, j p.2 * f p ^ 2 / |p.1| ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hRm] with p hp
    dsimp [F]
    rw [mul_pow, Real.sq_sqrt (hj0 p.2 (hmap hp))]
  have hsecond : (∫ p, |p.1| * G p ^ 2 ∂μ) = ∫ p, j p.2 * |p.1| * g p ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hRm] with p hp
    dsimp [G]
    rw [mul_pow, Real.sq_sqrt (hj0 p.2 (hmap hp))]
    ring
  rw [hprod, hfirst, hsecond] at hcs
  have hP := hJ.mul ((hf.mul hg).abs)
  have hI1 := (hJ.mul (hf.pow 2)).div hW (fun p hp => (hs0 p hp).ne')
  have hI2 := (hJ.mul hW).mul (hg.pow 2)
  have hWq : ContinuousOn (fun p : ℝ × ℝ => |p.1| ^ q) R :=
    hW.rpow_const (fun p hp => Or.inl (hs0 p hp).ne')
  have hIq := hJ.mul (hWq.mul (hg.pow 2))
  have hI1bound : (∫ p, j p.2 * f p ^ 2 / |p.1| ∂μ) ≤ E1 := by
    have hedge : 0 ≤ ∫ t in Icc (vCurve c Λ a) v, j t * f (a, t) ^ 2 :=
      setIntegral_nonneg measurableSet_Icc (fun t ht => mul_nonneg (hj0 t ht) (sq_nonneg _))
    have heq := o2Mj_characteristicIntegral hc hΛ ha hv
      (fun p => j p.2 * f p ^ 2 / |p.1|) hI1
    change (∫ p in characteristicRegion c Λ a v,
      j p.2 * f p ^ 2 / |p.1| ∂(volume.prod volume)) ≤ E1
    rw [heq]
    linarith only [hedge, hB1]
  have hI2bound : (∫ p, j p.2 * |p.1| * g p ^ 2 ∂μ) ≤
      |a| ^ (1 - q) * E2 * ∫ t in Icc (vCurve c Λ a) v, j t := by
    calc
      _ ≤ ∫ p, |a| ^ (1 - q) * (j p.2 * (|p.1| ^ q * g p ^ 2)) ∂μ := by
        apply integral_mono_ae (hI2.integrableOn_compact hRc)
          ((hIq.const_mul _).integrableOn_compact hRc)
        filter_upwards [ae_restrict_mem hRm] with p hp
        have hpabs : |p.1| ≤ |a| := by
          rw [abs_of_neg (hp.2.1.trans_lt hb), abs_of_neg ha]
          linarith only [hp.1]
        have hpwr : |p.1| ^ (1 - q) ≤ |a| ^ (1 - q) :=
          Real.rpow_le_rpow (hs0 p hp).le hpabs (by linarith only [hq])
        have hid : |p.1| = |p.1| ^ (1 - q) * |p.1| ^ q := by
          rw [← Real.rpow_add (hs0 p hp), sub_add_cancel, Real.rpow_one]
        have hh := mul_le_mul_of_nonneg_right hpwr
          (mul_nonneg (hj0 p.2 (hmap hp))
            (mul_nonneg (Real.rpow_nonneg (abs_nonneg p.1) q) (sq_nonneg (g p))))
        calc
          _ = |p.1| ^ (1 - q) * (j p.2 * (|p.1| ^ q * g p ^ 2)) := by
            change j p.2 * |p.1| * g p ^ 2 = _
            calc
              _ = j p.2 * (|p.1| ^ (1 - q) * |p.1| ^ q) * g p ^ 2 :=
                congrArg (fun x : ℝ => j p.2 * x * g p ^ 2) hid
              _ = _ := by ring
          _ ≤ _ := by convert hh using 1 <;> ring
      _ = |a| ^ (1 - q) * (∫ p, j p.2 * (|p.1| ^ q * g p ^ 2) ∂μ) := integral_const_mul _ _
      _ ≤ |a| ^ (1 - q) * (E2 * ∫ t in Icc (vCurve c Λ a) v, j t) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (abs_nonneg _) _)
        have heq := o2Mj_characteristicIntegral hc hΛ ha hv
          (fun p => j p.2 * (|p.1| ^ q * g p ^ 2)) hIq
        change (∫ p in characteristicRegion c Λ a v,
          j p.2 * (|p.1| ^ q * g p ^ 2) ∂(volume.prod volume)) ≤ _
        rw [heq]
        exact o2Mj_secondBulkEnergy hc hΛ ha hv hstart g j hg hj hj0 hB2
      _ = _ := by ring
  have hPeq := o2Mj_characteristicIntegral hc hΛ ha hv
    (fun p => j p.2 * |f p * g p|) hP
  change (∫ p in characteristicRegion c Λ a v,
    j p.2 * |f p * g p| ∂(volume.prod volume)) ≤ _ at hcs
  rw [hPeq] at hcs
  exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hI1bound) (Real.sqrt_le_sqrt hI2bound)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end CriticalCollapse.O2Chain
