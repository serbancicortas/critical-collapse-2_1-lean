module

public import CriticalCollapse.Proofs.O2Chain.StripGeometry
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- RR-O2 §4.3: the characteristic integration region below a fixed v-line
and above the actual matching curve, including all four boundaries. -/
noncomputable def characteristicRegion (c Λ a v : ℝ) : Set (ℝ × ℝ) :=
  {p | a ≤ p.1 ∧ p.1 ≤ uCurve c Λ v ∧ vCurve c Λ p.1 ≤ p.2 ∧ p.2 ≤ v}

/-- Graph nodes O2-MJ and O2-A3 (RR-O2 §2, §4.3): the exact source
matching curve is strictly increasing on the negative half-line. -/
theorem o2Mj_curveMonotone {c Λ : ℝ} (hc : 0 < c ^ 2) (hΛ : Λ < 0) :
    StrictMonoOn (vCurve c Λ) (Iic 0) := by
  have hK := Riid288.curveK_pos c hΛ
  intro x hx y hy hxy
  change x ≤ 0 at hx
  change y ≤ 0 at hy
  rw [Riid288.vCurve_eq hc, Riid288.vCurve_eq hc,
    abs_of_nonpos hx, abs_of_nonpos hy]
  have hpow : (-y) ^ (c ^ 2 + 2) < (-x) ^ (c ^ 2 + 2) :=
    Real.rpow_lt_rpow (by linarith) (by linarith) (by positivity)
  nlinarith only [mul_lt_mul_of_pos_left hpow hK]

/-- Graph nodes O2-MJ and O2-A3 (RR-O2 §4.3, characteristic domain):
the exact source curve inequality is equivalent to the inverse-endpoint
inequality, including equality on the matching boundary. -/
theorem o2Mj_curveOrder {c Λ u v : ℝ} (hc : 0 < c ^ 2) (hΛ : Λ < 0)
    (hu : u < 0) (hv : v < 0) :
    vCurve c Λ u ≤ v ↔ u ≤ uCurve c Λ v := by
  have hK := Riid288.curveK_pos c hΛ
  have ht : uCurve c Λ v < 0 := by
    rw [Riid288.uCurve_eq hc hΛ]
    have hh : 0 < (Riid288.curveK c Λ) ^ (-(1 / (c ^ 2 + 2))) *
        |v| ^ (1 / (c ^ 2 + 2)) := by
      exact mul_pos (Real.rpow_pos_of_pos hK _) (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _)
    linarith only [hh]
  simpa only [Riid288.vCurve_uCurve hc hΛ hv] using
    (o2Mj_curveMonotone hc hΛ).le_iff_le hu.le ht.le

/-- Graph node O2-MJ (RR-O2 §4.3, T3/T4 exchange of integration):
Fubini on the actual characteristic region bounded by C_eps. Integrability
is derived from continuity on this compact region itself; neither a
Fubini identity nor an inverse-curve relation is assumed. Substitution
c=c_eps gives the precise source region used by both energy estimates. -/
theorem o2Mj_characteristicExchange {c Λ a v : ℝ}
    (hc : 0 < c ^ 2) (hΛ : Λ < 0) (ha : a < 0) (hv : v < 0)
    (hstart : vCurve c Λ a ≤ v) (f : ℝ × ℝ → ℝ)
    (hf : ContinuousOn f (characteristicRegion c Λ a v)) :
    (∫ s in Icc a (uCurve c Λ v), ∫ t in Icc (vCurve c Λ s) v, f (s, t)) =
      ∫ t in Icc (vCurve c Λ a) v, ∫ s in Icc a (uCurve c Λ t), f (s, t) := by
  have hK := Riid288.curveK_pos c hΛ
  have hnegative (t : ℝ) (ht : t < 0) : uCurve c Λ t < 0 := by
    rw [Riid288.uCurve_eq hc hΛ]
    exact neg_neg_of_pos (mul_pos (Real.rpow_pos_of_pos hK _)
      (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) _))
  have hb := hnegative v hv
  have hab : a ≤ uCurve c Λ v := (o2Mj_curveOrder hc hΛ ha hv).mp hstart
  have hg : Continuous (vCurve c Λ) := by
    have heq : vCurve c Λ = fun s => -(Riid288.curveK c Λ * |s| ^ (c ^ 2 + 2)) :=
      funext (Riid288.vCurve_eq hc)
    rw [heq]
    exact (continuous_const.mul ((Real.continuous_rpow_const (by positivity)).comp continuous_abs)).neg
  let H : Set (ℝ × ℝ) := {p | vCurve c Λ p.1 ≤ p.2}
  let F := H.indicator f
  have hH : MeasurableSet H :=
    measurableSet_le (hg.measurable.comp measurable_fst) measurable_snd
  have hreg : H ∩ (Icc a (uCurve c Λ v) ×ˢ Icc (vCurve c Λ a) v) =
      characteristicRegion c Λ a v := by
    ext p
    constructor
    · rintro ⟨hHp, hsp, htp⟩
      exact ⟨hsp.1, hsp.2, hHp, htp.2⟩
    · rintro ⟨hpa, hpb, hpt, hpv⟩
      have hlo : vCurve c Λ a ≤ vCurve c Λ p.1 :=
        (o2Mj_curveMonotone hc hΛ).monotoneOn ha.le (hpb.trans_lt hb).le hpa
      exact ⟨hpt, ⟨hpa, hpb⟩, ⟨hlo.trans hpt, hpv⟩⟩
  have hcR : IsCompact (characteristicRegion c Λ a v) := by
    rw [← hreg]
    exact (isCompact_Icc.prod isCompact_Icc).inter_left
      (isClosed_le (hg.comp continuous_fst) continuous_snd)
  have hi : IntegrableOn F (Icc a (uCurve c Λ v) ×ˢ Icc (vCurve c Λ a) v)
      (volume.prod volume) := by
    apply (integrableOn_indicator_iff hH).mpr
    rw [hreg]
    exact hf.integrableOn_compact hcR
  have hswap :
      (∫ s in Icc a (uCurve c Λ v), ∫ t in Icc (vCurve c Λ a) v, F (s, t)) =
      ∫ t in Icc (vCurve c Λ a) v, ∫ s in Icc a (uCurve c Λ v), F (s, t) := by
    rw [IntegrableOn, ← Measure.prod_restrict] at hi
    exact integral_integral_swap hi
  calc
    _ = ∫ s in Icc a (uCurve c Λ v), ∫ t in Icc (vCurve c Λ a) v, F (s, t) := by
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
      symm
      change (∫ t in Icc (vCurve c Λ a) v,
        (Ici (vCurve c Λ s)).indicator (fun t => f (s, t)) t) = _
      rw [setIntegral_indicator measurableSet_Ici, hset]
    _ = _ := hswap
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      have ht0 : t < 0 := ht.2.trans_lt hv
      have hct := hnegative t ht0
      have hctb : uCurve c Λ t ≤ uCurve c Λ v :=
        (o2Mj_curveOrder hc hΛ hct hv).mp
          (by simpa only [Riid288.vCurve_uCurve hc hΛ ht0] using ht.2)
      have hset : Icc a (uCurve c Λ v) ∩ {s | vCurve c Λ s ≤ t} =
          Icc a (uCurve c Λ t) := by
        ext s
        simp only [mem_inter_iff, mem_Icc, mem_setOf_eq]
        constructor
        · rintro ⟨⟨has, hsb⟩, hst⟩
          exact ⟨has, (o2Mj_curveOrder hc hΛ (hsb.trans_lt hb) ht0).mp hst⟩
        · rintro ⟨has, hsct⟩
          exact ⟨⟨has, hsct.trans hctb⟩,
            (o2Mj_curveOrder hc hΛ (hsct.trans_lt hct) ht0).mpr hsct⟩
      change (∫ s in Icc a (uCurve c Λ v),
        {s | vCurve c Λ s ≤ t}.indicator (fun s => f (s, t)) s) = _
      rw [setIntegral_indicator (measurableSet_le hg.measurable measurable_const), hset]

/-- Graph node O2-MJ (RR-O2 §4.3, T3/T4): the source B2 flux bound
controls the actual characteristic bulk energy after exchanging the order.
The nonnegative vertical weight j is arbitrary, so it can be the background
V-chart Jacobian; its total mass is retained exactly. Only continuity on the
characteristic region is required for the scalar difference. -/
theorem o2Mj_secondBulkEnergy {c Λ a v q E : ℝ}
    (hc : 0 < c ^ 2) (hΛ : Λ < 0) (ha : a < 0) (hv : v < 0)
    (hstart : vCurve c Λ a ≤ v) (g : ℝ × ℝ → ℝ) (j : ℝ → ℝ)
    (hg : ContinuousOn g (characteristicRegion c Λ a v))
    (hj : ContinuousOn j (Icc (vCurve c Λ a) v))
    (hj0 : ∀ t ∈ Icc (vCurve c Λ a) v, 0 ≤ j t)
    (hB2 : ∀ t ∈ Icc (vCurve c Λ a) v,
      (∫ s in Icc a (uCurve c Λ t), |s| ^ q * g (s, t) ^ 2) ≤ E) :
    (∫ s in Icc a (uCurve c Λ v), ∫ t in Icc (vCurve c Λ s) v,
      j t * (|s| ^ q * g (s, t) ^ 2)) ≤ E * ∫ t in Icc (vCurve c Λ a) v, j t := by
  have hK := Riid288.curveK_pos c hΛ
  have hb : uCurve c Λ v < 0 := by
    rw [Riid288.uCurve_eq hc hΛ]
    exact neg_neg_of_pos (mul_pos (Real.rpow_pos_of_pos hK _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _))
  have hmap : MapsTo Prod.snd (characteristicRegion c Λ a v) (Icc (vCurve c Λ a) v) := by
    intro p hp
    have hlo : vCurve c Λ a ≤ vCurve c Λ p.1 :=
      (o2Mj_curveMonotone hc hΛ).monotoneOn ha.le (hp.2.1.trans_lt hb).le hp.1
    exact ⟨hlo.trans hp.2.2.1, hp.2.2.2⟩
  have hw : ContinuousOn (fun p : ℝ × ℝ => |p.1| ^ q) (characteristicRegion c Λ a v) :=
    continuous_fst.abs.continuousOn.rpow_const
      (fun p hp => Or.inl (abs_pos.mpr (hp.2.1.trans_lt hb).ne).ne')
  have hF : ContinuousOn (fun p => j p.2 * (|p.1| ^ q * g p ^ 2))
      (characteristicRegion c Λ a v) :=
    (hj.comp continuous_snd.continuousOn hmap).mul (hw.mul (hg.pow 2))
  rw [o2Mj_characteristicExchange hc hΛ ha hv hstart _ hF]
  simp_rw [integral_const_mul]
  calc
    _ ≤ ∫ t in Icc (vCurve c Λ a) v, j t * E := by
      apply integral_mono_of_nonneg
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact mul_nonneg (hj0 t ht) (integral_nonneg (fun s =>
          mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)))
      · exact hj.integrableOn_Icc.mul_const E
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact mul_le_mul_of_nonneg_left (hB2 t ht) (hj0 t ht)
    _ = _ := by rw [integral_mul_const]; ring

end CriticalCollapse.O2Chain
