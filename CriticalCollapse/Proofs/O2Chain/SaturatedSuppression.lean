module

public import CriticalCollapse.Proofs.O2Chain.SaturatedGeometry
public import CriticalCollapse.Proofs.O2Chain.CharacteristicExchange

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph node O2-A3 (RR-O2 §6.2, boundary summand): the exact
matching-curve prefactor |u_C|^k_bg is at most exp(T)Y, uniformly in epsilon.
This supplies the actual A/(A+B) numerator, without a prefactor hypothesis. -/
theorem o2A3_boundaryPrefactor
    (n : ℕ) (hn : 4 ≤ n) (c Λ ε v : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ)))
    (hε : ε ∈ Ioc 0 (1 / 2 : ℝ)) (hv : v < 0) :
    |uCurve ((1 - ε) * c) Λ v| ^ (c ^ 2 * (((1 - ε) * c) ^ 2 + 2)) ≤
      Real.exp (5 * (Real.log 4 + |Real.log (|Λ|)|)) * |v| ^ (c ^ 2) := by
  let qe := ((1 - ε) * c) ^ 2
  let K := Riid288.curveK ((1 - ε) * c) Λ
  let a := |uCurve ((1 - ε) * c) Λ v|
  let T := 5 * (Real.log 4 + |Real.log (|Λ|)|)
  have hq := o2J2_positiveGap n hn c hc
  have hq0 : 0 < c ^ 2 := by linarith [hq.1]
  have hqe : 0 < qe := by
    dsimp [qe]
    rw [mul_pow]
    exact mul_pos (sq_pos_of_pos (by linarith [hε.2])) hq0
  have hK : 0 < K := Riid288.curveK_pos ((1 - ε) * c) hΛ
  have hT : 0 ≤ T := by
    have : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
    dsimp [T]
    positivity
  have hlogK : -Real.log K ≤ T :=
    (neg_le_abs _).trans (o2C2w_curveLogBound n hn c Λ ε hΛ hc hε.1.le hε.2)
  have hcoeff : K ^ (-(c ^ 2)) ≤ Real.exp T := by
    rw [Real.rpow_def_of_pos hK]
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_left hlogK hq0.le
    have hm' := mul_le_mul_of_nonneg_right hq.2.1.le hT
    nlinarith only [hm, hm']
  have hcurve : |v| = K * a ^ (qe + 2) := by
    have h := congrArg abs (Riid288.vCurve_uCurve hqe hΛ hv)
    rw [Riid288.vCurve_eq hqe, abs_neg, abs_of_nonneg (by positivity)] at h
    exact h.symm
  have hidentity : a ^ (c ^ 2 * (qe + 2)) = K ^ (-(c ^ 2)) * |v| ^ (c ^ 2) := by
    rw [hcurve, Real.mul_rpow hK.le (by positivity),
      ← Real.rpow_mul (abs_nonneg _), ← mul_assoc, ← Real.rpow_add hK,
      neg_add_cancel, Real.rpow_zero, one_mul]
    congr 1
    ring
  change a ^ (c ^ 2 * (qe + 2)) ≤ Real.exp T * |v| ^ (c ^ 2)
  rw [hidentity]
  exact mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg (abs_nonneg _) _)

/-- Graph node O2-A3 (RR-O2 §6.2): the actual representation's boundary
mass is suppressed by min(1,Y/X) on the whole first strip, including its
matching boundary. The uniform cutoff and constant are chosen before u_in
and epsilon. Both the actual prefactor bound and saturated half-interval
condition are proved internally from the exact curve. The supplied scalar
clauses are the background B2 and J/Q bounds; this is a representation helper,
not a substitute for their complete predecessor contracts. -/
theorem o2A3_curveIntegralSuppression
    (n : ℕ) (hn : 4 ≤ n) (c Λ κ C B : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) (hκ : 0 < κ) (hC : 0 < C) :
    ∃ U > 0, ∃ Csup > 0, ∀ uIn ∈ Ico (-U) 0,
      ∀ ε ∈ Ioc 0 (1 / 2 : ℝ), ∀ p ∈ firstStrip c Λ uIn ε,
      let a := |uCurve ((1 - ε) * c) Λ p.2|
      let b := |p.1|
      let qe := ((1 - ε) * c) ^ 2
      let k := c ^ 2 * (qe + 2)
      ∀ γ J Q : ℝ → ℝ,
      ContinuousOn γ (Icc a b) → ContinuousOn J (Icc a b) → ContinuousOn Q (Icc a b) →
      (∀ s ∈ Icc a b, C⁻¹ * s ^ (-(c ^ 2 * (qe + 1))) ≤ γ s) →
      (∀ s ∈ Icc a b, γ s ≤ C * s ^ (-(c ^ 2 * (qe + 1)))) →
      (∀ s ∈ Icc a b, |J s| + |Q s| ≤ B) →
      a ^ k / (a ^ k +
        ∫ s in a..b, κ * s * γ s * s ^ k * Real.exp (-J s + Q s)) ≤
      Csup * min 1 (|p.2| ^ (c ^ 2) / |p.1| ^ (c ^ 2 + 2)) := by
  obtain ⟨Us, hUs, hsat⟩ := o2A3_saturatedCurve n hn c Λ hΛ hc
  obtain ⟨Ug, hUg, hgeom⟩ := o2C2w_stripGeometry n hn c Λ hΛ hc
  let T := 5 * (Real.log 4 + |Real.log (|Λ|)|)
  let m := κ * C⁻¹ * Real.exp (-B)
  let Csup := max 1 (Real.exp T * (2 : ℝ) ^ (c ^ 2 + 2) / m)
  have hm : 0 < m := by dsimp [m]; positivity
  refine ⟨min Us Ug, lt_min hUs hUg, Csup, lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro uIn huIn ε hε p hp
  dsimp only
  intro γ J Q hγ hJ hQ hγlo hγhi hJQ
  have huS : uIn ∈ Ico (-Us) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans huIn.1, huIn.2⟩
  have huG : uIn ∈ Ico (-Ug) 0 :=
    ⟨(neg_le_neg (min_le_right _ _)).trans huIn.1, huIn.2⟩
  have hg := hgeom uIn huG ε hε p hp
  have hq := o2J2_positiveGap n hn c hc
  have hq0 : 0 < c ^ 2 := by linarith [hq.1]
  have hqe : 0 < ((1 - ε) * c) ^ 2 := by
    rw [mul_pow]
    exact mul_pos (sq_pos_of_pos (by linarith [hε.2])) hq0
  have hK := Riid288.curveK_pos ((1 - ε) * c) hΛ
  have ha : 0 < |uCurve ((1 - ε) * c) Λ p.2| := by
    rw [Riid288.uCurve_eq hqe hΛ, abs_neg, abs_of_nonneg (by positivity)]
    exact mul_pos (Real.rpow_pos_of_pos hK _) (Real.rpow_pos_of_pos (abs_pos.mpr hg.2.1.ne) _)
  have huc : uCurve ((1 - ε) * c) Λ p.2 < 0 := by
    rw [Riid288.uCurve_eq hqe hΛ]
    exact neg_neg_of_pos (mul_pos (Real.rpow_pos_of_pos hK _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hg.2.1.ne) _))
  have hab : |uCurve ((1 - ε) * c) Λ p.2| ≤ |p.1| := by
    have hh := (o2Mj_curveOrder hqe hΛ hp.2.1 hg.2.1).mp hp.2.2.1
    rw [abs_of_neg huc, abs_of_neg hp.2.1]
    linarith only [hh]
  have hw : ContinuousOn
      (fun s => κ * s * γ s * s ^ (c ^ 2 * (((1 - ε) * c) ^ 2 + 2)) *
        Real.exp (-J s + Q s)) (Icc |uCurve ((1 - ε) * c) Λ p.2| |p.1|) :=
    (((continuousOn_id.const_mul κ).mul hγ).mul
      (continuousOn_id.rpow_const (fun s hs => Or.inl (ha.trans_le hs.1).ne'))).mul
      (Real.continuous_exp.comp_continuousOn (hJ.neg.add hQ))
  have hlo : ∀ s ∈ Icc |uCurve ((1 - ε) * c) Λ p.2| |p.1|,
      m * s ^ (1 + c ^ 2) ≤
        κ * s * γ s * s ^ (c ^ 2 * (((1 - ε) * c) ^ 2 + 2)) * Real.exp (-J s + Q s) := by
    intro s hs
    exact (o2M2_sourceWeight_comparable s (c ^ 2) (((1 - ε) * c) ^ 2) κ C B
      (γ s) (J s) (Q s) (ha.trans_le hs.1) hκ hC
      (hγlo s hs) (hγhi s hs) (hJQ s hs)).1
  have hzY := o2A3_boundaryPrefactor n hn c Λ ε p.2 hΛ hc hε hg.2.1
  have hsaturated : |p.2| ^ (c ^ 2) ≤ |p.1| ^ (c ^ 2 + 2) →
      |uCurve ((1 - ε) * c) Λ p.2| ≤ |p.1| / 2 := by
    intro hYX
    have hu : p.1 ∈ Ico (-Us) 0 := ⟨huS.1.trans hp.1, hp.2.1⟩
    exact (hsat p.1 hu ε hε p.2 hg.2.1 hYX).2
  have hscale : (|p.1| / 2) ^ ((1 + c ^ 2) + 1) =
      |p.1| ^ (c ^ 2 + 2) / (2 : ℝ) ^ ((1 + c ^ 2) + 1) := by
    rw [show (1 + c ^ 2) + 1 = c ^ 2 + 2 by ring,
      Real.div_rpow (abs_nonneg _) (by norm_num)]
  have hbound := o2A3_integralSuppression
    (p := 1 + c ^ 2) (m := m)
    (X := |p.1| ^ (c ^ 2 + 2)) (Y := |p.2| ^ (c ^ 2))
    (B0 := Real.exp T)
    ha hab (by positivity) hm
    (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hg.2.1.ne) _) (Real.exp_pos T).le hw hlo hzY hsaturated hscale
  simpa only [show (1 + c ^ 2) + 1 = c ^ 2 + 2 by ring] using hbound

end CriticalCollapse.O2Chain
