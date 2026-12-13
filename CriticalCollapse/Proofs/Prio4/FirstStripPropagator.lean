module

public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Proofs.RrChainC.WeightExponents
public import CriticalCollapse.Proofs.RrChainC.WeightComparisons
public import CriticalCollapse.Proofs.O2Chain.BoundaryCurve

@[expose] public section

namespace CriticalCollapse.Prio4
open Set NCData Elem Rrx294 RrChainA RrChainC

/-- RIIE1-D2SHARP, C-AQ. Retain the derivative-ratio weight in the
physical Duhamel kernel. The perturbed powers on the fixed outgoing
segment are converted to background powers uniformly in epsilon. The
numerical comparisons are the local inputs to this step. -/
theorem firstStrip_propagator_of_radiusRows {n : ℕ} {Λ A : ℝ} (hn : 4 ≤ n)
    (hΛ : Λ < 0) (hA : 0 < A) :
    ∃ U > 0, U ≤ 1 ∧ ∃ e > 0, e ≤ 1 / 16 ∧
      ∀ c ε uIn : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      0 < ε → ε ≤ e → -U ≤ uIn →
      let S := RrChainC.firstStrip c Λ uIn ε
      ∀ r : ℝ × ℝ → ℝ,
      (∀ p ∈ S,
        let Xe := |p.1| ^ ((cEps c ε) ^ 2 + 2)
        let Ye := |p.2| ^ ((cEps c ε) ^ 2)
        (Xe + Ye) / (A * Ye) ≤ partialV S r p ∧
        partialV S r p ≤ A * (Xe + Ye) / Ye ∧
        |p.1| / A ≤ r p ∧ r p ≤ A * |p.1|) →
      ∀ p ∈ S, ∀ s ∈ Icc p.1 (inverseEpsilonCurve c Λ ε p.2),
        let T := |s| ^ (c ^ 2 + 2)
        let X := |p.1| ^ (c ^ 2 + 2)
        let Y := |p.2| ^ (c ^ 2)
        let ratio := partialV S r (s, p.2) / partialV S r p
        (s, p.2) ∈ S ∧ r (s, p.2) / r p ≤ A ^ 2 * (|s| / |p.1|) ∧
        ratio ≤ (256 * A ^ 2) * ((T + Y) / (X + Y)) ∧
        Real.sqrt (r (s, p.2) / r p) * ratio ^ 2 ≤
          (65536 * A ^ 5) * (Real.sqrt (|s| / |p.1|) * ((T + Y) / (X + Y)) ^ 2) := by
  obtain ⟨U, hU, hU1, e, he, he1, hpower⟩ := rr64bW_segmentPowerComparisons hn hΛ
  refine ⟨U, hU, hU1, e, he, he1, ?_⟩
  intro c ε uIn hc hε hcut huIn S r hrows p hp s hs T X Y ratio
  have hcp := rrP_sourceParameterBounds hn hc
  have hpar := rrP_parameterShifts hcp.1 hcp.2 hε.le (hcut.trans he1)
  have hcε : cEps c ε ≠ 0 := sq_pos_iff.mp (by linarith only [hpar.2.2.2.1])
  have hu : p.1 < 0 := hp.1.2.1.trans_lt (uEps_neg hε)
  have hv : p.2 < 0 := hp.2.trans_lt (vCurveEps_neg c Λ ε _ hΛ hcε (uEps_neg hε))
  obtain ⟨hseg, hXlo, hXhi, hTlo, hThi, hYlo, hYhi⟩ :=
    hpower c ε uIn hc hε hcut huIn p hp.1 hp.2 s hs
  have hp' : (s, p.2) ∈ S := ⟨hseg, hp.2⟩
  have hs0 : s < 0 := hseg.2.1.trans_lt (uEps_neg hε)
  have huabs := abs_pos.mpr hu.ne
  have hsabs := abs_pos.mpr hs0.ne
  have hX : 0 < X := Real.rpow_pos_of_pos huabs _
  have hT : 0 < T := Real.rpow_pos_of_pos hsabs _
  have hY : 0 < Y := Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _
  obtain ⟨huVlo, huVhi, hrlo, _⟩ := hrows p hp
  obtain ⟨hsVlo, hsVhi, _, hrhi⟩ := hrows (s, p.2) hp'
  have hXhi' := hXhi.trans (show 4 * X ≤ 256 * X by linarith)
  have hThi' := hThi.trans (show 4 * T ≤ 256 * T by linarith)
  have hpow := rr64bW_weightConversion (by norm_num : (1 : ℝ) ≤ 256) hX hT hY hsabs
    hXlo hXhi' hTlo hThi' hYlo hYhi
  obtain ⟨hdlo, hdhi⟩ := rr64bW_ratioComparison hA (hX.trans_le hXlo)
    (hT.trans_le hTlo) (hY.trans_le hYlo) huVlo huVhi hsVlo hsVhi
  have hdnon : 0 ≤ ratio := (by positivity : 0 ≤
    (|s| ^ ((cEps c ε) ^ 2 + 2) + |p.2| ^ ((cEps c ε) ^ 2)) /
      (A ^ 2 * (|p.1| ^ ((cEps c ε) ^ 2 + 2) + |p.2| ^ ((cEps c ε) ^ 2)))).trans hdlo
  have hd : ratio ≤ (256 * A ^ 2) * ((T + Y) / (X + Y)) := calc
    _ ≤ _ := hdhi
    _ ≤ A ^ 2 * (256 * (T + Y) / (X + Y)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hpow.2.1 (sq_nonneg A)
    _ = _ := by ring
  have hR : r (s, p.2) / r p ≤ A ^ 2 * (|s| / |p.1|) := calc
    _ ≤ (A * |s|) / (|p.1| / A) := div_le_div₀ (by positivity) hrhi (by positivity) hrlo
    _ = _ := by field_simp
  refine ⟨hp', hR, hd, ?_⟩
  have hsqrt := Real.sqrt_le_sqrt hR
  rw [Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA.le] at hsqrt
  calc
    _ ≤ (A * Real.sqrt (|s| / |p.1|)) * ((256 * A ^ 2) * ((T + Y) / (X + Y))) ^ 2 :=
      mul_le_mul hsqrt (pow_le_pow_left₀ hdnon hd 2) (sq_nonneg _) (by positivity)
    _ = _ := by ring

/-- RIIE1-D2SHARP, C-AQ. At the matching endpoint the incoming-radius
scale in the outgoing derivative ratio is absorbed by the outgoing
weight. This is the sharper endpoint ratio used by the damped datum. -/
theorem firstStrip_matchingRatio_of_radiusRows {n : ℕ} {Λ c A : ℝ} (hn : 4 ≤ n)
    (hΛ : Λ < 0) (hA : 0 < A) (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) :
    ∃ U > 0, U ≤ 1 ∧ ∃ e > 0, e ≤ 1 / 16 ∧ ∃ H > 0,
      ∀ ε uIn : ℝ, 0 < ε → ε ≤ e → -U ≤ uIn →
      let S := RrChainC.firstStrip c Λ uIn ε
      ∀ r : ℝ × ℝ → ℝ,
      (∀ p ∈ S,
        let Xe := |p.1| ^ ((cEps c ε) ^ 2 + 2)
        let Ye := |p.2| ^ ((cEps c ε) ^ 2)
        (Xe + Ye) / (A * Ye) ≤ partialV S r p ∧
        partialV S r p ≤ A * (Xe + Ye) / Ye ∧
        |p.1| / A ≤ r p ∧ r p ≤ A * |p.1|) →
      ∀ p ∈ S,
        let b := inverseEpsilonCurve c Λ ε p.2
        let X := |p.1| ^ (c ^ 2 + 2)
        let Y := |p.2| ^ (c ^ 2)
        (b, p.2) ∈ S ∧ r (b, p.2) / r p ≤ H * (|b| / |p.1|) ∧
        partialV S r (b, p.2) / partialV S r p ≤ H * (Y / (X + Y)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hcq : c ^ 2 = 1 - 1 / (2 * (n : ℝ)) := by rw [hc]; field_simp
  obtain ⟨hc0, hc1⟩ := rrP_sourceParameterBounds hn hc
  obtain ⟨U, hU, hU1, e, he, he1, hprop⟩ := firstStrip_propagator_of_radiusRows hn hΛ hA
  obtain ⟨l, hl, _, _, hcurve⟩ := O2Chain.o2RiL1_matchingComparability n hn c Λ hΛ hcq
  obtain ⟨UW, hUW, hUW1, eW, heW, heW1, hwidth⟩ := rr64bW_firstStripWidths hn hΛ
  let H := 256 * A ^ 2 * (1 / l + 1)
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨min U UW, lt_min hU hUW, (min_le_left _ _).trans hU1,
    min e eW, lt_min he heW, (min_le_left _ _).trans he1, H, hH, ?_⟩
  intro ε uIn hε hcut huIn S r hrows p hp b X Y
  have huP : -U ≤ uIn := (neg_le_neg (min_le_left _ _)).trans huIn
  have huW : -UW ≤ uIn := (neg_le_neg (min_le_right _ _)).trans huIn
  have heP : ε ≤ e := hcut.trans (min_le_left _ _)
  have heW' : ε ≤ eW := hcut.trans (min_le_right _ _)
  have h16 := heP.trans he1
  have hpar := rrP_parameterShifts hc0 hc1 hε.le h16
  have hcε : cEps c ε ≠ 0 := sq_pos_iff.mp (by linarith only [hpar.2.2.2.1])
  have ht := uEps_neg hε
  have hu := hp.1.2.1.trans_lt ht
  have hv := hp.2.trans_lt (vCurveEps_neg c Λ ε _ hΛ hcε ht)
  obtain ⟨hb, hbv⟩ := rr64bW_inverseCurve hΛ hcε hv
  have hmono := rr64bW_curveStrictMono hΛ hcε
  have hub : p.1 ≤ b := by
    by_contra! h
    have hlt := hmono hb.le hu.le h
    rw [hbv] at hlt
    exact (not_lt_of_ge hp.1.2.2.1) hlt
  have hbt : b ≤ uEps ε := by
    by_contra! h
    have hlt := hmono ht.le hb.le h
    rw [hbv] at hlt
    exact (not_lt_of_ge hp.2) hlt
  have hb1 : |b| ≤ 1 := by
    rw [abs_of_neg hb]
    linarith only [hub, hp.1.1, huP, hU1]
  have hqChart : vCurve ((1 - ε) * c) Λ b = vCurveEps c Λ ε b := by
    unfold vCurve vCurveEps zC zEps alphaC alphaEps cEps
    simp only [neg_mul, Real.rpow_eq_pow]
  have habsV : |p.2| ≤ 1 := (hwidth c ε uIn hc hε heW' huW p hp.1 hp.2).2.2.2.2.1
  have hlo := (hcurve ε ⟨hε, h16.trans (by norm_num)⟩ b hb hbt hb1).1
  rw [hqChart, hbv] at hlo
  have hVY : |p.2| ≤ Y := calc
    _ = |p.2| ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hv.ne) habsV hc1.le
  have hT : |b| ^ (c ^ 2 + 2) ≤ Y / l := (le_div_iff₀ hl).mpr (by
    rw [mul_comm]
    exact hlo.trans hVY)
  obtain ⟨hseg, hR, hd, _⟩ := hprop c ε uIn hc hε heP huP r hrows p hp b ⟨hub, le_rfl⟩
  have hA2 : A ^ 2 ≤ H := by
    have hinv : 0 ≤ 1 / l := by positivity
    dsimp [H]
    nlinarith only [sq_nonneg A, mul_nonneg (sq_nonneg A) hinv]
  have hden : 0 ≤ X + Y := by dsimp [X, Y]; positivity
  refine ⟨hseg, hR.trans (mul_le_mul_of_nonneg_right hA2 (by positivity)), hd.trans ?_⟩
  calc
    _ ≤ (256 * A ^ 2) * ((Y / l + Y) / (X + Y)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (add_le_add hT le_rfl) hden) (by positivity)
    _ = _ := by dsimp [H]; ring

end CriticalCollapse.Prio4
