module

public import CriticalCollapse.Proofs.O2Chain.D2MatchingSegment

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set

/-- Graph node O2-D2 (BG-CEPS §7.3 and BTHETA-RERUN §4): the
background seam time and the perturbed integration endpoint are
uniformly comparable on the same characteristic. -/
theorem o2D2_seamComparison
    (n : ℕ) (hn : 4 ≤ n) (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) :
    ∃ U > 0, ∃ L > 0, ∃ H > 0,
      ∀ uIn ∈ Ico (-U) 0, ∀ ε ∈ Ioc 0 (1 / 2 : ℝ),
        ∀ p ∈ firstStrip c Λ uIn ε,
          let a := |uCurve c Λ p.2|
          let b := |uCurve ((1 - ε) * c) Λ p.2|
          0 < b ∧ L * b ≤ a ∧ a ≤ H * b ∧
            a ^ (-(1 / 2 : ℝ)) ≤ L ^ (-(1 / 2 : ℝ)) * b ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨U, hU, hgeom⟩ := o2C2w_stripGeometry n hn c Λ hΛ hc
  obtain ⟨U', hU', k, hk, hsegment⟩ := o2D2_matchingSegment n hn c Λ hΛ hc
  obtain ⟨lo, hlo, hi, hhi, hcompare⟩ := o2RiL1_matchingComparability n hn c Λ hΛ hc
  let d := 1 / (c ^ 2 + 2)
  let K := Riid288.curveK c Λ
  let A := K ^ (-d)
  have hK : 0 < K := Riid288.curveK_pos c hΛ
  have hA : 0 < A := Real.rpow_pos_of_pos hK _
  refine ⟨min U U', lt_min hU hU', A * lo ^ d, by positivity,
    A * hi ^ d, by positivity, ?_⟩
  intro uIn huIn ε hε p hp a b
  have huU : uIn ∈ Ico (-U) 0 :=
    ⟨by linarith only [huIn.1, min_le_left U U'], huIn.2⟩
  have huU' : uIn ∈ Ico (-U') 0 :=
    ⟨by linarith only [huIn.1, min_le_right U U'], huIn.2⟩
  obtain ⟨_, hv, _, hu1⟩ := hgeom uIn huU ε hε p hp
  obtain ⟨hb, hb0, hbv, _, _, _, _⟩ := hsegment uIn huU' ε hε p hp
  have hb1 : b ≤ 1 := by
    dsimp only [b]
    rw [abs_of_neg hb0]
    rw [abs_of_neg hp.2.1] at hu1
    linarith only [hb.1, hu1]
  have hbpos : 0 < b := abs_pos.mpr hb0.ne
  obtain ⟨hloV, hhiV⟩ := hcompare ε hε _ hb0 hb.2 hb1
  rw [hbv] at hloV hhiV
  have hq := o2J2_positiveGap n hn c hc
  have hq0 : 0 < c ^ 2 := by linarith only [hq.1]
  have ha : a = A * |p.2| ^ d := by
    dsimp only [a, A, K, d]
    rw [Riid288.uCurve_eq hq0 hΛ, abs_neg, abs_of_nonneg (by positivity)]
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hexp : (c ^ 2 + 2) * d = 1 := by
    dsimp only [d]
    exact mul_one_div_cancel (by positivity : c ^ 2 + 2 ≠ 0)
  have hloB := Real.rpow_le_rpow (by positivity) hloV hd
  have hhiB := Real.rpow_le_rpow (abs_nonneg _) hhiV hd
  change (lo * b ^ (c ^ 2 + 2)) ^ d ≤ _ at hloB
  change _ ≤ (hi * b ^ (c ^ 2 + 2)) ^ d at hhiB
  rw [Real.mul_rpow hlo.le (by positivity), ← Real.rpow_mul hbpos.le, hexp,
    Real.rpow_one] at hloB
  rw [Real.mul_rpow hhi.le (by positivity), ← Real.rpow_mul hbpos.le, hexp,
    Real.rpow_one] at hhiB
  have hlower : (A * lo ^ d) * b ≤ a := by
    rw [ha, mul_assoc]
    exact mul_le_mul_of_nonneg_left hloB hA.le
  have hupper : a ≤ (A * hi ^ d) * b := by
    rw [ha, mul_assoc]
    exact mul_le_mul_of_nonneg_left hhiB hA.le
  refine ⟨hbpos, hlower, hupper, ?_⟩
  have hpw := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (A * lo ^ d) * b)
    hlower (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  rwa [Real.mul_rpow (by positivity) hbpos.le] at hpw

end CriticalCollapse.O2Chain
