module

public import CriticalCollapse.Proofs.O2Chain.D2ThetaFirstStrip
public import CriticalCollapse.Proofs.O2Chain.D2BackgroundLower
public import CriticalCollapse.Proofs.O2Chain.D2MatchingSegment
public import CriticalCollapse.Proofs.O2Chain.BondiLocalization
public import CriticalCollapse.Proofs.O2Chain.ThetaLogEstimate

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory DoubleNull MiscBGB Elem

/-- Graph node O2-D2 (BTHETA-RERUN §5): integrate the actual background
Bondi derivative against the explicit majorant of the damping weight.
The integration reaches the perturbed matching curve, and retains the
outgoing term from the corrected BTheta estimate. -/
theorem o2D2_backgroundThetaIntegral {n : ℕ} (hn : 4 ≤ n) {Λ θ : ℝ}
    (hΛ : Λ < 0) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 3) :
    ∃ U > 0, ∃ E > 0, E ≤ 1 / 16 ∧ ∃ C > 0,
      ∀ uIn ∈ Ico (-U) 0, ∀ ε ∈ Ioc 0 E,
        ∀ p ∈ firstStrip (b0c n) Λ uIn ε,
          let D := B0.toUV n '' B0.b0D uIn
          let r := bgCommonRadius hn hΛ uIn
          let φ := bgCommonScalar hn hΛ uIn
          let q := b0c n ^ 2
          let x := |p.1|
          let V := B0.b0Vchart n p.2
          let y := |V|
          let a := |uCurve ((1 - ε) * b0c n) Λ p.2|
          let X := x ^ (q + 2)
          let Y := y ^ (2 * (n : ℝ) - 1)
          let W := fun s : ℝ =>
            let T := s ^ (q + 2)
            Real.sqrt (s / x) * ((T + Y) * T / ((X + Y) ^ 2 * s))
          let f := fun s => W s * (1 + Real.log (1 / s)) *
            |bondiRadial D r (bondiRadial D r φ) (-s, V)|
          IntervalIntegrable f volume a x ∧
            (∫ s in a..x, f s) ≤
              C * ((1 + Real.log (1 / x)) * x ^ (-(2 : ℝ)) + y * x ^ (-(9 : ℝ))) := by
  let c := b0c n
  have hc := b0Par_c_sq n hn
  obtain ⟨UT, hUT, _, hUTbg, ET, hET, hET1, B, hB, HT⟩ :=
    o2D2_thetaBackgroundFirstStrip hn hΛ
  obtain ⟨UL, hUL, _, _, EL, hEL, hEL1, L, hL, HL⟩ :=
    o2D2_backgroundOutgoingLower hn hΛ
  obtain ⟨US, hUS, k, hk, HS⟩ := o2D2_matchingSegment n hn c Λ hΛ hc
  obtain ⟨UG, hUG, HG⟩ := o2C2w_stripGeometry n hn c Λ hΛ hc
  have hq := (b0Par_c_sq_mem n hn).1
  obtain ⟨A, hA, HA⟩ := o2D2_correctedThetaIntegral_log (n : ℝ) (c ^ 2) θ k
    (by exact_mod_cast hn) hq.1 hq.2.le hθ hθ1 hk
  let U := min (min UT UL) (min US UG)
  let E := min ET EL
  refine ⟨U, lt_min (lt_min hUT hUL) (lt_min hUS hUG), E, lt_min hET hEL,
    (min_le_left _ _).trans hET1, A * B, mul_pos hA hB, ?_⟩
  intro uIn huIn ε hε p hp D r φ q x V y a X Y W f
  have hcut {u : ℝ} (hu : U ≤ u) : uIn ∈ Ico (-u) 0 :=
    ⟨(neg_le_neg hu).trans huIn.1, huIn.2⟩
  have huT := hcut ((min_le_left _ _).trans (min_le_left _ _))
  have huL := hcut ((min_le_left _ _).trans (min_le_right _ _))
  have huS := hcut ((min_le_right _ _).trans (min_le_left _ _))
  have huG := hcut ((min_le_right _ _).trans (min_le_right _ _))
  have heT : ε ∈ Ioc 0 ET := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have heL : ε ≤ EL := hε.2.trans (min_le_right _ _)
  have heS : ε ∈ Ioc 0 (1 / 2 : ℝ) := ⟨hε.1, heL.trans (hEL1.trans (by norm_num))⟩
  obtain ⟨hb, hb0, _, hseg, hy, hy1, hkya⟩ := HS uIn huS ε heS p hp
  obtain ⟨_, hv, _, hx1⟩ := HG uIn huG ε heS p hp
  have ha : 0 < a := abs_pos.mpr hb0.ne
  have hax : a ≤ x := by
    dsimp only [a, x]
    rw [abs_of_neg hb0, abs_of_neg hp.2.1]
    exact neg_le_neg hb.1
  have hx := ha.trans_le hax
  have hseg' (s : ℝ) (hs : s ∈ Icc a x) : (-s, p.2) ∈ firstStrip c Λ uIn ε := by
    have hsa := hs.1
    have hsx := hs.2
    dsimp only [a] at hsa
    dsimp only [x] at hsx
    rw [abs_of_neg hb0] at hsa
    rw [abs_of_neg hp.2.1] at hsx
    exact hseg (-s) ⟨by linarith only [hsx], by linarith only [hsa]⟩
  have hpD (s : ℝ) (hs : s ∈ Icc a x) : (-s, V) ∈ D := by
    have hp' := hseg' s hs
    obtain ⟨hu, hv', hw, _⟩ := HG uIn huG ε heS (-s, p.2) hp'
    refine ⟨(-s, p.2), ⟨hu.1, ?_, hv'⟩, rfl⟩
    have hh : |p.2| ≤ |-s| := hw
    rw [abs_of_neg hv, abs_of_neg hp'.2.1] at hh
    linarith only [hh]
  have hrv (s : ℝ) (hs : s ∈ Icc a x) : 0 < partialV D r (-s, V) := by
    have hp' := hseg' s hs
    have hgeom := HG uIn huG ε heS (-s, p.2) hp'
    have hcurve (u : ℝ) : NCData.vCurveEps (b0c n) Λ ε u = vCurve ((1 - ε) * b0c n) Λ u := by
      unfold NCData.vCurveEps NCData.zEps NCData.alphaEps NCData.cEps vCurve zC alphaC
      simp only [Real.rpow_eq_pow, neg_mul]
    have hbnd := HL ε uIn hε.1 heL huL (-s) p.2 hgeom.1
      (by rw [hcurve]; exact hp'.2.2.1)
      (by rw [hcurve]; exact hp'.2.2.2)
    exact (mul_pos hL (add_pos_of_pos_of_nonneg
      (Real.rpow_pos_of_pos (abs_pos.mpr hp'.2.1.ne) _) (Real.rpow_nonneg (abs_nonneg _) _))).trans_le hbnd
  have hSol := bgSource_common_chart_solution hn hΛ uIn
    (hcut (((min_le_left _ _).trans (min_le_left _ _)).trans hUTbg)) 3 (by norm_num)
  have hPV := (contDiffOn_partialV (n := 1)
    (hSol.2.2.2.1.of_le (by norm_num)) hSol.2.1).continuousOn
  obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.mp hPV (Ioi 0) isOpen_Ioi
  change (partialV D r) ⁻¹' Ioi 0 ∩ D = O ∩ D at hOeq
  have hlocal := Model2.isDoubleNullSolution_mono hSol
    (show D ∩ O ⊆ D from inter_subset_left) (hSol.2.1.inter hO)
  have hlocPV (z : ℝ × ℝ) (hz : z ∈ D ∩ O) : partialV (D ∩ O) r z ≠ 0 := by
    rw [(Ria279.partials_inter_open6 (D := D) hO hz.2 r).2]
    have hh : z ∈ O ∩ D := ⟨hz.2, hz.1⟩
    rw [← hOeq] at hh
    exact (show 0 < partialV D r z from hh.1).ne'
  have hTheta : ContinuousOn (fun s => bondiRadial D r (bondiRadial D r φ) (-s, V)) (Icc a x) := by
    have hmap : MapsTo (fun s : ℝ => (-s, V)) (Icc a x) (D ∩ O) := by
      intro s hs
      have hmem : (-s, V) ∈ (partialV D r) ⁻¹' Ioi 0 ∩ D := ⟨hrv s hs, hpD s hs⟩
      rw [hOeq] at hmem
      exact ⟨hmem.2, hmem.1⟩
    have hcont := (o2D2_secondRadialRegularity hlocal hlocPV).continuousOn.comp
      ((continuous_neg.prodMk continuous_const).continuousOn) hmap
    exact hcont.congr (fun s hs =>
      (o2D2_bondiOpenRestriction (Ω2 := bgCommonLapse hn hΛ uIn) Λ hO (hmap hs)).2.1.symm)
  have hXY : 0 < X + Y := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hx _)
    (Real.rpow_nonneg hy.le _)
  have hW : ContinuousOn W (Icc a x) := by
    dsimp only [W]
    apply ContinuousOn.mul
    · exact (continuous_id.div_const x).sqrt.continuousOn
    · apply ContinuousOn.div
      · have hpow : ContinuousOn (fun s : ℝ => s ^ (q + 2)) (Icc a x) :=
          continuousOn_id.rpow_const (fun s hs => Or.inl (ha.trans_le hs.1).ne')
        exact (hpow.add continuousOn_const).mul hpow
      · exact continuousOn_id.const_mul _
      · exact fun s hs => mul_ne_zero (pow_ne_zero _ hXY.ne') (ha.trans_le hs.1).ne'
  have hlog : ContinuousOn (fun s : ℝ => 1 + Real.log (1 / s)) (Icc a x) :=
    continuousOn_const.add
      ((continuousOn_const.div continuousOn_id
        (fun s hs => (ha.trans_le hs.1).ne')).log
          (fun s hs => div_ne_zero one_ne_zero (ha.trans_le hs.1).ne'))
  have hf : ContinuousOn f (Icc a x) := (hW.mul hlog).mul hTheta.abs
  refine ⟨hf.intervalIntegrable_of_Icc hax, ?_⟩
  have hBound := HA a x y B ha hax hx1 hy hy1 hkya hB.le f hf
  specialize hBound (by
    intro s hs X' T' Y'
    have hΘ := HT uIn huT ε heT (-s, p.2) (hseg' s hs)
    have hs0 := ha.trans_le hs.1
    have hs1 := hs.2.trans hx1
    have hlog0 : 0 ≤ 1 + Real.log (1 / s) := by
      have hl := Real.log_nonneg ((le_div_iff₀ hs0).2 (by simpa using hs1))
      linarith
    have hΘ' := hΘ
    dsimp only [B0.toUV, Prod.fst, Prod.snd] at hΘ'
    rw [abs_neg, abs_of_pos hs0] at hΘ'
    change _ ≤ B * _ at hΘ'
    have hW0 : 0 ≤ W s := by dsimp only [W, X, Y]; positivity
    rw [show |f s| = f s from abs_of_nonneg (mul_nonneg
      (mul_nonneg hW0 hlog0) (abs_nonneg _))]
    calc
      f s ≤ W s * (1 + Real.log (1 / s)) * (B * _) :=
        mul_le_mul_of_nonneg_left hΘ' (mul_nonneg hW0 hlog0)
      _ = _ := by dsimp only [W, X', T', Y', X, Y]; ring)
  have hInt : (∫ s in a..x, f s) ≤ ∫ s in a..x, |f s| :=
    intervalIntegral.integral_mono_on hax
      (hf.intervalIntegrable_of_Icc hax) (hf.intervalIntegrable_of_Icc hax).abs
        (fun s _ => le_abs_self (f s))
  exact hInt.trans (hBound.trans_eq (by ring))

end CriticalCollapse.O2Chain
