module

public import CriticalCollapse.Proofs.O2Chain.D2ThetaRegionI
public import CriticalCollapse.Proofs.O2Chain.D2ThetaQuotientBound
public import CriticalCollapse.Proofs.O2Chain.D2SeamComparison
public import CriticalCollapse.Proofs.MiscBGB.FirstStripBackground

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set Elem Ri211 MiscBGB

/-- Graph node O2-D2 (BG-CEPS §7): the corrected background scalar
envelope on the actual first strip. The radius remainder is written
using the perturbed endpoint required by the D2 source integral.
The cutoff also ensures the Region I part lies in the regime (X ≤ Y). -/
theorem o2D2_thetaBackgroundFirstStrip {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ U ≤ bgSourceCutoff hn hΛ ∧
    ∃ E > 0, E ≤ 1 / 16 ∧ ∃ C > 0,
      ∀ uIn ∈ Ico (-U) 0, ∀ ε ∈ Ioc 0 E,
        ∀ p ∈ firstStrip (b0c n) Λ uIn ε,
          let D := B0.toUV n '' B0.b0D uIn
          let r := bgCommonRadius hn hΛ uIn
          let φ := bgCommonScalar hn hΛ uIn
          let q := b0c n ^ 2
          let s := |p.1|
          let y := |B0.b0Vchart n p.2|
          let X := s ^ (q + 2)
          let Y := y ^ (2 * (n : ℝ) - 1)
          let b := |uCurve ((1 - ε) * b0c n) Λ p.2|
          |bondiRadial D r (bondiRadial D r φ) (B0.toUV n p)| ≤ C *
            (s ^ (-(2 : ℝ)) + s ^ (-(1 / 2 : ℝ)) * y ^ (-3 * (n : ℝ)) * min 1 ((Y / X) ^ 2) +
              (if Y < X then X⁻¹ ^ 2 * b ^ (-(1 / 2 : ℝ)) * y ^ ((n : ℝ) - 1) *
                (s ^ (q + 1) + s ^ (-(1 / 2 : ℝ)) * y ^ ((n : ℝ) - 1)) else 0)) := by
  let c := b0c n
  let q := c ^ 2
  have hq := b0Par_c_sq_mem n hn
  have hq0 : 0 < q := (by norm_num : (0 : ℝ) < 7 / 8).trans_le hq.1.1
  have hq1 : q < 1 := hq.1.2
  let K := (4 : ℝ) ^ (zC c - 1) * |Λ| ^ (1 / q)
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  let d := (q + 2) * (1 - q)
  have hd : 0 < d := mul_pos (by positivity) (sub_pos.mpr hq1)
  let Uwidth := K ^ (q / d)
  have hUwidth : 0 < Uwidth := Real.rpow_pos_of_pos hK _
  obtain ⟨UI, hUI, hUI1, hUIS, CI, hCI, HI⟩ := o2D2_thetaBackgroundRegionI hn hΛ
  obtain ⟨CII, hCII, HII⟩ := o2D2_thetaBackgroundRegionII hn hΛ
  obtain ⟨US, hUS, _, E, hE, hE16, HS⟩ := iifBg_firstStrip_source_split hn (b0Par_c_sq n hn) hΛ
  obtain ⟨UG, hUG, HG⟩ := o2C2w_stripGeometry n hn c Λ hΛ (b0Par_c_sq n hn)
  obtain ⟨UT, hUT, L, hL, _, _, HT⟩ := o2D2_seamComparison n hn c Λ hΛ (b0Par_c_sq n hn)
  let U := min UI (min US (min UG (min UT Uwidth)))
  have hU : 0 < U := lt_min hUI (lt_min hUS (lt_min hUG (lt_min hUT hUwidth)))
  have hUI' : U ≤ UI := min_le_left _ _
  have hUS' : U ≤ US := (min_le_right _ _).trans (min_le_left _ _)
  have hUG' : U ≤ UG := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUT' : U ≤ UT := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hUwidth' : U ≤ Uwidth := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let M := 1 + L ^ (-(1 / 2 : ℝ))
  have hM : 1 ≤ M := le_add_of_nonneg_right (Real.rpow_nonneg hL.le _)
  let C := CI + CII * M
  have hC : 0 < C := add_pos hCI (mul_pos hCII (by linarith only [hM]))
  have hCI' : CI ≤ C := le_add_of_nonneg_right (mul_nonneg hCII.le (by linarith only [hM]))
  have hCII' : CII * M ≤ C := le_add_of_nonneg_left hCI.le
  refine ⟨U, hU, hUI'.trans hUI1, hUI'.trans hUIS, E, hE, hE16, C, hC, ?_⟩
  intro uIn huIn ε hε p hp D r φ q' s y X Y b
  have huCut {u : ℝ} (hu : U ≤ u) : uIn ∈ Ico (-u) 0 :=
    ⟨(neg_le_neg hu).trans huIn.1, huIn.2⟩
  have hε' : ε ∈ Ioc 0 (1 / 2 : ℝ) := ⟨hε.1, hε.2.trans (hE16.trans (by norm_num))⟩
  obtain ⟨hu, hv, _, _⟩ := HG uIn (huCut hUG') ε hε' p hp
  have huS : |uIn| ≤ US := by
    rw [abs_of_neg huIn.2]
    linarith only [huIn.1, hUS']
  have hc_eq (u : ℝ) : NCData.vCurveEps (b0c n) Λ ε u = vCurve ((1 - ε) * b0c n) Λ u := by
    unfold NCData.vCurveEps NCData.zEps NCData.alphaEps NCData.cEps vCurve zC alphaC
    simp only [Real.rpow_eq_pow, neg_mul]
  obtain ⟨hregion, hEnlarged⟩ := HS ε uIn p.1 p.2 hε.1 hε.2 huS hu
    (by simpa only [hc_eq] using hp.2.2.1) (by simpa only [hc_eq] using hp.2.2.2)
  have hs : 0 < s := abs_pos.mpr hp.2.1.ne
  have hy : 0 < y := abs_pos.mpr (B0.b0Vchart_neg hv).ne
  have hX : 0 < X := Real.rpow_pos_of_pos hs _
  have hshape : |p.2| = y ^ (2 * n) := (background_chart_nat_weights hn hv).1.symm
  have hscale : |p.2| ^ (-(3 / 2 : ℝ)) = y ^ (-3 * (n : ℝ)) := by
    rw [hshape, ← Real.rpow_natCast, ← Real.rpow_mul hy.le, Nat.cast_mul, Nat.cast_ofNat]
    congr 1
    ring
  rcases hregion with hI | hII
  · have hraw := hEnlarged hI
    have hwidth : K * X ≤ |p.2| := by
      rw [abs_of_neg hv]
      have hh := hraw.2.2.2
      change p.2 ≤ -(K * X) at hh
      linarith only [hh]
    have hsU : s ≤ Uwidth := by
      dsimp only [s]
      rw [abs_of_neg hp.2.1]
      linarith only [hp.1, huIn.1, hUwidth']
    have hexp : X ^ (1 - q) ≤ K ^ q := by
      have h := Real.rpow_le_rpow hs.le hsU hd.le
      have hden : q / d * d = q := div_mul_cancel₀ q hd.ne'
      change (K ^ (q / d)) ^ d ≥ s ^ d at h
      rw [← Real.rpow_mul hK.le, hden] at h
      change (s ^ (q + 2)) ^ (1 - q) ≤ _
      rw [← Real.rpow_mul hs.le]
      exact h
    have hXY : X ≤ Y := by
      change X ≤ |B0.b0Vchart n p.2| ^ (2 * (n : ℝ) - 1)
      rw [background_chart_power_weight hn]
      calc
        X = X ^ (1 - q) * X ^ q := by rw [← Real.rpow_add hX, sub_add_cancel, Real.rpow_one]
        _ ≤ K ^ q * X ^ q := mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hX.le _)
        _ = (K * X) ^ q := (Real.mul_rpow hK.le hX.le).symm
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hwidth hq0.le
    have hmin : min 1 ((Y / X) ^ 2) = 1 := by
      have hh := (one_le_div hX).mpr hXY
      exact min_eq_left (one_le_pow₀ hh)
    have hΘ := HI uIn (huCut hUI') p hraw
    rw [hscale] at hΘ
    rw [hmin, mul_one, ite_eq_right hXY.not_gt, add_zero]
    exact hΘ.trans (mul_le_mul hCI' (le_add_of_nonneg_left (by positivity))
      (by positivity) hC.le)
  · have hreg : B0.regionII n Λ uIn = CriticalCollapse.regionII c Λ uIn := by
      have he : 1 + alphaC (b0c n) / b0c n ^ 2 = b0c n ^ 2 + 2 := by
        rw [alphaC, mul_div_cancel_left₀ _ hq0.ne']
        ring
      simp only [B0.regionII, CriticalCollapse.regionII, Elem.b0vC, Elem.b0K, Elem.b0z,
        c, zC, he, neg_mul]
    have hpII : B0.toUV n p ∈ B0.toUV n '' B0.regionII n Λ uIn :=
      ⟨p, by rwa [hreg], rfl⟩
    have hUmin : U ≤ min 1 (bgSourceCutoff hn hΛ) :=
      le_min (hUI'.trans hUI1) (hUI'.trans hUIS)
    have hΘ := HII uIn (huCut hUmin) (B0.toUV n p) hpII
    let a := |uCurve c Λ p.2|
    have ha : -y ^ (2 * n) = p.2 := by rw [← hshape, abs_of_neg hv, neg_neg]
    dsimp only at hΘ
    change _ ≤ CII * (s ^ (-(2 : ℝ)) +
      s ^ (-(1 / 2 : ℝ)) * y ^ (-3 * (n : ℝ)) * min 1 ((Y / X) ^ 2) +
      (if Y < X then X⁻¹ ^ 2 * |uCurve c Λ (-y ^ (2 * n))| ^ (-(1 / 2 : ℝ)) *
        y ^ ((n : ℝ) - 1) * (s ^ (q + 1) + s ^ (-(1 / 2 : ℝ)) * y ^ ((n : ℝ) - 1))
       else 0)) at hΘ
    rw [ha] at hΘ
    have hT := (HT uIn (huCut hUT') ε hε' p hp).2.2.2
    change a ^ (-(1 / 2 : ℝ)) ≤ L ^ (-(1 / 2 : ℝ)) * b ^ (-(1 / 2 : ℝ)) at hT
    let ordinary := s ^ (-(2 : ℝ)) +
      s ^ (-(1 / 2 : ℝ)) * y ^ (-3 * (n : ℝ)) * min 1 ((Y / X) ^ 2)
    let tail (t : ℝ) := X⁻¹ ^ 2 * t ^ (-(1 / 2 : ℝ)) * y ^ ((n : ℝ) - 1) *
      (s ^ (q + 1) + s ^ (-(1 / 2 : ℝ)) * y ^ ((n : ℝ) - 1))
    have hOrd : 0 ≤ ordinary :=
      add_nonneg (by positivity) (mul_nonneg (by positivity) (le_min zero_le_one (sq_nonneg _)))
    have hTail : 0 ≤ tail b := by dsimp only [tail, b]; positivity
    have hTa : tail a ≤ M * tail b := by
      have hh : a ^ (-(1 / 2 : ℝ)) ≤ M * b ^ (-(1 / 2 : ℝ)) :=
        hT.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
          (Real.rpow_nonneg (abs_nonneg _) _))
      calc
        _ ≤ X⁻¹ ^ 2 * (M * b ^ (-(1 / 2 : ℝ))) * y ^ ((n : ℝ) - 1) *
            (s ^ (q + 1) + s ^ (-(1 / 2 : ℝ)) * y ^ ((n : ℝ) - 1)) := by
          dsimp only [tail]
          gcongr
        _ = _ := by dsimp only [tail]; ring
    change _ ≤ C * (ordinary + if Y < X then tail b else 0)
    apply hΘ.trans
    change CII * (ordinary + if Y < X then tail a else 0) ≤ _
    calc
      _ ≤ CII * (M * ordinary + M * (if Y < X then tail b else 0)) := by
        apply mul_le_mul_of_nonneg_left _ hCII.le
        apply add_le_add ((one_mul ordinary).symm.trans_le (mul_le_mul_of_nonneg_right hM hOrd))
        split_ifs with h
        · exact hTa
        · simp
      _ = CII * M * (ordinary + if Y < X then tail b else 0) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCII' (add_nonneg hOrd (by
        split_ifs
        · exact hTail
        · exact le_rfl))

end CriticalCollapse.O2Chain
