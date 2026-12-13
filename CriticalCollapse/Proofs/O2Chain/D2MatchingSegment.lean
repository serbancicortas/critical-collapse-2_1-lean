module

public import CriticalCollapse.Proofs.O2Chain.BoundaryCurve
public import CriticalCollapse.Proofs.O2Chain.BoundaryDamping
public import CriticalCollapse.Proofs.O2Chain.BoundaryPowers
public import CriticalCollapse.Proofs.O2Chain.CharacteristicExchange
public import CriticalCollapse.Proofs.B0.Regions

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set

/-- Graph node O2-D2 (RR-O2 §8.2–8.3): the actual fixed-v segment ends
on the perturbed matching curve. Its reflected lower endpoint has the
uniform lower power bound required by the source integrals. -/
theorem o2D2_matchingSegment
    (n : ℕ) (hn : 4 ≤ n) (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) :
    ∃ U > 0, ∃ k > 0, ∀ uIn ∈ Ico (-U) 0, ∀ ε ∈ Ioc 0 (1 / 2 : ℝ),
      ∀ p ∈ firstStrip c Λ uIn ε,
        let b := uCurve ((1 - ε) * c) Λ p.2
        let V := B0.b0Vchart n p.2
        b ∈ Icc p.1 (Elem.uEps ε) ∧ b < 0 ∧
        vCurve ((1 - ε) * c) Λ b = p.2 ∧
        (∀ t ∈ Icc p.1 b, (t, p.2) ∈ firstStrip c Λ uIn ε) ∧
        0 < |V| ∧ |V| ≤ 1 ∧
        k * |V| ^ (2 * (n : ℝ) / (c ^ 2 + 2)) ≤ |b| := by
  obtain ⟨U, hU, hgeom⟩ := o2C2w_stripGeometry n hn c Λ hΛ hc
  obtain ⟨lo, hlo, hi, hhi, hcurve⟩ := o2RiL1_matchingComparability n hn c Λ hΛ hc
  let k := hi ^ (-(1 / (c ^ 2 + 2) : ℝ))
  refine ⟨U, hU, k, Real.rpow_pos_of_pos hhi _, ?_⟩
  intro uIn huIn ε hε p hp b V
  obtain ⟨hu, hv0, hvu, hu1⟩ := hgeom uIn huIn ε hε p hp
  have hq := o2J2_positiveGap n hn c hc
  have hce : 0 < ((1 - ε) * c) ^ 2 := by
    rw [mul_pow]
    exact mul_pos (sq_pos_of_pos (by linarith [hε.2])) (by linarith [hq.1])
  have hb0 : b < 0 := by
    dsimp [b, uCurve]
    exact neg_neg_of_pos (mul_pos (mul_pos
      (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _))
      (Real.rpow_pos_of_pos (abs_pos.mpr hv0.ne) _))
  have hInv : vCurve ((1 - ε) * c) Λ b = p.2 :=
    Riid288.vCurve_uCurve hce hΛ hv0
  have hmono := (o2Mj_curveMonotone hce hΛ).monotoneOn
  have hub : p.1 ≤ b := by
    by_contra! hnle
    have hstrict := o2Mj_curveMonotone hce hΛ hb0.le hp.2.1.le hnle
    rw [hInv] at hstrict
    exact (not_lt_of_ge hp.2.2.1) hstrict
  have hbt : b ≤ Elem.uEps ε := by
    by_contra! hnle
    have hstrict := o2Mj_curveMonotone hce hΛ (Elem.uEps_neg hε.1).le hb0.le hnle
    rw [hInv] at hstrict
    exact (not_lt_of_ge hp.2.2.2) hstrict
  have hb1 : |b| ≤ 1 := by
    rw [abs_of_neg hb0]
    rw [abs_of_neg hp.2.1] at hu1
    linarith only [hub, hu1]
  have hv : 0 < |p.2| := abs_pos.mpr hv0.ne
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hV : |V| = |p.2| ^ (1 / (2 * (n : ℝ))) := by
    dsimp [V, B0.b0Vchart]
    rw [abs_neg, abs_of_pos (Real.rpow_pos_of_pos hv _)]
  refine ⟨⟨hub, hbt⟩, hb0, hInv, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have ht0 : t < 0 := ht.2.trans_lt hb0
    exact ⟨hu.1.trans ht.1, ht0,
      (hmono ht0.le hb0.le ht.2).trans_eq hInv, hp.2.2.2⟩
  · rw [hV]
    exact Real.rpow_pos_of_pos hv _
  · rw [hV]
    exact Real.rpow_le_one hv.le (hvu.trans hu1) (by positivity)
  · have hpow :
        |V| ^ (2 * (n : ℝ) / (c ^ 2 + 2)) = |p.2| ^ (1 / (c ^ 2 + 2)) := by
      rw [hV, ← Real.rpow_mul hv.le]
      congr 1
      field_simp
    have hcomp := (hcurve ε hε b hb0 hbt hb1).2
    rw [hInv] at hcomp
    have hscaled := Real.rpow_le_rpow hv.le hcomp
      (show 0 ≤ 1 / (c ^ 2 + 2) by positivity)
    have hden : 0 < c ^ 2 + 2 := by positivity
    rw [Real.mul_rpow hhi.le (by positivity), ← Real.rpow_mul (abs_nonneg b),
      mul_one_div_cancel hden.ne', Real.rpow_one] at hscaled
    have hk : k * hi ^ (1 / (c ^ 2 + 2)) = 1 := by
      dsimp [k]
      rw [← Real.rpow_add hhi, neg_add_cancel, Real.rpow_zero]
    rw [hpow]
    calc
      _ ≤ k * (hi ^ (1 / (c ^ 2 + 2)) * |b|) :=
        mul_le_mul_of_nonneg_left hscaled (Real.rpow_nonneg hhi.le _)
      _ = |b| := by rw [← mul_assoc, hk, one_mul]

/-- Graph node O2-D2 (RR-O2 §8.3(i)): convert the printed Region I
second Bondi datum to its matching-curve power. The factor multiplying
the loss in the exponent is exactly `4 * (c² + 1)`. -/
theorem o2D2_matchingDatumPower
    (n : ℕ) (hn : 4 ≤ n) (c Λ θ : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) :
    ∃ C > 0, ∀ ε ∈ Ioc 0 (1 / 2 : ℝ), ∀ b : ℝ,
      b ≤ Elem.uEps ε → |b| ≤ 1 →
      let v := vCurve ((1 - ε) * c) Λ b
      |b| * |v|⁻¹ * (|b| / |v|) ^ (c ^ 2 + 1 / 2 + 4 * θ) ≤
        C * |b| ^ (-(c ^ 2) ^ 2 - 5 * c ^ 2 / 2 - 3 / 2 - 4 * (c ^ 2 + 1) * θ) := by
  obtain ⟨lo, hlo, hi, hhi, hcurve⟩ := o2RiL1_matchingComparability n hn c Λ hΛ hc
  let j := c ^ 2 + 1 / 2 + 4 * θ
  let C := max (lo ^ (-(1 + j))) (hi ^ (-(1 + j)))
  refine ⟨C, (Real.rpow_pos_of_pos hlo _).trans_le (le_max_left _ _), ?_⟩
  intro ε hε b hbt hb1 v
  have hb : b < 0 := hbt.trans_lt (Elem.uEps_neg hε.1)
  have hx : 0 < |b| := abs_pos.mpr hb.ne
  obtain ⟨hl, hh⟩ := hcurve ε hε b hb hbt hb1
  have hy : 0 < |v| := (mul_pos hlo (Real.rpow_pos_of_pos hx _)).trans_le hl
  have hmono := o2RiL1_curveMonomial hx hy hlo hl hh (a := 1 + j) (b := -(1 + j))
  have hid : |b| * |v|⁻¹ * (|b| / |v|) ^ j =
      |b| ^ (1 + j) * |v| ^ (-(1 + j)) := by
    rw [Real.div_rpow hx.le hy.le, Real.rpow_neg hy.le,
      Real.rpow_add hx 1 j, Real.rpow_one,
      Real.rpow_add hy 1 j, Real.rpow_one, mul_inv]
    ring
  have hexp : 1 + j + (c ^ 2 + 2) * (-(1 + j)) =
      -(c ^ 2) ^ 2 - 5 * c ^ 2 / 2 - 3 / 2 - 4 * (c ^ 2 + 1) * θ := by
    dsimp [j]
    ring
  change |b| * |v|⁻¹ * (|b| / |v|) ^ j ≤ _
  rwa [hid, ← hexp]

/-- Graph node O2-D2 (RR-O2 §8.3(i)): apply the damping estimate at
the actual matching endpoint, starting from the unconverted I-j datum
and the boundary ratio with denominator X+Y. -/
theorem o2D2_dampedMatchingDatum
    (n : ℕ) (hn : 4 ≤ n) (c Λ η H B : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ)))
    (hη : η ∈ Ioc 0 ((2 - c ^ 2 * (c ^ 2 + 1)) / 40))
    (hH : 0 ≤ H) (hB : 0 ≤ B) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0, ∀ ε ∈ Ioc 0 (1 / 2 : ℝ),
      ∀ p ∈ firstStrip c Λ uIn ε,
        let b := uCurve ((1 - ε) * c) Λ p.2
        let V := B0.b0Vchart n p.2
        let X := |p.1| ^ (c ^ 2 + 2)
        let Y := |V| ^ (2 * (n : ℝ) - 1)
        ∀ R d rB z : ℝ, 0 ≤ d → R ≤ H * (|b| / |p.1|) →
          d ≤ H * (Y / (X + Y)) → rB ≤ H * |b| →
          |z| ≤ B * ε * rB * |p.2|⁻¹ *
            (|b| / |p.2|) ^ (c ^ 2 + 1 / 2 + 4 * (η / (40 * (n : ℝ)))) →
          Real.sqrt R * d ^ 2 * |z| ≤ C * ε * |V| * |p.1| ^ (-(10 : ℝ)) := by
  let θ := η / (40 * (n : ℝ))
  let loss := 4 * (c ^ 2 + 1) * θ
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith only [hnR]
  have hq1 : c ^ 2 ≤ 1 := by
    rw [hc]
    exact sub_le_self _ (by positivity)
  have hθ : 0 ≤ θ := div_nonneg hη.1.le (by positivity)
  have hloss : 0 ≤ loss := by dsimp [loss]; positivity
  have hθbound : θ ≤ η / 40 := by
    dsimp [θ]
    exact div_le_div_of_nonneg_left hη.1.le (by norm_num) (by linarith only [hnR])
  have hsmall : loss ≤ (2 - c ^ 2 * (c ^ 2 + 1)) / 10 := by
    calc
      _ ≤ 8 * θ := by dsimp [loss]; nlinarith only [mul_le_mul_of_nonneg_right hq1 hθ]
      _ ≤ η / 5 := by linarith only [hθbound]
      _ ≤ _ := by
        have hηupper : η ≤ (2 - c ^ 2 * (c ^ 2 + 1)) / 40 := hη.2
        linarith only [hηupper, hη.1]
  obtain ⟨U1,hU1,hgeom⟩ := o2C2w_stripGeometry n hn c Λ hΛ hc
  obtain ⟨U2,hU2,k,hk,hseg⟩ := o2D2_matchingSegment n hn c Λ hΛ hc
  obtain ⟨M,hM,hdata⟩ := o2D2_matchingDatumPower n hn c Λ θ hΛ hc
  have hsmall' : loss ≤
      (2 - (1 - 1 / (2 * (n : ℝ))) * (1 - 1 / (2 * (n : ℝ)) + 1)) / 10 := by
    rw [← hc]
    exact hsmall
  obtain ⟨C,hC,hdamp⟩ := o2D2_boundaryDamping (n : ℝ) loss k H (B * H * M)
    hnR hk hH (by positivity) hloss hsmall'
  refine ⟨min U1 U2, lt_min hU1 hU2, C, hC, ?_⟩
  intro uIn huIn ε hε p hp b V X Y R d rB z hd hR hdu hrB hz
  have hcone1 : uIn ∈ Ico (-U1) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans huIn.1, huIn.2⟩
  have hcone2 : uIn ∈ Ico (-U2) 0 :=
    ⟨(neg_le_neg (min_le_right _ _)).trans huIn.1, huIn.2⟩
  obtain ⟨hu, hv, _, hx1⟩ := hgeom uIn hcone1 ε hε p hp
  obtain ⟨hb, hb0, hInv, _, hV, hV1, hmatch⟩ := hseg uIn hcone2 ε hε p hp
  have hu0 : p.1 < 0 := hu.2.trans_lt (Elem.uEps_neg hε.1)
  have hx : 0 < |p.1| := abs_pos.mpr hu0.ne
  have ha : 0 < |b| := abs_pos.mpr hb0.ne
  have ha1 : |b| ≤ 1 := by
    rw [abs_of_neg hb0]
    rw [abs_of_neg hu0] at hx1
    linarith only [hb.1, hx1]
  have hBpow := hdata ε hε b hb.2 ha1
  change |b| * |vCurve ((1 - ε) * c) Λ b|⁻¹ *
      (|b| / |vCurve ((1 - ε) * c) Λ b|) ^ (c ^ 2 + 1 / 2 + 4 * θ) ≤ _ at hBpow
  rw [hInv] at hBpow
  have hε0 : 0 ≤ ε := hε.1.le
  have hz' : |z| ≤ B * H * M * ε *
      |b| ^ (-((c ^ 2) ^ 2 + 5 * c ^ 2 / 2 + 1 + loss + 1 / 2)) := by
    calc
      _ ≤ B * ε * (H * |b|) * |p.2|⁻¹ *
          (|b| / |p.2|) ^ (c ^ 2 + 1 / 2 + 4 * θ) := hz.trans (by gcongr)
      _ = (B * ε * H) * (|b| * |p.2|⁻¹ *
          (|b| / |p.2|) ^ (c ^ 2 + 1 / 2 + 4 * θ)) := by ring
      _ ≤ (B * ε * H) * (M * |b| ^ (-(c ^ 2) ^ 2 - 5 * c ^ 2 / 2 - 3 / 2 -
          4 * (c ^ 2 + 1) * θ)) :=
        mul_le_mul_of_nonneg_left hBpow (by positivity)
      _ = _ := by
        have he : -(c ^ 2) ^ 2 - 5 * c ^ 2 / 2 - 3 / 2 - 4 * (c ^ 2 + 1) * θ =
            -((c ^ 2) ^ 2 + 5 * c ^ 2 / 2 + 1 + loss + 1 / 2) := by dsimp [loss]; ring
        rw [he]
        ring
  have hXu : 0 < X := Real.rpow_pos_of_pos hx _
  have hY : 0 ≤ Y := Real.rpow_nonneg hV.le _
  have hdu' : d ≤ H * Y / X := by
    rw [mul_div_assoc]
    exact hdu.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hY hXu (le_add_of_nonneg_right hY)) hH)
  have hβ : 2 - c ^ 2 * (c ^ 2 + 1) = (c ^ 2 + 2) / (2 * (n : ℝ)) := by
    calc
      _ = (c ^ 2 + 2) * (1 - c ^ 2) := by ring
      _ = _ := by rw [show 1 - c ^ 2 = 1 / (2 * (n : ℝ)) by rw [hc]; ring]; ring
  have hmatch' : k * |V| ^ (1 / (2 - c ^ 2 * (c ^ 2 + 1))) ≤ |b| := by
    rw [hβ, one_div_div]
    exact hmatch
  simp only [← hc] at hdamp
  exact hdamp |b| |p.1| |V| ε R d z ha hx hx1 hV hV1 hε.1.le hmatch' hd hR hdu' hz'

end CriticalCollapse.O2Chain
