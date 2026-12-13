module

public import CriticalCollapse.Proofs.Skel.BTHETA
public import CriticalCollapse.Proofs.Skel.O2_ID
public import CriticalCollapse.Proofs.MiscBGA.ThetaBound

@[expose] public section

namespace CriticalCollapse.Cond

open Set MeasureTheory B0 Elem O2Chain MiscBGA

set_option autoImplicit false

set_option linter.unusedVariables false in
/-- BTHETA-RERUN §§0–5. The BTHETA skeleton supplies the pointwise transport
bounds, so the named O2-ID parameter is retained for instantiation. The weighted
integral follows from the first-strip endpoint comparison and logarithmic moments. -/
theorem BTHETA_of_skel (h_O2_ID : CriticalCollapse.Skel.O2_ID) :
    CriticalCollapse.Skel.BTHETA := by
  intro n hn Λ hΛ CΘ CW Ca epsP4 hCΘ hCW hCa _ εBG η hη θ hθ1
  let c := b0c n
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith only [hnR]
  have hθ : 0 < θ := div_pos hη (by positivity)
  have hc := b0Par_c_sq n hn
  have hq := (b0Par_c_sq_mem n hn).1
  obtain ⟨US, hUS, k, hk, hSegment⟩ := o2D2_matchingSegment n hn c Λ hΛ hc
  obtain ⟨UG, hUG, hGeometry⟩ := o2C2w_stripGeometry n hn c Λ hΛ hc
  let A := max CΘ CW
  have hA : 0 < A := hCΘ.trans_le (le_max_left _ _)
  obtain ⟨M, hM, hIntegral⟩ := btheta_of_pointwiseBounds hnR hq.1 hq.2 hk hθ hθ1 hA.le
  let B := M * (Ca / A)
  have hB : 0 < B := mul_pos hM (div_pos hCa hA)
  obtain ⟨N, hN, hVerdict⟩ := btheta_rrO2_verdict hB.le hη
  let C := max B N
  refine ⟨min US UG, lt_min hUS hUG, C, hB.trans_le (le_max_left _ _), ?_⟩
  intro uIn huIn V0 hV0 Ωb rb φb hSol hCenter ε hε
    c' d S D Ω r φ γ De Ωe re φe hDe hSolE p hp uC x b V X Y ell z γe a Θ W RII
    hSlice hRows I
  have huS : uIn ∈ Ico (-US) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans huIn.1, huIn.2⟩
  have huG : uIn ∈ Ico (-UG) 0 :=
    ⟨(neg_le_neg (min_le_right _ _)).trans huIn.1, huIn.2⟩
  have hεS : ε ∈ Ioc (0 : ℝ) (1 / 2) :=
    ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (by norm_num))⟩
  have hε0 : 0 ≤ ε := hε.1.le
  have hCurve (u : ℝ) : NCData.vCurveEps c Λ ε u = vCurve ((1 - ε) * c) Λ u := by
    unfold NCData.vCurveEps NCData.zEps NCData.alphaEps NCData.cEps vCurve zC alphaC
    simp only [Real.rpow_eq_pow, neg_mul]
  have hp0 : p.1 < 0 := hp.1.2.1.trans_lt (uEps_neg hε.1)
  have hpStrip : p ∈ O2Chain.firstStrip c Λ uIn ε := by
    refine ⟨hp.1.1, hp0, ?_, ?_⟩
    · rw [← hCurve]
      exact hp.1.2.2.1
    · rw [← hCurve]
      exact hp.2
  obtain ⟨huC, huC0, _, _, hV, hV1, hMatch⟩ := hSegment uIn huS ε hεS p hpStrip
  obtain ⟨_, hv, _, hx1⟩ := hGeometry uIn huG ε hεS p hpStrip
  have hb : 0 < b := abs_pos.mpr huC0.ne
  have hbx : b ≤ x := by
    dsimp only [b, x, uC, d, NCData.cEps, c']
    rw [abs_of_neg huC0, abs_of_neg hp0]
    exact neg_le_neg huC.1
  have hx : 0 < x := hb.trans_le hbx
  have hvPow : |p.2| ^ (-(3 / 2 : ℝ)) = V ^ (-3 * (n : ℝ)) := by
    dsimp only [V, b0Vchart]
    rw [abs_neg, abs_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _),
      ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    field_simp
  let bMin := k * V ^ (2 * (n : ℝ) / (c ^ 2 + 2))
  have hbMin : 0 < bMin := mul_pos hk (Real.rpow_pos_of_pos hV _)
  have hMinPow : b ^ (-(1 / 2 : ℝ)) ≤ bMin ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hbMin hMatch (by norm_num)
  have hW (s : ℝ) (hs : s ∈ Icc b x) :
      W s ≤ A * ((X s + Y) * X s / ((X x + Y) ^ 2 * s)) :=
    (hRows s hs).2.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by
      have hs0 := hb.trans_le hs.1
      dsimp only [X, Y]
      positivity))
  have hTheta (s : ℝ) (hs : s ∈ Icc b x) :
      |Θ s| ≤ A * (s ^ (-(2 : ℝ)) + s ^ (-(1 / 2 : ℝ)) * V ^ (-3 * (n : ℝ)) *
        min 1 ((Y / X s) ^ 2) +
        if Y < X s then (X s)⁻¹ ^ 2 * bMin ^ (-(1 / 2 : ℝ)) * V ^ ((n : ℝ) - 1) *
          (s ^ (c ^ 2 + 1) + s ^ (-(1 / 2 : ℝ)) * V ^ ((n : ℝ) - 1)) else 0) := by
    have hs0 := hb.trans_le hs.1
    have hX : 0 ≤ X s := Real.rpow_nonneg hs0.le _
    have hR : RII s ≤ (X s)⁻¹ ^ 2 * bMin ^ (-(1 / 2 : ℝ)) * V ^ ((n : ℝ) - 1) *
        (s ^ (c ^ 2 + 1) + s ^ (-(1 / 2 : ℝ)) * V ^ ((n : ℝ) - 1)) := by
      dsimp only [RII]
      rw [Real.rpow_neg hX, Real.rpow_two, inv_pow]
      gcongr
    have hTerm : 0 ≤ (if Y < X s then RII s else 0) := by
      split_ifs
      · dsimp only [RII]
        positivity
      · exact le_rfl
    calc
      _ ≤ CΘ * (s ^ (-(2 : ℝ)) + s ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(3 / 2 : ℝ)) *
          min 1 ((Y / X s) ^ 2) + (if Y < X s then RII s else 0)) := (hRows s hs).1
      _ ≤ _ := by
        rw [hvPow]
        gcongr
        · exact le_max_left _ _
        · split_ifs <;> first | exact hR | exact le_rfl
  have hScaled := hIntegral (Ca / A * ε) x V b (by positivity) hx hx1 hV hV1
    hMatch hbx W Θ hW hTheta
  have hI : I ≤ B * ε * thetaEll x * x ^ (-(2 : ℝ)) + B * ε * V * x ^ (-(9 : ℝ)) := by
    have hScale : A * (Ca / A * ε) = Ca * ε := by field_simp [hA.ne']
    rw [hScale] at hScaled
    dsimp only [I, B, ell]
    rw [thetaEll]
    simpa only [Real.sqrt_eq_rpow, mul_assoc, thetaEll] using hScaled
  have hLog : 0 ≤ ell x := by
    have h := Real.log_nonneg ((le_div_iff₀ hx).2 (by simpa using hx1))
    dsimp only [ell]
    linarith
  have hPower := hVerdict ε x V I hε.1.le hx hx1 hV.le hI
  constructor
  · calc
      I ≤ B * ε * (ell x * x ^ (-(2 : ℝ)) + V * x ^ (-(9 : ℝ))) := by
        change I ≤ B * ε * (thetaEll x * x ^ (-(2 : ℝ)) + V * x ^ (-(9 : ℝ)))
        simpa only [mul_add, mul_assoc] using hI
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hε0) (by positivity)
  · calc
      I ≤ N * ε * (x ^ (-2 - η) + V * x ^ (-(10 : ℝ))) := by
        simpa only [mul_add, mul_assoc] using hPower
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hε0) (by positivity)

end CriticalCollapse.Cond
