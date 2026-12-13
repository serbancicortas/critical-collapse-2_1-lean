module

public import CriticalCollapse.Proofs.CondO2_D2.Rows
public import CriticalCollapse.Proofs.CondO2_D2.ScalarProfile
public import CriticalCollapse.Proofs.O2Chain.D2MatchingSegment
public import CriticalCollapse.Proofs.O2Chain.StripGeometry

@[expose] public section

namespace CriticalCollapse.Cond.O2D2

open Set B0 B0x287 Elem NCData O2Chain MiscBGB

set_option autoImplicit false

/-- The perturbation's outgoing scalar profile follows from the matching datum,
the incoming scalar difference and the outgoing radius logarithm. All derivatives
are on the original perturbation domain. -/
theorem outgoingScalarProfile
    {n : ℕ} (hn : 4 ≤ n) {c Λ η k B Bv : ℝ} (hΛ : Λ < 0)
    (hc : c^2 = 1 - 1 / (2 * (n : ℝ)))
    (hη : η ∈ Ioc 0 ((2 - c^2 * (c^2 + 1)) / 40))
    (hk : 0 < k) (hB : 0 < B) (hBv : 0 < Bv) :
    ∃ C > 0, ∀ {a b v ε : ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ},
      a ≤ b → b ≤ uEps ε → |a| ≤ 1 → v < 0 →
      vCurve (cEps c ε) Λ b = v → |b0Vchart n v| ≤ 1 → ε ∈ Ioc 0 (1 / 2 : ℝ) →
      IsDoubleNullSolution 3 Λ D Ω r φ →
      let y := |b0Vchart n v|
      let q := c^2
      let θ := η / (40 * (n : ℝ))
      let dv := chartVPartial (n : ℝ) q
      let dve := chartVPartial (RrChainC.firstStripIndex c ε) ((cEps c ε)^2) D
      let A := fun s : ℝ => s^(q + 1) + y^((n : ℝ) - 1) * s^(-(1 / 2 : ℝ))
      let W := fun s : ℝ => s^(q + 2) + y^(2 * (n : ℝ) - 1)
      k * y^(2 * (n : ℝ) / (q + 2)) ≤ |b| →
      ∀ (DB : Set (ℝ × ℝ)) (rb φb : ℝ × ℝ → ℝ),
        (∀ t ∈ Icc a b,
          let p := (t, v)
          let s := |t|
          p ∈ D ∧ s / B ≤ r p ∧ r p ≤ B * s ∧
          0 < dve r p ∧ 0 < dv DB rb p ∧ dv DB rb p ≤ Bv * W s ∧
          |Real.log (dve r p) - Real.log (dv DB rb p)| ≤ B * ε * (1 + Real.log (1 / s)) ∧
          |partialU DB φb p| ≤ B * s^(-1 : ℝ) ∧
          |partialU D φ p - (1 - ε) * partialU DB φb p| ≤
            B * θ⁻¹^2 * ε * s^((q - 1) / 2 - 2 * θ) ∧
          |dv DB φb p| ≤ B * A s ∧
          |dve φ p - (1 - ε) * dv DB φb p| ≤ B * θ⁻¹^2 * ε *
            (s^(q + 1 - 2 * θ) + (1 + Real.log (1 / y)) *
              y^((n : ℝ) - 1) * s^(-(1 / 2 : ℝ)))) →
        |dve φ (a, v)| ≤ C * A |a| := by
  let q := c^2
  let θ := η / (40 * (n : ℝ))
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hθ : 0 ≤ θ := div_nonneg hη.1.le (by positivity)
  have hθsmall : θ ≤ 1 / 4 := by
    apply (div_le_iff₀ (show (0 : ℝ) < 40 * n by positivity)).mpr
    have hq : 0 ≤ c^2 * (c^2 + 1) := by positivity
    linarith only [hη.2, hq, hnR]
  let H := B + B * θ⁻¹^2
  have hH : 0 < H := by dsimp only [H]; positivity
  have hBH : B ≤ H := le_add_of_nonneg_right (by positivity)
  have hPH : B * θ⁻¹^2 ≤ H := le_add_of_nonneg_left hB.le
  obtain ⟨lo, hlo, _, _, compare⟩ := o2RiL1_matchingComparability n hn c Λ hΛ hc
  let m := 1 / (2 * (n : ℝ))
  let T := 1 + 5 * (Real.log 4 + |Real.log (|Λ|)|) + 3 * Real.log 2
  have hm : 0 < m := by dsimp [m]; positivity
  have hm1 : m ≤ 1 := by
    exact (div_le_one (by positivity)).mpr (by linarith only [hnR])
  have hT : 0 ≤ T := by
    have h₁ := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
    have h₂ := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    dsimp [T]
    positivity
  obtain ⟨C₀, hC₀, terminal⟩ := scalarEndpointDatum
    (N := (n : ℝ)) (q := q) (θ := θ) (M := T) hnR
    (o2J2_positiveGap n hn c hc).1 ⟨hθ, hθsmall.trans (by norm_num)⟩
    (Real.rpow_pos_of_pos hlo m) hH hH.le hT
  let J := H + C₀ + Real.exp (B * (1 + Real.log 2)) * Bv
  have hJ : 0 < J := by dsimp only [J]; positivity
  have hHJ : H ≤ J := by dsimp only [J]; linarith [show 0 ≤ Real.exp (B * (1 + Real.log 2)) * Bv by positivity]
  have hC₀J : C₀ ≤ J := by dsimp only [J]; linarith [show 0 ≤ Real.exp (B * (1 + Real.log 2)) * Bv by positivity]
  have hRJ : Real.exp (B * (1 + Real.log 2)) * Bv ≤ J :=
    le_add_of_nonneg_left (by positivity)
  obtain ⟨C, hC, profile⟩ := scalarProfile hnR hk hc (inv_pos.mpr hB) hJ
  refine ⟨C, hC, ?_⟩
  intro a b v ε D Ω r φ hab hbε ha1 hv hvc hy1 he hSol y q' θ' dv dve A W hMatch DB rb φb hRows
  have hb : b < 0 := hbε.trans_lt (uEps_neg he.1)
  have ha : a < 0 := hab.trans_lt hb
  have he1 : ε ≤ 1 := he.2.trans (by norm_num)
  have hba : |b| ≤ |a| := by rw [abs_of_neg hb, abs_of_neg ha]; exact neg_le_neg hab
  have hy : y = |v|^(1 / (2 * (n : ℝ))) := by
    simp only [y, b0Vchart, abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg v) _)]
  let μ := 2 * RrChainC.firstStripIndex c ε * |v|^((cEps c ε)^2)
  have hchart (f : ℝ × ℝ → ℝ) (t : ℝ) : dve f (t, v) = μ * partialV D f (t, v) := rfl
  have hy0 : 0 < y := by rw [hy]; exact Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _
  have hv1 : |v| ≤ 1 := by
    by_contra! hvbig
    have hw := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1) hvbig hm
    rw [Real.one_rpow, ← hy] at hw
    exact hw.not_ge hy1
  have hCap : ε * (1 + Real.log (1 / y)) ≤ T := by
    have hlog : Real.log (1 / y) = m * Real.log (1 / |v|) := by
      dsimp only [m]
      simp only [hy, one_div, Real.log_inv, Real.log_rpow (abs_pos.mpr hv.ne)]
      ring
    have hvlog := Real.log_nonneg ((one_le_div (abs_pos.mpr hv.ne)).mpr hv1)
    rw [hlog]
    have hd : 0 < (cEps c ε)^2 := by
      rw [cEps, mul_pow]
      exact mul_pos (sq_pos_of_pos (by linarith only [he.2]))
        (by linarith only [(o2J2_positiveGap n hn c hc).1])
    have hvc' : v ≤ vCurve ((1 - ε) * c) Λ (uEps ε) := by
      rw [← hvc]
      exact (o2Mj_curveMonotone hd hΛ).monotoneOn hb.le (uEps_neg he.1).le hbε
    calc
      _ ≤ ε * (1 + Real.log (1 / |v|)) := mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_of_le_one_left hvlog hm1) 1) he.1.le
      _ ≤ T := o2C2w_stripLogCap n hn c Λ ε v hΛ hc he.1 he.2 hv hvc'
  have hEC : |Real.sqrt (r (b,v)) * dve φ (b,v)| ≤ C₀ * y^((n : ℝ) - 1) := by
    obtain ⟨_, _, hr, _, _, _, _, _, _, hf, hP⟩ := hRows b ⟨hab, le_rfl⟩
    have hmatch := (compare ε he b hb hbε (hba.trans ha1)).1
    rw [show (1 - ε) * c = cEps c ε from rfl, hvc] at hmatch
    have hyMatch := Real.rpow_le_rpow (by positivity) hmatch hm.le
    rw [Real.mul_rpow hlo.le (by positivity), ← Real.rpow_mul (abs_nonneg b)] at hyMatch
    have hl : 0 ≤ 1 + Real.log (1 / y) :=
      add_nonneg zero_le_one (Real.log_nonneg ((one_le_div hy0).mpr hy1))
    have hgoal := terminal (re := r (b,v)) (f := dv DB φb (b,v)) (fe := dve φ (b,v))
      ⟨abs_pos.mpr hb.ne, hba.trans ha1⟩ ⟨hy0, hy1⟩ ⟨he.1.le, he1⟩
    apply hgoal
    · rw [hy]
      simpa only [m, div_eq_mul_inv, one_mul] using hyMatch
    · exact hr.trans (by gcongr)
    · exact hf.trans (by dsimp only [A]; gcongr)
    · exact hP.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hPH he.1.le) (by positivity))
    · exact hCap
  rw [hchart]
  conv_lhs => rw [← show -|a| = a by rw [abs_of_neg ha, neg_neg]]
  apply profile (a := |b|) (x := |a|) (V := b0Vchart n v) (μ := μ) (v := v)
    (abs_pos.mpr hb.ne) hba ha1 hMatch hSol
  · intro s hs
    have hs0 : 0 < s := (abs_pos.mpr hb.ne).trans_le hs.1
    have hs1 : s ≤ 1 := hs.2.trans ha1
    have ht : -s ∈ Icc a b := by
      rw [abs_of_neg hb, abs_of_neg ha] at hs
      exact ⟨le_neg.mp hs.2, neg_le.mp hs.1⟩
    have hts : |-s| = s := by rw [abs_neg, abs_of_pos hs0]
    obtain ⟨hm, hL, _, hdve, hdv, hrad, hlog, hφ, hQ, _, _⟩ := hRows (-s) ht
    have heS : |uEps ε| ≤ s := by
      rw [abs_of_neg (uEps_neg he.1)]
      exact (neg_le_neg hbε).trans (by linarith only [ht.2])
    have hlog' : |Real.log (dve r (-s,v)) - Real.log (dv DB rb (-s,v))| ≤
        B * ε * (1 + Real.log (1 / s)) := by simpa only [hts] using hlog
    have hUpper := (firstStrip_log_ratio_bounds hdve hdv hB.le
      (ingoingLogCap he.1 he1 heS) hlog').1
    have hd : dve r (-s,v) ≤ Real.exp (B * (1 + Real.log 2)) * dv DB rb (-s,v) :=
      (div_le_iff₀ hdv).mp hUpper
    have hφ' : |partialU DB φb (-s,v)| ≤ B / s := by
      simpa only [hts, Real.rpow_neg_one, div_eq_mul_inv] using hφ
    have hQ' : |partialU D φ (-s,v) - (1 - ε) * partialU DB φb (-s,v)| ≤
        (B * θ⁻¹^2) / s := by
      have hpow : -(1 : ℝ) ≤ (q - 1) / 2 - 2 * θ :=
        by linarith only [hθsmall, sq_nonneg c]
      calc
        _ ≤ B * θ⁻¹^2 * ε * s^((q - 1) / 2 - 2 * θ) := by simpa only [hts] using hQ
        _ ≤ B * θ⁻¹^2 * 1 * s^(-1 : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left he1 (by positivity))
            (Real.rpow_le_rpow_of_exponent_ge hs0 hs1 hpow)
            (Real.rpow_nonneg hs0.le _) (by positivity)
        _ = _ := by rw [Real.rpow_neg_one, mul_one, div_eq_mul_inv]
    refine ⟨hm, ?_, ?_, ?_⟩
    · simpa only [hts, div_eq_mul_inv, mul_comm] using hL
    · rw [← hchart, abs_of_pos hdve]
      exact hd.trans ((mul_le_mul_of_nonneg_left (by simpa only [hts] using hrad)
        (Real.exp_pos _).le).trans (by rw [← mul_assoc]; gcongr))
    · have h := abs_add_le (partialU D φ (-s,v) - (1 - ε) * partialU DB φb (-s,v))
        ((1 - ε) * partialU DB φb (-s,v))
      rw [sub_add_cancel, abs_mul, abs_of_nonneg (sub_nonneg.mpr he1)] at h
      calc
        _ ≤ (B * θ⁻¹^2) / s + B / s :=
          h.trans (add_le_add hQ' ((mul_le_of_le_one_left (abs_nonneg _)
            (by linarith only [he.1])).trans hφ'))
        _ = H / s := by dsimp only [H]; rw [add_comm, add_div]
        _ ≤ J / s := div_le_div_of_nonneg_right hHJ hs0.le
  · rw [show -|b| = b by rw [abs_of_neg hb, neg_neg], ← hchart]
    exact hEC.trans (by gcongr)

end CriticalCollapse.Cond.O2D2
