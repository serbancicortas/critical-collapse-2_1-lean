module

public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_bondi_c2_differences
public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_bondi_differences
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_bondi_dr2_phi_transport
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_c1_difference_double_null
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps
public import CriticalCollapse.Proofs.Skel.RIIE1_BD
public import CriticalCollapse.Proofs.Skel.RR_F1_S1
public import CriticalCollapse.Proofs.BondiConv2.Formulas
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_bondi_c2_differences.Background
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_bondi_c2_differences.Boundary
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_bondi_c2_differences.IncomingSign
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_bondi_c2_differences.Propagator
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_bondi_c2_differences.SharpTransport
public import CriticalCollapse.Proofs.O2Chain.D2ThetaFirstStrip

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem Geom NCData O2Chain Rrx294

set_option autoImplicit false

/-- Transfer the retained second scalar jet bound to the physical background domain. -/
private theorem firstStrip_bondi_background_second_bound {n : ℕ} (hn : 4 ≤ n)
    {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∃ E > 0, ∃ C > 0,
      ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
      ∀ ε ∈ Ioc 0 E, ∀ p ∈ RrChainC.firstStrip (b0c n) Λ uIn ε,
      p ∈ b0D uIn → partialV (b0D uIn) (rb ∘ toUV n) p ≠ 0 →
        let c := b0c n
        let x := |p.1|
        let y := |b0Vchart n p.2|
        let X := x^(c^2 + 2)
        let Y := y^(2 * (n : ℝ) - 1)
        let b := |uCurve (cEps c ε) Λ p.2|
        let remainder := X^(-(2 : ℝ)) * b^(-(1/2 : ℝ)) * y^((n : ℝ)-1) *
          (x^(c^2+1) + x^(-(1/2 : ℝ))*y^((n : ℝ)-1))
        let Dr := BdBondi.radial (b0D uIn) (rb ∘ toUV n)
        |Dr (Dr (φb ∘ toUV n)) p| ≤ C * (x^(-(2 : ℝ)) +
          x^(-(1/2 : ℝ))*|p.2|^(-(3/2 : ℝ))*min 1 ((Y / X)^2) +
          (if Y < X then remainder else 0)) := by
  obtain ⟨U, hU, _, hUcut, E, hE, _, C, hC, H⟩ := o2D2_thetaBackgroundFirstStrip hn hΛ
  refine ⟨U, hU, E, hE, C, hC, ?_⟩
  intro uIn hu V₀ hV₀ Ωb rb φb hsol hcenter ε he p hp hpD hrv c x y X Y b remainder Dr
  have hp' : p ∈ O2Chain.firstStrip c Λ uIn ε := by
    refine ⟨hp.1.1, hp.1.2.1.trans_lt (uEps_neg he.1), ?_, ?_⟩
    · simpa only [Eps290.vCurveEps_eq_vCurve, cEps] using hp.1.2.2.1
    · have hcap := hp.2
      change p.2 ≤ vCurveEps c Λ ε (uEps ε) at hcap
      simpa only [Eps290.vCurveEps_eq_vCurve, cEps] using hcap
  have hu' : uIn ∈ Ico (-MiscBGB.bgSourceCutoff hn hΛ) 0 :=
    ⟨(neg_le_neg hUcut).trans hu.1, hu.2⟩
  have hX : 0 < X := Real.rpow_pos_of_pos (abs_pos.mpr hp'.2.1.ne) _
  have hXpow : X^(-(2 : ℝ)) = X⁻¹^(2 : ℕ) := by
    rw [Real.rpow_neg hX.le, ← Real.inv_rpow hX.le, Real.rpow_two]
  have hweight : |p.2|^(-(3/2 : ℝ)) = y^(-3*(n : ℝ)) :=
    d2sharp_angular_weight hn hpD.2.2
  have hRadial : O2Chain.bondiRadial = BdBondi.radial := by
    funext domain radius field point
    rfl
  dsimp only [Dr]
  rw [firstStrip_bondi_background_second_eq hn hΛ hu' hV₀ hsol hcenter hpD hrv]
  rw [hweight]
  dsimp only [remainder]
  rw [hXpow]
  simpa only [hRadial, b, Y, X, y, x, c, cEps] using H uIn hu ε he p hp'

/-- Combine the outgoing radius ratio with the background lapse and radius bounds. -/
private theorem firstStrip_bondi_lapse_kernel {ratio K total localTotal s c Λ γ r CB B BQ : ℝ}
    (hs : 0 < s) (htotal : 0 < total) (hlocal : 0 < localTotal)
    (hK : 0 < K) (hCB : 0 < CB)
    (hratio₀ : 0 ≤ ratio) (hratio : ratio ≤ K * (localTotal / total))
    (hγ₀ : 0 ≤ γ) (hγ : γ ≤ CB * s^(c^2) / localTotal)
    (hr₀ : 0 ≤ r) (hr : r ≤ B * s) (hB : K^2 * |Λ| * CB * B ≤ BQ) :
    ratio^2 * |Λ| * γ * r ≤ BQ * localTotal * s^(c^2 + 2) / (total^2 * s) := by
  rw [mul_assoc BQ, mul_div_assoc]
  calc
    _ ≤ (K*(localTotal/total))^2 * |Λ| * (CB*s^(c^2)/localTotal) * (B*s) := by
      exact mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hratio₀ hratio 2) (abs_nonneg Λ)) hγ hγ₀ (by positivity))
        hr hr₀ (by positivity)
    _ = (K^2 * |Λ| * CB * B) * (localTotal * s^(c^2 + 2) / (total^2 * s)) := by
      rw [Real.rpow_add hs _ 2, Real.rpow_two]
      field_simp [htotal.ne', hlocal.ne', hs.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right hB (by positivity)

/-- The physical strip bounds and the matching trace supply the retained transport weight. -/
private theorem firstStrip_bondi_c2_differences (h_RIIE1_BD : Skel.RIIE1_BD) :
    Skel.P_region_ii_epsilon_part_1_proposition_bondi_c2_differences := by
  intro n hn Λ hΛ c α
  obtain ⟨ηD, hηD, hηDcap, HD⟩ := h_RIIE1_BD n hn Λ hΛ
  obtain ⟨ηQ, hηQ, _, HQ⟩ := firstStrip_bondi_sharp_transport n hn Λ hΛ
  let η₀ := min ηD ηQ
  refine ⟨η₀, lt_min hηD hηQ, (min_le_left _ _).trans hηDcap, ?_⟩
  intro η hη θ B hB B₃ hB₃ BR hBR
  have hηD' : η ∈ Ioc 0 ηD := ⟨hη.1, hη.2.trans (min_le_left _ _)⟩
  have hηQ' : η ∈ Ioc 0 ηQ := ⟨hη.1, hη.2.trans (min_le_right _ _)⟩
  have hηpos : 0 < η := hη.1
  have hθpos : 0 < θ := div_pos hηpos (by positivity)
  have hη₁ : η ≤ 1 := by
    have hα : 0 ≤ α := by change 0 ≤ c^2 * (c^2 + 1); positivity
    linarith only [hηD'.2, hηDcap, hα]
  obtain ⟨UB, hUB, hUB₁, EB, hEB, hEBcap, CB, hCB, HB⟩ :=
    firstStrip_bondi_background_retained hn hΛ
  obtain ⟨UJ, hUJ, EJ, hEJ, CJ, hCJ, HJ⟩ :=
    firstStrip_bondi_background_second_bound hn hΛ
  obtain ⟨US, hUS, ES, hES, _, HS⟩ :=
    firstStrip_bondi_incoming_sign_of_comparisons hn hΛ hη.1 hη₁ hB
  obtain ⟨CT, hCT, UT, hUT, ET, hET, _, HT⟩ :=
    firstStrip_bondi_second_scalar_on_matching_curve n hn hΛ hη.1 hB hBR
  obtain ⟨ETR, _, UTR, hUTR, _, _, hETR, HTR⟩ := FrontierGT.bgCeps hn hΛ
  let W := Real.exp (2 * B * (1 + Real.log 2)) * B
  let K := W * CB
  let KT := W * ((3/2) * (n : ℝ))
  let KL := K^2 * |Λ| * CB * B
  let KK := B * K^2
  let BQ := B + CB + CJ + CT + KT + KL + KK
  have hW : 0 < W := by dsimp [W]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hKT : 0 < KT := by dsimp [KT]; positivity
  have hKL : 0 ≤ KL := by dsimp [KL]; positivity
  have hKK : 0 ≤ KK := by dsimp [KK]; positivity
  have hBQ : 0 < BQ := by dsimp only [BQ]; linarith
  obtain ⟨CQ, hCQ, UQ, hUQ, EQ, hEQ, _, Hsharp⟩ := HQ η hηQ' BQ hBQ
  let BD := B + CQ
  have hBD : 0 < BD := add_pos hB hCQ
  obtain ⟨C, hC, UD, hUD, ED, hED, hEDcap, Hbondi⟩ := HD η hηD' BD hBD
  let U := min (1/2) (min UB (min UJ (min US (min UT (min UTR (min UQ UD))))))
  let E := min EB (min EJ (min ES (min ET (min (min ETR (1/20)) (min EQ ED)))))
  have hU : 0 < U := lt_min (by norm_num) (lt_min hUB (lt_min hUJ (lt_min hUS
    (lt_min hUT (lt_min hUTR (lt_min hUQ hUD))))))
  have hE : 0 < E := lt_min hEB (lt_min hEJ (lt_min hES
    (lt_min hET (lt_min hETR (lt_min hEQ hED)))))
  refine ⟨C, hC, U, hU, E, hE, (show E ≤ ED by dsimp [E]; simp).trans hEDcap, ?_⟩
  intro uIn hu V₀ hV₀ Ωb rb φb hsol hcenter ε he cε S T DB Ω r φ D Ωε rε φε hSD hsole
    γ γε V dv dvε ell X Y inv R Φ scaled P Q δm γbar γbarε Dr Drε N Nε H₀ seam
    inversePower H Vhat Δ₂ hsize hfirst _ htrace hcoarse
  have hepos : 0 < ε := he.1
  have huCut {u : ℝ} (h : U ≤ u) : uIn ∈ Ico (-u) 0 :=
    ⟨(neg_le_neg h).trans hu.1, hu.2⟩
  have heCut {e : ℝ} (h : E ≤ e) : ε ∈ Ioo 0 (min e (eps1 uIn)) :=
    ⟨he.1, he.2.trans_le (min_le_min h le_rfl)⟩
  have heCap {e : ℝ} (h : E ≤ e) : ε ≤ e :=
    he.2.le.trans ((min_le_left _ _).trans h)
  have he₁ : ε < 1 :=
    (heCap (show E ≤ EB by dsimp [E]; simp)).trans_lt (hEBcap.trans_lt (by norm_num))
  have hcε : cε ≠ 0 := mul_ne_zero (sub_pos.mpr he₁).ne' (b0Par_c_pos n hn).ne'
  have hu₁ : -1 ≤ uIn := (neg_le_neg ((show U ≤ UB by dsimp [U]; simp).trans hUB₁)).trans hu.1
  have huEarly : uIn < uEps ε := by
    have huSmall : -1 < uIn := by
      have hUhalf : U ≤ 1/2 := min_le_left _ _
      linarith only [hu.1, hUhalf]
    exact ((bn01_between_iff hu.2 huSmall he.1).2 (he.2.trans_le (min_le_right _ _))).1
  obtain ⟨hSDB, hbackground⟩ := HB uIn (huCut (by dsimp [U]; simp))
    V₀ hV₀ Ωb rb φb hsol hcenter ε he.1 (heCap (by dsimp [E]; simp))
  have hsign := HS uIn (huCut (by dsimp [U]; simp)) V₀ hV₀ Ωb rb φb hsol hcenter
    ε (heCut (by dsimp [E]; simp)) D Ωε rε φε hSD hSDB hsole
    (fun p hp => (hsize p hp).2.2.1) (fun z hz => (hfirst z hz).2.1)
  have hθtrace := HT uIn (huCut (by dsimp [U]; simp)) ε (heCut (by dsimp [E]; simp))
    r Δ₂ (fun p hp => (hsize p hp).2.1) (by
      intro u hu
      have hh := ((htrace u hu).2.2.1 2 (by decide) le_rfl).2
      simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply, Nat.cast_ofNat,
        show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one] using hh)
  have htr := HTR uIn (huCut (by dsimp [U]; simp)) V₀ hV₀ Ωb rb φb hsol hcenter
    ε ⟨he.1, heCap (by dsimp [E]; simp)⟩
  have hscale (p : ℝ × ℝ) (hp : p ∈ S) : |uEps ε| ≤ |p.1| ∧ |p.1| ≤ 1 := by
    rw [abs_of_neg (uEps_neg he.1), abs_of_neg (hp.1.2.1.trans_lt (uEps_neg he.1))]
    exact ⟨neg_le_neg hp.1.2.1, by linarith only [hu₁, hp.1.1]⟩
  have hx (p : ℝ × ℝ) (hp : p ∈ S) : 0 < |p.1| :=
    (abs_pos.mpr (uEps_neg he.1).ne).trans_le (hscale p hp).1
  have hA (p : ℝ × ℝ) (hp : p ∈ S) : 0 < X |p.1| + Y p :=
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (hx p hp) _) (by dsimp [Y]; positivity)
  have hve (p : ℝ × ℝ) (hp : p ∈ S) : 0 < partialV D rε p := by
    have hp' := (hsize p hp).2.2.2.2.2.1
    have hm : 0 < RrChainC.firstStripIndex c ε :=
      (o2C2w_logChartRatio n hn c ε (b0Par_c_sq n hn) he.1.le he₁.le).1
    have hv : p.2 < 0 := (hSDB hp).2.2
    change 0 < (2 * RrChainC.firstStripIndex c ε * |p.2|^(cε^2)) * partialV D rε p at hp'
    have hjac := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hm)
      (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) (cε^2))
    exact (mul_pos_iff_of_pos_left hjac).1 hp'
  have hratio {u t v L A : ℝ} (hp : (u,v) ∈ S) (hz : (t,v) ∈ S)
      (hupper : dv r (t,v) ≤ L*A) :
      partialV D rε (t,v) / partialV D rε (u,v) ≤ W*L*(A/(X |u|+Y (u,v))) := by
    have hmem (w : ℝ) (hw : w ∈ ({u,t} : Set ℝ)) : (w,v) ∈ S := by
      rcases (show w = u ∨ w = t by simpa using hw) with rfl | rfl
      · exact hp
      · exact hz
    have h := firstStrip_bondi_outgoing_ratio (D := DB) (De := D)
      (r := r) (re := rε) (m := n) (me := RrChainC.firstStripIndex c ε)
      (a := c^2) (ae := cε^2) he.1 he₁.le hB
      (hscale _ hp).1 (hscale _ hp).2 (hscale _ hz).1 (hscale _ hz).2 (hA _ hp)
      (fun w hw => (hsize _ (hmem w hw)).2.2.2.2.1)
      (fun w hw => (hsize _ (hmem w hw)).2.2.2.2.2.1)
      (fun w hw => (hsize _ (hmem w hw)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      (hsize _ hp).2.2.2.2.2.2.1 hupper
    exact h.trans_eq (by dsimp only [W]; ring)
  have hBQ_B : B ≤ BQ := by dsimp only [BQ]; linarith only [hCB, hCJ, hCT, hKT, hKL, hKK]
  have hBQ_CB : CB ≤ BQ := by dsimp only [BQ]; linarith only [hB, hCJ, hCT, hKT, hKL, hKK]
  have hBQ_CJ : CJ ≤ BQ := by dsimp only [BQ]; linarith only [hB, hCB, hCT, hKT, hKL, hKK]
  have hBQ_CT : CT ≤ BQ := by dsimp only [BQ]; linarith only [hB, hCB, hCJ, hKT, hKL, hKK]
  have hBQ_KT : KT ≤ BQ := by dsimp only [BQ]; linarith only [hB, hCB, hCJ, hCT, hKL, hKK]
  have hBQ_KL : KL ≤ BQ := by dsimp only [BQ]; linarith only [hB, hCB, hCJ, hCT, hKT, hKK]
  have hBQ_KK : KK ≤ BQ := by dsimp only [BQ]; linarith only [hB, hCB, hCJ, hCT, hKT, hKL]
  have hcoeff {b b' f : ℝ} (hb : b ≤ b') (hf : 0 ≤ f) : b*f ≤ b'*f :=
    mul_le_mul_of_nonneg_right hb hf
  have hfirstCoeff {b b' factor weight : ℝ} (hb : b ≤ b') (hf : 0 ≤ factor)
      (hw : 0 ≤ weight) : b * factor * ε * weight ≤ b' * factor * ε * weight :=
    hcoeff (hcoeff (hcoeff hb hf) he.1.le) hw
  have hpPowers (x : ℝ) (e : ℝ) : 0 ≤ |x|^e := Real.rpow_nonneg (abs_nonneg x) e
  have hnonneg_log (p : ℝ × ℝ) (hp : p ∈ S) : 0 ≤ ell |p.1| := by
    have hl := Real.log_nonneg (one_le_one_div (hx p hp) (hscale p hp).2)
    dsimp only [ell]
    linarith
  have hchartLog (z : ℝ × ℝ) (hz : z ∈ T) : 0 ≤ ell |z.2| := by
    obtain ⟨p, hp, rfl⟩ := hz
    have hpv := (hSDB hp).2.2
    have hvp : |p.2| ≤ 1 := by
      rw [abs_of_neg hpv]
      linarith only [show p.1 ≤ p.2 from (hSDB hp).2.1, hp.1.1, hu₁]
    have hW₁ : |b0Vchart n p.2| ≤ 1 := by
      rw [b0Vchart, abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_one (abs_nonneg _) hvp (by positivity)
    exact add_nonneg zero_le_one (Real.log_nonneg
      (one_le_one_div (abs_pos.mpr (b0Vchart_neg hpv).ne) hW₁))
  have hPweight (z : ℝ × ℝ) (hz : z ∈ T) :
      0 ≤ |z.1|^(c^2 + 1 - 2*θ) + ell |z.2| * |z.2|^((n : ℝ) - 1) * |z.1|^(-(1/2 : ℝ)) :=
    add_nonneg (hpPowers _ _) (mul_nonneg (mul_nonneg (hchartLog z hz) (hpPowers _ _))
      (hpPowers _ _))
  have hsharp : ∀ p ∈ S,
      |Δ₂ p| ≤ CQ * ε * (|p.1|^(-2-η) + V p * |p.1|^(-(25/4 : ℝ))) := by
    refine Hsharp uIn (huCut (by dsimp [U]; simp)) V₀ hV₀ Ωb rb φb hsol hcenter
      ε (heCut (by dsimp [E]; simp)) D Ωε rε φε hSD hsole ?_ ?_ ?_
    · intro p hp
      obtain ⟨hrlo, hrhi, helo, hehi, hdv, hdve, hdlo, hg, _, hbar, _, hN, hf, _, hlg, hlm⟩ :=
        hsize p hp
      obtain ⟨_, hgb⟩ := hbackground p hp
      have hx₀ := hx p hp
      have hh : 0 ≤ X |p.1| + Y p := (hA p hp).le
      have hv : partialV DB r p ≠ 0 := by
        intro hv
        change 0 < (2 * (n : ℝ) * |p.2|^(c^2)) * partialV DB r p at hdv
        rw [hv, mul_zero] at hdv
        exact (lt_irrefl 0) hdv
      have hjet := HJ uIn (huCut (by dsimp [U]; simp)) V₀ hV₀ Ωb rb φb hsol hcenter
        ε ⟨he.1, heCap (by dsimp [E]; simp)⟩ p hp (hSDB hp) hv
      have hUb : |partialU DB r p| ≤ B := by
        change |-2 * partialU DB r p| ≤ B at hbar
        rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num] at hbar
        linarith only [hbar, abs_nonneg (partialU DB r p)]
      refine ⟨(div_le_div_of_nonneg_left hx₀.le hB hBQ_B).trans hrlo,
        hrhi.trans (hcoeff hBQ_B hx₀.le),
        (div_le_div_of_nonneg_left hx₀.le hB hBQ_B).trans helo,
        hehi.trans (hcoeff hBQ_B hx₀.le), hsign p hp, hUb.trans hBQ_B,
        hdv, hdve, (div_le_div_of_nonneg_left hh hB hBQ_B).trans hdlo,
        hg, hgb.trans ?_, hN.trans (hcoeff hBQ_B (by positivity)), hf.trans (hcoeff hBQ_B (by positivity)),
        ?_, hlg.trans ?_, hlm.trans ?_⟩
      · exact div_le_div_of_nonneg_right (hcoeff hBQ_CB (by positivity)) hh
      · let b := |uCurve cε Λ p.2|
        let RII := (X |p.1|)^(-(2 : ℝ)) * b^(-(1/2 : ℝ)) * V p^((n : ℝ)-1) *
          (|p.1|^(c^2+1) + |p.1|^(-(1/2 : ℝ))*V p^((n : ℝ)-1))
        let F := |p.1|^(-(2 : ℝ)) + |p.1|^(-(1/2 : ℝ))*|p.2|^(-(3/2 : ℝ)) *
          min 1 ((Y p / X |p.1|)^2) + if Y p < X |p.1| then RII else 0
        change |BdBondi.radial (b0D uIn) (rb ∘ toUV n)
          (BdBondi.radial (b0D uIn) (rb ∘ toUV n) (φb ∘ toUV n)) p| ≤ BQ * F
        have hF : 0 ≤ F := by
          apply add_nonneg (add_nonneg (by positivity)
            (mul_nonneg (by positivity) (le_min zero_le_one (sq_nonneg _))))
          dsimp [RII]
          split_ifs <;> positivity
        exact hjet.trans (hcoeff hBQ_CJ hF)
      · exact hcoeff (hcoeff hBQ_B he.1.le) (hnonneg_log p hp)
      · exact hcoeff (hcoeff hBQ_B he.1.le) (hnonneg_log p hp)
    · intro z hz
      obtain ⟨hR, hRu, _, hQ, hP⟩ := hfirst z hz
      have hInv := inv_nonneg.mpr hθpos.le
      exact ⟨hR.trans (hfirstCoeff hBQ_B hInv (hpPowers _ _)),
        hRu.trans (hfirstCoeff hBQ_B hInv (hpPowers _ _)),
        hQ.trans (hfirstCoeff hBQ_B (sq_nonneg _) (hpPowers _ _)),
        hP.trans (hfirstCoeff hBQ_B (sq_nonneg _) (hPweight z hz))⟩
    · intro p hp
      let b := uCurve cε Λ p.2
      obtain ⟨hb, hvb, hseg⟩ := firstStrip_bondi_matching_segment hΛ he.1 hcε huEarly hp
      change vCurve cε Λ b = p.2 at hvb
      have hb₁ : b ∈ Icc uIn (uEps ε) := ⟨hp.1.1.trans hb.1, hb.2⟩
      have hbS := hseg b ⟨hb.1, le_rfl⟩
      have hterm := hθtrace b hb₁
      change |Δ₂ (b,vCurve cε Λ b)| ≤ _ at hterm
      rw [hvb] at hterm
      have hbV := (htr b hb₁).2.2.2.2.2.1.2
      change partialV DB r (b,vCurveEps c Λ ε b) ≤ (3/4 : ℝ) at hbV
      rw [congrFun (Eps290.vCurveEps_eq_vCurve c Λ ε) b, hvb] at hbV
      have htermV : dv r (b,p.2) ≤ ((3/2)*(n : ℝ))*Y p := by
        change (2*(n : ℝ)*|p.2|^(c^2))*partialV DB r (b,p.2) ≤ _
        have hpow : Y p = |p.2|^(c^2) := MiscBGB.background_chart_power_weight hn p.2
        rw [hpow]
        exact (mul_le_mul_of_nonneg_left hbV (by positivity)).trans_eq (by ring)
      have hpr := hratio (u := p.1) (v := p.2) (t := b)
        (by simpa only [Prod.mk.eta] using hp) hbS htermV
      refine ⟨hterm.trans (hcoeff (hcoeff hBQ_CT he.1.le) (hpPowers _ _)), hpr.trans ?_, ?_⟩
      · simpa only [Prod.mk.eta, KT, mul_div_assoc] using
          hcoeff hBQ_KT (div_nonneg (by dsimp [Y]; positivity) (hA p hp).le)
      · intro t ht
        let z := (t,p.2)
        let s := |t|
        let total := X |p.1| + Y p
        let localTotal := X s + Y p
        have hz := hseg t ht
        have hs := hx z hz
        have htot := hA p hp
        have hloc : 0 < localTotal := hA z hz
        have hr := hratio (u := p.1) (v := p.2) (t := t)
          (by simpa only [Prod.mk.eta] using hp) hz (hbackground z hz).1
        have hrr : partialV D rε z / partialV D rε p ≤ K*(localTotal/total) := by
          simpa only [z, s, localTotal, total, K, Y, V, Prod.mk.eta] using hr
        have hrr₀ : 0 ≤ partialV D rε z / partialV D rε p :=
          div_nonneg (hve z hz).le (hve p hp).le
        have hker := firstStrip_bondi_kernel_of_ratio (D := D) (r := rε) (u := p.1) (t := t)
          (v := p.2) (K := K) (hx p hp) hB
          (by simpa only [Prod.mk.eta] using (hsize p hp).2.2.1)
          (hsize z hz).2.2.2.1 (by simpa only [Prod.mk.eta] using hrr₀)
          (by simpa only [Prod.mk.eta] using hrr)
        have hgam : γ z ≤ CB * s^(c^2) / localTotal := (hbackground z hz).2
        have hgam₀ : 0 ≤ γ z := (hsize z hz).2.2.2.2.2.2.2.1.le
        have hr₀ : 0 ≤ r z :=
          (div_nonneg hs.le hB.le).trans (hsize z hz).1
        constructor
        · exact firstStrip_bondi_lapse_kernel hs htot hloc hK hCB hrr₀ hrr hgam₀ hgam
            hr₀ (hsize z hz).2.1 hBQ_KL
        · calc
            _ ≤ KK * (Real.sqrt (s/|p.1|) * (localTotal/total)^2) := by
              simpa only [Prod.mk.eta, KK] using hker
            _ ≤ BQ * (Real.sqrt (s/|p.1|) * (localTotal/total)^2) :=
              hcoeff hBQ_KK (by positivity)
            _ = _ := by rw [mul_assoc]
  refine Hbondi uIn (huCut (by dsimp [U]; simp)) V₀ hV₀ Ωb rb φb hsol hcenter ε
    (heCut (by dsimp [E]; simp)) D Ωε rε φε hSD hsole ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hrlo, hrhi, helo, hehi, hdv, hdve, hdlo, hg, hgmax, hb, hbe, hN, hf, hΘ, hlg, hlm⟩ :=
      hsize p hp
    have hBB : B ≤ BD := le_add_of_nonneg_right hCQ.le
    have hxp := hx p hp
    refine ⟨(div_le_div_of_nonneg_left hxp.le hB hBB).trans hrlo, hrhi.trans (hcoeff hBB hxp.le),
      (div_le_div_of_nonneg_left hxp.le hB hBB).trans helo, hehi.trans (hcoeff hBB hxp.le),
      hdv, hdve, (div_le_div_of_nonneg_left (hA p hp).le hB hBB).trans hdlo,
      hg, hgmax.trans (hcoeff hBB (by positivity)), hb.trans hBB, hbe.trans hBB,
      hN.trans (hcoeff hBB (by positivity)), hf.trans (hcoeff hBB (by positivity)),
      hΘ.trans (hcoeff hBB (by positivity)), hlg.trans ?_, hlm.trans ?_⟩
    · exact hcoeff (hcoeff hBB he.1.le) (hnonneg_log p hp)
    · exact hcoeff (hcoeff hBB he.1.le) (hnonneg_log p hp)
  · intro z hz
    obtain ⟨hR, hRu, hRuv, hQ, hP⟩ := hfirst z hz
    have hBB : B ≤ BD := le_add_of_nonneg_right hCQ.le
    have hInv := inv_nonneg.mpr hθpos.le
    exact ⟨hR.trans (hfirstCoeff hBB hInv (hpPowers _ _)),
      hRu.trans (hfirstCoeff hBB hInv (hpPowers _ _)),
      hRuv.trans (hfirstCoeff hBB hInv (hpPowers _ _)),
      hQ.trans (hfirstCoeff hBB (sq_nonneg _) (hpPowers _ _)),
      hP.trans (hfirstCoeff hBB (sq_nonneg _) (hPweight z hz))⟩
  · intro p hp
    have hBB : B ≤ BD := le_add_of_nonneg_right hCQ.le
    exact (hcoarse p hp).trans (hcoeff (hcoeff hBB he.1.le)
      (add_nonneg (hpPowers _ _) (mul_nonneg (abs_nonneg _) (hpPowers _ _))))
  · intro p hp
    have hCB : CQ ≤ BD := le_add_of_nonneg_left hB.le
    exact (hsharp p hp).trans (hcoeff (hcoeff hCB he.1.le)
      (add_nonneg (hpPowers _ _) (mul_nonneg (abs_nonneg _) (hpPowers _ _))))

/-- The target supplies the pointwise C¹ and size estimates on the physical strip.
The assembly uses those estimates and `RIIE1_BD`. The other parameters give the
fixed predecessor interface for this graph node. -/
theorem P_region_ii_epsilon_part_1_proposition_bondi_c2_differences_of_skel
    (h_P_region_i_epsilon_proposition_bondi_differences :
      Skel.P_region_i_epsilon_proposition_bondi_differences)
    (h_P_region_ii_epsilon_part_1_proposition_bondi_dr2_phi_transport :
      Skel.P_region_ii_epsilon_part_1_proposition_bondi_dr2_phi_transport)
    (h_P_region_ii_epsilon_part_1_proposition_c1_difference_double_null :
      Skel.P_region_ii_epsilon_part_1_proposition_c1_difference_double_null)
    (h_P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps :
      Skel.P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps)
    (h_RIIE1_BD : Skel.RIIE1_BD)
    (h_RR_F1_S1 : Skel.RR_F1_S1) :
    Skel.P_region_ii_epsilon_part_1_proposition_bondi_c2_differences :=
  firstStrip_bondi_c2_differences h_RIIE1_BD

end CriticalCollapse.Cond
