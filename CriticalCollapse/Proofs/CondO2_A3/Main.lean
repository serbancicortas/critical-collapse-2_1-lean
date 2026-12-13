module

public import CriticalCollapse.Proofs.Skel.O2_A3
public import CriticalCollapse.Proofs.Skel.O2_MJ
public import CriticalCollapse.Proofs.CondO2_A3.Representation
public import CriticalCollapse.Proofs.CondO2_A3.Segments

@[expose] public section

namespace CriticalCollapse.Cond

open Set MeasureTheory B0 B0x287 Elem Geom O2Chain DoubleNull
open O2A3

/-- RR-O2 §6, on the audited first-strip interface. The integrating-factor
estimate follows from O2-MJ on the same bootstrap domain. -/
theorem O2_A3_of_skel (h_O2_MJ : CriticalCollapse.Skel.O2_MJ) : CriticalCollapse.Skel.O2_A3 := by
  intro n hn Λ hΛ B hB c α loss hloss
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ)) := by
    change (b0c n) ^ 2 = _
    rw [b0c_sq_eq n hn]
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    field_simp
  obtain ⟨η₀, hη₀, hη₀cap, mj⟩ := h_O2_MJ n hn Λ hΛ B hB loss hloss
  refine ⟨η₀, hη₀, hη₀cap, ?_⟩
  intro η hη θ
  obtain ⟨CJ, hCJ, _, mj⟩ := mj η hη
  have hgap := o2J2_positiveGap n hn c hc
  have hχ : 0 < c ^ 2 := by linarith [hgap.1]
  have hgapα : 0 < 2 - α := by
    change 0 < 2 - c ^ 2 * (c ^ 2 + 1)
    exact hgap.2.2
  have hη1 : η ≤ 1 := by
    have hα : 0 ≤ α := by change 0 ≤ c ^ 2 * (c ^ 2 + 1); positivity
    linarith only [hη.2, hη₀cap, hα]
  let rate := |Λ| / 4
  have hRate : 0 < rate := div_pos (abs_pos.mpr hΛ.ne) (by norm_num)
  obtain ⟨Ug, hUg, hgeom⟩ := o2C2w_stripGeometry n hn c Λ hΛ hc
  obtain ⟨Us, hUs, Cw, hCw, hsupp⟩ := o2A3_curveIntegralSuppression n hn c Λ rate B B
    hΛ hc hRate hB
  let Tlog := 5 * (Real.log 4 + |Real.log (|Λ|)|)
  let K := Real.exp Tlog
  let N := 1 + Tlog + 3 * Real.log 2
  let Dlog := 6 + 2 * (B + CJ)
  let Slog := Dlog * N
  let P := B * Real.exp B
  let m := rate * B⁻¹ * Real.exp (-B)
  let M := rate * B * Real.exp B
  let I := Real.exp (2 * Slog) * Dlog * (1 + M / m / (1 + c ^ 2 + 1))
  let Cabs := Real.exp Slog * (P * K * Dlog * (2 + |Real.log K|) + P * M * I) / η
  let Clog := Real.exp (2 * Slog) * (Cw * Dlog * (1 + 3 / c ^ 2) + I)
  let C := max 1 (max Cabs Clog)
  have hK : 0 < K := Real.exp_pos _
  have hN : 0 ≤ N := by
    have hlog4 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    have hlog2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    dsimp [N, Tlog]
    positivity
  refine ⟨C, one_pos.trans_le (le_max_left _ _), ?_⟩
  intro M1 M2 M3 M4 h1 h2 h3 h4
  obtain ⟨Um, hUm, Em, hEm, readMJ⟩ := mj M1 M2 M3 M4 h1 h2 h3 h4
  refine ⟨min (min Ug Us) Um, lt_min (lt_min hUg hUs) hUm,
    min (1 / 2) Em, lt_min (by norm_num) hEm, ?_⟩
  intro uIn huIn V0 hV0 Ωb rb φb hBsol hCenter ε hε d S D Ω r φ
    De Ωe re φe hSub hEsol T hPast hCurve γ γe dv dve ell₀ X Y vc uc J Je g ge q qe Q Qe F Fe
    hpoint hdata Bbg δℓ hj2 Φ hboot hJQ k ke hRep p hp
  have cone {Z : ℝ} (h : min (min Ug Us) Um ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans huIn.1, huIn.2⟩
  have hεm : ε ∈ Ioo 0 (min Em (eps1 uIn)) :=
    ⟨hε.1, hε.2.trans_le (min_le_min_right _ (min_le_right _ _))⟩
  have rows := readMJ uIn (cone (min_le_right _ _)) V0 hV0 Ωb rb φb hBsol hCenter ε hεm
    De Ωe re φe hSub hEsol T hPast hCurve hpoint hdata hj2 hboot
  have hF (w : ℝ × ℝ) (hw : w ∈ T) := (rows w hw).2
  have hV (w : ℝ × ℝ) (hw : w ∈ T) := And.intro (hpoint w hw).1 (hpoint w hw).2.1
  have hData (u : ℝ) (hu : u ∈ Icc uIn (uEps ε)) :=
    And.intro (And.intro (hj2 u hu).2.1 (hdata u hu).2.2.1) (hdata u hu).2.2.2
  have hεhalf : ε ∈ Ioc 0 (1 / 2 : ℝ) :=
    ⟨hε.1, hε.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have huG := cone ((min_le_left _ _).trans (min_le_left _ _))
  have huS := cone ((min_le_left _ _).trans (min_le_right _ _))
  have hdEq : d = (1 - ε) * c := rfl
  have hd2 : d ^ 2 = (1 - ε) ^ 2 * c ^ 2 := by rw [hdEq, mul_pow]
  have hd0 : 0 < d ^ 2 := by
    rw [hd2]
    exact mul_pos (sq_pos_of_pos (by linarith [hεhalf.2])) hχ
  have hdle : d ^ 2 ≤ c ^ 2 := by
    rw [hd2]
    have he : (1 - ε) ^ 2 ≤ 1 := by nlinarith [hεhalf.1, hεhalf.2]
    simpa using mul_le_mul_of_nonneg_right he hχ.le
  have hd1 := hdle.trans hgap.2.1.le
  have hdiff : |(d ^ 2 - c ^ 2) * (d ^ 2 + 2)| ≤ 6 * ε := by
    have heq : c ^ 2 - d ^ 2 = ε * (2 - ε) * c ^ 2 := by rw [hd2]; ring
    rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hdle),
      abs_of_nonneg (by positivity : 0 ≤ d ^ 2 + 2), neg_sub, heq]
    calc
      _ ≤ (ε * 2 * 1) * 3 := by gcongr <;> linarith [hεhalf.1, hεhalf.2, hgap.2.1]
      _ = _ := by ring
  have hp' := sourceStrip hε.1 (hPast.1 hp)
  have hgeomP := hgeom uIn huG ε hεhalf p hp'
  have hu0 := hp'.2.1
  have hv0 := hgeomP.2.1
  let b := uc p.2
  have hb0 : b < 0 := by
    change uCurve d Λ p.2 < 0
    rw [Riid288.uCurve_eq hd0 hΛ]
    exact neg_neg_of_pos (mul_pos (Real.rpow_pos_of_pos (Riid288.curveK_pos d hΛ) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hv0.ne) _))
  have hpvc : vc p.1 ≤ p.2 := hp'.2.2.1
  have hub : p.1 ≤ b := (o2Mj_curveOrder hd0 hΛ hu0 hv0).mp hpvc
  have hbcurve : vc b = p.2 := Riid288.vCurve_uCurve hd0 hΛ hv0
  have hRpast : characteristicRegion d Λ p.1 p.2 ⊆ T :=
    segmentInPast rfl hd0 hΛ hε.1 hPast hp
  have hhor (s : ℝ) (hs : s ∈ Icc p.1 b) : (s, p.2) ∈ T :=
    hRpast ⟨hs.1, hs.2, (o2Mj_curveOrder hd0 hΛ (hs.2.trans_lt hb0) hv0).mpr hs.2, le_rfl⟩
  have hbT : (b, p.2) ∈ T := hhor b ⟨hub, le_rfl⟩
  have hgeomB := hgeom uIn huG ε hεhalf (b, p.2) (sourceStrip hε.1 (hPast.1 hbT))
  have hS0 : T ⊆ D := by
    intro w hw
    have hw' := sourceStrip hε.1 (hPast.1 hw)
    have hg' := hgeom uIn huG ε hεhalf w hw'
    exact ⟨hw'.1, by simpa only [abs_of_neg hw'.2.1, abs_of_neg hg'.2.1, neg_le_neg_iff]
      using hg'.2.2.1, hg'.2.1⟩
  have hE0 : T ⊆ De := hPast.1.trans hSub
  have hBg := GtMisc.gt19_solution_two
    (B0ChainB.paperChart_solutionAndPartialV hn huIn.2 hV0 hBsol).1
  have hγpos (w : ℝ × ℝ) (hw : w ∈ T) : 0 < γ w := by
    exact div_pos (hBg.2.2.2.2.2.1 w (hS0 hw)) (hV w hw).1
  have hγepos (w : ℝ × ℝ) (hw : w ∈ T) : 0 < γe w := by
    exact div_pos (hEsol.2.2.2.2.2.1 w (hE0 hw)) (hV w hw).2
  obtain ⟨hgc, hJc, hQc⟩ := segmentContinuity (c := c) hBg hd0 hΛ hu0 hv0
    hpvc (hRpast.trans hS0) (fun w hw => (hV w (hRpast hw)).1)
  obtain ⟨hgec, hJec, hQec⟩ := segmentContinuity (c := d) hEsol hd0 hΛ hu0 hv0
    hpvc (hRpast.trans hE0) (fun w hw => (hV w (hRpast hw)).2)
  let a := |b|
  let x := |p.1|
  let y := |p.2|
  have ha : 0 < a := abs_pos.mpr hb0.ne
  have hx : 0 < x := abs_pos.mpr hu0.ne
  have hy : 0 < y := abs_pos.mpr hv0.ne
  have hax : a ≤ x := by dsimp [a, x]; rwa [abs_of_neg hb0, abs_of_neg hu0, neg_le_neg_iff]
  have hx1 : x ≤ 1 := hgeomP.2.2.2
  have hya : y ≤ a := hgeomB.2.2.1
  have hcap : ε * ell y ≤ N := by
    exact o2C2w_stripLogCap n hn c Λ ε p.2 hΛ hc hε.1 hεhalf.2 hv0 hp'.2.2.2
  have haY : a ^ k ≤ K * y ^ (c ^ 2) := o2A3_boundaryPrefactor n hn c Λ ε p.2 hΛ hc hεhalf hv0
  have hratio : y / x ≤ K * x := by
    let Kd := Riid288.curveK d Λ
    have hKd : 0 < Kd := Riid288.curveK_pos d hΛ
    have hKdK : Kd ≤ K := by
      rw [← Real.exp_log hKd]
      apply Real.exp_le_exp.mpr
      exact (le_abs_self _).trans (o2C2w_curveLogBound n hn c Λ ε hΛ hc hε.1.le hεhalf.2)
    have hY : y ≤ Kd * x ^ (d ^ 2 + 2) := by
      have hh := hpvc
      change vCurve d Λ p.1 ≤ p.2 at hh
      rw [Riid288.vCurve_eq hd0] at hh
      simpa only [y, x, Kd, abs_of_neg hv0, neg_neg] using neg_le_neg hh
    have hY2 : y ≤ K * x ^ (2 : ℝ) := hY.trans
      (mul_le_mul hKdK (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith only [hd0] : 2 ≤ d ^ 2 + 2))
        (by positivity) hK.le)
    apply (div_le_iff₀ hx).mpr
    simpa only [Real.rpow_two, pow_two, mul_assoc] using hY2
  let gPos := fun s => g (-s)
  let gePos := fun s => ge (-s)
  let JPos := fun s => J (-s, p.2)
  let JePos := fun s => Je (-s, p.2)
  let QPos := fun s => Q (-s, p.2)
  let QePos := fun s => Qe (-s, p.2)
  have hmap : MapsTo (fun s : ℝ => -s) (Icc a x) (Icc p.1 b) := by
    intro s hs
    have hslo : -b ≤ s := by simpa only [a, abs_of_neg hb0] using hs.1
    have hshi : s ≤ -p.1 := by simpa only [x, abs_of_neg hu0] using hs.2
    exact ⟨by linarith, by linarith⟩
  have hcneg : ContinuousOn (fun s : ℝ => -s) (Icc a x) := continuous_neg.continuousOn
  have hDataPos (s : ℝ) (hs : s ∈ Icc a x) :
      gPos s ∈ Icc (B⁻¹ * s ^ (-(c ^ 2 * (d ^ 2 + 1)))) (B * s ^ (-(c ^ 2 * (d ^ 2 + 1)))) ∧
      0 < gePos s ∧ |Real.log (gePos s / gPos s)| ≤ B * ε * ell s := by
    have hs' : -s ∈ Icc uIn (uEps ε) :=
      ⟨hp'.1.trans (hmap hs).1, (hmap hs).2.trans hgeomB.1.2⟩
    have h := hData (-s) hs'
    have hs0 := ha.trans_le hs.1
    exact ⟨by simpa only [Set.mem_Icc, gPos, abs_neg, abs_of_pos hs0] using h.1,
      hγepos _ (hCurve _ hs'), by simpa only [ell₀, ell, abs_neg, abs_of_pos hs0] using h.2⟩
  have hJQPos (s : ℝ) (hs : s ∈ Icc a x) : |JPos s| + |QPos s| ≤ B := by
    have hs0 := ha.trans_le hs.1
    have hh := hJQ (-s, p.2) (hhor _ (hmap hs))
    simp only [abs_neg, abs_of_pos hs0] at hh
    have hpwr := Real.rpow_le_one hs0.le (hs.2.trans hx1) hgapα.le
    exact hh.trans (mul_le_of_le_one_right hB.le hpwr)
  have hFPos (s : ℝ) (hs : s ∈ Icc a x) :
      |(JePos s - QePos s) - (JPos s - QPos s)| ≤ CJ * ε := by
    let κ := (2 - α) / 2
    have hs0 := ha.trans_le hs.1
    have hh := hF (-s, p.2) (hhor _ (hmap hs))
    change |Real.log (Real.exp (JePos s - QePos s) / Real.exp (JPos s - QPos s))| ≤
      CJ * ε * |-s| ^ κ at hh
    rw [← Real.exp_sub, Real.log_exp, abs_neg, abs_of_pos hs0] at hh
    have hκ : 0 ≤ κ := div_nonneg hgapα.le (by norm_num)
    have hpwr := Real.rpow_le_one hs0.le (hs.2.trans hx1) hκ
    exact hh.trans (mul_le_of_le_one_right (mul_nonneg hCJ.le hε.1.le) hpwr)
  have hsupp' := hsupp uIn huS ε hεhalf p hp' gPos JPos QPos
    (hgc.comp hcneg hmap) (hJc.comp hcneg hmap) (hQc.comp hcneg hmap)
    (fun s hs => (hDataPos s hs).1.1) (fun s hs => (hDataPos s hs).1.2) hJQPos
  have hsupp'' : a ^ k / (a ^ k + ∫ s in a..x,
      rate * s * gPos s * s ^ k / Real.exp (JPos s - QPos s)) ≤
      Cw * min 1 (y ^ (c ^ 2) / x ^ (c ^ 2 + 2)) := by
    have hExp (s : ℝ) : (Real.exp (JPos s - QPos s))⁻¹ =
        Real.exp (-JPos s + QPos s) := by
      rw [← Real.exp_neg]
      congr 1
      ring
    simpa only [a, b, uc, k, d, NCData.cEps, x, y, div_eq_mul_inv, hExp] using hsupp'
  have hestimate := representationEstimate ha hax hx1 hy hya hχ hgap.2.1.le hdiff
    hη.1 hη1 hε.1.le hK hratio hcap hN hRate hB hCJ.le hCw.le (hgc.comp hcneg hmap)
    (hgec.comp hcneg hmap) (hJc.comp hcneg hmap) (hQc.comp hcneg hmap)
    (hJec.comp hcneg hmap) (hQec.comp hcneg hmap) hDataPos hJQPos hFPos haY hsupp''
  let W := ∫ s in a..x, rate * s * gPos s * s ^ k / Real.exp (JPos s - QPos s)
  let We := ∫ s in a..x, rate * s * gePos s * s ^ ke / Real.exp (JePos s - QePos s)
  have hFx : Real.exp (JPos x - QPos x) = F p := by
    dsimp only [JPos, QPos, F, x]
    simp only [abs_of_neg hu0, neg_neg, Prod.eta]
  have hFex : Real.exp (JePos x - QePos x) = Fe p := by
    dsimp only [JePos, QePos, Fe, x]
    simp only [abs_of_neg hu0, neg_neg, Prod.eta]
  have hgx : gPos x = g p.1 := by dsimp only [gPos, x]; rw [abs_of_neg hu0, neg_neg]
  have hgex : gePos x = ge p.1 := by dsimp only [gePos, x]; rw [abs_of_neg hu0, neg_neg]
  change |Real.exp (JePos x - QePos x) / (x ^ ke * gePos x) * (a ^ ke + We) -
      Real.exp (JPos x - QPos x) / (x ^ k * gPos x) * (a ^ k + W)| ≤
      Cabs * ε * ((y / x) ^ (c ^ 2 - η) + x ^ (2 - η)) ∧
    |Real.log ((Real.exp (JePos x - QePos x) / (x ^ ke * gePos x) * (a ^ ke + We)) /
        (Real.exp (JPos x - QPos x) / (x ^ k * gPos x) * (a ^ k + W)))| ≤
      Clog * ε * ell x at hestimate
  rw [hFx, hFex, hgx, hgex] at hestimate
  have factor (k' : ℝ) (G E : ℝ → ℝ) (Fv gx : ℝ) :
      (a / x) ^ k' * Fv / gx +
        (∫ s in p.1..b, rate * |s| * G s * (|s| / x) ^ k' * (Fv / E s)) / gx =
      Fv / (x ^ k' * gx) *
        (a ^ k' + ∫ s in a..x, rate * s * G (-s) * s ^ k' / E (-s)) := by
    rw [reflectIntegral hu0 hb0, Real.div_rpow ha.le hx.le, mul_add]
    have hInt :
        (∫ s in a..x, rate * |-s| * G (-s) * (|-s| / x) ^ k' * (Fv / E (-s))) =
        (Fv / x ^ k') * ∫ s in a..x, rate * s * G (-s) * s ^ k' / E (-s) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hax]
      intro s hs
      have hs0 := (ha.trans_le hs.1).le
      dsimp only
      rw [abs_neg, abs_of_nonneg hs0, Real.div_rpow hs0 hx.le]
      ring
    rw [hInt]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hrepr := hRep p hp
  have hRe : (γe p)⁻¹ = Fe p / (x ^ ke * ge p.1) * (a ^ ke + We) :=
    hrepr.1.trans (factor ke ge (fun s => Fe (s, p.2)) (Fe p) (ge p.1))
  have hR : (γ p)⁻¹ = F p / (x ^ k * g p.1) * (a ^ k + W) :=
    hrepr.2.trans (factor k g (fun s => F (s, p.2)) (F p) (g p.1))
  rw [← hRe, ← hR] at hestimate
  have hlog : Real.log ((γe p)⁻¹ / (γ p)⁻¹) = -Real.log (γe p / γ p) := by
    have hγ := hγpos p hp
    have hγe := hγepos p hp
    rw [Real.log_div (inv_ne_zero hγe.ne') (inv_ne_zero hγ.ne'),
      Real.log_inv, Real.log_inv, Real.log_div hγe.ne' hγ.ne']
    ring
  rw [hlog, abs_neg] at hestimate
  have habsC : Cabs ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hlogC : Clog ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_div]
    exact hestimate.1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right habsC hε.1.le) (by positivity))
  · change |Real.log (γe p / γ p)| ≤ C * ε * ell x
    exact hestimate.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hlogC hε.1.le) (zero_le_one.trans (one_le_ell hx hx1)))
  · change (2 - d ^ 2 * (d ^ 2 + 1) + d ^ 2 * (d ^ 2 + 2)) /
        (2 - c ^ 2 * (d ^ 2 + 1) + c ^ 2 * (d ^ 2 + 2)) - 1 = _
    rw [(o2A3_saturatedDenominators (c ^ 2) (d ^ 2)).1,
      (o2A3_saturatedDenominators (c ^ 2) (d ^ 2)).2]
    rw [hdEq]
    simpa only [add_comm (2 : ℝ), neg_mul] using o2A3_saturatedCorrection c ε

end CriticalCollapse.Cond
