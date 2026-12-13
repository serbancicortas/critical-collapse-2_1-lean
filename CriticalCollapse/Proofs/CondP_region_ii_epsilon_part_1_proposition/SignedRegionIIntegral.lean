module

/- Signed incoming comparison for Proposition 6.4. Proof adapted from
   NonColl/SignedRegionIIntegral.lean for the fixed interface. -/

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.SignedFirstStripForcing
public import CriticalCollapse.Proofs.GarfEight.Size
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

namespace CriticalCollapse.Cond.FirstStripMargin

open Set MeasureTheory

set_option autoImplicit false

private theorem exp_small_upper {z : ℝ} (hz : 0 ≤ z) (hz₁ : z ≤ 1) :
    Real.exp z - 1 ≤ (Real.exp 1 - 1) * z := by
  have h := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    (sub_nonneg.mpr hz₁) hz (show 1 - z + z = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at h
  linarith

private theorem exp_negative_step {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    Real.exp (-ε) - 1 ≤ -ε/2 := by
  have h := Real.add_one_le_exp ε
  rw [Real.exp_neg]
  have hc : (Real.exp ε)⁻¹ ≤ 1 - ε/2 := by
    rw [← one_div]
    apply (div_le_iff₀ (Real.exp_pos ε)).2
    have hprod := mul_le_mul_of_nonneg_left (show 1 + ε ≤ Real.exp ε by linarith)
      (show 0 ≤ 1 - ε/2 by linarith)
    nlinarith only [hprod, mul_nonneg hε (sub_nonneg.mpr hε₁)]
  linarith

/-- Lower M4 of Proposition 6.2 (L.2399 and L.2514–2529).
The logarithmic lapse comparison and multiplicative radius and slope
errors bound the signed forcing, preserving the negative scaling term. -/
theorem regionI_signedForcing_of_logGamma
    {ε G Ge D De r re L E₁ E₂ E₃ : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) 1)
    (hG : 0 < G) (hGe : 0 < Ge) (hD : 0 ≤ D) (hDe : 0 ≤ De)
    (hr : 0 ≤ r) (hre : 0 ≤ re)
    (hLogG : L ≤ Real.log G - Real.log 2)
    (hLog : |Real.log Ge - (ε*(2-ε)*Real.log 2 + (1-ε)^2*Real.log G)| ≤ ε*E₁)
    (hSlope : De ≤ D*(1+ε*E₂)) (hRadius : re ≤ r*(1+ε*E₃)) :
    Ge*De*re ≤ G*D*r * Real.exp (ε*(E₁+E₂+E₃-(2-ε)*L)) := by
  have heL : 0 ≤ ε*(2-ε) := mul_nonneg hε.1 (by linarith [hε.2])
  have hL := mul_le_mul_of_nonneg_left hLogG heL
  have hGammaLog : Real.log Ge ≤ Real.log G + ε*(E₁-(2-ε)*L) := by
    have h := (le_abs_self _).trans hLog
    nlinarith only [h, hL]
  have hGamma := Real.exp_le_exp.mpr hGammaLog
  rw [Real.exp_add, Real.exp_log hGe, Real.exp_log hG] at hGamma
  have hSlope' : De ≤ D*Real.exp (ε*E₂) :=
    hSlope.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (ε*E₂)]) hD)
  have hRadius' : re ≤ r*Real.exp (ε*E₃) :=
    hRadius.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (ε*E₃)]) hr)
  calc
    _ ≤ (G*Real.exp (ε*(E₁-(2-ε)*L))) * (D*Real.exp (ε*E₂)) * (r*Real.exp (ε*E₃)) :=
      mul_le_mul (mul_le_mul hGamma hSlope' hDe (by positivity)) hRadius' hre (by positivity)
    _ = _ := by
      rw [show ε*(E₁+E₂+E₃-(2-ε)*L) =
        ε*(E₁-(2-ε)*L) + ε*E₂ + ε*E₃ by ring, Real.exp_add, Real.exp_add]
      ring

/-- Lower M4 of Proposition 6.2 (L.2399). A fixed fractional subinterval
supplies a negative contribution of order epsilon times the square
of the incoming scale. The positive remainder has a small coefficient
against the integrable background lapse weight. -/
theorem regionI_signedSection
    {u m l h q B b w d ε : ℝ} {f fe : ℝ → ℝ}
    (hul : u ≤ l) (hlh : l ≤ h) (hhm : h ≤ m) (hm : m < 0)
    (hq : q < 1) (hB : 0 ≤ B) (hb : 0 < b) (_hw : 0 < w)
    (hWidth : w*|u| ≤ h-l) (hε : ε ∈ Icc (0 : ℝ) 1)
    (hd : d ∈ Icc (0 : ℝ) 1)
    (hSmall : (Real.exp 1-1)*B*d/(1-q) ≤ b*w/4)
    (hf : ContinuousOn f (Icc u m)) (hfe : ContinuousOn fe (Icc u m))
    (hPos : ∀ v ∈ Icc u m, 0 ≤ f v)
    (hBg : ∀ v ∈ Icc u m, f v ≤ B*|u| *(|u|/|v|)^q)
    (hUpper : ∀ v ∈ Icc u m, fe v ≤ f v * Real.exp (ε*d))
    (hLower : ∀ v ∈ Icc l h, b*|u| ≤ f v ∧ fe v ≤ f v*Real.exp (-ε)) :
    (∫ v in u..m, fe v-f v) ≤ -(b*w/4)*ε*|u| ^2 := by
  let g := fun v : ℝ => fe v-f v
  let A := (Real.exp 1-1)*B*d*ε*|u| *|u| ^q/(1-q)
  let P := fun v : ℝ => A*((1-q)*|v| ^(-q))
  let N := ε*b*|u|/2
  have hum := hul.trans (hlh.trans hhm)
  have hε₀ : 0 ≤ ε := hε.1
  have hd₀ : 0 ≤ d := hd.1
  have he₁ : 0 ≤ Real.exp 1-1 := sub_nonneg.mpr (by simp)
  have hA : 0 ≤ A := by
    dsimp only [A]
    exact div_nonneg (by positivity) (sub_pos.mpr hq).le
  have hg : ContinuousOn g (Icc u m) := hfe.sub hf
  have hP : ContinuousOn P (Icc u m) := by
    apply continuousOn_const.mul (continuousOn_const.mul ?_)
    exact continuous_abs.continuousOn.rpow_const
      (fun v hv => Or.inl (abs_pos.mpr (hv.2.trans_lt hm).ne).ne')
  have hPpos (v : ℝ) : 0 ≤ P v := by
    dsimp only [P]
    exact mul_nonneg hA (mul_nonneg (sub_pos.mpr hq).le (Real.rpow_nonneg (abs_nonneg _) _))
  have hεd : ε*d ≤ 1 :=
    (mul_le_mul hε.2 hd.2 hd.1 zero_le_one).trans_eq (one_mul _)
  have he := exp_small_upper (mul_nonneg hε.1 hd.1) hεd
  have hGlob (v : ℝ) (hv : v ∈ Icc u m) : g v ≤ P v := by
    have hC : 0 ≤ (Real.exp 1-1)*(ε*d) :=
      mul_nonneg he₁ (mul_nonneg hε₀ hd₀)
    have hW : (|u|/|v|)^q = |u| ^q*|v| ^(-q) := by
      rw [Real.div_rpow (abs_nonneg _) (abs_nonneg _), Real.rpow_neg (abs_nonneg _), div_eq_mul_inv]
    calc
      g v ≤ f v*(Real.exp (ε*d)-1) := by dsimp only [g]; linarith only [hUpper v hv]
      _ ≤ f v*((Real.exp 1-1)*(ε*d)) := mul_le_mul_of_nonneg_left he (hPos v hv)
      _ ≤ B*|u| *(|u|/|v|)^q*((Real.exp 1-1)*(ε*d)) :=
        mul_le_mul_of_nonneg_right (hBg v hv) hC
      _ = P v := by rw [hW]; dsimp only [P, A]; field_simp [(sub_pos.mpr hq).ne']
  have hMid (v : ℝ) (hv : v ∈ Icc l h) : g v ≤ P v-N := by
    have hsub := hLower v hv
    have hpos : 0 ≤ f v := hPos v ⟨hul.trans hv.1, hv.2.trans hhm⟩
    calc
      g v ≤ f v*(Real.exp (-ε)-1) := by dsimp only [g]; linarith only [hsub.2]
      _ ≤ f v*(-ε/2) := mul_le_mul_of_nonneg_left (exp_negative_step hε.1 hε.2) hpos
      _ ≤ -N := by
        have hb := mul_le_mul_of_nonneg_right hsub.1 (show 0 ≤ ε/2 by positivity)
        dsimp only [N]
        nlinarith only [hb]
      _ ≤ P v-N := by linarith only [hPpos v]
  have hgInt {x y : ℝ} (hx : u ≤ x) (hxy : x ≤ y) (hy : y ≤ m) :
      IntervalIntegrable g volume x y :=
    (hg.mono (Icc_subset_Icc hx hy)).intervalIntegrable_of_Icc hxy
  have hPInt {x y : ℝ} (hx : u ≤ x) (hxy : x ≤ y) (hy : y ≤ m) :
      IntervalIntegrable P volume x y :=
    (hP.mono (Icc_subset_Icc hx hy)).intervalIntegrable_of_Icc hxy
  have hLeft := intervalIntegral.integral_mono_on hul (hgInt le_rfl hul (hlh.trans hhm))
    (hPInt le_rfl hul (hlh.trans hhm)) (fun v hv => hGlob v ⟨hv.1,hv.2.trans (hlh.trans hhm)⟩)
  have hRight := intervalIntegral.integral_mono_on hhm (hgInt (hul.trans hlh) hhm le_rfl)
    (hPInt (hul.trans hlh) hhm le_rfl) (fun v hv => hGlob v ⟨(hul.trans hlh).trans hv.1,hv.2⟩)
  have hMiddle := intervalIntegral.integral_mono_on hlh (hgInt hul hlh hhm)
    ((hPInt hul hlh hhm).sub (intervalIntegrable_const (c := N))) hMid
  rw [intervalIntegral.integral_sub (hPInt hul hlh hhm) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hMiddle
  have hTotal : (∫ v in u..m, g v) ≤ (∫ v in u..m, P v)-(h-l)*N := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hgInt le_rfl (hul.trans hlh) hhm) (hgInt (hul.trans hlh) hhm le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals (hgInt le_rfl hul (hlh.trans hhm)) (hgInt hul hlh hhm),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hPInt le_rfl (hul.trans hlh) hhm) (hPInt (hul.trans hlh) hhm le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals (hPInt le_rfl hul (hlh.trans hhm)) (hPInt hul hlh hhm)]
    linarith
  have hRP := firstStrip_paperIntegral_upper hum hm hq hA hP (fun _ _ => le_rfl)
  have huPos : 0 < |u| := abs_pos.mpr (hum.trans_lt hm).ne
  have hScale : A*|u| ^(1-q) = ((Real.exp 1-1)*B*d/(1-q))*ε*|u| ^2 := by
    dsimp only [A]
    calc
      _ = ((Real.exp 1-1)*B*d/(1-q))*ε*|u| *(|u| ^q*|u| ^(1-q)) := by ring
      _ = _ := by rw [← Real.rpow_add huPos, show q+(1-q)=1 by ring, Real.rpow_one]; ring
  have hLoss := mul_le_mul_of_nonneg_right hSmall (show 0 ≤ ε*|u| ^2 by positivity)
  have hGain := mul_le_mul_of_nonneg_right hWidth (show 0 ≤ N by dsimp only [N]; positivity)
  change (∫ v in u..m, g v) ≤ _
  dsimp only [N] at hGain hTotal
  rw [hScale] at hRP
  nlinarith only [hTotal, hRP, hLoss, hGain]

/-- Lower M4 of Proposition 6.2 (L.2399). The Region I outgoing-radius
difference weight retains a positive power of the incoming time even
at the matching curve. -/
theorem regionI_outgoingRadiusErrorWeight
    {x y K q θ : ℝ}
    (hx : 0 < x) (hx₁ : x ≤ 1) (hK : 0 < K)
    (hqθ : q+θ ∈ Icc (0 : ℝ) 1) (hq : 0 ≤ q)
    (hy : K*x^(q+2) ≤ y) :
    x^2 * (x/y)^(q+θ) ≤ K^(-(q+θ))*x^(1-q) := by
  let s := q+θ
  have hLow : 0 < K*x^(q+2) := mul_pos hK (Real.rpow_pos_of_pos hx _)
  have hY := hLow.trans_le hy
  rw [Real.div_rpow hx.le hY.le, div_eq_mul_inv, ← Real.rpow_neg hY.le]
  have hW := Real.rpow_le_rpow_of_nonpos hLow hy (show -s ≤ 0 by exact neg_nonpos.mpr hqθ.1)
  calc
    _ ≤ x^2 * (x^s * (K*x^(q+2))^(-s)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW (Real.rpow_nonneg hx.le _)) (sq_nonneg _)
    _ = K^(-s)*x^(2-(q+1)*s) := by
      rw [Real.mul_rpow hK.le (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le,
        ← Real.rpow_two]
      calc
        x^(2:ℝ)*(x^s*(K^(-s)*x^((q+2)*(-s)))) =
            K^(-s)*(x^(2:ℝ)*x^s*x^((q+2)*(-s))) := by ring
        _ = _ := by rw [← Real.rpow_add hx, ← Real.rpow_add hx]; congr 2; ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hqθ.2 (show 0 ≤ q+1 by linarith)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx hx₁ (by linarith))
        (Real.rpow_nonneg hK.le _)

private theorem garfinkle_lapse_log_of_ratio
    {c u v : ℝ} (hc : 1/2 ≤ c^2) (hp : (u,v) ∈ GarfExact.D0)
    (hRatio : 2048 ≤ |u|/|v|) : 2 ≤ Real.log (GarfExact.lapse c (u,v)) := by
  let X := |u|/|v|
  have hX : 0 < X := by dsimp only [X]; linarith
  have hX₀ : 1 ≤ X/16 := by dsimp only [X]; linarith
  have h8 : (8 : ℝ) ≤ (X/16)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have hh : (8:ℝ)^2 ≤ X/16 := by dsimp only [X]; linarith
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)] using (Real.sqrt_le_sqrt hh)
  have hPow : (X/16)^c^2 = (4:ℝ)^(-2*c^2)*X^c^2 := by
    rw [Real.div_rpow hX.le (by norm_num), show (16:ℝ) = (4:ℝ)^(2:ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 4), show -2*c^2 = -(2*c^2) by ring,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4), div_eq_mul_inv, mul_comm]
  have hLower := (GarfEight.garfEight_lapseSize c hp).2.1
  change (4:ℝ)^(-2*c^2)*X^c^2 ≤ GarfExact.lapse c (u,v) at hLower
  have h := h8.trans ((Real.rpow_le_rpow_of_exponent_le hX₀ hc).trans (hPow ▸ hLower))
  have hLog := Real.log_le_log (by norm_num : (0:ℝ) < 8) h
  have hLog8 : Real.log (8:ℝ) = 3*Real.log 2 := by
    rw [show (8:ℝ) = 2^(3:ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [hLog8] at hLog
  linarith only [hLog, Real.log_two_gt_d9]

/-- Lower M4 of Proposition 6.2 (L.2399 and L.2514–2529).
The Garfinkle lapse has a definite logarithmic gain on a fixed portion
of a Region I ray. The background gamma comparison, the scaled
log-gamma difference and the two radius differences imply the required
strictly negative integral for any sufficiently small combined error. -/
theorem regionI_signedSection_of_garfinkle
    {c u m B E₀ E₁ E₂ E₃ ε : ℝ} {O Oe r re D De : ℝ → ℝ}
    (hc : c^2 ∈ Ico (1/2 : ℝ) 1) (hm : m < 0) (hSection : u/4096 ≤ m)
    (hB : 0 < B) (hε : ε ∈ Icc (0 : ℝ) 1)
    (hd : 2*E₀+E₁+E₂+E₃ ∈ Icc (0 : ℝ) 1)
    (hSmall : (Real.exp 1-1)*B*(2*E₀+E₁+E₂+E₃)/(1-c^2) ≤ (8*B)⁻¹/4096/4)
    (hf : ContinuousOn (fun v => O v*r v) (Icc u m))
    (hfe : ContinuousOn (fun v => Oe v*re v) (Icc u m))
    (hRows : ∀ v ∈ Icc u m,
      let G := O v/D v
      let Ge := Oe v/De v
      0 < O v ∧ 0 < Oe v ∧ 0 < D v ∧ 0 < De v ∧
      (v-u)/4 ≤ r v ∧ r v ≤ |u| ∧ 0 ≤ re v ∧
      B⁻¹*(|u|/|v|)^c^2 ≤ O v ∧ O v ≤ B*(|u|/|v|)^c^2 ∧
      |Real.log G - Real.log (GarfExact.gamma c (u,v))| ≤ E₀ ∧
      |Real.log Ge - (ε*(2-ε)*Real.log 2+(1-ε)^2*Real.log G)| ≤ ε*E₁ ∧
      De v ≤ D v*(1+ε*E₂) ∧ re v ≤ r v*(1+ε*E₃)) :
    (∫ v in u..m, Oe v*re v-O v*r v) ≤ -((8*B)⁻¹/4096/4)*ε*|u| ^2 := by
  let f := fun v => O v*r v
  let fe := fun v => Oe v*re v
  let l := u/2048
  let h := u/4096
  let d := 2*E₀+E₁+E₂+E₃
  have hu : u < 0 := by linarith
  have hul : u ≤ l := by dsimp only [l]; linarith
  have hlh : l ≤ h := by dsimp only [l,h]; linarith
  have hW : (4096 : ℝ)⁻¹*|u| ≤ h-l := by
    rw [← one_div,abs_of_neg hu]
    dsimp only [l,h]
    linarith
  have hE₀ : 0 ≤ E₀ := (abs_nonneg _).trans (hRows u ⟨le_rfl,hul.trans (hlh.trans hSection)⟩).2.2.2.2.2.2.2.2.2.1
  have hCommon (v : ℝ) (hv : v ∈ Icc u m) :
      0 ≤ f v ∧ f v ≤ B*|u| *(|u|/|v|)^c^2 ∧
      fe v ≤ f v*Real.exp (ε*(d-(2-ε)*Real.log (GarfExact.lapse c (u,v)))) := by
    obtain ⟨hO,hOe,hD,hDe,hr,hrUp,hre,hLo,hHi,hLogG,hLog,hdiff,hRdiff⟩ := hRows v hv
    have hr₀ : 0 ≤ r v := (div_nonneg (sub_nonneg.mpr hv.1) (by norm_num)).trans hr
    have hG : 0 < O v/D v := div_pos hO hD
    have hGe : 0 < Oe v/De v := div_pos hOe hDe
    have hPos := (GarfExact.garfExact_lapse_pos c (u,v)).1
    change |Real.log (O v/D v) - Real.log (2*GarfExact.lapse c (u,v))| ≤ E₀ at hLogG
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hPos.ne'] at hLogG
    have hGlo : Real.log (GarfExact.lapse c (u,v))-E₀ ≤ Real.log (O v/D v)-Real.log 2 :=
      by linarith only [(abs_le.mp hLogG).1]
    have hCmp := regionI_signedForcing_of_logGamma hε hG hGe hD.le hDe.le hr₀ hre
      hGlo hLog hdiff hRdiff
    rw [div_mul_cancel₀ _ hDe.ne', div_mul_cancel₀ _ hD.ne'] at hCmp
    refine ⟨mul_nonneg hO.le hr₀,?_,?_⟩
    · dsimp only [f]
      calc
        _ ≤ (B*(|u|/|v|)^c^2)*|u| :=
          mul_le_mul hHi hrUp hr₀ (by positivity)
        _ = _ := by ring
    · refine hCmp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hO.le hr₀))
      exact mul_le_mul_of_nonneg_left
        (by dsimp only [d]; nlinarith only [mul_nonneg hε.1 hE₀]) hε.1
  refine regionI_signedSection hul hlh hSection hm hc.2 hB.le
    (inv_pos.mpr (by positivity)) (by norm_num) hW hε hd hSmall hf hfe
    (fun v hv => (hCommon v hv).1) (fun v hv => (hCommon v hv).2.1) ?_ ?_
  · intro v hv
    have hLg : 0 ≤ Real.log (GarfExact.lapse c (u,v)) :=
      Real.log_nonneg (GarfEight.garfEight_lapseSize c ⟨hv.1,hv.2.trans_lt hm⟩).2.2.2
    exact (hCommon v hv).2.2.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sub_le_self _ (mul_nonneg (by linarith [hε.2]) hLg)) hε.1)) (hCommon v hv).1)
  · intro v hv
    have hv' : v ∈ Icc u m := ⟨hul.trans hv.1, hv.2.trans hSection⟩
    have hv₀ := hv'.2.trans_lt hm
    have hRat : 2048 ≤ |u|/|v| := by
      rw [le_div_iff₀ (abs_pos.mpr hv₀.ne),abs_of_neg hu,abs_of_neg hv₀]
      have hLower : u/2048 ≤ v := hv.1
      linarith only [hLower]
    have hLg := garfinkle_lapse_log_of_ratio hc.1 ⟨hv'.1,hv₀⟩ hRat
    have hFac : 2 ≤ (2-ε)*Real.log (GarfExact.lapse c (u,v)) :=
      calc
        2 = 1*2 := by ring
        _ ≤ _ := mul_le_mul (by linarith [hε.2]) hLg (by norm_num) (by linarith [hε.2])
    have hNeg : ε*(d-(2-ε)*Real.log (GarfExact.lapse c (u,v))) ≤ -ε := by
      have hd₁ : d ≤ 1 := hd.2
      calc
        _ ≤ ε*(-1) := mul_le_mul_of_nonneg_left (by linarith) hε.1
        _ = _ := by ring
    refine ⟨?_,(hCommon v hv').2.2.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hNeg) (hCommon v hv').1)⟩
    obtain ⟨_,_,_,_,hr,_,_,hLo,_⟩ := hRows v hv'
    have hLapse : B⁻¹ ≤ O v := by
      have hRatio : 1 ≤ |u|/|v| := by
        rw [le_div_iff₀ (abs_pos.mpr hv₀.ne), one_mul, abs_of_neg hu, abs_of_neg hv₀]
        linarith only [hv'.1]
      have hPow := Real.one_le_rpow hRatio (sq_nonneg c)
      exact (le_mul_of_one_le_right (inv_nonneg.mpr hB.le) hPow).trans hLo
    have hRadius : |u|/8 ≤ r v := by
      rw [abs_of_neg hu]
      have hLower : u/2048 ≤ v := hv.1
      linarith only [hr,hLower,hu]
    change _ ≤ O v*r v
    calc
      _ = B⁻¹*(|u|/8) := by rw [mul_inv]; ring
      _ ≤ _ := mul_le_mul hLapse hRadius (by positivity) ((inv_nonneg.mpr hB.le).trans hLapse)

end CriticalCollapse.Cond.FirstStripMargin
