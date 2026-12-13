module

public import CriticalCollapse.Proofs.EpsChainB.RadialTransport

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set DoubleNull BdBondi

/-- RIIE1-E (E4), manuscript L.896–898. The second and third Bondi
radial scalar jets are computed using only outgoing within-domain
derivatives in the chart in which the radius slope is nonzero. -/
theorem firstStrip_bondiScalarJetIdentities {D : Set (ℝ × ℝ)}
    {r φ : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hr : ContDiffOn ℝ 3 r D) (hφ : ContDiffOn ℝ 3 φ D)
    (hs : ∀ p ∈ D, partialV D r p ≠ 0) {p : ℝ × ℝ} (hp : p ∈ D) :
    let V := partialV D
    let R := radial D r
    R (R φ) p = (V (V φ) p - V (V r) p * R φ p) / (V r p)^2 ∧
    R (R (R φ)) p =
      (V (V (V φ)) p - V (V (V r)) p * R φ p) / (V r p)^3 -
        3 * V (V r) p * R (R φ) p / (V r p)^2 := by
  dsimp only
  have hs₀ := hs p hp
  have hrV : ContDiffOn ℝ 2 (partialV D r) D := Calc.contDiffOn_partialV hD hr
  have hφV : ContDiffOn ℝ 2 (partialV D φ) D := Calc.contDiffOn_partialV hD hφ
  have hrVV : ContDiffOn ℝ 1 (partialV D (partialV D r)) D := Calc.contDiffOn_partialV hD hrV
  have hφVV : ContDiffOn ℝ 1 (partialV D (partialV D φ)) D := Calc.contDiffOn_partialV hD hφV
  have hRφ : ContDiffOn ℝ 2 (radial D r φ) D := hφV.div hrV hs
  have hsecond : EqOn (radial D r (radial D r φ))
      (fun q => (partialV D (partialV D φ) q - partialV D (partialV D r) q * radial D r φ q) /
        (partialV D r q)^2) D := by
    intro q hq
    have hsQ := hs q hq
    change partialV D (fun x => partialV D φ x / partialV D r x) q / partialV D r q = _
    rw [Cont180.partialV_div' (hD q hq) hsQ
      (hφV.differentiableOn (by norm_num) q hq) (hrV.differentiableOn (by norm_num) q hq)]
    change (partialV D (partialV D φ) q * partialV D r q -
        partialV D φ q * partialV D (partialV D r) q) / (partialV D r q)^2 / partialV D r q =
      (partialV D (partialV D φ) q -
        partialV D (partialV D r) q * (partialV D φ q / partialV D r q)) / (partialV D r q)^2
    field_simp
  refine ⟨hsecond hp, ?_⟩
  have hrVd := hrV.differentiableOn (by norm_num) p hp
  have hrVVd := hrVV.differentiableOn (by norm_num) p hp
  have hφVVd := hφVV.differentiableOn (by norm_num) p hp
  have hRφd := hRφ.differentiableOn (by norm_num) p hp
  rw [radial_congr hsecond hp, hsecond hp]
  have hVR : partialV D (radial D r φ) p =
      (partialV D (partialV D φ) p - partialV D (partialV D r) p * radial D r φ p) /
        partialV D r p := by
    change partialV D (fun q => partialV D φ q / partialV D r q) p = _
    rw [Cont180.partialV_div' (hD p hp) hs₀
      (hφV.differentiableOn (by norm_num) p hp) hrVd]
    change _ = (partialV D (partialV D φ) p -
      partialV D (partialV D r) p * (partialV D φ p / partialV D r p)) / partialV D r p
    field_simp
  change partialV D (fun q => (partialV D (partialV D φ) q -
      partialV D (partialV D r) q * radial D r φ q) / (partialV D r q)^2) p / partialV D r p =
    (partialV D (partialV D (partialV D φ)) p - partialV D (partialV D (partialV D r)) p * radial D r φ p) / (partialV D r p)^3 -
      3 * partialV D (partialV D r) p *
        ((partialV D (partialV D φ) p - partialV D (partialV D r) p * radial D r φ p) /
          (partialV D r p)^2) / (partialV D r p)^2
  rw [Cont180.partialV_div'
    (f := fun q => partialV D (partialV D φ) q - partialV D (partialV D r) q * radial D r φ q)
    (g := fun q => (partialV D r q)^2) (hD p hp) (pow_ne_zero 2 hs₀)
    (hφVVd.sub (hrVVd.mul hRφd)) (hrVd.pow 2),
    partialV_sub (g := fun q => partialV D (partialV D r) q * radial D r φ q)
      (hD p hp) hφVVd (hrVVd.mul hRφd),
    partialV_mul (hD p hp) hrVVd hRφd,
    partialV_sq (hD p hp) hrVd, hVR]
  field_simp
  ring

/-- RIIE1-E (E4) and BN-05(d). A common positive slope lower bound
and uniform outgoing jet bounds on a fixed cone give uniform second
and third Bondi radial scalar bounds there. -/
theorem firstStrip_bondiScalarJetBounds {D : Set (ℝ × ℝ)}
    {r φ : ℝ × ℝ → ℝ} {L M B : ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D) (hφ : ContDiffOn ℝ 3 φ D)
    (hs : ∀ p ∈ D, partialV D r p ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ D)
    (hL : 0 < L) (hSlope : L ≤ partialV D r p)
    (hM : 0 ≤ M)
    (hφ₁ : |radial D r φ p| ≤ B)
    (hr₂ : |partialV D (partialV D r) p| ≤ M)
    (hr₃ : |partialV D (partialV D (partialV D r)) p| ≤ M)
    (hφ₂ : |partialV D (partialV D φ) p| ≤ M)
    (hφ₃ : |partialV D (partialV D (partialV D φ)) p| ≤ M) :
    let R := radial D r
    let C₂ := (M + M*B) / L^2
    |R (R φ) p| ≤ C₂ ∧
    |R (R (R φ)) p| ≤ (M + M*B) / L^3 + 3*M*C₂ / L^2 := by
  dsimp only
  obtain ⟨h₂,h₃⟩ := firstStrip_bondiScalarJetIdentities hD hr hφ hs hp
  let v := partialV D r p
  have hv : 0 < v := hL.trans_le hSlope
  have hpow (j : ℕ) : L^j ≤ v^j := pow_le_pow_left₀ hL.le hSlope j
  have hquot {x A : ℝ} (j : ℕ) (hx : |x| ≤ A) : |x / v^j| ≤ A / L^j := by
    rw [abs_div, abs_of_pos (pow_pos hv j)]
    exact (div_le_div_of_nonneg_right hx (pow_nonneg hv.le j)).trans
      (div_le_div_of_nonneg_left ((abs_nonneg x).trans hx) (pow_pos hL j) (hpow j))
  have hNum {f a : ℝ} (hf : |f| ≤ M) (ha : |a| ≤ M) :
      |f - a * radial D r φ p| ≤ M + M*B := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add hf (mul_le_mul ha hφ₁ (abs_nonneg _) hM)
  have hSecond : |radial D r (radial D r φ) p| ≤ (M + M*B) / L^2 := by
    rw [h₂]
    exact hquot 2 (hNum hφ₂ hr₂)
  refine ⟨hSecond, ?_⟩
  rw [h₃]
  apply (abs_sub _ _).trans
  refine add_le_add (hquot 3 (hNum hφ₃ hr₃)) (hquot 2 ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hr₂ (by norm_num))
    hSecond (abs_nonneg _) (mul_nonneg (by norm_num) hM)

/-- RIIE1-E (E4), fixed-cone order zero. The outgoing first-order
row and the value at the matching end bound the scalar on the full
closed cone interval. The factor on the right depends on the fixed
incoming scale and lower radius coefficient. -/
theorem firstStrip_fixedConeScalarValue {a b U κ C B α m : ℝ} {r φ : ℝ → ℝ}
    (hab : a ≤ b) (hlength : b-a ≤ 1)
    (hU : 0 < U) (hU₁ : U ≤ 1) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hα : 0 ≤ α) (hm : 1 ≤ m)
    (hφ : DifferentiableOn ℝ φ (Icc a b)) (hTrace : |φ a| ≤ B)
    (hRows : ∀ v ∈ Icc a b, |v| ≤ 1 ∧ κ*U ≤ r v ∧
      |Real.sqrt (r v) * derivWithin φ (Icc a b) v| ≤ C*(U^(α+3/2)+|v|^(m-1))) :
    ∀ v ∈ Icc a b, |φ v| ≤ B + 2*C/Real.sqrt (κ*U) := by
  have hκU : 0 < κ*U := mul_pos hκ hU
  have hK : 0 ≤ 2*C/Real.sqrt (κ*U) := by positivity
  have hBound (v : ℝ) (hv : v ∈ Icc a b) :
      ‖derivWithin φ (Icc a b) v‖ ≤ 2*C/Real.sqrt (κ*U) := by
    obtain ⟨hv₁,hr,hjet⟩ := hRows v hv
    have hsqrt : Real.sqrt (κ*U) ≤ Real.sqrt (r v) := Real.sqrt_le_sqrt hr
    have hU' : U^(α+3/2) ≤ 1 := Real.rpow_le_one hU.le hU₁ (by linarith)
    have hv' : |v|^(m-1) ≤ 1 := Real.rpow_le_one (abs_nonneg v) hv₁ (by linarith)
    rw [Real.norm_eq_abs]
    apply (le_div_iff₀ (Real.sqrt_pos.2 hκU)).mpr
    calc
      _ ≤ |derivWithin φ (Icc a b) v| * Real.sqrt (r v) :=
        mul_le_mul_of_nonneg_left hsqrt (abs_nonneg _)
      _ = |Real.sqrt (r v) * derivWithin φ (Icc a b) v| := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
      _ ≤ _ := hjet.trans (by linarith [mul_le_mul_of_nonneg_left (add_le_add hU' hv') hC])
  intro v hv
  have hDiff := (convex_Icc a b).norm_image_sub_le_of_norm_derivWithin_le
    hφ hBound (left_mem_Icc.mpr hab) hv
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hv.1)] at hDiff
  have hDiff' : |φ v - φ a| ≤ 2*C/Real.sqrt (κ*U) :=
    hDiff.trans (by simpa using
      (mul_le_mul_of_nonneg_left ((sub_le_sub_right hv.2 a).trans hlength) hK))
  calc
    |φ v| = |φ a + (φ v-φ a)| := by rw [add_sub_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hTrace hDiff')

/-- RR-64-A (A1), at the incoming endpoint of the matching curve.
The scalar trace is bounded at fixed incoming time with a constant
uniform in the perturbed parameter and matching-curve label. -/
theorem firstStrip_fixedConeMatchingValue {U y c C e F : ℝ}
    (hU : 0 < U) (hU₁ : U ≤ 1) (hy₁ : y ≤ 1)
    (hc : |c| ≤ 1) (hC : 0 ≤ C) (he : 0 ≤ e)
    (hTrace : |F - (-c*Real.log U - 2*c*Real.log ((1+Real.sqrt y)/2))| ≤ C*U^e) :
    |F| ≤ |Real.log U| + 2*Real.log 2 + C := by
  let q := (1+Real.sqrt y)/2
  have hq₁ : (1:ℝ)/2 ≤ q := by dsimp [q]; linarith [Real.sqrt_nonneg y]
  have hq₂ : q ≤ 1 := by
    have hsqrt : Real.sqrt y ≤ 1 := by simpa using Real.sqrt_le_sqrt hy₁
    dsimp [q]
    linarith
  have hq : 0 < q := (by norm_num : (0:ℝ) < 1/2).trans_le hq₁
  have hlog : |Real.log q| ≤ Real.log 2 := by
    rw [abs_of_nonpos (Real.log_nonpos hq.le hq₂)]
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 1/2) hq₁
    rw [one_div, Real.log_inv] at h
    linarith
  have hC' : C * U^e ≤ C := by
    simpa using mul_le_mul_of_nonneg_left (Real.rpow_le_one hU.le hU₁ he) hC
  let A := -c*Real.log U - 2*c*Real.log q
  have hA : |A| ≤ |Real.log U| + 2*Real.log 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    refine add_le_add ?_ ?_
    · simpa using mul_le_mul_of_nonneg_right hc (abs_nonneg (Real.log U))
    · exact mul_le_mul (by simpa using mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2))
        hlog (abs_nonneg _) (by norm_num)
  calc
    |F| = |A + (F - A)| := by rw [add_sub_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hA (hTrace.trans hC'))

end CriticalCollapse.EpsChainB
