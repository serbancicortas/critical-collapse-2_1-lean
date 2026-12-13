module

public import CriticalCollapse.Proofs.O2Chain.SaturatedSuppression
public import CriticalCollapse.Proofs.O2Chain.GeometricWeights
public import CriticalCollapse.Proofs.O2Chain.ConvexMix
public import CriticalCollapse.Proofs.O2Chain.WeakBounds

@[expose] public section

namespace CriticalCollapse.Cond.O2A3

open Set MeasureTheory O2Chain

noncomputable def ell (x : ℝ) : ℝ := 1 + Real.log (1 / x)

theorem ell_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : ell y ≤ ell x := by
  unfold ell
  exact add_le_add_right (Real.log_le_log (one_div_pos.mpr (hx.trans_le hxy))
    (one_div_le_one_div_of_le hx hxy)) _

theorem one_le_ell {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) : 1 ≤ ell x := by
  simpa [ell] using ell_antitone hx hx1

theorem integralFactor {a x q m M D ε S : ℝ} {w f : ℝ → ℝ}
    (ha : 0 < a) (hax : a ≤ x) (hx1 : x ≤ 1) (hq : 0 ≤ q)
    (hm : 0 < m) (hM : 0 ≤ M) (hD : 0 ≤ D) (hε : 0 ≤ ε) (hS : 0 ≤ S)
    (hw : ContinuousOn w (Icc a x)) (hf : ContinuousOn f (Icc a x))
    (hlo : ∀ s ∈ Icc a x, m * s ^ (1 + q) ≤ w s)
    (hhi : ∀ s ∈ Icc a x, w s ≤ M * s ^ (1 + q))
    (hfbound : ∀ s ∈ Icc a x, |f s| ≤ D * ε * ell s)
    (hcutoff : D * ε * ell a ≤ S) :
    let W := ∫ s in a..x, w s
    let We := ∫ s in a..x, w s * Real.exp (f s)
    0 ≤ W ∧ W ≤ M * x ^ (q + 2) ∧
      ∃ g, We = W * Real.exp g ∧ |g| ≤ S ∧
        |g| ≤ (Real.exp (2 * S) * D * (1 + M / m / (1 + q + 1))) * ε * ell x := by
  dsimp only
  have hx := ha.trans_le hax
  have hp : 0 ≤ 1 + q := by linarith
  have hw0 (s : ℝ) (hs : s ∈ Icc a x) : 0 ≤ w s :=
    (mul_nonneg hm.le (Real.rpow_nonneg (ha.trans_le hs.1).le _)).trans (hlo s hs)
  have hi := hw.intervalIntegrable_of_Icc (μ := volume) hax
  have hie := (hw.mul (Real.continuous_exp.comp_continuousOn hf)).intervalIntegrable_of_Icc
    (μ := volume) hax
  refine ⟨intervalIntegral.integral_nonneg hax hw0, ?_, ?_⟩
  · calc
      _ ≤ ∫ s in a..x, M * x ^ (1 + q) :=
        intervalIntegral.integral_mono_on hax hi intervalIntegrable_const
          (fun s hs => (hhi s hs).trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ha.trans_le hs.1).le hs.2 hp) hM))
      _ ≤ x * (M * x ^ (1 + q)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = M * x ^ (q + 2) := by
        rw [show q + 2 = (1 + q) + 1 by ring,
          Real.rpow_add hx (1 + q) 1, Real.rpow_one]
        ring
  obtain rfl | hax := hax.eq_or_lt
  · exact ⟨0, by simp, by simpa using hS, by
      rw [abs_zero]
      exact mul_nonneg (mul_nonneg (by positivity) hε) (zero_le_one.trans (one_le_ell ha hx1))⟩
  · let W := ∫ s in a..x, w s
    let We := ∫ s in a..x, w s * Real.exp (f s)
    have hW := (o2M2_logConcentration ha hax (by linarith : -1 < 1 + q)
      hm hM hw hlo hhi).1
    have hfs (s : ℝ) (hs : s ∈ Icc a x) : |f s| ≤ S :=
      (hfbound s hs).trans ((mul_le_mul_of_nonneg_left (ell_antitone ha hs.1)
        (mul_nonneg hD hε)).trans hcutoff)
    have hlow : Real.exp (-S) * W ≤ We := by
      dsimp [W, We]
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hax.le (hi.const_mul _) hie
      intro s hs
      rw [mul_comm (Real.exp (-S))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp (hfs s hs)).1) (hw0 s hs)
    have hhigh : We ≤ Real.exp S * W := by
      dsimp [W, We]
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hax.le hie (hi.const_mul _)
      intro s hs
      rw [mul_comm (Real.exp S)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp (hfs s hs)).2) (hw0 s hs)
    have hratio : 0 < We / W := (Real.exp_pos (-S)).trans_le ((le_div_iff₀ hW).mpr hlow)
    let g := Real.log (We / W)
    refine ⟨g, ?_, ?_, ?_⟩
    · change We = W * Real.exp (Real.log (We / W))
      rw [Real.exp_log hratio]
      calc
        _ = We * W / W := (mul_div_cancel_right₀ We hW.ne').symm
        _ = _ := by ring
    · apply abs_le.mpr
      dsimp [g]
      constructor
      · simpa using Real.log_le_log (Real.exp_pos (-S)) ((le_div_iff₀ hW).mpr hlow)
      · simpa using Real.log_le_log hratio ((div_le_iff₀ hW).mpr hhigh)
    · convert o2M2_concentratedLogAverage ha hax hx1 (by linarith : -1 < 1 + q)
        hm hM hD hε hS hw hf hlo hhi hfbound hcutoff using 1
      unfold ell
      ring

theorem boundaryLogWeight {x y q : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1)
    (hq : 0 < q) (hq1 : q ≤ 1) :
    min 1 (y ^ q / x ^ (q + 2)) * ell y ≤ (1 + 3 / q) * ell x := by
  let w := min 1 (y ^ q / x ^ (q + 2))
  have hw : w ≤ 1 := min_le_left _ _
  have h := o2M2_minLogWeight (x ^ (q + 2)) (y ^ q)
    (Real.rpow_pos_of_pos hx _) (Real.rpow_le_one hx.le hx1 (by linarith))
    (Real.rpow_pos_of_pos hy _) (Real.rpow_le_one hy.le hy1 hq.le)
  simp only [one_div, Real.log_inv, Real.log_rpow hx, Real.log_rpow hy] at h
  change w * (-(q * Real.log y)) ≤ -( (q + 2) * Real.log x) + 1 at h
  have hl := Real.log_nonpos hx.le hx1
  have h' : w * (-Real.log y) ≤ (3 / q) * ell x := by
    have hh : (w * (-Real.log y)) * q ≤ 3 * ell x := by
      dsimp [ell]
      simp only [one_div, Real.log_inv]
      nlinarith only [h, hl, mul_nonneg (sub_nonneg.mpr hq1) (neg_nonneg.mpr hl)]
    calc
      _ ≤ (3 * ell x) / q := (le_div_iff₀ hq).mpr hh
      _ = _ := by ring
  simp only [ell, one_div, Real.log_inv] at h' ⊢
  change w * (1 + -Real.log y) ≤ _
  nlinarith only [h', hw, hl]

theorem ell_le_power {x η : ℝ} (hx : 0 < x) (hη : 0 < η) (hη1 : η ≤ 1) :
    ell x ≤ η⁻¹ * x ^ (-η) := by
  simpa [ell, one_div] using o2C2w_logLoss x η hx hη hη1

theorem ell_ratio {x y K : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hyx : y ≤ x) (hK : 0 < K) (hgeom : y / x ≤ K * x) :
    ell y ≤ (2 + |Real.log K|) * ell (y / x) := by
  have hratio := div_pos hy hx
  have hlog := Real.log_le_log hratio hgeom
  rw [Real.log_mul hK.ne' hx.ne'] at hlog
  have heq : Real.log y = Real.log (y / x) + Real.log x := by
    rw [Real.log_div hy.ne' hx.ne']
    ring
  have hn := Real.log_nonpos hratio.le ((div_le_one hx).mpr hyx)
  simp only [ell, one_div, Real.log_inv]
  rw [heq]
  nlinarith only [hlog, hn, le_abs_self (Real.log K),
    mul_nonneg (abs_nonneg (Real.log K)) (neg_nonneg.mpr hn)]

theorem compareSums {x y q η ε K A B f g S C_A C_B D_A D_B C_w : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (hyx : y ≤ x)
    (hq : 0 < q) (hq1 : q ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1)
    (hε : 0 ≤ ε) (hK : 0 < K) (hgeom : y / x ≤ K * x)
    (hA : 0 < A) (hB : 0 ≤ B) (hS : 0 ≤ S)
    (hCA : 0 ≤ C_A) (hCB : 0 ≤ C_B) (hDA : 0 ≤ D_A) (hDB : 0 ≤ D_B) (hCw : 0 ≤ C_w)
    (hAs : A ≤ C_A * (y / x) ^ q) (hBs : B ≤ C_B * x ^ (2 : ℝ))
    (hfS : |f| ≤ S) (hgS : |g| ≤ S)
    (hf : |f| ≤ D_A * ε * ell y) (hg : |g| ≤ D_B * ε * ell x)
    (hw : A / (A + B) ≤ C_w * min 1 (y ^ q / x ^ (q + 2))) :
    |(A * Real.exp f + B * Real.exp g) - (A + B)| ≤
      (Real.exp S * (C_A * D_A * (2 + |Real.log K|) + C_B * D_B) / η) * ε *
        ((y / x) ^ (q - η) + x ^ (2 - η)) ∧
    |Real.log ((A * Real.exp f + B * Real.exp g) / (A + B))| ≤
      (Real.exp (2 * S) * (C_w * D_A * (1 + 3 / q) + D_B)) * ε * ell x := by
  have ht := div_pos hy hx
  have ht1 := (div_le_one hx).mpr hyx
  have heX := zero_le_one.trans (one_le_ell hx hx1)
  have heY := zero_le_one.trans (one_le_ell hy (hyx.trans hx1))
  have hAB := add_pos_of_pos_of_nonneg hA hB
  constructor
  · have h1 : |A * (Real.exp f - 1)| ≤
        (Real.exp S * (C_A * D_A * (2 + |Real.log K|)) / η) * ε * (y / x) ^ (q - η) := by
      rw [abs_mul, abs_of_pos hA]
      calc
        _ ≤ A * (Real.exp S * |f|) := by gcongr; exact o2M2_expDifference f S hS hfS
        _ ≤ (C_A * (y / x) ^ q) * (Real.exp S * (D_A * ε * ell y)) := by gcongr
        _ ≤ (C_A * (y / x) ^ q) *
            (Real.exp S * (D_A * ε * ((2 + |Real.log K|) * (η⁻¹ * (y / x) ^ (-η))))) := by
          gcongr
          exact (ell_ratio hx hy hyx hK hgeom).trans (by gcongr; exact ell_le_power ht hη hη1)
        _ = _ := by rw [sub_eq_add_neg, Real.rpow_add ht]; ring
    have h2 : |B * (Real.exp g - 1)| ≤
        (Real.exp S * (C_B * D_B) / η) * ε * x ^ (2 - η) := by
      rw [abs_mul, abs_of_nonneg hB]
      calc
        _ ≤ B * (Real.exp S * |g|) := by gcongr; exact o2M2_expDifference g S hS hgS
        _ ≤ (C_B * x ^ (2 : ℝ)) * (Real.exp S * (D_B * ε * ell x)) := by gcongr
        _ ≤ (C_B * x ^ (2 : ℝ)) * (Real.exp S * (D_B * ε * (η⁻¹ * x ^ (-η)))) := by
          gcongr
          exact ell_le_power hx hη hη1
        _ = _ := by rw [sub_eq_add_neg, Real.rpow_add hx]; ring
    rw [show A * Real.exp f + B * Real.exp g - (A + B) =
      A * (Real.exp f - 1) + B * (Real.exp g - 1) by ring]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    have ha0 : 0 ≤ (Real.exp S * (C_A * D_A * (2 + |Real.log K|)) / η) *
        ε * x ^ (2 - η) := by positivity
    have hb0 : 0 ≤ (Real.exp S * (C_B * D_B) / η) * ε * (y / x) ^ (q - η) := by positivity
    calc
      _ ≤ (Real.exp S * (C_A * D_A * (2 + |Real.log K|)) / η) * ε * (y / x) ^ (q - η) +
          (Real.exp S * (C_B * D_B) / η) * ε * x ^ (2 - η) + _ :=
        le_add_of_nonneg_right (add_nonneg ha0 hb0)
      _ = _ := by ring
  · have hwpos : 0 ≤ A / (A + B) := by positivity
    have hwB : B / (A + B) ≤ 1 := (div_le_one hAB).mpr (by linarith)
    have hAf : A / (A + B) * |f| ≤ (C_w * D_A * (1 + 3 / q)) * ε * ell x := by
      calc
        _ ≤ (C_w * min 1 (y ^ q / x ^ (q + 2))) * (D_A * ε * ell y) := by gcongr
        _ = C_w * D_A * ε * (min 1 (y ^ q / x ^ (q + 2)) * ell y) := by ring
        _ ≤ C_w * D_A * ε * ((1 + 3 / q) * ell x) := by
          exact mul_le_mul_of_nonneg_left (boundaryLogWeight hx hx1 hy (hyx.trans hx1) hq hq1)
            (by positivity)
        _ = _ := by ring
    have hBg : B / (A + B) * |g| ≤ D_B * ε * ell x := by
      calc
        _ ≤ 1 * (D_B * ε * ell x) := by gcongr
        _ = _ := one_mul _
    refine (o2A3_convexLogBound A B f g S hA.le hB hAB hS hfS hgS).trans ?_
    calc
      _ ≤ Real.exp (2 * S) * ((C_w * D_A * (1 + 3 / q)) * ε * ell x +
          D_B * ε * ell x) := by gcongr
      _ = _ := by ring

end CriticalCollapse.Cond.O2A3
