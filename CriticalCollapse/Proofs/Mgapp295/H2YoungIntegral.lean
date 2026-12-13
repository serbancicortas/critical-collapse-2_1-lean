module

public import CriticalCollapse.Proofs.Mgapp295.H2YoungPointwise

@[expose] public section
namespace CriticalCollapse.Mgapp295
open Set MeasureTheory Mg155 Cont180 Mgv242 Mgh2292 Mgi284

/-- Graph node `MG-H2#h2bc`: on a full source
radial slice, the second-radial-derivative energy is at most 9(1+epsilon) times the
w derivative energy plus the explicit geometric error. Hardy and MG-H1-ENERGY
are discharged in the actual Bondi model. -/
theorem mgH2_h2c_slice_young {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ t ε : ℝ} (hε : 0 < ε)
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (ha : 0 < a) (ha2 : a ≤ 2 * ρ₀)
    (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p)
    (ht : t ∈ Ico 0 a) :
    let U := bondiImage D r a
    let X := bondiX D r φ a
    let w := bondiW D r φ a
    let δ := 1 - Elem.dataMass Λ R φd ρ₀
    let s := uB D r t
    (∫ y in (0 : ℝ)..r (t,a), y * partialV U X (s,y) ^ 2) ≤
      (9 * (1 + ε)) * (∫ y in (0 : ℝ)..r (t,a), y * partialV U w (s,y) ^ 2) +
        (1 + 1 / ε) * (2 * |Λ| / δ) ^ 2 * r (t,a) ^ 2 / δ := by
  dsimp only
  let U := bondiImage D r a
  let X := bondiX D r φ a
  let w := bondiW D r φ a
  let gb := bondiGamBar D r a
  let δ := 1 - Elem.dataMass Λ R φd ρ₀
  let s := uB D r t
  let b := r (t,a)
  let K := 2 * |Λ| / δ
  let P := fun y => y * partialV U X (s,y) ^ 2
  let E := fun y => y * partialV U w (s,y) ^ 2
  let H := fun y => (w (s,y) - gb (s,y) * X (s,y)) ^ 2 / y
  let J := fun y => y ^ 3 * X (s,y) ^ 2
  have hb : 0 ≤ b := (hd.2.2.2.2.2.2.1 _ (hDp (mem_deltaP_iff.mpr ⟨ht.1,ht.2.le,le_rfl,ht.2⟩))).1
  have hsec : MapsTo (fun y : ℝ => (s,y)) (Icc 0 b) U := by
    intro y hy
    obtain ⟨v,_,hp,he⟩ := section_mem hΛ hd hDp hv ⟨le_rfl,ha⟩ ht hy
    exact ⟨(t,v),hp,he⟩
  have hjet := fullBondi_w_X_C1 hΛ hd ha hDp hv
  have hUD := bondiImage_uniqueDiffOn_full hΛ hd ha hDp hv
  have hXc := hjet.2.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hsec
  have hXrc := (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hjet.2) hUD).continuousOn.comp
    (continuousOn_const.prodMk continuousOn_id) hsec
  have hwrc := (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hjet.1) hUD).continuousOn.comp
    (continuousOn_const.prodMk continuousOn_id) hsec
  have hPi : IntervalIntegrable P volume 0 b := (continuousOn_id.mul (hXrc.pow 2)).intervalIntegrable_of_Icc hb
  have hEi : IntervalIntegrable E volume 0 b := (continuousOn_id.mul (hwrc.pow 2)).intervalIntegrable_of_Icc hb
  have hJi : IntervalIntegrable J volume 0 b := ((continuousOn_id.pow 3).mul (hXc.pow 2)).intervalIntegrable_of_Icc hb
  have hHardy := mgH2_hardy_slice hΛ hd ha hDp hv ht (show b ∈ Icc 0 (r (t,a)) from ⟨hb,le_rfl⟩)
  have hHi : IntervalIntegrable H volume 0 b := hHardy.1
  have hGi := (((hEi.const_mul 6).add (hHi.const_mul 3)).const_mul (1 + ε)).add (hJi.const_mul ((1 + 1 / ε) * K ^ 2))
  have hmono := intervalIntegral.integral_mono_on hb hPi hGi (fun y hy => ?_)
  swap
  · change P y ≤ (1 + ε) * (6 * E y + 3 * H y) + ((1 + 1 / ε) * K ^ 2) * J y
    rcases eq_or_lt_of_le hy.1 with hy0 | hy0
    · subst y; simp [P,E,H,J]
    · have hh := mgH2_secondDerivative_pointwise_young hε hΛ hd hρ₀ hm ha ha2 hDp hv (hsec hy) hy0
      convert hh using 1
      all_goals dsimp only [P,E,H,J,K,δ,s,w,X,gb,U]; ring
  change (∫ y in 0..b, P y) ≤ ∫ y in 0..b, (1 + ε) * (6 * E y + 3 * H y) + ((1 + 1 / ε) * K ^ 2) * J y at hmono
  rw [intervalIntegral.integral_add (((hEi.const_mul 6).add (hHi.const_mul 3)).const_mul _) (hJi.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hEi.const_mul _) (hHi.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have hXi : IntervalIntegrable (fun y => y * X (s,y) ^ 2) volume 0 b :=
    (continuousOn_id.mul (hXc.pow 2)).intervalIntegrable_of_Icc hb
  have hJbound := intervalIntegral.integral_mono_on hb hJi (hXi.const_mul (b ^ 2)) (fun y hy => ?_)
  swap
  · change y ^ 3 * X (s,y) ^ 2 ≤ b ^ 2 * (y * X (s,y) ^ 2)
    have hy2 : y ^ 2 ≤ b ^ 2 := by nlinarith [hy.1,hy.2]
    have hh := mul_le_mul_of_nonneg_right hy2 (mul_nonneg hy.1 (sq_nonneg (X (s,y))))
    nlinarith only [hh]
  rw [intervalIntegral.integral_const_mul] at hJbound
  have hMass := mgH1Energy_noC3 hΛ hρ₀ hm hd ha hDp hv (t,a)
    (mem_deltaP_iff.mpr ⟨ht.1,ht.2.le,le_rfl,ht.2⟩) ha2
  have hMass' : (∫ y in 0..b, y * X (s,y) ^ 2) ≤ 1 / δ := hMass.1.trans hMass.2
  have hJ : (∫ y in 0..b, J y) ≤ b ^ 2 / δ := by
    have hh := mul_le_mul_of_nonneg_left hMass' (sq_nonneg b)
    exact hJbound.trans (by simpa only [div_eq_mul_inv,mul_one,one_mul] using hh)
  have hH : (∫ y in 0..b, H y) ≤ ∫ y in 0..b, E y := hHardy.2
  have hJ' := mul_le_mul_of_nonneg_left hJ (show 0 ≤ (1 + 1 / ε) * K ^ 2 by positivity)
  change (∫ y in 0..b, P y) ≤ (9 * (1 + ε)) * (∫ y in 0..b, E y) + (1 + 1 / ε) * K ^ 2 * b ^ 2 / δ
  calc
    _ ≤ (1 + ε) * (6 * (∫ y in 0..b, E y) + 3 * (∫ y in 0..b, H y)) +
        (1 + 1 / ε) * K ^ 2 * (∫ y in 0..b, J y) := hmono
    _ ≤ (9 * (1 + ε)) * (∫ y in 0..b, E y) + (1 + 1 / ε) * K ^ 2 * (∫ y in 0..b, J y) := by
      have hh := mul_le_mul_of_nonneg_left hH (show 0 ≤ 3 * (1 + ε) by positivity)
      nlinarith only [hh]
    _ ≤ (9 * (1 + ε)) * (∫ y in 0..b, E y) + (1 + 1 / ε) * K ^ 2 * (b ^ 2 / δ) := add_le_add_right hJ' _
    _ = _ := by ring

end CriticalCollapse.Mgapp295
