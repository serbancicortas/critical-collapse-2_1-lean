module

public import CriticalCollapse.Proofs.Mgv242.PsiReg

@[expose] public section
namespace CriticalCollapse.Mgv242
open Set Filter Topology Mgd230 MeasureTheory Mg155 Cont180

section
variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0) {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
  (hd : IsDevelopment k Λ R φd D Ω r φ)
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
  {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {u₁ : ℝ} (h1a : u₁ < a)
include hΛ hρ₀ hm hd hDp hv ha2 hu h1a

/-- Quartic boundary term at one slice (MASS-GAP L411, Step 6): with `R = r(t,a)`,
`ψ⁴(s,R) = (∫₀^R 2ψ∂_rψ)² ≤ (4/δ)∫₀^R r²(∂_rψ)²` (Cauchy–Schwarz and MG-H1-ENERGY), whence
`|Λ|γψ⁴/(4R) ≤ (2|Λ|/δ²)∫₀^R r(∂_rψ)²` and `≤ (2|Λ|r_*²/δ²)∫₀^R (∂_rψ)²/r`. -/
lemma quartic_boundary_slice {t : ℝ} (ht : t ∈ Icc u₀ u₁) :
    |Λ| * bondiGam D Ω r a (uB D r t, r (t,a)) *
        bondiPsi D r φ a (uB D r t, r (t,a)) ^ 4 / (4 * r (t,a)) ≤
      2 * |Λ| / (1 - Elem.dataMass Λ R φd ρ₀) ^ 2 *
        ∫ y in (0 : ℝ)..r (t,a), y * partialV (bondiImage D r a) (bondiPsi D r φ a)
          (uB D r t, y) ^ 2 ∧
    |Λ| * bondiGam D Ω r a (uB D r t, r (t,a)) *
        bondiPsi D r φ a (uB D r t, r (t,a)) ^ 4 / (4 * r (t,a)) ≤
      2 * |Λ| * r (u₀,a) ^ 2 / (1 - Elem.dataMass Λ R φd ρ₀) ^ 2 *
        ∫ y in (0 : ℝ)..r (t,a), partialV (bondiImage D r a) (bondiPsi D r φ a)
          (uB D r t, y) ^ 2 / y := by
  have ha : 0 < a := hu.1.trans_lt hu.2
  have htI : t ∈ Ico u₀ a := ⟨ht.1, ht.2.trans_lt h1a⟩
  set δ := 1 - Elem.dataMass Λ R φd ρ₀ with hδdef
  have hδ : 0 < δ := (Mg155.mgReg_regularRegion hΛ hd hρ₀ hm).1
  set ρ := r (t,a) with hρdef
  have hρ0 : 0 < ρ := by
    have hz : r (t,t) = 0 :=
      (hd.2.2.2.2.2.2.1 _ (hDp (mem_deltaP_iff.mpr
        ⟨hu.1.trans ht.1, le_rfl, htI.2.le, htI.2⟩))).2.mpr rfl
    have := radius_slice_strictMono hd hDp hv (u := t) ⟨hu.1.trans ht.1, htI.2⟩
    have h2 := this ⟨le_rfl, htI.2.le⟩ ⟨htI.2.le, le_rfl⟩ htI.2
    simp only at h2
    rw [hz] at h2
    exact h2
  have hρle : ρ ≤ r (u₀,a) :=
    radius_decreasing hd hΛ hDp hv hu hρ₀ hm ha2 htI htI.2.le le_rfl
  set s := uB D r t with hs
  have hsec : ∀ y ∈ Icc 0 ρ, (s, y) ∈ bondiImage D r a := by
    intro y hy
    obtain ⟨v, -, hp, he⟩ := section_mem hΛ hd hDp hv hu htI hy
    exact ⟨(t,v), hp, he⟩
  set ψ : ℝ → ℝ := fun y => bondiPsi D r φ a (s, y) with hψ
  set ψ' : ℝ → ℝ := fun y => partialV (bondiImage D r a) (bondiPsi D r φ a) (s, y) with hψ'
  set X : ℝ → ℝ := fun y => bondiX D r φ a (s, y) with hX
  have hψc : ContinuousOn ψ (Icc 0 ρ) := fun y hy =>
    ((bondiPsi_differentiableWithinAt hΛ hd ha hDp hv (hsec y hy)).continuousWithinAt).comp
      ((continuous_const.prodMk continuous_id).continuousWithinAt) (fun y' hy' => hsec y' hy')
  have hψ'c : ContinuousOn ψ' (Icc 0 ρ) :=
    (bondiPsi_partialV_continuousOn hΛ hd ha hDp hv).comp
      (continuousOn_const.prodMk continuousOn_id) (fun y hy => hsec y hy)
  have hψd : ∀ y ∈ Icc 0 ρ, HasDerivWithinAt ψ (ψ' y) (Icc 0 ρ) y := fun y hy =>
    MassGap194.line_deriv (bondiPsi_differentiableWithinAt hΛ hd ha hDp hv (hsec y hy))
      (fun y' hy' => hsec y' hy')
  have hψ0 : ψ 0 = 0 := by simp [hψ, bondiPsi]
  have hXc : ContinuousOn X (Icc 0 ρ) := fun y hy =>
    ((bondiX_differentiableWithinAt hΛ hd ha hDp hv (hsec y hy)).continuousWithinAt).comp
      ((continuous_const.prodMk continuous_id).continuousWithinAt) (fun y' hy' => hsec y' hy')
  have hψsq : ∀ y ∈ Icc 0 ρ, ψ y ^ 2 = y ^ 3 * X y ^ 2 := fun y hy =>
    bondiPsi_sq (D := D) (r := r) (φ := φ) (a := a) (q := (s, y)) hy.1
  -- Step 1: fundamental theorem of calculus
  have hFTC : ψ ρ ^ 2 = ∫ y in (0 : ℝ)..ρ, 2 * ψ y * ψ' y := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun y => ψ y ^ 2)
      (f' := fun y => 2 * ψ y * ψ' y) hρ0.le (hψc.pow 2)
      (fun y hy => by
        have hd1 := (hψd y (Ioo_subset_Icc_self hy)).hasDerivAt
          (Icc_mem_nhds hy.1 hy.2)
        have h := (hasDerivAt_pow 2 (ψ y)).comp y hd1
        exact h.congr_deriv (by simp))
      (by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hρ0.le]
        exact (continuousOn_const.mul hψc).mul hψ'c)
    rw [this, hψ0]; ring
  -- Step 2: Cauchy-Schwarz
  have hcsA : IntervalIntegrable (fun y => y * X y ^ 2) volume 0 ρ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hρ0.le]
    exact continuousOn_id.mul (hXc.pow 2)
  have hcsB : IntervalIntegrable (fun y => y ^ 2 * ψ' y ^ 2) volume 0 ρ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hρ0.le]
    exact (continuousOn_id.pow 2).mul (hψ'c.pow 2)
  have hcsC : IntervalIntegrable (fun y => ψ y * ψ' y) volume 0 ρ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hρ0.le]
    exact hψc.mul hψ'c
  have hpos : ∀ l : ℝ, ∀ y ∈ Icc 0 ρ,
      0 ≤ l ^ 2 * (y * X y ^ 2) - 2 * l * (ψ y * ψ' y) + y ^ 2 * ψ' y ^ 2 := by
    intro l y hy
    rcases hy.1.eq_or_lt with rfl | hy0
    · simp [hψ0]
    · have h3 := hψsq y hy
      have hy2 : 0 < y ^ 2 := by positivity
      have key : 0 ≤ y ^ 2 * (l ^ 2 * (y * X y ^ 2) - 2 * l * (ψ y * ψ' y) + y ^ 2 * ψ' y ^ 2) := by
        have : y ^ 2 * (l ^ 2 * (y * X y ^ 2) - 2 * l * (ψ y * ψ' y) + y ^ 2 * ψ' y ^ 2) =
            (l * ψ y - y ^ 2 * ψ' y) ^ 2 := by
          have e : y ^ 2 * (y * X y ^ 2) = ψ y ^ 2 := by rw [h3]; ring
          calc _ = l ^ 2 * (y ^ 2 * (y * X y ^ 2)) - 2 * l * y ^ 2 * (ψ y * ψ' y) +
                y ^ 4 * ψ' y ^ 2 := by ring
            _ = (l * ψ y - y ^ 2 * ψ' y) ^ 2 := by rw [e]; ring
        rw [this]; exact sq_nonneg _
      exact (mul_nonneg_iff_of_pos_left hy2).1 key
  have hdisc : (∫ y in (0 : ℝ)..ρ, 2 * ψ y * ψ' y) ^ 2 ≤
      4 * (∫ y in (0 : ℝ)..ρ, y * X y ^ 2) * ∫ y in (0 : ℝ)..ρ, y ^ 2 * ψ' y ^ 2 := by
    have hne : ∀ l : ℝ, 0 ≤ (∫ y in (0 : ℝ)..ρ, y * X y ^ 2) * (l * l) +
        (-2 * ∫ y in (0 : ℝ)..ρ, ψ y * ψ' y) * l + ∫ y in (0 : ℝ)..ρ, y ^ 2 * ψ' y ^ 2 := by
      intro l
      have h1 : 0 ≤ ∫ y in (0 : ℝ)..ρ, (l ^ 2 * (y * X y ^ 2) - 2 * l * (ψ y * ψ' y) +
          y ^ 2 * ψ' y ^ 2) :=
        intervalIntegral.integral_nonneg hρ0.le (fun y hy => hpos l y hy)
      have h2 : ∫ y in (0 : ℝ)..ρ, (l ^ 2 * (y * X y ^ 2) - 2 * l * (ψ y * ψ' y) +
          y ^ 2 * ψ' y ^ 2) =
          l ^ 2 * (∫ y in (0 : ℝ)..ρ, y * X y ^ 2) - 2 * l * (∫ y in (0 : ℝ)..ρ, ψ y * ψ' y) +
            ∫ y in (0 : ℝ)..ρ, y ^ 2 * ψ' y ^ 2 := by
        rw [intervalIntegral.integral_add ((hcsA.const_mul _).sub (hcsC.const_mul _)) hcsB,
          intervalIntegral.integral_sub (hcsA.const_mul _) (hcsC.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [h2] at h1
      linarith
    have := discrim_le_zero hne
    unfold discrim at this
    have e : ∫ y in (0 : ℝ)..ρ, 2 * ψ y * ψ' y = 2 * ∫ y in (0 : ℝ)..ρ, ψ y * ψ' y := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun y _ => ?_)
      ring
    rw [e]
    nlinarith
  -- Step 3: the energy bound
  have hE := mgH1Energy_noC3 hΛ hρ₀ hm hd ha hDp hv (t,a) (mem_deltaP_iff.mpr
    ⟨hu.1.trans ht.1, htI.2.le, le_rfl, htI.2⟩) (by simpa using ha2)
  simp only at hE
  have hE1 : ∫ y in (0 : ℝ)..ρ, y * X y ^ 2 ≤ 1 / δ := hE.1.trans hE.2
  have hB0 : 0 ≤ ∫ y in (0 : ℝ)..ρ, y ^ 2 * ψ' y ^ 2 :=
    intervalIntegral.integral_nonneg hρ0.le (fun y _ => by positivity)
  have hψ4 : ψ ρ ^ 4 ≤ 4 / δ * ∫ y in (0 : ℝ)..ρ, y ^ 2 * ψ' y ^ 2 := by
    have h4 : ψ ρ ^ 4 = (ψ ρ ^ 2) ^ 2 := by ring
    rw [h4, hFTC]
    refine hdisc.trans ?_
    calc 4 * (∫ y in (0 : ℝ)..ρ, y * X y ^ 2) * ∫ y in (0 : ℝ)..ρ, y ^ 2 * ψ' y ^ 2
        ≤ 4 * (1 / δ) * ∫ y in (0 : ℝ)..ρ, y ^ 2 * ψ' y ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ hB0
          linarith
      _ = 4 / δ * ∫ y in (0 : ℝ)..ρ, y ^ 2 * ψ' y ^ 2 := by ring
  -- Step 4: geometric factor
  have hg := mgGeom_noC3 hΛ hρ₀ hm hd ha hDp hv (t, a)
    (mem_deltaP_iff.mpr ⟨hu.1.trans ht.1, htI.2.le, le_rfl, htI.2⟩) (by simpa using ha2)
  have hq' : chartMap (uB D r) r (t,a) = (s, ρ) := rfl
  rw [hq'] at hg
  have hγ : bondiGam D Ω r a (s, ρ) ≤ 2 / δ := hg.2.2.1.2
  have hγ0 : 0 ≤ bondiGam D Ω r a (s, ρ) := by linarith [hg.2.2.1.1]
  have hΛa := abs_nonneg Λ
  have hmain : |Λ| * bondiGam D Ω r a (s, ρ) * ψ ρ ^ 4 / (4 * ρ) ≤
      2 * |Λ| / δ ^ 2 * ∫ y in (0 : ℝ)..ρ, y * ψ' y ^ 2 := by
    have hyR : ∫ y in (0 : ℝ)..ρ, y ^ 2 * ψ' y ^ 2 ≤ ρ * ∫ y in (0 : ℝ)..ρ, y * ψ' y ^ 2 := by
      have hi : IntervalIntegrable (fun y => y * ψ' y ^ 2) volume 0 ρ := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hρ0.le]
        exact continuousOn_id.mul (hψ'c.pow 2)
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hρ0.le hcsB (hi.const_mul ρ) (fun y hy => by
        have : y ^ 2 ≤ ρ * y := by nlinarith [hy.1, hy.2]
        nlinarith [sq_nonneg (ψ' y), mul_le_mul_of_nonneg_right this (sq_nonneg (ψ' y))])
    have hI0 : 0 ≤ ∫ y in (0 : ℝ)..ρ, y * ψ' y ^ 2 :=
      intervalIntegral.integral_nonneg hρ0.le (fun y hy => by have := hy.1; positivity)
    calc |Λ| * bondiGam D Ω r a (s, ρ) * ψ ρ ^ 4 / (4 * ρ)
        ≤ |Λ| * (2 / δ) * (4 / δ * ∫ y in (0 : ℝ)..ρ, y ^ 2 * ψ' y ^ 2) / (4 * ρ) := by
          gcongr
      _ ≤ |Λ| * (2 / δ) * (4 / δ * (ρ * ∫ y in (0 : ℝ)..ρ, y * ψ' y ^ 2)) / (4 * ρ) := by
          gcongr
      _ = 2 * |Λ| / δ ^ 2 * ∫ y in (0 : ℝ)..ρ, y * ψ' y ^ 2 := by
          field_simp
  refine ⟨hmain, ?_⟩
  -- Step 5: pass to `(∂_rψ)²/r`
  have hX'c : ContinuousOn (fun y => partialV (bondiImage D r a) (bondiX D r φ a) (s, y))
      (Icc 0 ρ) :=
    (bondiX_partialV_continuousOn (φ := φ) hΛ hd ha hDp hv).comp
      (continuousOn_const.prodMk continuousOn_id) (fun y hy => hsec y hy)
  set g : ℝ → ℝ := fun y => (3 / 2 * X y + y * partialV (bondiImage D r a)
      (bondiX D r φ a) (s, y)) ^ 2 with hg_def
  have hgc : IntervalIntegrable g volume 0 ρ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hρ0.le]
    exact ((continuousOn_const.mul hXc).add (continuousOn_id.mul hX'c)).pow 2
  have hgy : ∀ y ∈ Ioc 0 ρ, ψ' y ^ 2 / y = g y := by
    intro y hy
    have hy0 : 0 < y := hy.1
    have hψ'eq := bondiPsi_partialV_eq (φ := φ) hΛ hd ha hDp hv (hsec y ⟨hy0.le, hy.2⟩)
    simp only [hψ', hg_def, hX]
    rw [hψ'eq]
    have h32 : y ^ (3 / 2 : ℝ) = y * y ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_one_add' hy0.le (by norm_num)]; norm_num
    have hsq : (y ^ (1 / 2 : ℝ)) ^ 2 = y := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
    show (3 / 2 * (s, y).2 ^ (1 / 2 : ℝ) * bondiX D r φ a (s, y) + (s, y).2 ^ (3 / 2 : ℝ) *
      partialV (bondiImage D r a) (bondiX D r φ a) (s, y)) ^ 2 / y = _
    simp only [h32]
    have : (3 / 2 * y ^ (1 / 2 : ℝ) * bondiX D r φ a (s, y) + y * y ^ (1 / 2 : ℝ) *
        partialV (bondiImage D r a) (bondiX D r φ a) (s, y)) ^ 2 =
        (y ^ (1 / 2 : ℝ)) ^ 2 * (3 / 2 * bondiX D r φ a (s, y) + y *
          partialV (bondiImage D r a) (bondiX D r φ a) (s, y)) ^ 2 := by ring
    rw [this, hsq]
    field_simp
  have hi2 : IntervalIntegrable (fun y => ψ' y ^ 2 / y) volume 0 ρ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hρ0.le]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hρ0.le).1 hgc).congr_fun
      (fun y hy => (hgy y hy).symm) measurableSet_Ioc
  have hi1 : IntervalIntegrable (fun y => y * ψ' y ^ 2) volume 0 ρ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hρ0.le]
    exact continuousOn_id.mul (hψ'c.pow 2)
  have hcmp : ∫ y in (0 : ℝ)..ρ, y * ψ' y ^ 2 ≤
      r (u₀,a) ^ 2 * ∫ y in (0 : ℝ)..ρ, ψ' y ^ 2 / y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hρ0.le hi1 (hi2.const_mul _) (fun y hy => ?_)
    rcases hy.1.eq_or_lt with rfl | hy0
    · simp
    · have hyr : y ≤ r (u₀,a) := hy.2.trans hρle
      have e : y * ψ' y ^ 2 = y ^ 2 * (ψ' y ^ 2 / y) := by field_simp
      rw [e]
      have : 0 ≤ ψ' y ^ 2 / y := by positivity
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy0.le hyr 2) this
  refine hmain.trans ?_
  have hc0 : 0 ≤ 2 * |Λ| / δ ^ 2 := by positivity
  calc 2 * |Λ| / δ ^ 2 * ∫ y in (0 : ℝ)..ρ, y * ψ' y ^ 2
      ≤ 2 * |Λ| / δ ^ 2 * (r (u₀,a) ^ 2 * ∫ y in (0 : ℝ)..ρ, ψ' y ^ 2 / y) :=
        mul_le_mul_of_nonneg_left hcmp hc0
    _ = 2 * |Λ| * r (u₀,a) ^ 2 / δ ^ 2 * ∫ y in (0 : ℝ)..ρ, ψ' y ^ 2 / y := by ring


end
end CriticalCollapse.Mgv242
