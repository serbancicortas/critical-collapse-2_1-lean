module

public import CriticalCollapse.Proofs.Ab3H.Holder

@[expose] public section

namespace CriticalCollapse.Gt18L2

open Real Set MeasureTheory intervalIntegral YClass Abel Abel2 Centre C3Formula LegendreK Ab3H

/-- Graph node C3-AB3#lower-order: the second
within derivative of the Abel inverse, including both endpoints. -/
theorem c3Ab3_second_formula {ℓ : ℝ} (hℓ : 0 < ℓ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Icc 0 ℓ)) {t : ℝ} (ht : t ∈ Icc 0 ℓ) :
    iteratedDerivWithin 2 (abelInverse ℓ f) (Icc 0 ℓ) t =
      2 * kPsi 1 (iteratedDerivWithin 2 f (Icc 0 ℓ)) t +
        t * kPsi 2 (iteratedDerivWithin 3 f (Icc 0 ℓ)) t := by
  let U := Icc (0 : ℝ) ℓ
  have hU : UniqueDiffOn ℝ U := uniqueDiffOn_Icc hℓ
  let g1 := derivWithin f U
  let g2 := derivWithin g1 U
  let g3 := derivWithin g2 U
  have hg1 : ContDiffOn ℝ 2 g1 U := hf.derivWithin hU (by norm_num)
  have hg2 : ContDiffOn ℝ 1 g2 U := hg1.derivWithin hU (by norm_num)
  have hd1 : ∀ y ∈ U, HasDerivWithinAt g1 (g2 y) U y :=
    fun y hy => (hg1.differentiableOn (by norm_num) y hy).hasDerivWithinAt
  have hd2 : ∀ y ∈ U, HasDerivWithinAt g2 (g3 y) U y :=
    fun y hy => (hg2.differentiableOn (by norm_num) y hy).hasDerivWithinAt
  let F1 := fun t => kPsi 0 g1 t + t * kPsi 1 g2 t
  have dF : ∀ t ∈ U, HasDerivWithinAt (abelInverse ℓ f) (F1 t) U t := by
    intro t ht
    have hh := ((hasDerivWithinAt_id t U).mul
      (hasDerivWithinAt_kPsi hℓ 0 hd1 hg2.continuousOn ht)).const_add (f 0)
    have hF : ∀ y, abelInverse ℓ f y = f 0 + y * kPsi 0 g1 y := by
      intro y
      simp only [abelInverse, kPsi, pow_zero, one_mul]
      rfl
    exact (hh.congr (fun y _ => hF y) (hF t)).congr_deriv (by simp [F1])
  have dF1 : HasDerivWithinAt F1 (2 * kPsi 1 g2 t + t * kPsi 2 g3 t) U t := by
    have hh := (hasDerivWithinAt_kPsi hℓ 0 hd1 hg2.continuousOn ht).add
      ((hasDerivWithinAt_id t U).mul
        (hasDerivWithinAt_kPsi hℓ 1 hd2 (hg2.continuousOn_derivWithin hU le_rfl) ht))
    exact hh.congr_deriv (by simp only [id]; norm_num; ring)
  have he : EqOn (derivWithin (abelInverse ℓ f) U) F1 U :=
    fun y hy => (dF y hy).derivWithin (hU y hy)
  have he2 := (dF1.congr (fun y hy => he hy) (he ht)).derivWithin (hU t ht)
  simpa only [iteratedDerivWithin_succ', iteratedDerivWithin_one, iteratedDerivWithin_zero, g2, g3, g1, U] using he2

/-- Graph node C3-AB3#lower-order: weighted integral bound
with the exact first and second beta-integral masses. -/
lemma kPsi_bound {ℓ t M : ℝ} {g : ℝ → ℝ} (ht : t ∈ Icc 0 ℓ)
    (hg : ∀ y ∈ Icc 0 ℓ, |g y| ≤ M) (j : ℕ) :
    |kPsi j g t| ≤ M * ∫ x in (0 : ℝ)..1, x ^ j * (1 - x) ^ (-(1 / 2 : ℝ)) := by
  unfold kPsi
  have hk := intervalIntegrable_one_sub_rpow.continuousOn_mul (continuous_pow j).continuousOn
  have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) zero_le_one
    (f := fun x => x ^ j * g (t * x) * (1 - x) ^ (-(1 / 2 : ℝ)))
    (g := fun x => M * (x ^ j * (1 - x) ^ (-(1 / 2 : ℝ))))
    (Filter.Eventually.of_forall fun x hx => by
      have hx0 := hx.1.le
      have htx : t * x ∈ Icc 0 ℓ := mul_mem_Icc ht (by
        rw [uIcc_of_le zero_le_one]; exact ⟨hx0, hx.2⟩)
      have hkn := rpow_neg_half_nonneg (1 - x)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx0 j),
        abs_of_nonneg hkn]
      calc x ^ j * |g (t * x)| * (1 - x) ^ (-(1 / 2 : ℝ))
          ≤ x ^ j * M * (1 - x) ^ (-(1 / 2 : ℝ)) := by gcongr; exact hg _ htx
        _ = _ := by ring)
    (hk.const_mul M)
  simpa only [Real.norm_eq_abs, intervalIntegral.integral_const_mul] using hb

/-- Graph node C3-AB3#lower-order ( B-1(iii), L.114–115, L.138):
the absolute constant 56/15 controls the complete C² norm of the Abel inverse. -/
theorem c3Ab3_lower_C2 {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Icc 0 ℓ)) :
    ckNorm 2 ℓ (abelInverse ℓ f) ≤ (56 / 15) * ckNorm 3 ℓ f := by
  let M := ckNorm 3 ℓ f
  have hM : 0 ≤ M := ckNorm_nonneg
  have h0 : ∀ x ∈ Icc 0 ℓ, |f x| ≤ M := fun x hx => by simpa using abs_le_ckNorm (j := 0) hf (by norm_num) hx
  have h1 : ∀ x ∈ Icc 0 ℓ, |derivWithin f (Icc 0 ℓ) x| ≤ M :=
    fun x hx => by simpa using abs_le_ckNorm (j := 1) hf (by norm_num) hx
  have h2 : ∀ x ∈ Icc 0 ℓ, |iteratedDerivWithin 2 f (Icc 0 ℓ) x| ≤ M :=
    fun x hx => abs_le_ckNorm hf (by norm_num) hx
  have h3 : ∀ x ∈ Icc 0 ℓ, |iteratedDerivWithin 3 f (Icc 0 ℓ) x| ≤ M :=
    fun x hx => abs_le_ckNorm hf le_rfl hx
  apply ckNorm_le (by positivity)
  intro j hj t ht
  interval_cases j
  · have hh := gtCtAb2_supBound_C0 hℓ hℓ1 (hf.of_le (by norm_num)) h0 h1 t ht
    simpa only [iteratedDerivWithin_zero] using hh.trans (by dsimp [M] at *; nlinarith)
  · have hh := (gtCtAb2_supBound_C1 hℓ hℓ1 (hf.of_le (by norm_num))).2.2 M h0 h1
      (fun x hx => by simpa only [iteratedDerivWithin_succ', iteratedDerivWithin_one, iteratedDerivWithin_zero] using h2 x hx) t ht
    simpa only [iteratedDerivWithin_one] using hh.trans (by nlinarith)
  · rw [c3Ab3_second_formula hℓ hf ht]
    have hb2 := kPsi_bound ht h2 1
    have hb3 := kPsi_bound ht h3 2
    simp only [pow_one, integral_x_kernel] at hb2
    rw [integral_x2_kernel] at hb3
    have hsum := abs_add_le (2 * kPsi 1 (iteratedDerivWithin 2 f (Icc 0 ℓ)) t)
      (t * kPsi 2 (iteratedDerivWithin 3 f (Icc 0 ℓ)) t)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_of_nonneg ht.1] at hsum
    have hm := mul_le_mul_of_nonneg_left hb3 ht.1
    have ht1 := ht.2.trans hℓ1
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) hM]

/-- C³ Hölder norm with the max convention. -/
noncomputable def c3HolderNorm (β ℓ : ℝ) (F : ℝ → ℝ) : ℝ :=
  ckNorm 3 ℓ F + holderSemi β ℓ (iteratedDerivWithin 3 F (Icc 0 ℓ))

/-- The prescribed C3-AB3 constant; all terms depend only on α. -/
noncomputable def c3Ab3CA (α : ℝ) : ℝ :=
  4 + Flat.gtCtAb2Ca α + 16 / 5 + c3Ab3Ca α + c3Ab3CM α

/-- Graph node C3-AB3#lower-order ( B-3, L.122–124, L.145):
the complete C³ bound, including the three lower derivatives. -/
theorem c3Ab3_lower_C3 {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) {f : ℝ → ℝ} (hf : MemY3 α ℓ f) :
    ckNorm 3 ℓ (abelInverse ℓ f) ≤ 4 * ckNorm 3 ℓ f + c3Ab3Ca α * y3Semi α ℓ f := by
  have hc : 0 ≤ c3Ab3Ca α := by
    have := yc1_nonneg hα.1
    have : 0 < α - 1 / 2 := by linarith [hα.1]
    unfold c3Ab3Ca
    positivity
  have hs : 0 ≤ y3Semi α ℓ f := wSemi_nonneg
  have hn : 0 ≤ ckNorm 3 ℓ f := ckNorm_nonneg
  apply ckNorm_le (by positivity)
  intro j hj t ht
  rcases le_or_gt j 2 with hj2 | hj2
  · have hF := (c3Ab3_vertexBound hα hℓ1 hf).2.2.2
    have hb := (abs_le_ckNorm (hF.of_le (by norm_num)) hj2 ht).trans
      (c3Ab3_lower_C2 hℓ hℓ1 hf.1)
    nlinarith [mul_nonneg hc hs]
  · have hj3 : j = 3 := by omega
    subst j
    have he : iteratedDerivWithin 3 (abelInverse ℓ f) (Icc 0 ℓ) t =
        abelM3 (iteratedDerivWithin 3 f (Icc 0 ℓ)) t := by
      rcases ht.1.eq_or_lt with he | hp
      · rw [← he, abelM3_zero]
        exact (c3Ab3_vertexBound hα hℓ1 hf).2.2.1 hℓ
      · exact ((c3Ab3_formula hα hℓ1 hf).1 t ⟨hp, ht.2⟩).2.2.2
    have hv := c3Ab3_M3_vertex_closed hα hℓ1 hf ht
    rw [← he] at hv
    have hp : t ^ (α - 1 / 2) ≤ 1 := Real.rpow_le_one ht.1 (ht.2.trans hℓ1) (by linarith [hα.1])
    have hv' := hv.trans (mul_le_mul_of_nonneg_left hp (mul_nonneg hc hs))
    have hq := abs_le_ckNorm hf.1 (j := 3) le_rfl (show (0 : ℝ) ∈ Icc 0 ℓ from ⟨le_rfl, hℓ.le⟩)
    have ht := abs_add_le
      (iteratedDerivWithin 3 (abelInverse ℓ f) (Icc 0 ℓ) t - (16 / 5) * iteratedDerivWithin 3 f (Icc 0 ℓ) 0)
      ((16 / 5) * iteratedDerivWithin 3 f (Icc 0 ℓ) 0)
    rw [sub_add_cancel, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16 / 5)] at ht
    nlinarith

/-- Graph node C3-AB3#lower-order ( B-3): the explicit Hölder norm
bound, with the constant fixed before interval and datum. -/
theorem c3Ab3_lower_holder {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) {f : ℝ → ℝ} (hf : MemY3 α ℓ f) :
    c3HolderNorm (α - 1 / 2) ℓ (abelInverse ℓ f) ≤ c3Ab3CA α * y3Norm α ℓ f := by
  have h1 := c3Ab3_lower_C3 hα hℓ hℓ1 hf
  have h2 := (c3Ab3_holderBound hα hℓ1 hf).2
  have hn : 0 ≤ ckNorm 3 ℓ f := ckNorm_nonneg
  have hs : 0 ≤ y3Semi α ℓ f := wSemi_nonneg
  have ha : 0 ≤ Flat.gtCtAb2Ca α := by
    have hc1 := yc1_nonneg hα.1
    have hc2 : 0 ≤ yc2 α := zero_le_one.trans one_le_yc2
    have hb : 0 < α - 1 / 2 := by linarith [hα.1]
    unfold Flat.gtCtAb2Ca
    positivity
  have ha3 : 0 ≤ c3Ab3Ca α := by
    have hc1 := yc1_nonneg hα.1
    have hb : 0 < α - 1 / 2 := by linarith [hα.1]
    unfold c3Ab3Ca
    positivity
  have hm := c3Ab3CM_nonneg hα
  unfold c3HolderNorm y3Norm c3Ab3CA
  nlinarith [mul_nonneg ha hn, mul_nonneg ha hs, mul_nonneg ha3 hn, mul_nonneg hm hn]

/-- Graph node C3-AB3#lower-order ( B-4, L.149): subtraction
preserves the source class and its two norm components are subadditive. -/
theorem c3Ab3_sub_input {α ℓ : ℝ} (hℓ : 0 < ℓ) {f K : ℝ → ℝ}
    (hf : MemY3 α ℓ f) (hK : MemY3 α ℓ K) :
    MemY3 α ℓ (f - K) ∧
    ckNorm 3 ℓ (f - K) ≤ ckNorm 3 ℓ f + ckNorm 3 ℓ K ∧
    y3Norm α ℓ (f - K) ≤ y3Norm α ℓ f + y3Norm α ℓ K := by
  have hU := uniqueDiffOn_Icc hℓ
  have he : ∀ j ≤ 3, ∀ x ∈ Icc 0 ℓ,
      iteratedDerivWithin j (f - K) (Icc 0 ℓ) x =
        iteratedDerivWithin j f (Icc 0 ℓ) x - iteratedDerivWithin j K (Icc 0 ℓ) x := by
    intro j hj x hx
    exact iteratedDerivWithin_sub hx hU
      ((hf.1.of_le (by exact_mod_cast hj)) x hx)
      ((hK.1.of_le (by exact_mod_cast hj)) x hx)
  have hcn : ckNorm 3 ℓ (f - K) ≤ ckNorm 3 ℓ f + ckNorm 3 ℓ K := by
    apply ckNorm_le (add_nonneg ckNorm_nonneg ckNorm_nonneg)
    intro j hj x hx
    rw [he j hj x hx]
    exact (abs_sub _ _).trans (add_le_add (abs_le_ckNorm hf.1 hj hx) (abs_le_ckNorm hK.1 hj hx))
  have hs : ∀ r ∈ wSet 3 α ℓ (f - K), r ≤ y3Semi α ℓ f + y3Semi α ℓ K := by
    rintro r ⟨x, y, hx, hxl, hy, hyl, hd, hd2, rfl⟩
    have hxI : x ∈ Icc 0 ℓ := ⟨hx.le, hxl⟩
    have hyI : y ∈ Icc 0 ℓ := ⟨hy, hyl⟩
    have hfx := le_wSemi hf.2 hx hxl hy hyl hd hd2
    have hKx := le_wSemi hK.2 hx hxl hy hyl hd hd2
    have hp : 0 < |x - y| ^ α := Real.rpow_pos_of_pos hd α
    rw [he 3 le_rfl x hxI, he 3 le_rfl y hyI]
    have hab : |(iteratedDerivWithin 3 f (Icc 0 ℓ) x - iteratedDerivWithin 3 K (Icc 0 ℓ) x) -
        (iteratedDerivWithin 3 f (Icc 0 ℓ) y - iteratedDerivWithin 3 K (Icc 0 ℓ) y)| ≤
        |iteratedDerivWithin 3 f (Icc 0 ℓ) x - iteratedDerivWithin 3 f (Icc 0 ℓ) y| +
        |iteratedDerivWithin 3 K (Icc 0 ℓ) x - iteratedDerivWithin 3 K (Icc 0 ℓ) y| := by
      have hh := abs_sub (iteratedDerivWithin 3 f (Icc 0 ℓ) x - iteratedDerivWithin 3 f (Icc 0 ℓ) y)
        (iteratedDerivWithin 3 K (Icc 0 ℓ) x - iteratedDerivWithin 3 K (Icc 0 ℓ) y)
      convert hh using 1
      congr 1
      ring
    calc
      _ ≤ x ^ (1 / 2 : ℝ) *
          (|iteratedDerivWithin 3 f (Icc 0 ℓ) x - iteratedDerivWithin 3 f (Icc 0 ℓ) y| +
          |iteratedDerivWithin 3 K (Icc 0 ℓ) x - iteratedDerivWithin 3 K (Icc 0 ℓ) y|) / |x - y| ^ α := by
        gcongr
      _ = x ^ (1 / 2 : ℝ) *
          |iteratedDerivWithin 3 f (Icc 0 ℓ) x - iteratedDerivWithin 3 f (Icc 0 ℓ) y| / |x - y| ^ α +
          x ^ (1 / 2 : ℝ) *
          |iteratedDerivWithin 3 K (Icc 0 ℓ) x - iteratedDerivWithin 3 K (Icc 0 ℓ) y| / |x - y| ^ α := by ring
      _ ≤ _ := add_le_add ((div_le_iff₀ hp).2 hfx) ((div_le_iff₀ hp).2 hKx)
  have hsemi : y3Semi α ℓ (f - K) ≤ y3Semi α ℓ f + y3Semi α ℓ K :=
    Real.sSup_le hs (add_nonneg wSemi_nonneg wSemi_nonneg)
  exact ⟨⟨hf.1.sub hK.1, ⟨_, hs⟩⟩, hcn, by unfold y3Norm; linarith⟩

/-- Graph node C3-AB3#lower-order ( B-4, L.126–128, L.149):
for `f,K ∈ Y³`, `0 < ℓ ≤ 1`, the full lower-order and C³ Hölder estimates for
`F = A⁻¹(f-K)` with exactly the prescribed constant depending only on α. -/
theorem c3Ab3_lowerOrder_pos {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) {f K : ℝ → ℝ}
    (hf : MemY3 α ℓ f) (hK : MemY3 α ℓ K) :
    ckNorm 2 ℓ (abelInverse ℓ (f - K)) ≤ (56 / 15) * (ckNorm 3 ℓ f + ckNorm 3 ℓ K) ∧
    c3HolderNorm (α - 1 / 2) ℓ (abelInverse ℓ (f - K)) ≤
      c3Ab3CA α * (y3Norm α ℓ f + y3Norm α ℓ K) := by
  obtain ⟨hg, hcn, hyn⟩ := c3Ab3_sub_input hℓ hf hK
  have hc : 0 ≤ c3Ab3CA α := by
    have hc1 := yc1_nonneg hα.1
    have hc2 : 0 ≤ yc2 α := zero_le_one.trans one_le_yc2
    have hb : 0 < α - 1 / 2 := by linarith [hα.1]
    have hm := c3Ab3CM_nonneg hα
    unfold c3Ab3CA Flat.gtCtAb2Ca c3Ab3Ca
    positivity
  exact ⟨(c3Ab3_lower_C2 hℓ hℓ1 hg.1).trans (mul_le_mul_of_nonneg_left hcn (by norm_num)),
    (c3Ab3_lower_holder hα hℓ hℓ1 hg).trans (mul_le_mul_of_nonneg_left hyn hc)⟩

/-- Graph node C3-AB3#lower-order ( B-4, L.126–128): the full
node contract with only `ℓ ≤ 1`. Nonpositive lengths are interpreted by the landed
closed-interval carriers; positive lengths give the source's usual interval. -/
theorem c3Ab3_lowerOrder {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1)
    (hℓ1 : ℓ ≤ 1) {f K : ℝ → ℝ} (hf : MemY3 α ℓ f) (hK : MemY3 α ℓ K) :
    ckNorm 2 ℓ (abelInverse ℓ (f - K)) ≤ (56 / 15) * (ckNorm 3 ℓ f + ckNorm 3 ℓ K) ∧
    c3HolderNorm (α - 1 / 2) ℓ (abelInverse ℓ (f - K)) ≤
      c3Ab3CA α * (y3Norm α ℓ f + y3Norm α ℓ K) := by
  by_cases hℓ : 0 < ℓ
  · exact c3Ab3_lowerOrder_pos hα hℓ hℓ1 hf hK
  have hℓ0 : ℓ ≤ 0 := le_of_not_gt hℓ
  have hn : 0 ≤ ckNorm 3 ℓ f + ckNorm 3 ℓ K := add_nonneg ckNorm_nonneg ckNorm_nonneg
  have hbound : ∀ k : ℕ, ckNorm k ℓ (abelInverse ℓ (f - K)) ≤ ckNorm 3 ℓ f + ckNorm 3 ℓ K := by
    intro k
    apply ckNorm_le hn
    intro j hj x hx
    have hx0 : x = 0 := by linarith [hx.1, hx.2]
    have he : ℓ = 0 := by linarith [hx.1, hx.2]
    subst x
    subst ℓ
    rcases j with _ | j
    · simp only [iteratedDerivWithin_zero, abelInverse, zero_mul, add_zero, Pi.sub_apply]
      exact (abs_sub _ _).trans (add_le_add
        (by simpa using abs_le_ckNorm (j := 0) hf.1 (by norm_num) hx)
        (by simpa using abs_le_ckNorm (j := 0) hK.1 (by norm_num) hx))
    · rw [iteratedDerivWithin_succ, derivWithin_Icc_self_zero]
      simpa only [abs_zero] using hn
  have hholder : holderSemi (α - 1 / 2) ℓ
      (iteratedDerivWithin 3 (abelInverse ℓ (f - K)) (Icc 0 ℓ)) = 0 := by
    unfold holderSemi
    have he : holderSet (α - 1 / 2) ℓ
        (iteratedDerivWithin 3 (abelInverse ℓ (f - K)) (Icc 0 ℓ)) = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      rintro r ⟨x, hx, y, hy, hne, _⟩
      apply hne
      linarith [hx.1, hx.2, hy.1, hy.2]
    rw [he, Real.sSup_empty]
  have hCA : 4 ≤ c3Ab3CA α := by
    have hc1 := yc1_nonneg hα.1
    have hc2 : 0 ≤ yc2 α := zero_le_one.trans one_le_yc2
    have hb : 0 < α - 1 / 2 := by linarith [hα.1]
    have hm := c3Ab3CM_nonneg hα
    have ha : 0 ≤ Flat.gtCtAb2Ca α := by unfold Flat.gtCtAb2Ca; positivity
    have ha3 : 0 ≤ c3Ab3Ca α := by unfold c3Ab3Ca; positivity
    unfold c3Ab3CA
    linarith
  constructor
  · exact (hbound 2).trans (by nlinarith)
  · unfold c3HolderNorm y3Norm y3Semi
    rw [hholder, add_zero, wSemi_eq_zero hℓ0, wSemi_eq_zero hℓ0, add_zero, add_zero]
    exact (hbound 3).trans (by nlinarith)

end CriticalCollapse.Gt18L2
