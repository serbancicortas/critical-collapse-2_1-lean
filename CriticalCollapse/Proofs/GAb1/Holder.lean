module

public import CriticalCollapse.Proofs.GAb1.Vertex

@[expose] public section

namespace CriticalCollapse.GAb1

open Real Set MeasureTheory intervalIntegral Filter Topology YClass
  Abel Abel2 Centre Flat Ab3H Ab3Full

/-- Graph node CTX-AB1: the unweighted-x
singular integrand in M₁ is integrable for the second derivative of a Y primitive. -/
lemma ctxAb1_K_integrable {α ℓ : ℝ} (hα : 1/2 < α ∧ α < 1) (hℓ1 : ℓ ≤ 1)
    {g : ℝ → ℝ} (hg : MemY α ℓ g) {τ : ℝ} (hτ : τ ∈ Ioc 0 ℓ) :
    IntervalIntegrable (fun x => (iteratedDerivWithin 2 g (Icc 0 ℓ) τ -
      iteratedDerivWithin 2 g (Icc 0 ℓ) (τ*x)) * (1-x) ^ (-(3/2 : ℝ))) volume 0 1 := by
  let q := iteratedDerivWithin 2 g (Icc 0 ℓ)
  have hℓ : 0 < ℓ := hτ.1.trans_le hτ.2
  have hqc : ContinuousOn q (Icc 0 ℓ) :=
    hg.1.continuousOn_iteratedDerivWithin (m := 2) le_rfl (uniqueDiffOn_Icc hℓ)
  have hG : IntervalIntegrable (fun x => q (τ*x) * (1-x) ^ (-(1/2 : ℝ))) volume 0 1 :=
    intervalIntegrable_one_sub_rpow.continuousOn_mul
      (hqc.comp (by fun_prop) (fun x hx => mul_mem ⟨hτ.1.le, hτ.2⟩
        (by rwa [uIcc_of_le zero_le_one] at hx)))
  have hk := intervalIntegrable_one_sub_rpow.const_mul (q τ)
  have hK := gtCtAb2_K1_integrable hα hℓ1 hg hτ
  refine ((hK.add hk).sub hG).congr ?_
  intro x hx
  rw [uIoc_of_le zero_le_one] at hx
  change x * (q τ-q (τ*x)) * (1-x) ^ (-(3/2 : ℝ)) +
    q τ * (1-x) ^ (-(1/2 : ℝ)) - q (τ*x) * (1-x) ^ (-(1/2 : ℝ)) = _
  have hp : (1-x) ^ (-(1/2 : ℝ)) = (1-x) * (1-x) ^ (-(3/2 : ℝ)) := by
    rcases hx.2.lt_or_eq with hx1 | hx1
    · have h := Real.rpow_add (by linarith : 0 < 1-x) 1 (-(3/2 : ℝ))
      rw [Real.rpow_one] at h
      rw [← h]; norm_num
    · subst x; norm_num
  rw [hp]; ring

/-- Graph node CTX-AB1: scaled differences at τ₂x
are bounded uniformly in x, using α−1/2>0. -/
lemma ctxAb1_scaled_difference {α ℓ : ℝ} (hα : 1/2 < α ∧ α < 1)
    {g : ℝ → ℝ} (hg : MemY α ℓ g) {a b x : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ ℓ) (hnear : 2*(b-a) < b)
    (hx : 0 < x) (hx1 : x ≤ 1) :
    b ^ (1/2 : ℝ) * |iteratedDerivWithin 2 g (Icc 0 ℓ) (b*x) -
      iteratedDerivWithin 2 g (Icc 0 ℓ) (a*x)| ≤ ySemi α ℓ g * (b-a) ^ α := by
  let q := iteratedDerivWithin 2 g (Icc 0 ℓ)
  have hb0 : 0 < b := by linarith
  have hd : 0 < b-a := sub_pos.mpr hab
  have hm2 := mul_mem (show b ∈ Icc 0 ℓ from ⟨hb0.le, hb⟩) ⟨hx.le, hx1⟩
  have hm1 := mul_mem (show a ∈ Icc 0 ℓ from ⟨ha, hab.le.trans hb⟩) ⟨hx.le, hx1⟩
  have he : |b*x-a*x| = (b-a)*x := by rw [← sub_mul, abs_of_pos (mul_pos hd hx)]
  have hw := le_wSemi (m := 2) hg.2 (mul_pos hb0 hx) hm2.2 hm1.1 hm1.2
    (by rw [he]; exact mul_pos hd hx) (by rw [he]; nlinarith)
  rw [he, Real.mul_rpow hb0.le hx.le, Real.mul_rpow hd.le hx.le] at hw
  have hp : x ^ α = x ^ (1/2 : ℝ) * x ^ (α-1/2) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  rw [hp] at hw
  change b ^ (1/2 : ℝ)*x ^ (1/2 : ℝ)*|q (b*x)-q (a*x)| ≤
    ySemi α ℓ g*((b-a) ^ α*(x ^ (1/2 : ℝ)*x ^ (α-1/2))) at hw
  have hxh := Real.rpow_pos_of_pos hx (1/2 : ℝ)
  have hcancel : b ^ (1/2 : ℝ) * |q (b*x)-q (a*x)| ≤
      ySemi α ℓ g * (b-a) ^ α * x ^ (α-1/2) := by
    apply le_of_mul_le_mul_left (a := x ^ (1/2 : ℝ)) _ hxh
    change x ^ (1/2 : ℝ) * (b ^ (1/2 : ℝ) * |q (b*x)-q (a*x)|) ≤ _
    nlinarith [hw]
  have hxβ : x ^ (α-1/2) ≤ 1 := Real.rpow_le_one hx.le hx1 (by linarith [hα.1])
  exact hcancel.trans (by
    simpa using (mul_le_mul_of_nonneg_left hxβ
      (mul_nonneg ySemi_nonneg (Real.rpow_nonneg hd.le α))))

/-- Graph node CTX-AB1: the singular integral difference
away from its upper endpoint costs at most 4[f]Y d^β. -/
lemma ctxAb1_holder_farPiece {α ℓ : ℝ} (hα : 1/2 < α ∧ α < 1)
    {g : ℝ → ℝ} (hg : MemY α ℓ g) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ ℓ) (hnear : 2*(b-a) < b) :
    |∫ x in (0 : ℝ)..(1-(b-a)/b),
      ((iteratedDerivWithin 2 g (Icc 0 ℓ) b - iteratedDerivWithin 2 g (Icc 0 ℓ) (b*x)) -
       (iteratedDerivWithin 2 g (Icc 0 ℓ) a - iteratedDerivWithin 2 g (Icc 0 ℓ) (a*x))) *
       (1-x) ^ (-(3/2 : ℝ))| ≤ 4 * ySemi α ℓ g * (b-a) ^ (α-1/2) := by
  let q := iteratedDerivWithin 2 g (Icc 0 ℓ)
  let S := ySemi α ℓ g
  let d := b-a
  let ε := d/b
  have hb0 : 0 < b := by linarith
  have hd : 0 < d := sub_pos.mpr hab
  have hS : 0 ≤ S := ySemi_nonneg
  have hε : 0 < ε := div_pos hd hb0
  have hε1 : ε < 1/2 := (div_lt_iff₀ hb0).mpr (by dsimp [d]; linarith)
  have hεd : b*ε=d := by dsimp [ε]; field_simp
  have hfirst : b ^ (1/2 : ℝ) * |q b-q a| ≤ S*d ^ α := by
    simpa only [mul_one] using ctxAb1_scaled_difference hα hg ha hab hb hnear zero_lt_one le_rfl
  have hpt : ∀ x ∈ Ioc (0 : ℝ) (1-ε),
      ‖((q b-q (b*x))-(q a-q (a*x))) * (1-x) ^ (-(3/2 : ℝ))‖ ≤
      (2*S*d ^ α*b ^ (-(1/2 : ℝ))) * (1-x) ^ (-(3/2 : ℝ)) := by
    intro x hx
    have hx1 : x ≤ 1 := by linarith [hx.2]
    have hsecond := ctxAb1_scaled_difference hα hg ha hab hb hnear hx.1 hx1
    have ht := abs_sub (q b-q a) (q (b*x)-q (a*x))
    have he : (q b-q (b*x))-(q a-q (a*x)) = (q b-q a)-(q (b*x)-q (a*x)) := by ring
    have hsum : b ^ (1/2 : ℝ) * |(q b-q (b*x))-(q a-q (a*x))| ≤ 2*S*d ^ α := by
      rw [he]
      have ht' := mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hb0.le (1/2 : ℝ))
      nlinarith [hsecond]
    have hn := Real.rpow_nonneg hb0.le (-(1/2 : ℝ))
    have hsum' := mul_le_mul_of_nonneg_right hsum hn
    have heinv := rpow_half_mul_rpow_neg_half hb0
    have hsum'' : |(q b-q (b*x))-(q a-q (a*x))| ≤ 2*S*d ^ α*b ^ (-(1/2 : ℝ)) := by
      calc _ = (b ^ (1/2 : ℝ)*b ^ (-(1/2 : ℝ))) * |(q b-q (b*x))-(q a-q (a*x))| := by rw [heinv, one_mul]
        _ = _ := by ring
        _ ≤ _ := hsum'
    have hk0 := Real.rpow_nonneg (by linarith [hx.2] : 0 ≤ 1-x) (-(3/2 : ℝ))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk0]
    exact mul_le_mul_of_nonneg_right hsum'' hk0
  have hki : IntervalIntegrable (fun x : ℝ => (1-x) ^ (-(3/2 : ℝ))) volume 0 (1-ε) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith)]
    exact ContinuousOn.rpow_const (by fun_prop) (fun x hx => Or.inl (by linarith [hx.2]))
  have hint := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (by linarith)
    (Eventually.of_forall fun x hx => hpt x hx) (hki.const_mul (2*S*d ^ α*b ^ (-(1/2 : ℝ))))
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at hint
  have hI := integral_one_sub_rpow_far hε (by linarith)
  have hc0 : 0 ≤ 2*S*d ^ α*b ^ (-(1/2 : ℝ)) := by positivity
  have he : b ^ (-(1/2 : ℝ))*ε ^ (-(1/2 : ℝ)) = d ^ (-(1/2 : ℝ)) := by
    rw [← Real.mul_rpow hb0.le hε.le, hεd]
  have he2 : d ^ α*d ^ (-(1/2 : ℝ)) = d ^ (α-1/2) := by
    simpa only [sub_eq_add_neg] using (Real.rpow_add hd α (-(1/2 : ℝ))).symm
  calc _ ≤ (2*S*d ^ α*b ^ (-(1/2 : ℝ))) *
      ∫ x in (0 : ℝ)..(1-ε), (1-x) ^ (-(3/2 : ℝ)) := hint
    _ ≤ (2*S*d ^ α*b ^ (-(1/2 : ℝ))) * (2*ε ^ (-(1/2 : ℝ))) :=
      mul_le_mul_of_nonneg_left hI hc0
    _ = 4*S*(d ^ α*(b ^ (-(1/2 : ℝ))*ε ^ (-(1/2 : ℝ)))) := by ring
    _ = _ := by rw [he, he2]

/-- Graph node CTX-AB1: the singular integral difference
near its upper endpoint costs at most 2[f]Y d^β/β. -/
lemma ctxAb1_holder_nearPiece {α ℓ : ℝ} (hα : 1/2 < α ∧ α < 1)
    {g : ℝ → ℝ} (hg : MemY α ℓ g) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ ℓ) (hnear : 2*(b-a) < b) :
    |∫ x in (1-(b-a)/b)..1,
      ((iteratedDerivWithin 2 g (Icc 0 ℓ) b - iteratedDerivWithin 2 g (Icc 0 ℓ) (b*x)) -
       (iteratedDerivWithin 2 g (Icc 0 ℓ) a - iteratedDerivWithin 2 g (Icc 0 ℓ) (a*x))) *
       (1-x) ^ (-(3/2 : ℝ))| ≤ 2 * ySemi α ℓ g * (b-a) ^ (α-1/2) / (α-1/2) := by
  let q := iteratedDerivWithin 2 g (Icc 0 ℓ)
  let S := ySemi α ℓ g
  let d := b-a
  let β := α-1/2
  let ε := d/b
  have hβ : 0 < β := by dsimp [β]; linarith [hα.1]
  have hb0 : 0 < b := by linarith
  have ha0 : 0 < a := by linarith
  have hd : 0 < d := sub_pos.mpr hab
  have hε : 0 < ε := div_pos hd hb0
  have hε1 : ε < 1/2 := (div_lt_iff₀ hb0).mpr (by dsimp [d]; linarith)
  have hεd : b*ε=d := by dsimp [ε]; field_simp
  have hS : 0 ≤ S := ySemi_nonneg
  have hτβ : a ^ β ≤ b ^ β := Real.rpow_le_rpow ha hab.le hβ.le
  have hpt : ∀ x ∈ Ioc (1-ε) 1,
      ‖((q b-q (b*x))-(q a-q (a*x))) * (1-x) ^ (-(3/2 : ℝ))‖ ≤
      (2*S*b ^ β) * (1-x) ^ (β-1) := by
    intro x hx
    rcases hx.2.lt_or_eq with hx1 | hx1
    · have hxh : 1/2 ≤ x := by linarith [hx.1]
      have hpos : 0 < 1-x := by linarith
      have w2 := gtCtAb2_wq_bound hα hg ⟨hb0, hb⟩ hxh hx1
      have w1 := gtCtAb2_wq_bound hα hg ⟨ha0, hab.le.trans hb⟩ hxh hx1
      have hcomb : (1-x) ^ α*(1-x) ^ (-(3/2 : ℝ)) = (1-x) ^ (β-1) := by
        rw [← Real.rpow_add hpos]; congr 1; dsimp [β]; ring
      have hk0 := Real.rpow_nonneg hpos.le (-(3/2 : ℝ))
      have hsum : |(q b-q (b*x))-(q a-q (a*x))| ≤ 2*S*b ^ β*(1-x) ^ α := by
        have ht := abs_sub (q b-q (b*x)) (q a-q (a*x))
        have he : S*a ^ β*(1-x) ^ α ≤ S*b ^ β*(1-x) ^ α := by gcongr
        linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk0]
      calc _ ≤ (2*S*b ^ β*(1-x) ^ α)*(1-x) ^ (-(3/2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hsum hk0
        _ = _ := by rw [mul_assoc, hcomb]
    · subst x
      simp only [mul_one, sub_self, zero_mul, norm_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
  have hint := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (by linarith)
    (Eventually.of_forall fun x hx => hpt x hx)
    ((intervalIntegrable_one_sub_rpow_near hβ).const_mul (2*S*b ^ β))
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_one_sub_rpow_near hβ] at hint
  have he : b ^ β*ε ^ β=d ^ β := by rw [← Real.mul_rpow hb0.le hε.le, hεd]
  calc _ ≤ 2*S*b ^ β*(ε ^ β/β) := hint
    _ = 2*S*(b ^ β*ε ^ β)/β := by ring
    _ = _ := by rw [he]

/-- Graph node CTX-AB1: the regular M₁ integral
preserves β-Hölder estimates with kernel mass two. -/
lemma ctxAb1_regular_holder {γ ℓ S : ℝ} (hγ : 0 ≤ γ) {q : ℝ → ℝ}
    (hqc : ContinuousOn q (Icc 0 ℓ)) (hS : 0 ≤ S)
    (hq : ∀ x ∈ Icc 0 ℓ, ∀ y ∈ Icc 0 ℓ, |q x-q y| ≤ S*|x-y| ^ γ)
    {a b : ℝ} (ha : a ∈ Icc 0 ℓ) (hb : b ∈ Icc 0 ℓ) :
    |(∫ x in (0 : ℝ)..1, q (a*x)*(1-x) ^ (-(1/2 : ℝ))) -
      ∫ x in (0 : ℝ)..1, q (b*x)*(1-x) ^ (-(1/2 : ℝ))| ≤ 2*S*|a-b| ^ γ := by
  have hG : ∀ t ∈ Icc 0 ℓ,
      IntervalIntegrable (fun x => q (t*x)*(1-x) ^ (-(1/2 : ℝ))) volume 0 1 := by
    intro t ht
    exact intervalIntegrable_one_sub_rpow.continuousOn_mul
      (hqc.comp (by fun_prop) (fun x hx => mul_mem ht (by rwa [uIcc_of_le zero_le_one] at hx)))
  rw [← intervalIntegral.integral_sub (hG a ha) (hG b hb)]
  have hint := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) zero_le_one
    (f := fun x => q (a*x)*(1-x) ^ (-(1/2 : ℝ))-q (b*x)*(1-x) ^ (-(1/2 : ℝ)))
    (g := fun x => (S*|a-b| ^ γ)*(1-x) ^ (-(1/2 : ℝ)))
    (Eventually.of_forall fun x hx => by
      have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
      have hdist : |a*x-b*x| ≤ |a-b| := by
        rw [← sub_mul, abs_mul, abs_of_nonneg hx.1.le]
        exact mul_le_of_le_one_right (abs_nonneg _) hx.2
      have hp := Real.rpow_le_rpow (abs_nonneg (a*x-b*x)) hdist hγ
      have ht := (hq _ (mul_mem ha hxI) _ (mul_mem hb hxI)).trans
        (mul_le_mul_of_nonneg_left hp hS)
      have hk0 := Real.rpow_nonneg (by linarith [hx.2] : 0 ≤ 1-x) (-(1/2 : ℝ))
      have he : q (a*x)*(1-x) ^ (-(1/2 : ℝ))-q (b*x)*(1-x) ^ (-(1/2 : ℝ)) =
          (q (a*x)-q (b*x))*(1-x) ^ (-(1/2 : ℝ)) := by ring
      rw [he, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hk0]
      exact mul_le_mul_of_nonneg_right ht hk0)
    (intervalIntegrable_one_sub_rpow.const_mul _)
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_kernel_eq_two] at hint
  nlinarith

/-- Graph node CTX-AB1: the exact near-pair
Marchaud bound for the second derivative of a Y primitive. -/
lemma ctxAb1_M1_near {α ℓ : ℝ} (hα : 1/2 < α ∧ α < 1) (hℓ : 0 < ℓ)
    (hℓ1 : ℓ ≤ 1) {g : ℝ → ℝ} (hg : MemY α ℓ g) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ ℓ) (hnear : 2*(b-a) < b) :
    |abelM1 (iteratedDerivWithin 2 g (Icc 0 ℓ)) b -
      abelM1 (iteratedDerivWithin 2 g (Icc 0 ℓ)) a| ≤
      (2*yc2 α + 1/(α-1/2) + 2)*ySemi α ℓ g*(b-a) ^ (α-1/2) := by
  let q := iteratedDerivWithin 2 g (Icc 0 ℓ)
  let S := ySemi α ℓ g
  let d := b-a
  let β := α-1/2
  let ε := d/b
  let G := fun t => ∫ x in (0 : ℝ)..1, q (t*x)*(1-x) ^ (-(1/2 : ℝ))
  let K := fun t x => (q t-q (t*x))*(1-x) ^ (-(3/2 : ℝ))
  let D := fun x => ((q b-q (b*x))-(q a-q (a*x)))*(1-x) ^ (-(3/2 : ℝ))
  have hβ : 0 < β := by dsimp [β]; linarith [hα.1]
  have hb0 : 0 < b := by linarith
  have ha0 : 0 < a := by linarith
  have hd : 0 < d := sub_pos.mpr hab
  have hε : 0 < ε := div_pos hd hb0
  have hε1 : ε < 1/2 := (div_lt_iff₀ hb0).mpr (by dsimp [d]; linarith)
  have hIa : a ∈ Icc 0 ℓ := ⟨ha, hab.le.trans hb⟩
  have hIb : b ∈ Icc 0 ℓ := ⟨hb0.le, hb⟩
  have hq : ContinuousOn q (Icc 0 ℓ) :=
    hg.1.continuousOn_iteratedDerivWithin (m := 2) le_rfl (uniqueDiffOn_Icc hℓ)
  have hA : |q b-q a| ≤ yc2 α*S*d ^ β := by
    simpa only [abs_of_pos (sub_pos.mpr hab)] using gtCtY1_holder hα hg hIb hIa
  have hB : |G b-G a| ≤ 2*(yc2 α*S)*d ^ β := by
    simpa only [abs_of_pos (sub_pos.mpr hab)] using ctxAb1_regular_holder hβ.le hq (mul_nonneg (zero_le_one.trans one_le_yc2) ySemi_nonneg)
      (fun _ hx _ hy => gtCtY1_holder hα hg hx hy) hIb hIa
  have hKa : IntervalIntegrable (K a) volume 0 1 := ctxAb1_K_integrable hα hℓ1 hg ⟨ha0, hIa.2⟩
  have hKb : IntervalIntegrable (K b) volume 0 1 := ctxAb1_K_integrable hα hℓ1 hg ⟨hb0, hb⟩
  have hDi : IntervalIntegrable D volume 0 1 := by
    refine (hKb.sub hKa).congr ?_
    intro x _; dsimp only [K, D]; ring
  have hsubA : uIcc (0 : ℝ) (1-ε) ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one, uIcc_of_le (by linarith)]
    exact Icc_subset_Icc le_rfl (by linarith)
  have hsubB : uIcc (1-ε) (1 : ℝ) ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one, uIcc_of_le (by linarith)]
    exact Icc_subset_Icc (by linarith) le_rfl
  have hsplit : (∫ x in (0 : ℝ)..1, K b x) - (∫ x in (0 : ℝ)..1, K a x) =
      (∫ x in (0 : ℝ)..(1-ε), D x) + ∫ x in (1-ε)..1, D x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hDi.mono_set hsubA) (hDi.mono_set hsubB),
      ← intervalIntegral.integral_sub hKb hKa]
    apply intervalIntegral.integral_congr; intro x _; dsimp only [K, D]; ring
  have hN : |∫ x in (1-ε)..1, D x| ≤ 2*S*d ^ β/β := ctxAb1_holder_nearPiece hα hg ha hab hb hnear
  have hF : |∫ x in (0 : ℝ)..(1-ε), D x| ≤ 4*S*d ^ β := ctxAb1_holder_farPiece hα hg ha hab hb hnear
  have hM : abelM1 q b-abelM1 q a =
      (q b-q a) + (1/2)*(G b-G a) +
      (1/2)*((∫ x in (0 : ℝ)..(1-ε), D x) + ∫ x in (1-ε)..1, D x) := by
    rw [← hsplit]
    dsimp only [abelM1, G, K]; ring
  change |abelM1 q b-abelM1 q a| ≤ (2*yc2 α+1/β+2)*S*d ^ β
  rw [hM]
  have ht1 := abs_add_le ((q b-q a)+(1/2)*(G b-G a))
    ((1/2)*((∫ x in (0 : ℝ)..(1-ε), D x) + ∫ x in (1-ε)..1, D x))
  have ht2 := abs_add_le (q b-q a) ((1/2)*(G b-G a))
  have ht3 := abs_add_le (∫ x in (0 : ℝ)..(1-ε), D x) (∫ x in (1-ε)..1, D x)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)] at ht1 ht2
  have he : (2*yc2 α+1/β+2)*S*d ^ β =
      2*yc2 α*S*d ^ β + S*d ^ β/β + 2*S*d ^ β := by ring
  rw [he]
  calc
    _ ≤ |q b-q a| + (1/2)*|G b-G a| +
        (1/2)*((|∫ x in (0 : ℝ)..(1-ε), D x|) + |∫ x in (1-ε)..1, D x|) := by
      linarith only [ht1, ht2, ht3]
    _ ≤ (yc2 α*S*d ^ β) + (1/2)*(2*(yc2 α*S)*d ^ β) +
        (1/2)*(4*S*d ^ β + 2*S*d ^ β/β) :=
      add_le_add (add_le_add hA (mul_le_mul_of_nonneg_left hB (by norm_num)))
        (mul_le_mul_of_nonneg_left (add_le_add hF hN) (by norm_num))
    _ = _ := by ring

/-- Graph node CTX-AB1: the exact source
C_M1 bound, with the maximum of the far- and near-pair constants. -/
theorem ctxAb1_M1_holder {α ℓ : ℝ} (hα : 1/2 < α ∧ α < 1)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) {f : ℝ → ℝ} (hf : MemY1 α ℓ f)
    {x y : ℝ} (hx : x ∈ Icc 0 ℓ) (hy : y ∈ Icc 0 ℓ) :
    |abelM1 (derivWithin f (Icc 0 ℓ)) x - abelM1 (derivWithin f (Icc 0 ℓ)) y| ≤
      ctxAb1CM α*y1Semi α ℓ f*|x-y| ^ (α-1/2) := by
  have hβ : 0 < α-1/2 := by linarith [hα.1]
  have hS : 0 ≤ y1Semi α ℓ f := wSemi_nonneg
  have hc1 : 0 ≤ yc1 α := yc1_nonneg hα.1
  have hc2 : 0 ≤ yc2 α := zero_le_one.trans one_le_yc2
  have hCa : 0 ≤ ctxAb1Ca α := by unfold ctxAb1Ca; positivity
  have hCM : 0 ≤ ctxAb1CM α := by unfold ctxAb1CM; positivity
  have hord : ∀ a ∈ Icc 0 ℓ, ∀ b ∈ Icc 0 ℓ, a < b →
      |abelM1 (derivWithin f (Icc 0 ℓ)) b-abelM1 (derivWithin f (Icc 0 ℓ)) a| ≤
        ctxAb1CM α*y1Semi α ℓ f*(b-a) ^ (α-1/2) := by
    intro a ha b hb hab
    have hb0 : 0 < b := by linarith [ha.1]
    have hd : 0 < b-a := sub_pos.mpr hab
    by_cases hfar : b ≤ 2*(b-a)
    · have hv1 := ctxAb1_M1_vertex hα hℓ hf ha
      have hv2 := ctxAb1_M1_vertex hα hℓ hf hb
      have hp1 := Real.rpow_le_rpow ha.1 hab.le hβ.le
      have hp2 := Real.rpow_le_rpow hb0.le hfar hβ.le
      have hp3 : (2*(b-a)) ^ (α-1/2) = (2 : ℝ) ^ (α-1/2)*(b-a) ^ (α-1/2) :=
        Real.mul_rpow (by norm_num) hd.le
      have hp4 : (2 : ℝ) ^ (1+(α-1/2)) = 2*(2 : ℝ) ^ (α-1/2) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]
      have ht := abs_sub_le (abelM1 (derivWithin f (Icc 0 ℓ)) b)
        (2*derivWithin f (Icc 0 ℓ) 0) (abelM1 (derivWithin f (Icc 0 ℓ)) a)
      rw [abs_sub_comm (2*derivWithin f (Icc 0 ℓ) 0)] at ht
      have he1 := mul_le_mul_of_nonneg_left hp1 (mul_nonneg hCa hS)
      have he2 := mul_le_mul_of_nonneg_left hp2 (mul_nonneg hCa hS)
      rw [hp3] at he2
      have hpre : |abelM1 (derivWithin f (Icc 0 ℓ)) b-abelM1 (derivWithin f (Icc 0 ℓ)) a| ≤
          ((2 : ℝ) ^ (1+(α-1/2))*ctxAb1Ca α)*y1Semi α ℓ f*(b-a) ^ (α-1/2) := by
        rw [hp4]; nlinarith
      exact hpre.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hS) (Real.rpow_nonneg hd.le _))
    · obtain ⟨g, hg, -, he, hs⟩ := ctxAb1_primitive hℓ hf
      have ht := ctxAb1_M1_near hα hℓ hℓ1 hg ha.1 hab hb.2 (lt_of_not_ge hfar)
      rw [M1_congr he hb, M1_congr he ha, hs] at ht
      exact ht.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hS) (Real.rpow_nonneg hd.le _))
  rcases lt_trichotomy x y with h | h | h
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_pos (sub_pos.mpr h)]
    exact hord x hx y hy h
  · subst y
    simp only [sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg hCM hS) (Real.rpow_nonneg le_rfl _)
  · rw [abs_of_pos (sub_pos.mpr h)]
    exact hord y hy x hx h

end CriticalCollapse.GAb1
