module

public import CriticalCollapse.Proofs.YClass.Y2

/-!
# GT-CT-Y2S (Y2-split): `g∘h ∈ 𝒴_α` with the `‖h‴‖` contribution isolated

Source: §1.2 (statement, L.43–76) and §2 (proof, L.106–185);
confirmed by. The classes `𝒴_α`, `‖·‖_C^k`,
`[·]_𝒴` are those of `CriticalCollapse.Proofs.YClass.Defs`. `β = α − ½`, so
`ℓ^(1−β) = ℓ^(3/2−α)`.
-/

@[expose] public section

namespace CriticalCollapse
namespace Centre

open Set YClass

/-- The step count `N := ⌈2b/a⌉` of. -/
noncomputable def y2sN (a b : ℝ) : ℕ := ⌈2 * b / a⌉₊

/-- `Ch(a,b,α) := b^(2+α)(2/a)^½ N^(1−α)`, `N = ⌈2b/a⌉`. -/
noncomputable def y2sCh (a b α : ℝ) : ℝ :=
  b ^ (2 + α) * (2 / a) ^ (1 / 2 : ℝ) * ((y2sN a b : ℕ) : ℝ) ^ (1 - α)

/-- `C_Y(a,b,H₂,α) := max(B² + (1+3b)H₂, Ch(a,b,α))`, `B := max(1,b)`. -/
noncomputable def y2sCY (a b H₂ α : ℝ) : ℝ :=
  max (max 1 b ^ 2 + (1 + 3 * b) * H₂) (y2sCh a b α)

/-- Helper (steps 1–4): chaining for `g″` with base ratio `a` and
`N = ⌈2b/a⌉` steps. -/
theorem y2s_chain {G : ℝ → ℝ} {L S α a b x d X Y : ℝ} (hα0 : 0 < α) (hS : 0 ≤ S)
    (ha : 0 < a) (hab : a ≤ b)
    (hP : ∀ z w : ℝ, 0 < z → z ≤ L → 0 ≤ w → w ≤ L → 0 < |z - w| → |z - w| ≤ z / 2 →
      z ^ (1 / 2 : ℝ) * |G z - G w| ≤ S * |z - w| ^ α)
    (hx : 0 < x) (hd : 0 < d) (hdx : d ≤ x / 2)
    (hX : a * x / 2 ≤ X) (hY : a * x / 2 ≤ Y) (hXL : X ≤ L) (hYL : Y ≤ L)
    (hXY : |X - Y| ≤ b * d) :
    x ^ (1 / 2 : ℝ) * |G X - G Y| ≤
      b ^ α * (2 / a) ^ (1 / 2 : ℝ) * ((y2sN a b : ℕ) : ℝ) ^ (1 - α) * S * d ^ α := by
  have hb : 0 < b := ha.trans_le hab
  set N := y2sN a b with hNdef
  have hN : 2 * b / a ≤ (N : ℝ) := Nat.le_ceil _
  have hNa : 2 * b ≤ N * a := by rwa [div_le_iff₀ ha] at hN
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hN0 : 0 < N := by exact_mod_cast hNpos
  have hm : 0 < a * x / 2 := by positivity
  have hstep : |X - Y| / N ≤ (a * x / 2) / 2 := by
    rw [div_le_iff₀ hNpos]
    have : b * d ≤ b * (x / 2) := mul_le_mul_of_nonneg_left hdx hb.le
    nlinarith
  have hc := chain_bound hN0 hS hm hP hX hY hXL hYL hstep
  have hpow : (|X - Y| / N) ^ α ≤ (b * d / N) ^ α :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hXY hNpos.le) hα0.le
  have hx12 : x ^ (1 / 2 : ℝ) = (2 / a) ^ (1 / 2 : ℝ) * (a * x / 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) hm.le]; congr 1; field_simp
  have h2a : 0 ≤ (2 / a) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hNα : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hNpos α
  calc x ^ (1 / 2 : ℝ) * |G X - G Y|
      = (2 / a) ^ (1 / 2 : ℝ) * ((a * x / 2) ^ (1 / 2 : ℝ) * |G X - G Y|) := by
        rw [hx12]; ring
    _ ≤ (2 / a) ^ (1 / 2 : ℝ) * (N * (S * (b * d / N) ^ α)) := by
        refine mul_le_mul_of_nonneg_left (hc.trans ?_) h2a
        gcongr
    _ = b ^ α * (2 / a) ^ (1 / 2 : ℝ) * ((N : ℕ) : ℝ) ^ (1 - α) * S * d ^ α := by
        rw [Real.div_rpow (by positivity) hNpos.le, Real.mul_rpow hb.le hd.le,
          Real.rpow_sub hNpos, Real.rpow_one]
        field_simp

/-- Helper: `supNorm` of the `j`-th derivative is bounded by `‖·‖_(C^k)` for `j ≤ k`. -/
theorem supNorm_le_ckNorm {k j : ℕ} {ℓ : ℝ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ k f (Icc 0 ℓ))
    (hj : j ≤ k) : supNorm ℓ (iteratedDerivWithin j f (Icc 0 ℓ)) ≤ ckNorm k ℓ f :=
  Real.sSup_le (by rintro r ⟨x, hx, rfl⟩; exact abs_le_ckNorm hf hj hx) ckNorm_nonneg

/-- Graph node GT-CT-Y2S (proof §2, L.106–175), master inequality:
for `α ∈ (½,1)`, `0 < a ≤ b`, `H₂, H₃ ≥ 0`, `ℓ > 0`, `h ∈ C³([0,ℓ])` with `h(0) = 0`,
`a ≤ h′ ≤ b`, `‖h″‖ ≤ H₂`, `‖h‴‖ ≤ H₃`, and `g ∈ 𝒴_α([0,h(ℓ)])`: `g∘h ∈ 𝒴_α([0,ℓ])`,
(Y2S-a) `‖g∘h‖_C² ≤ (B² + H₂)‖g‖_C²`, `B = max(1,b)`, and
(Y2S-b) `[g∘h]_𝒴 ≤ Ch[g]_𝒴 + 3bH₂ℓ^(1−β)‖g″‖ + ℓ^(1−β)H₃‖g′‖`. -/
theorem gtCtY2s_master {α a b H₂ H₃ ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (ha : 0 < a)
    (hab : a ≤ b) (hH₂ : 0 ≤ H₂) (hH₃ : 0 ≤ H₃) (hℓ : 0 < ℓ) {g h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 3 h (Icc 0 ℓ)) (h0 : h 0 = 0)
    (hh' : ∀ x ∈ Icc (0 : ℝ) ℓ, a ≤ derivWithin h (Icc 0 ℓ) x ∧ derivWithin h (Icc 0 ℓ) x ≤ b)
    (hh2 : supNorm ℓ (iteratedDerivWithin 2 h (Icc 0 ℓ)) ≤ H₂)
    (hh3 : supNorm ℓ (iteratedDerivWithin 3 h (Icc 0 ℓ)) ≤ H₃)
    (hg : MemY α (h ℓ) g) :
    MemY α ℓ (g ∘ h) ∧
      ckNorm 2 ℓ (g ∘ h) ≤ (max 1 b ^ 2 + H₂) * ckNorm 2 (h ℓ) g ∧
      ySemi α ℓ (g ∘ h) ≤ y2sCh a b α * ySemi α (h ℓ) g +
        3 * b * H₂ * ℓ ^ (1 - (α - 1 / 2)) * supNorm (h ℓ) (iteratedDerivWithin 2 g (Icc 0 (h ℓ))) +
        ℓ ^ (1 - (α - 1 / 2)) * H₃ * supNorm (h ℓ) (iteratedDerivWithin 1 g (Icc 0 (h ℓ))) := by
  have hb : 0 < b := ha.trans_le hab
  have hdh : DifferentiableOn ℝ h (Icc 0 ℓ) := hh.differentiableOn (by norm_num)
  have hlow : ∀ x ∈ Icc (0 : ℝ) ℓ, a * x ≤ h x := by
    intro x hx
    have := mul_sub_le_sub_of_le_deriv hdh (fun t ht => (hh' t ht).1) le_rfl hx.1 hx.2
    rw [h0] at this; linarith
  have hmono : ∀ x ∈ Icc (0 : ℝ) ℓ, h x ≤ h ℓ := by
    intro x hx
    have := mul_sub_le_sub_of_le_deriv hdh (fun t ht => (hh' t ht).1) hx.1 hx.2 le_rfl
    have := mul_nonneg ha.le (sub_nonneg.2 hx.2)
    linarith
  have hL : 0 < h ℓ := by linarith [hlow ℓ ⟨hℓ.le, le_rfl⟩, mul_pos ha hℓ]
  have hmap : MapsTo h (Icc 0 ℓ) (Icc 0 (h ℓ)) := fun x hx =>
    ⟨by linarith [hlow x hx, mul_nonneg ha.le hx.1], hmono x hx⟩
  have hp : ∀ x ∈ Icc (0 : ℝ) ℓ, a ≤ iteratedDerivWithin 1 h (Icc 0 ℓ) x ∧
      iteratedDerivWithin 1 h (Icc 0 ℓ) x ≤ b := by
    intro x hx; rw [iteratedDerivWithin_one]; exact hh' x hx
  have hb2 : ∀ x ∈ Icc (0 : ℝ) ℓ, |iteratedDerivWithin 2 h (Icc 0 ℓ) x| ≤ H₂ :=
    fun x hx => (abs_le_supNorm hh (by norm_num) hx).trans hh2
  have hb3 : ∀ x ∈ Icc (0 : ℝ) ℓ, |iteratedDerivWithin 3 h (Icc 0 ℓ) x| ≤ H₃ :=
    fun x hx => (abs_le_supNorm hh le_rfl hx).trans hh3
  set G := ckNorm 2 (h ℓ) g with hGdef
  set G1 := supNorm (h ℓ) (iteratedDerivWithin 1 g (Icc 0 (h ℓ))) with hG1def
  set G2 := supNorm (h ℓ) (iteratedDerivWithin 2 g (Icc 0 (h ℓ))) with hG2def
  set Sg := ySemi α (h ℓ) g with hSgdef
  have hG0 : 0 ≤ G := ckNorm_nonneg
  have hG10 : 0 ≤ G1 := supNorm_nonneg
  have hG20 : 0 ≤ G2 := supNorm_nonneg
  have hSg0 : 0 ≤ Sg := ySemi_nonneg
  have hbg : ∀ j ≤ 2, ∀ z ∈ Icc (0 : ℝ) (h ℓ), |iteratedDerivWithin j g (Icc 0 (h ℓ)) z| ≤ G :=
    fun j hj z hz => abs_le_ckNorm hg.1 hj hz
  have hbg1 : ∀ z ∈ Icc (0 : ℝ) (h ℓ), |iteratedDerivWithin 1 g (Icc 0 (h ℓ)) z| ≤ G1 :=
    fun z hz => abs_le_supNorm hg.1 (by norm_num) hz
  have hbg2 : ∀ z ∈ Icc (0 : ℝ) (h ℓ), |iteratedDerivWithin 2 g (Icc 0 (h ℓ)) z| ≤ G2 :=
    fun z hz => abs_le_supNorm hg.1 le_rfl hz
  have hh2' : ContDiffOn ℝ 2 h (Icc 0 ℓ) := hh.of_le (by norm_num)
  have hcomp : ContDiffOn ℝ 2 (g ∘ h) (Icc 0 ℓ) := hg.1.comp hh2' hmap
  set B := max 1 b
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBb : b ≤ B := le_max_right _ _
  -- (Y2S-a)
  have hC2 : ckNorm 2 ℓ (g ∘ h) ≤ (B ^ 2 + H₂) * G := by
    refine ckNorm_le (by positivity) fun j hj x hx => ?_
    have hpx := hp x hx
    have hp1 : |iteratedDerivWithin 1 h (Icc 0 ℓ) x| ≤ b := abs_le.2 ⟨by linarith, hpx.2⟩
    have hBB : B ≤ B ^ 2 := le_self_pow₀ hB1 (by norm_num)
    have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB1
    have hHG := mul_nonneg hH₂ hG0
    interval_cases j
    · rw [iteratedDerivWithin_zero, Function.comp_apply]
      have := hbg 0 (by norm_num) (h x) (hmap hx)
      rw [iteratedDerivWithin_zero] at this
      have := mul_le_mul_of_nonneg_right hB2 hG0
      linarith
    · rw [iter1_comp (n := 2) (by norm_num) hg.1 hh2' hmap hx, abs_mul]
      have := hbg 1 (by norm_num) (h x) (hmap hx)
      have := abs_nonneg (iteratedDerivWithin 1 g (Icc 0 (h ℓ)) (h x))
      have := abs_nonneg (iteratedDerivWithin 1 h (Icc 0 ℓ) x)
      calc _ ≤ G * b := mul_le_mul (hbg 1 (by norm_num) (h x) (hmap hx)) hp1 (abs_nonneg _) hG0
        _ ≤ G * B ^ 2 := mul_le_mul_of_nonneg_left (hBb.trans hBB) hG0
        _ ≤ (B ^ 2 + H₂) * G := by linarith
    · rw [iter2_comp (n := 2) le_rfl hℓ hL hg.1 hh2' hmap hx]
      have hA := hbg 2 (by norm_num) (h x) (hmap hx)
      have hB' := hbg 1 (by norm_num) (h x) (hmap hx)
      have hu := hb2 x hx
      have hsq : iteratedDerivWithin 1 h (Icc 0 ℓ) x ^ 2 ≤ B ^ 2 := by
        exact pow_le_pow_left₀ (by linarith [hpx.1]) (hpx.2.trans hBb) 2
      calc _ ≤ |iteratedDerivWithin 2 g (Icc 0 (h ℓ)) (h x) *
              iteratedDerivWithin 1 h (Icc 0 ℓ) x ^ 2| +
            |iteratedDerivWithin 1 g (Icc 0 (h ℓ)) (h x) *
              iteratedDerivWithin 2 h (Icc 0 ℓ) x| := abs_add_le _ _
        _ ≤ G * B ^ 2 + G * H₂ := by
            rw [abs_mul, abs_mul,
              abs_of_nonneg (sq_nonneg (iteratedDerivWithin 1 h (Icc 0 ℓ) x))]
            exact add_le_add (mul_le_mul hA hsq (sq_nonneg _) hG0)
              (mul_le_mul hB' hu (abs_nonneg _) hG0)
        _ = (B ^ 2 + H₂) * G := by ring
  -- (Y2S-b)
  set E := ℓ ^ (1 - (α - 1 / 2)) with hEdef
  have hE0 : 0 ≤ E := Real.rpow_nonneg hℓ.le _
  have hCh0 : 0 ≤ y2sCh a b α := by
    unfold y2sCh
    have := Real.rpow_nonneg hb.le (2 + α)
    have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 / a) (1 / 2 : ℝ)
    have := Real.rpow_nonneg (Nat.cast_nonneg (y2sN a b) : (0 : ℝ) ≤ (y2sN a b : ℝ)) (1 - α)
    positivity
  have hCs : 0 ≤ y2sCh a b α * Sg + 3 * b * H₂ * E * G2 + E * H₃ * G1 := by positivity
  have hsemi := wSemi_le (m := 2) (α := α) (ℓ := ℓ) (f := g ∘ h) hCs
    (fun x y hx0 hxl hy0 hyl hxy hxy2 => by
      have hxS : x ∈ Icc (0 : ℝ) ℓ := ⟨hx0.le, hxl⟩
      have hyS : y ∈ Icc (0 : ℝ) ℓ := ⟨hy0, hyl⟩
      have hyx : x / 2 ≤ y := by linarith [le_abs_self (x - y)]
      set d := |x - y| with hd
      have hab' : |h x - h y| ≤ b * d := by
        have := abs_sub_iter_le hh hℓ (j := 0) (B := b) (by norm_num) (fun t ht => by
          rw [zero_add]; exact abs_le.2 ⟨by linarith [(hp t ht).1], (hp t ht).2⟩) hxS hyS
        simpa only [iteratedDerivWithin_zero] using this
      -- T₁: chaining
      have hT1c := y2s_chain (G := iteratedDerivWithin 2 g (Icc 0 (h ℓ))) (L := h ℓ) (S := Sg)
        (by linarith) hSg0 ha hab
        (fun z w hz hzL hw hwL hzw hzw2 => le_wSemi hg.2 hz hzL hw hwL hzw hzw2)
        hx0 hxy hxy2 (by linarith [hlow x hxS, mul_nonneg ha.le hx0.le])
        (by linarith [hlow y hyS, mul_le_mul_of_nonneg_left hyx ha.le])
        (hmono x hxS) (hmono y hyS) hab'
      have hpx := hp x hxS
      have hpy := hp y hyS
      -- Lipschitz bounds
      have hpq : |iteratedDerivWithin 1 h (Icc 0 ℓ) x ^ 2 - iteratedDerivWithin 1 h (Icc 0 ℓ) y ^ 2|
          ≤ 2 * b * H₂ * d := by
        have hl := abs_sub_iter_le hh hℓ (j := 1) (B := H₂) (by norm_num)
          (fun t ht => hb2 t ht) hxS hyS
        rw [sq_sub_sq, abs_mul]
        have : |iteratedDerivWithin 1 h (Icc 0 ℓ) x + iteratedDerivWithin 1 h (Icc 0 ℓ) y| ≤ 2 * b :=
          abs_le.2 ⟨by linarith, by linarith⟩
        calc _ ≤ 2 * b * (H₂ * d) := mul_le_mul this hl (abs_nonneg _) (by positivity)
          _ = 2 * b * H₂ * d := by ring
      have hgB : |iteratedDerivWithin 1 g (Icc 0 (h ℓ)) (h x) -
          iteratedDerivWithin 1 g (Icc 0 (h ℓ)) (h y)| ≤ G2 * (b * d) := by
        have hl := abs_sub_iter_le hg.1 hL (j := 1) (B := G2) (by norm_num)
          (fun t ht => hbg2 t ht) (hmap hxS) (hmap hyS)
        exact hl.trans (mul_le_mul_of_nonneg_left hab' hG20)
      have huv := abs_sub_iter_le hh hℓ (j := 2) (B := H₃) (by norm_num)
          (fun t ht => hb3 t ht) hxS hyS
      rw [iter2_comp (n := 2) le_rfl hℓ hL hg.1 hh2' hmap hxS,
        iter2_comp (n := 2) le_rfl hℓ hL hg.1 hh2' hmap hyS]
      set A1 := iteratedDerivWithin 2 g (Icc 0 (h ℓ)) (h x)
      set A2 := iteratedDerivWithin 2 g (Icc 0 (h ℓ)) (h y)
      set B1 := iteratedDerivWithin 1 g (Icc 0 (h ℓ)) (h x)
      set B2 := iteratedDerivWithin 1 g (Icc 0 (h ℓ)) (h y)
      set p := iteratedDerivWithin 1 h (Icc 0 ℓ) x
      set q := iteratedDerivWithin 1 h (Icc 0 ℓ) y
      set u := iteratedDerivWithin 2 h (Icc 0 ℓ) x
      set v := iteratedDerivWithin 2 h (Icc 0 ℓ) y
      have iden : A1 * p ^ 2 + B1 * u - (A2 * q ^ 2 + B2 * v) =
          (A1 - A2) * p ^ 2 + A2 * (p ^ 2 - q ^ 2) + (B1 - B2) * u + B2 * (u - v) := by ring
      have hA2 : |A2| ≤ G2 := hbg2 _ (hmap hyS)
      have hB2 : |B2| ≤ G1 := hbg1 _ (hmap hyS)
      have hu : |u| ≤ H₂ := hb2 x hxS
      have hp2 : p ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by linarith [hpx.1]) hpx.2 2
      have t2 : |A2 * (p ^ 2 - q ^ 2)| ≤ G2 * (2 * b * H₂ * d) := by
        rw [abs_mul]; exact mul_le_mul hA2 hpq (abs_nonneg _) hG20
      have t3 : |(B1 - B2) * u| ≤ G2 * (b * d) * H₂ := by
        rw [abs_mul]; exact mul_le_mul hgB hu (abs_nonneg _) (by positivity)
      have t4 : |B2 * (u - v)| ≤ G1 * (H₃ * d) := by
        rw [abs_mul]; exact mul_le_mul hB2 huv (abs_nonneg _) hG10
      have t1 : |(A1 - A2) * p ^ 2| = |A1 - A2| * p ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg p)]
      have hsum : |A1 * p ^ 2 + B1 * u - (A2 * q ^ 2 + B2 * v)| ≤
          |A1 - A2| * p ^ 2 + (3 * b * H₂ * G2 + H₃ * G1) * d := by
        rw [iden]
        have e1 := abs_add_le ((A1 - A2) * p ^ 2 + A2 * (p ^ 2 - q ^ 2) + (B1 - B2) * u)
          (B2 * (u - v))
        have e2 := abs_add_le ((A1 - A2) * p ^ 2 + A2 * (p ^ 2 - q ^ 2)) ((B1 - B2) * u)
        have e3 := abs_add_le ((A1 - A2) * p ^ 2) (A2 * (p ^ 2 - q ^ 2))
        rw [t1] at e3
        linarith
      -- Lipschitz ⟹ 𝒴 (P4)
      have hconv : x ^ (1 / 2 : ℝ) * d ≤ E * d ^ α := by
        have h1 := conv_lip (x := x) hxy (by linarith) hα.2.le
        have h2 : x ^ (3 / 2 - α) ≤ E := by
          rw [hEdef, show (1 - (α - 1 / 2)) = (3 / 2 - α) by ring]
          exact Real.rpow_le_rpow hx0.le hxl (by linarith)
        have := Real.rpow_nonneg hxy.le α
        exact h1.trans (mul_le_mul_of_nonneg_right h2 this)
      have hx12 : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
      have hdα : 0 ≤ d ^ α := Real.rpow_nonneg hxy.le α
      have hChe : y2sCh a b α = b ^ 2 * (b ^ α * (2 / a) ^ (1 / 2 : ℝ) *
          ((y2sN a b : ℕ) : ℝ) ^ (1 - α)) := by
        unfold y2sCh
        rw [Real.rpow_add hb, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
      have hK0 : 0 ≤ b ^ α * (2 / a) ^ (1 / 2 : ℝ) * ((y2sN a b : ℕ) : ℝ) ^ (1 - α) := by
        have := Real.rpow_nonneg hb.le α
        have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 / a) (1 / 2 : ℝ)
        have := Real.rpow_nonneg (Nat.cast_nonneg (y2sN a b) : (0 : ℝ) ≤ (y2sN a b : ℝ)) (1 - α)
        positivity
      have hLc : 0 ≤ 3 * b * H₂ * G2 + H₃ * G1 := by positivity
      calc x ^ (1 / 2 : ℝ) * |A1 * p ^ 2 + B1 * u - (A2 * q ^ 2 + B2 * v)|
          ≤ x ^ (1 / 2 : ℝ) * (|A1 - A2| * p ^ 2 + (3 * b * H₂ * G2 + H₃ * G1) * d) :=
            mul_le_mul_of_nonneg_left hsum hx12
        _ = p ^ 2 * (x ^ (1 / 2 : ℝ) * |A1 - A2|) +
              (3 * b * H₂ * G2 + H₃ * G1) * (x ^ (1 / 2 : ℝ) * d) := by ring
        _ ≤ b ^ 2 * ((b ^ α * (2 / a) ^ (1 / 2 : ℝ) * ((y2sN a b : ℕ) : ℝ) ^ (1 - α)) * Sg *
              d ^ α) + (3 * b * H₂ * G2 + H₃ * G1) * (E * d ^ α) := by
            gcongr
        _ = (y2sCh a b α * Sg + 3 * b * H₂ * E * G2 + E * H₃ * G1) * d ^ α := by
            rw [hChe]; ring)
  exact ⟨⟨hcomp, hsemi.1⟩, hC2, hsemi.2⟩

/-- Graph node GT-CT-Y2S, the assembled form for `ℓ ≤ 1`: under the
hypotheses of `gtCtY2s_master` and `ℓ ≤ 1`,
`‖g∘h‖_𝒴 ≤ C_Y(a,b,H₂,α)‖g‖_𝒴 + ℓ^(1−β)H₃‖g‖_C¹` with
`C_Y = max(B² + (1+3b)H₂, Ch(a,b,α))`, independent of `H₃` and `ℓ`. -/
theorem gtCtY2s_split {α a b H₂ H₃ ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (ha : 0 < a)
    (hab : a ≤ b) (hH₂ : 0 ≤ H₂) (hH₃ : 0 ≤ H₃) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) {g h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 3 h (Icc 0 ℓ)) (h0 : h 0 = 0)
    (hh' : ∀ x ∈ Icc (0 : ℝ) ℓ, a ≤ derivWithin h (Icc 0 ℓ) x ∧ derivWithin h (Icc 0 ℓ) x ≤ b)
    (hh2 : supNorm ℓ (iteratedDerivWithin 2 h (Icc 0 ℓ)) ≤ H₂)
    (hh3 : supNorm ℓ (iteratedDerivWithin 3 h (Icc 0 ℓ)) ≤ H₃)
    (hg : MemY α (h ℓ) g) :
    MemY α ℓ (g ∘ h) ∧
      yNorm α ℓ (g ∘ h) ≤ y2sCY a b H₂ α * yNorm α (h ℓ) g +
        ℓ ^ (1 - (α - 1 / 2)) * H₃ * ckNorm 1 (h ℓ) g := by
  obtain ⟨hmem, hC2, hS⟩ := gtCtY2s_master hα ha hab hH₂ hH₃ hℓ hh h0 hh' hh2 hh3 hg
  refine ⟨hmem, ?_⟩
  have hb : 0 < b := ha.trans_le hab
  set E := ℓ ^ (1 - (α - 1 / 2))
  have hE0 : 0 ≤ E := Real.rpow_nonneg hℓ.le _
  have hE1 : E ≤ 1 := Real.rpow_le_one hℓ.le hℓ1 (by linarith)
  set G := ckNorm 2 (h ℓ) g
  have hG0 : 0 ≤ G := ckNorm_nonneg
  have hSg0 : 0 ≤ ySemi α (h ℓ) g := ySemi_nonneg
  have hG2 : supNorm (h ℓ) (iteratedDerivWithin 2 g (Icc 0 (h ℓ))) ≤ G :=
    supNorm_le_ckNorm hg.1 le_rfl
  have hc1 : ContDiffOn ℝ 1 g (Icc 0 (h ℓ)) := hg.1.of_le (by norm_num)
  have hG1 : supNorm (h ℓ) (iteratedDerivWithin 1 g (Icc 0 (h ℓ))) ≤ ckNorm 1 (h ℓ) g :=
    supNorm_le_ckNorm hc1 le_rfl
  have hG10 : 0 ≤ supNorm (h ℓ) (iteratedDerivWithin 1 g (Icc 0 (h ℓ))) := supNorm_nonneg
  have hG20 : 0 ≤ supNorm (h ℓ) (iteratedDerivWithin 2 g (Icc 0 (h ℓ))) := supNorm_nonneg
  have hm1 : max 1 b ^ 2 + (1 + 3 * b) * H₂ ≤ y2sCY a b H₂ α := le_max_left _ _
  have hm2 : y2sCh a b α ≤ y2sCY a b H₂ α := le_max_right _ _
  have t1 : 3 * b * H₂ * E * supNorm (h ℓ) (iteratedDerivWithin 2 g (Icc 0 (h ℓ))) ≤
      3 * b * H₂ * G := by
    have : 0 ≤ 3 * b * H₂ := by positivity
    calc _ = 3 * b * H₂ * (E * supNorm (h ℓ) (iteratedDerivWithin 2 g (Icc 0 (h ℓ)))) := by ring
      _ ≤ 3 * b * H₂ * (1 * G) := by gcongr
      _ = _ := by ring
  have t2 : E * H₃ * supNorm (h ℓ) (iteratedDerivWithin 1 g (Icc 0 (h ℓ))) ≤
      E * H₃ * ckNorm 1 (h ℓ) g := by gcongr
  calc yNorm α ℓ (g ∘ h) = ckNorm 2 ℓ (g ∘ h) + ySemi α ℓ (g ∘ h) := rfl
    _ ≤ (max 1 b ^ 2 + H₂) * G + (y2sCh a b α * ySemi α (h ℓ) g + 3 * b * H₂ * G +
          E * H₃ * ckNorm 1 (h ℓ) g) := by linarith
    _ = (max 1 b ^ 2 + (1 + 3 * b) * H₂) * G + y2sCh a b α * ySemi α (h ℓ) g +
          E * H₃ * ckNorm 1 (h ℓ) g := by ring
    _ ≤ y2sCY a b H₂ α * G + y2sCY a b H₂ α * ySemi α (h ℓ) g + E * H₃ * ckNorm 1 (h ℓ) g := by
        gcongr
    _ = y2sCY a b H₂ α * yNorm α (h ℓ) g + E * H₃ * ckNorm 1 (h ℓ) g := by rw [yNorm]; ring

/-- Graph node GT-CT-Y2S ((S1)): for `a = ¼`, `b = 1`, `H₂ = 2`,
`C_Y(¼,1,2,α) ≤ 9` for every `α ≥ ½` (in particular for all `α ∈ (½,1)`). -/
theorem gtCtY2s_S1 {α : ℝ} (hα : 1 / 2 ≤ α) : y2sCY (1 / 4) 1 2 α ≤ 9 := by
  have hN : y2sN (1 / 4) 1 = 8 := by
    unfold y2sN
    rw [show (2 * 1 / (1 / 4) : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  have hCh : y2sCh (1 / 4) 1 α ≤ 8 := by
    unfold y2sCh
    rw [hN, Real.one_rpow, one_mul, show (2 / (1 / 4) : ℝ) = 8 by norm_num]
    push_cast
    rw [← Real.rpow_add (by norm_num)]
    calc (8 : ℝ) ^ (1 / 2 + (1 - α)) ≤ 8 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 8 := Real.rpow_one 8
  unfold y2sCY
  rw [max_le_iff]
  refine ⟨by norm_num, by linarith⟩

/-- Helper: `(1/c)^(2+α)(2/c)^½⌈2(1/c)/c⌉^(1−α) ≤ 3c^(−9/2)` for `c ∈ (0,1]`, `α ∈ (½,1)`
(: `c^(−α) ≤ c^(−1)`, `N^(1−α) ≤ N^½`, `N ≤ 3c^(−2)`). -/
theorem y2sCh_symm_le {α c : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hc : 0 < c) (hc1 : c ≤ 1) :
    y2sCh c (1 / c) α ≤ 3 * c ^ (-(9 / 2 : ℝ)) := by
  unfold y2sCh
  set N := y2sN c (1 / c)
  have hic : 1 ≤ 1 / c := by rw [le_div_iff₀ hc]; linarith
  have hNle : (N : ℝ) ≤ 3 * c ^ (-(2 : ℝ)) := by
    have h1 : (N : ℝ) < 2 * (1 / c) / c + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 2 * (1 / c) / c = 2 * c ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg hc.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    have h3 : 1 ≤ c ^ (-(2 : ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hc hc1 (by norm_num)
    linarith
  have hN1 : (1 : ℝ) ≤ N := by
    have : 2 * (1 / c) / c ≤ (N : ℝ) := Nat.le_ceil _
    have h4 : 2 ≤ 2 * (1 / c) / c := by
      rw [le_div_iff₀ hc]; nlinarith
    linarith
  -- (1/c)^(2+α) ≤ (1/c)^3
  have e1 : (1 / c) ^ (2 + α) ≤ (1 / c) ^ (3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hic (by linarith)
  -- N^(1−α) ≤ N^½ ≤ (3c^(−2))^½
  have e2 : (N : ℝ) ^ (1 - α) ≤ (3 * c ^ (-(2 : ℝ))) ^ (1 / 2 : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans
      (Real.rpow_le_rpow (by linarith) hNle (by norm_num))
  have hp1 := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 / c) (2 + α)
  have hp2 := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 / c) (1 / 2 : ℝ)
  have hp3 := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ N) (1 - α)
  have hstep : (1 / c) ^ (2 + α) * (2 / c) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 - α) ≤
      (1 / c) ^ (3 : ℝ) * (2 / c) ^ (1 / 2 : ℝ) * (3 * c ^ (-(2 : ℝ))) ^ (1 / 2 : ℝ) := by
    gcongr
  have hc3 : (1 / c) ^ (3 : ℝ) = c ^ (-(3 : ℝ)) := by
    rw [one_div, Real.inv_rpow hc.le, ← Real.rpow_neg hc.le]
  have hprod : 2 / c * (3 * c ^ (-(2 : ℝ))) = 6 * c ^ (-(3 : ℝ)) := by
    have : c ^ (-(3 : ℝ)) = c ^ (-(1 : ℝ)) * c ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_add hc]; norm_num
    rw [this, Real.rpow_neg_one]; field_simp; norm_num
  have hhalf : (c ^ (-(3 : ℝ))) ^ (1 / 2 : ℝ) = c ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_mul hc.le]; norm_num
  have h92 : c ^ (-(3 : ℝ)) * c ^ (-(3 / 2 : ℝ)) = c ^ (-(9 / 2 : ℝ)) := by
    rw [← Real.rpow_add hc]; norm_num
  have hval : (1 / c) ^ (3 : ℝ) * (2 / c) ^ (1 / 2 : ℝ) * (3 * c ^ (-(2 : ℝ))) ^ (1 / 2 : ℝ) =
      (6 : ℝ) ^ (1 / 2 : ℝ) * c ^ (-(9 / 2 : ℝ)) := by
    rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity), hprod,
      Real.mul_rpow (by norm_num) (by positivity), hhalf, hc3, ← h92]
    ring
  have h6 : (6 : ℝ) ^ (1 / 2 : ℝ) ≤ 3 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
  rw [hval] at hstep
  exact hstep.trans (mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg hc.le _))

/-- Graph node GT-CT-Y2S, symmetric form (C1-F2 quantifiers, `a = c`,
`b = 1/c`): `C_Y(c,H₂,α) := C_Y(c,c⁻¹,H₂,α) ≤ c^(−2) + 4c^(−1)H₂ + 3c^(−9/2)` for
`c ∈ (0,1]`, `H₂ ≥ 0`, `α ∈ (½,1)`. -/
theorem gtCtY2s_symm_bound {α c H₂ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hc : 0 < c) (hc1 : c ≤ 1)
    (hH₂ : 0 ≤ H₂) :
    y2sCY c (1 / c) H₂ α ≤ c ^ (-(2 : ℝ)) + 4 * c ^ (-(1 : ℝ)) * H₂ + 3 * c ^ (-(9 / 2 : ℝ)) := by
  have hic : 1 ≤ 1 / c := by rw [le_div_iff₀ hc]; linarith
  have hB : max 1 (1 / c) = c ^ (-(1 : ℝ)) := by
    rw [max_eq_right hic, Real.rpow_neg_one, one_div]
  have hc2 : (c ^ (-(1 : ℝ))) ^ 2 = c ^ (-(2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]; norm_num
  have hc1' : 1 ≤ c ^ (-(1 : ℝ)) := by rw [← hB]; exact le_max_left _ _
  have h9 : 0 ≤ 3 * c ^ (-(9 / 2 : ℝ)) := by positivity
  have h2 : 0 ≤ c ^ (-(2 : ℝ)) := by positivity
  unfold y2sCY
  rw [max_le_iff, hB, hc2]
  constructor
  · rw [show 1 / c = c ^ (-(1 : ℝ)) by rw [Real.rpow_neg_one, one_div]]
    have : H₂ ≤ c ^ (-(1 : ℝ)) * H₂ := le_mul_of_one_le_left hH₂ hc1'
    nlinarith
  · have := y2sCh_symm_le hα hc hc1
    have : 0 ≤ 4 * c ^ (-(1 : ℝ)) * H₂ := by positivity
    linarith

/-- Graph node GT-CT-Y2S, form requested by C1 with all quantifiers:
`∀ α ∈ (½,1), ∀ c ∈ (0,1], ∀ H₂ ≥ 0, ∃ C_Y < ∞` (here `C_Y = y2sCY c c⁻¹ H₂ α`, bounded by
`c^(−2) + 4c^(−1)H₂ + 3c^(−9/2)`) such that `∀ ℓ ∈ (0,1], ∀ H₃ ≥ 0, ∀ h ∈ C³([0,ℓ])` with
`h(0) = 0`, `c ≤ h′ ≤ c⁻¹`, `‖h‖_C² ≤ H₂`, `‖h‴‖ ≤ H₃`, `∀ g ∈ 𝒴_α([0,h(ℓ)])`:
`g∘h ∈ 𝒴_α([0,ℓ])` and `‖g∘h‖_𝒴 ≤ C_Y‖g‖_𝒴 + ℓ^(1−β)H₃‖g‖_C¹`. -/
theorem gtCtY2s_c1Form {α : ℝ} (hα : 1 / 2 < α ∧ α < 1) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    {H₂ : ℝ} (hH₂ : 0 ≤ H₂) :
    ∃ CY : ℝ, CY ≤ c ^ (-(2 : ℝ)) + 4 * c ^ (-(1 : ℝ)) * H₂ + 3 * c ^ (-(9 / 2 : ℝ)) ∧
      ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 → ∀ H₃ : ℝ, 0 ≤ H₃ → ∀ h : ℝ → ℝ,
        ContDiffOn ℝ 3 h (Icc 0 ℓ) → h 0 = 0 →
        (∀ x ∈ Icc (0 : ℝ) ℓ, c ≤ derivWithin h (Icc 0 ℓ) x ∧
          derivWithin h (Icc 0 ℓ) x ≤ c⁻¹) →
        ckNorm 2 ℓ h ≤ H₂ → supNorm ℓ (iteratedDerivWithin 3 h (Icc 0 ℓ)) ≤ H₃ →
        ∀ g : ℝ → ℝ, MemY α (h ℓ) g →
          MemY α ℓ (g ∘ h) ∧
            yNorm α ℓ (g ∘ h) ≤ CY * yNorm α (h ℓ) g +
              ℓ ^ (1 - (α - 1 / 2)) * H₃ * ckNorm 1 (h ℓ) g := by
  refine ⟨y2sCY c (1 / c) H₂ α, gtCtY2s_symm_bound hα hc hc1 hH₂, ?_⟩
  intro ℓ hℓ hℓ1 H₃ hH₃ h hh h0 hh' hh2 hh3 g hg
  have hcc : c ≤ 1 / c := by
    rw [le_div_iff₀ hc]; nlinarith
  exact gtCtY2s_split hα hc hcc hH₂ hH₃ hℓ hℓ1 hh h0
    (fun x hx => ⟨(hh' x hx).1, by rw [one_div]; exact (hh' x hx).2⟩)
    ((supNorm_le_ckNorm (k := 2) (hh.of_le (by norm_num)) le_rfl).trans hh2) hh3 hg

end Centre
end CriticalCollapse
