module

public import CriticalCollapse.Proofs.Gc217.Rechain

@[expose] public section

/-!
# Weighted pair estimate for `(d∘χ)′ = d′(χ)χ′` (CTX-GC(c))

Source: L.690, L.700 (step 2, re-chaining), L.705-707 (steps 5-6:
at level 1, `(d∘χ)′ = d′(χ)χ′` needs only `|χ″| ≤ C(K)`). Abstract one-variable form: `f = d′`
on `[0,ℓ]`, `χt` the translated inverse gauge on `[0,len]` with derivative `q`.
-/

namespace CriticalCollapse.Gc217

open Set

/-- CTX-GC(c), weighted pair step: if `f` satisfies the
model weighted bound `X^{1/2}|f X − f Y| ≤ W|X−Y|^α` (`|X−Y| ≤ X/2`) and `|f| ≤ s` on `[0,ℓ]`,
and `χt : [0,len] → [0,ℓ]` fixes `0`, is bi-Lipschitz with constants `2K`, `K/2`, and its
weight `q ∈ [0,Q_b]` is `Lq`-Lipschitz, with `len ≤ 2K`, then for `x ∈ (0,len]`,
`y ∈ [0,len]`, `0 < |x−y| ≤ x/2`:
`x^{1/2}|f(χt x)q(x) − f(χt y)q(y)| ≤ (c₁W + c₂s)|x−y|^α`,
`c₁ = (1+4K)(⌈2K²⌉₊+1)(1+K/2)Q_b`, `c₂ = (1+2K)Lq(1+2K)`. -/
theorem coneData_weighted_pair {f χt q : ℝ → ℝ} {K ℓ len W s Lq α Qb : ℝ}
    (hK : 0 < K) (hW : 0 ≤ W) (hs : 0 ≤ s) (hLq : 0 ≤ Lq) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hlen : len ≤ 2*K)
    (hpair : ∀ X ∈ Ioc 0 ℓ, ∀ Y ∈ Icc 0 ℓ, 0 < |X-Y| → |X-Y| ≤ X/2 →
      X^(1/2:ℝ) * |f X - f Y| ≤ W * |X-Y|^α)
    (hfs : ∀ Y ∈ Icc 0 ℓ, |f Y| ≤ s)
    (hmap : MapsTo χt (Icc 0 len) (Icc 0 ℓ)) (h0 : χt 0 = 0)
    (hbi : ∀ x ∈ Icc 0 len, ∀ y ∈ Icc 0 len,
      |x-y| ≤ 2*K * abs (χt x - χt y) ∧ abs (χt x - χt y) ≤ K/2 * |x-y|)
    (hq : ∀ x ∈ Icc 0 len, 0 ≤ q x ∧ q x ≤ Qb)
    (hqlip : ∀ x ∈ Icc 0 len, ∀ y ∈ Icc 0 len, |q x - q y| ≤ Lq * |x-y|)
    {x y : ℝ} (hx : x ∈ Ioc 0 len) (hy : y ∈ Icc 0 len) (hxy0 : 0 < |x-y|) (hxy : |x-y| ≤ x/2) :
    x^(1/2:ℝ) * |f (χt x) * q x - f (χt y) * q y| ≤
      ((1+4*K)*((⌈2*K^2⌉₊ + 1 : ℕ) : ℝ)*(1+K/2)*Qb*W + (1+2*K)*Lq*(1+2*K)*s) * |x-y|^α := by
  have hxI : x ∈ Icc 0 len := ⟨hx.1.le, hx.2⟩
  have h0I : (0:ℝ) ∈ Icc 0 len := ⟨le_rfl, hx.1.le.trans hx.2⟩
  have hXm := hmap hxI
  have hYm := hmap hy
  -- lower bounds on the images
  have hyx : x/2 ≤ y := by
    have := (abs_le.mp hxy).2; linarith
  have hX : x/(2*K) ≤ χt x := by
    have h := (hbi x hxI 0 h0I).1
    rw [h0, sub_zero, sub_zero, abs_of_pos hx.1, abs_of_nonneg hXm.1] at h
    rw [div_le_iff₀ (by positivity)]; linarith
  have hY : x/(4*K) ≤ χt y := by
    have h := (hbi y hy 0 h0I).1
    rw [h0, sub_zero, sub_zero, abs_of_nonneg hy.1, abs_of_nonneg hYm.1] at h
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hXpos : 0 < χt x := (div_pos hx.1 (by positivity) : 0 < x/(2*K)).trans_le hX
  have hYpos : 0 < χt y := (div_pos hx.1 (by positivity) : 0 < x/(4*K)).trans_le hY
  have hm : x/(4*K) ≤ min (χt x) (χt y) := by
    refine le_min ?_ hY
    refine le_trans ?_ hX
    exact div_le_div_of_nonneg_left hx.1.le (by positivity) (by linarith)
  have hdXY := (hbi x hxI y hy).2
  have hκ : |χt x - χt y| ≤ K^2 * min (χt x) (χt y) := by
    calc |χt x - χt y| ≤ K/2 * |x-y| := hdXY
      _ ≤ K/2 * (x/2) := by gcongr
      _ = K^2 * (x/(4*K)) := by field_simp; ring
      _ ≤ K^2 * min (χt x) (χt y) := by gcongr
  have hrc := weighted_rechain (f := f) (L := ℓ) hW hα0 hpair ⟨hXpos, hXm.2⟩ ⟨hYpos, hYm.2⟩ hκ
  -- weight comparison
  have hxw : x^(1/2:ℝ) ≤ (1+4*K) * (min (χt x) (χt y))^(1/2:ℝ) := by
    have h1 : x ≤ 4*K * min (χt x) (χt y) := by
      rw [div_le_iff₀ (by positivity)] at hm; linarith
    calc x^(1/2:ℝ) ≤ (4*K * min (χt x) (χt y))^(1/2:ℝ) :=
          Real.rpow_le_rpow hx.1.le h1 (by norm_num)
      _ = (4*K)^(1/2:ℝ) * (min (χt x) (χt y))^(1/2:ℝ) :=
          Real.mul_rpow (by positivity) (le_min hXpos.le hYpos.le)
      _ ≤ (1+4*K) * (min (χt x) (χt y))^(1/2:ℝ) := by
          gcongr
          exact rpow_le_one_add (by positivity) (by norm_num) (by norm_num)
  have hpowXY : |χt x - χt y|^α ≤ (1+K/2) * |x-y|^α := by
    calc |χt x - χt y|^α ≤ (K/2 * |x-y|)^α := Real.rpow_le_rpow (abs_nonneg _) hdXY hα0
      _ = (K/2)^α * |x-y|^α := Real.mul_rpow (by positivity) (abs_nonneg _)
      _ ≤ (1+K/2) * |x-y|^α := by
          gcongr
          exact rpow_le_one_add (by positivity) hα0 hα1
  set N : ℝ := ((⌈2*K^2⌉₊ + 1 : ℕ) : ℝ) with hN
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  -- first term
  have hT1 : x^(1/2:ℝ) * (|f (χt x) - f (χt y)| * q x) ≤
      (1+4*K)*N*(1+K/2)*Qb*W * |x-y|^α := by
    have hq0 := hq x hxI
    have hm12 : 0 ≤ (min (χt x) (χt y))^(1/2:ℝ) := Real.rpow_nonneg (le_min hXpos.le hYpos.le) _
    have hrc' : (min (χt x) (χt y))^(1/2:ℝ) * |f (χt x) - f (χt y)| ≤ N * W * |χt x - χt y|^α :=
      hrc
    calc x^(1/2:ℝ) * (|f (χt x) - f (χt y)| * q x)
        ≤ ((1+4*K) * (min (χt x) (χt y))^(1/2:ℝ)) * (|f (χt x) - f (χt y)| * Qb) :=
          mul_le_mul hxw (mul_le_mul_of_nonneg_left hq0.2 (abs_nonneg _))
            (mul_nonneg (abs_nonneg _) hq0.1) (by positivity)
      _ = (1+4*K) * ((min (χt x) (χt y))^(1/2:ℝ) * |f (χt x) - f (χt y)|) * Qb := by ring
      _ ≤ (1+4*K) * (N * W * |χt x - χt y|^α) * Qb := by
          have hQb : 0 ≤ Qb := hq0.1.trans hq0.2
          gcongr
      _ ≤ (1+4*K) * (N * W * ((1+K/2) * |x-y|^α)) * Qb := by
          have hQb : 0 ≤ Qb := hq0.1.trans hq0.2
          gcongr
      _ = (1+4*K)*N*(1+K/2)*Qb*W * |x-y|^α := by ring
  -- second term
  have hxl : x ≤ 2*K := hx.2.trans hlen
  have hx12 : x^(1/2:ℝ) ≤ 1+2*K := by
    have := rpow_le_one_add (β := 1/2) hx.1.le (by norm_num) (by norm_num)
    linarith
  have hd12 : |x-y| ≤ (1+2*K) * |x-y|^α := by
    have hsplit : |x-y| = |x-y|^(1-α) * |x-y|^α := by
      rw [← Real.rpow_add hxy0, sub_add_cancel, Real.rpow_one]
    have hdl : |x-y| ≤ 2*K := by
      rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hx.1, hx.2]
    have h1 : |x-y|^(1-α) ≤ 1+2*K := by
      have := rpow_le_one_add (abs_nonneg (x-y)) (by linarith : 0 ≤ 1-α) (by linarith : 1-α ≤ 1)
      linarith
    calc |x-y| = |x-y|^(1-α) * |x-y|^α := hsplit
      _ ≤ (1+2*K) * |x-y|^α := by gcongr
  have hT2 : x^(1/2:ℝ) * (|f (χt y)| * |q x - q y|) ≤ (1+2*K)*Lq*(1+2*K)*s * |x-y|^α := by
    calc x^(1/2:ℝ) * (|f (χt y)| * |q x - q y|) ≤ (1+2*K) * (s * (Lq * |x-y|)) := by
          gcongr
          · exact hfs _ hYm
          · exact hqlip x hxI y hy
      _ ≤ (1+2*K) * (s * (Lq * ((1+2*K) * |x-y|^α))) := by gcongr
      _ = (1+2*K)*Lq*(1+2*K)*s * |x-y|^α := by ring
  have hsplit : |f (χt x) * q x - f (χt y) * q y| ≤
      |f (χt x) - f (χt y)| * q x + |f (χt y)| * |q x - q y| := by
    have he : f (χt x) * q x - f (χt y) * q y = (f (χt x) - f (χt y)) * q x + f (χt y) * (q x - q y) := by
      ring
    rw [he]
    calc _ ≤ |(f (χt x) - f (χt y)) * q x| + |f (χt y) * (q x - q y)| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (hq x hxI).1]
  have hx0 : 0 ≤ x^(1/2:ℝ) := Real.rpow_nonneg hx.1.le _
  calc x^(1/2:ℝ) * |f (χt x) * q x - f (χt y) * q y|
      ≤ x^(1/2:ℝ) * (|f (χt x) - f (χt y)| * q x + |f (χt y)| * |q x - q y|) :=
        mul_le_mul_of_nonneg_left hsplit hx0
    _ = x^(1/2:ℝ) * (|f (χt x) - f (χt y)| * q x) + x^(1/2:ℝ) * (|f (χt y)| * |q x - q y|) := by ring
    _ ≤ _ := by linarith [hT1, hT2]

end CriticalCollapse.Gc217
