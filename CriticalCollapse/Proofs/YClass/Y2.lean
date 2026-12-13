module

public import CriticalCollapse.Proofs.YClass.Basic
public import Mathlib.Tactic.IntervalCases

/-!
# GT-CT-Y2: reparametrisation of `𝒴_α` data by `C³` maps (`½ ≤ h′ ≤ 2`)

Source: L.126–136. Only the range `½ ≤ h′ ≤ 2`, as
stated. The ε-refinement (L.129) is not proved here: it is false as written (see the
handoff).
-/

@[expose] public section

namespace CriticalCollapse
namespace YClass

open Set

/-- Four-term splitting of `(g∘h)″(x) − (g∘h)″(y)`. -/
theorem y2_four_term {A1 A2 B1 B2 p q u v G H d : ℝ} (hG : 0 ≤ G)
    (hA2 : |A2| ≤ G) (hpq : |p ^ 2 - q ^ 2| ≤ 4 * H * d) (hB : |B1 - B2| ≤ 2 * G * d)
    (hu : |u| ≤ H) (hB2 : |B2| ≤ G) (huv : |u - v| ≤ H * d) :
    |A1 * p ^ 2 + B1 * u - (A2 * q ^ 2 + B2 * v)| ≤ |A1 - A2| * p ^ 2 + 7 * H * G * d := by
  have iden : A1 * p ^ 2 + B1 * u - (A2 * q ^ 2 + B2 * v) =
      (A1 - A2) * p ^ 2 + A2 * (p ^ 2 - q ^ 2) + (B1 - B2) * u + B2 * (u - v) := by ring
  have t2 : |A2 * (p ^ 2 - q ^ 2)| ≤ G * (4 * H * d) := by
    rw [abs_mul]; exact mul_le_mul hA2 hpq (abs_nonneg _) hG
  have t3 : |(B1 - B2) * u| ≤ 2 * G * d * H := by
    rw [abs_mul]; exact mul_le_mul hB hu (abs_nonneg _) ((abs_nonneg _).trans hB)
  have t4 : |B2 * (u - v)| ≤ G * (H * d) := by
    rw [abs_mul]; exact mul_le_mul hB2 huv (abs_nonneg _) hG
  have t1 : |(A1 - A2) * p ^ 2| = |A1 - A2| * p ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg p)]
  rw [iden]
  calc _ ≤ |(A1 - A2) * p ^ 2 + A2 * (p ^ 2 - q ^ 2) + (B1 - B2) * u| + |B2 * (u - v)| :=
        abs_add_le _ _
    _ ≤ |(A1 - A2) * p ^ 2 + A2 * (p ^ 2 - q ^ 2)| + |(B1 - B2) * u| + |B2 * (u - v)| := by
        gcongr; exact abs_add_le _ _
    _ ≤ |(A1 - A2) * p ^ 2| + |A2 * (p ^ 2 - q ^ 2)| + |(B1 - B2) * u| + |B2 * (u - v)| := by
        gcongr; exact abs_add_le _ _
    _ ≤ |A1 - A2| * p ^ 2 + G * (4 * H * d) + 2 * G * d * H + G * (H * d) := by
        rw [t1]; linarith
    _ = _ := by ring

/-- `(4:ℝ)^½ = 2`. -/
theorem four_rpow_half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Graph node GT-CT-Y2 (proof L.131–135), in the stated range
`½ ≤ h′ ≤ 2`: let `α ∈ (½,1)`, `h ∈ C³([0,ℓ])` with `h(0) = 0`, `½ ≤ h′ ≤ 2` on `[0,ℓ]` and
`‖h‖_C³ ≤ H`, and `g ∈ 𝒴_α([0,h(ℓ)])`. Then `g∘h ∈ 𝒴_α([0,ℓ])` and
`‖g∘h‖_𝒴 ≤ C(H)‖g‖_𝒴` with `C(H) = 2⁴(1+H)³`. -/
theorem gtCtY2_reparam {α ℓ H : ℝ} (hα : 1 / 2 < α ∧ α < 1) {g h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 3 h (Icc 0 ℓ)) (h0 : h 0 = 0)
    (hh' : ∀ x ∈ Icc (0 : ℝ) ℓ, 1 / 2 ≤ derivWithin h (Icc 0 ℓ) x ∧
      derivWithin h (Icc 0 ℓ) x ≤ 2)
    (hH : ckNorm 3 ℓ h ≤ H) (hg : MemY α (h ℓ) g) :
    MemY α ℓ (g ∘ h) ∧ yNorm α ℓ (g ∘ h) ≤ 2 ^ 4 * (1 + H) ^ 3 * yNorm α (h ℓ) g := by
  have hH0 : 0 ≤ H := ckNorm_nonneg.trans hH
  rcases lt_trichotomy ℓ 0 with hneg | hzero | hℓ
  · -- empty interval: both sides are trivial
    have hE : Icc (0 : ℝ) ℓ = ∅ := Icc_eq_empty (by linarith)
    have hck : ckNorm 2 ℓ (g ∘ h) = 0 := by
      refine le_antisymm (ckNorm_le le_rfl ?_) ckNorm_nonneg
      intro j _ x hx; rw [hE] at hx; exact absurd hx (notMem_empty x)
    refine ⟨⟨by rw [hE]; exact contDiffOn_empty, by
      rw [wSet_eq_empty hneg.le]; exact bddAbove_empty⟩, ?_⟩
    rw [yNorm, hck, ySemi, wSemi_eq_zero hneg.le, add_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith) 3)) yNorm_nonneg
  · exfalso
    subst hzero
    have := (hh' 0 ⟨le_rfl, le_rfl⟩).1
    rw [derivWithin_Icc_self_zero] at this
    norm_num at this
  -- the main case `ℓ > 0`
  have hS : ∀ x ∈ Icc (0 : ℝ) ℓ, x ∈ Icc (0 : ℝ) ℓ := fun _ h => h
  have hdh : DifferentiableOn ℝ h (Icc 0 ℓ) := hh.differentiableOn (by norm_num)
  have hlow : ∀ x ∈ Icc (0 : ℝ) ℓ, x / 2 ≤ h x := by
    intro x hx
    have := mul_sub_le_sub_of_le_deriv hdh (fun t ht => (hh' t ht).1) le_rfl hx.1 hx.2
    rw [h0] at this; linarith
  have hmono : ∀ x ∈ Icc (0 : ℝ) ℓ, h x ≤ h ℓ := by
    intro x hx
    have := mul_sub_le_sub_of_le_deriv hdh (fun t ht => (hh' t ht).1) hx.1 hx.2 le_rfl
    linarith [hx.2]
  have hL : 0 < h ℓ := by linarith [hlow ℓ ⟨hℓ.le, le_rfl⟩]
  have hmap : MapsTo h (Icc 0 ℓ) (Icc 0 (h ℓ)) := fun x hx =>
    ⟨by linarith [hlow x hx, hx.1], hmono x hx⟩
  -- pointwise bounds on `h`
  have hbh : ∀ j ≤ 3, ∀ x ∈ Icc (0 : ℝ) ℓ, |iteratedDerivWithin j h (Icc 0 ℓ) x| ≤ H :=
    fun j hj x hx => (abs_le_ckNorm hh hj hx).trans hH
  have hℓH : ℓ ≤ 2 * H := by
    have := hbh 0 (by norm_num) ℓ ⟨hℓ.le, le_rfl⟩
    rw [iteratedDerivWithin_zero] at this
    linarith [le_abs_self (h ℓ), hlow ℓ ⟨hℓ.le, le_rfl⟩]
  have hp : ∀ x ∈ Icc (0 : ℝ) ℓ, 1 / 2 ≤ iteratedDerivWithin 1 h (Icc 0 ℓ) x ∧
      iteratedDerivWithin 1 h (Icc 0 ℓ) x ≤ 2 := by
    intro x hx; rw [iteratedDerivWithin_one]; exact hh' x hx
  -- bounds on `g`
  set G := ckNorm 2 (h ℓ) g with hGdef
  set Sg := ySemi α (h ℓ) g with hSgdef
  have hG0 : 0 ≤ G := ckNorm_nonneg
  have hSg0 : 0 ≤ Sg := ySemi_nonneg
  have hbg : ∀ j ≤ 2, ∀ z ∈ Icc (0 : ℝ) (h ℓ), |iteratedDerivWithin j g (Icc 0 (h ℓ)) z| ≤ G :=
    fun j hj z hz => abs_le_ckNorm hg.1 hj hz
  have hh2 : ContDiffOn ℝ 2 h (Icc 0 ℓ) := hh.of_le (by norm_num)
  have hcomp : ContDiffOn ℝ 2 (g ∘ h) (Icc 0 ℓ) := hg.1.comp hh2 hmap
  -- (1) the `C²` part
  have hC2 : ckNorm 2 ℓ (g ∘ h) ≤ (4 + H) * G := by
    refine ckNorm_le (by positivity) fun j hj x hx => ?_
    have hpx := hp x hx
    have hp2 : |iteratedDerivWithin 1 h (Icc 0 ℓ) x| ≤ 2 := abs_le.2 ⟨by linarith, hpx.2⟩
    interval_cases j
    · rw [iteratedDerivWithin_zero, Function.comp_apply]
      have := hbg 0 (by norm_num) (h x) (hmap hx)
      rw [iteratedDerivWithin_zero] at this
      nlinarith
    · rw [iter1_comp (n := 2) (by norm_num) hg.1 hh2 hmap hx, abs_mul]
      have := hbg 1 (by norm_num) (h x) (hmap hx)
      have := abs_nonneg (iteratedDerivWithin 1 g (Icc 0 (h ℓ)) (h x))
      nlinarith
    · rw [iter2_comp (n := 2) le_rfl hℓ hL hg.1 hh2 hmap hx]
      have hA := hbg 2 (by norm_num) (h x) (hmap hx)
      have hB := hbg 1 (by norm_num) (h x) (hmap hx)
      have hu := hbh 2 (by norm_num) x hx
      have hsq : iteratedDerivWithin 1 h (Icc 0 ℓ) x ^ 2 ≤ 4 := by nlinarith
      calc _ ≤ |iteratedDerivWithin 2 g (Icc 0 (h ℓ)) (h x) *
              iteratedDerivWithin 1 h (Icc 0 ℓ) x ^ 2| +
            |iteratedDerivWithin 1 g (Icc 0 (h ℓ)) (h x) *
              iteratedDerivWithin 2 h (Icc 0 ℓ) x| := abs_add_le _ _
        _ ≤ G * 4 + G * H := by
            rw [abs_mul, abs_mul,
              abs_of_nonneg (sq_nonneg (iteratedDerivWithin 1 h (Icc 0 ℓ) x))]
            exact add_le_add (mul_le_mul hA hsq (sq_nonneg _) hG0)
              (mul_le_mul hB hu (abs_nonneg _) hG0)
        _ = (4 + H) * G := by ring
  -- (2) the weighted seminorm
  have hCs : 0 ≤ 16 * H ^ 2 * Sg + 7 * H * (1 + 2 * H) * G := by positivity
  have hsemi := wSemi_le (m := 2) (α := α) (ℓ := ℓ) (f := g ∘ h) hCs
    (fun x y hx0 hxl hy0 hyl hxy hxy2 => by
      have hxS : x ∈ Icc (0 : ℝ) ℓ := ⟨hx0.le, hxl⟩
      have hyS : y ∈ Icc (0 : ℝ) ℓ := ⟨hy0, hyl⟩
      have hyx : x / 2 ≤ y := by linarith [le_abs_self (x - y)]
      -- `|h x − h y| ≤ 2 |x - y|`
      have hab : |h x - h y| ≤ 2 * |x - y| := by
        have := abs_sub_iter_le hh hℓ (j := 0) (B := 2) (by norm_num) (fun t ht => by
          rw [zero_add]; exact abs_le.2 ⟨by linarith [(hp t ht).1], (hp t ht).2⟩) hxS hyS
        simpa only [iteratedDerivWithin_zero] using this
      -- chaining for `g″` (8 steps, bases `≥ x/4`)
      have hchain := chain_bound (G := iteratedDerivWithin 2 g (Icc 0 (h ℓ))) (L := h ℓ)
        (S := Sg) (α := α) (m := x / 4) (X := h x) (Y := h y) (n := 8) (by norm_num) hSg0
        (by linarith)
        (fun z w hz hzL hw hwL hzw hzw2 => le_wSemi hg.2 hz hzL hw hwL hzw hzw2)
        (by linarith [hlow x hxS]) (by linarith [hlow y hyS]) (hmono x hxS) (hmono y hyS)
        (by push_cast; linarith)
      have hstep8 : (|h x - h y| / (8 : ℕ)) ^ α ≤ |x - y| ^ α :=
        Real.rpow_le_rpow (by positivity) (by push_cast; linarith [abs_nonneg (h x - h y)])
          (by linarith)
      have hx4 : (x / 4) ^ (1 / 2 : ℝ) = x ^ (1 / 2 : ℝ) / 2 := by
        rw [Real.div_rpow hx0.le (by norm_num), four_rpow_half]
      have hT1 : x ^ (1 / 2 : ℝ) * |iteratedDerivWithin 2 g (Icc 0 (h ℓ)) (h x) -
          iteratedDerivWithin 2 g (Icc 0 (h ℓ)) (h y)| ≤ 16 * Sg * |x - y| ^ α := by
        rw [hx4] at hchain
        push_cast at hchain hstep8
        nlinarith
      -- the four-term splitting
      have hpx := hp x hxS
      have hpy := hp y hyS
      have hpq : |iteratedDerivWithin 1 h (Icc 0 ℓ) x ^ 2 - iteratedDerivWithin 1 h (Icc 0 ℓ) y ^ 2|
          ≤ 4 * H * |x - y| := by
        have hl := abs_sub_iter_le hh hℓ (j := 1) (B := H) (by norm_num)
          (fun t ht => hbh 2 (by norm_num) t ht) hxS hyS
        rw [sq_sub_sq, abs_mul]
        have : |iteratedDerivWithin 1 h (Icc 0 ℓ) x + iteratedDerivWithin 1 h (Icc 0 ℓ) y| ≤ 4 :=
          abs_le.2 ⟨by linarith, by linarith⟩
        calc _ ≤ 4 * (H * |x - y|) := mul_le_mul this hl (abs_nonneg _) (by norm_num)
          _ = 4 * H * |x - y| := by ring
      have hB : |iteratedDerivWithin 1 g (Icc 0 (h ℓ)) (h x) -
          iteratedDerivWithin 1 g (Icc 0 (h ℓ)) (h y)| ≤ 2 * G * |x - y| := by
        have hl := abs_sub_iter_le hg.1 hL (j := 1) (B := G) (by norm_num)
          (fun t ht => hbg 2 (by norm_num) t ht) (hmap hxS) (hmap hyS)
        calc _ ≤ G * |h x - h y| := hl
          _ ≤ G * (2 * |x - y|) := mul_le_mul_of_nonneg_left hab hG0
          _ = 2 * G * |x - y| := by ring
      have huv := abs_sub_iter_le hh hℓ (j := 2) (B := H) (by norm_num)
          (fun t ht => hbh 3 (by norm_num) t ht) hxS hyS
      have h4 := y2_four_term (A1 := iteratedDerivWithin 2 g (Icc 0 (h ℓ)) (h x)) hG0
        (hbg 2 (by norm_num) (h y) (hmap hyS)) hpq hB
        (hbh 2 (by norm_num) x hxS) (hbg 1 (by norm_num) (h y) (hmap hyS)) huv
      rw [iter2_comp (n := 2) le_rfl hℓ hL hg.1 hh2 hmap hxS,
        iter2_comp (n := 2) le_rfl hℓ hL hg.1 hh2 hmap hyS]
      -- `p² ≤ H²`
      have hp2 : iteratedDerivWithin 1 h (Icc 0 ℓ) x ^ 2 ≤ H ^ 2 := by
        have := hbh 1 (by norm_num) x hxS
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
      -- Lipschitz ⟹ 𝒴
      have hconv : x ^ (1 / 2 : ℝ) * |x - y| ≤ (1 + 2 * H) * |x - y| ^ α := by
        have h1 := conv_lip (x := x) hxy (by linarith) hα.2.le
        have h2 := rpow_le_one_add hx0.le (p := 3 / 2 - α) (by linarith) (by linarith)
        have := Real.rpow_nonneg hxy.le α
        calc _ ≤ x ^ (3 / 2 - α) * |x - y| ^ α := h1
          _ ≤ (1 + 2 * H) * |x - y| ^ α := by
              apply mul_le_mul_of_nonneg_right _ this; linarith
      have hx12 : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
      have hdα : 0 ≤ |x - y| ^ α := Real.rpow_nonneg hxy.le α
      calc _ ≤ x ^ (1 / 2 : ℝ) * (|iteratedDerivWithin 2 g (Icc 0 (h ℓ)) (h x) -
              iteratedDerivWithin 2 g (Icc 0 (h ℓ)) (h y)| *
              iteratedDerivWithin 1 h (Icc 0 ℓ) x ^ 2 + 7 * H * G * |x - y|) :=
            mul_le_mul_of_nonneg_left h4 hx12
        _ = iteratedDerivWithin 1 h (Icc 0 ℓ) x ^ 2 * (x ^ (1 / 2 : ℝ) *
              |iteratedDerivWithin 2 g (Icc 0 (h ℓ)) (h x) -
                iteratedDerivWithin 2 g (Icc 0 (h ℓ)) (h y)|) +
              7 * H * G * (x ^ (1 / 2 : ℝ) * |x - y|) := by ring
        _ ≤ H ^ 2 * (16 * Sg * |x - y| ^ α) + 7 * H * G * ((1 + 2 * H) * |x - y| ^ α) := by
            gcongr
        _ = (16 * H ^ 2 * Sg + 7 * H * (1 + 2 * H) * G) * |x - y| ^ α := by ring)
  refine ⟨⟨hcomp, hsemi.1⟩, ?_⟩
  -- (3) assemble
  have k1 : (4 + H) + 7 * H * (1 + 2 * H) ≤ 2 ^ 4 * (1 + H) ^ 3 := by
    nlinarith [pow_nonneg hH0 2, pow_nonneg hH0 3]
  have k2 : 16 * H ^ 2 ≤ 2 ^ 4 * (1 + H) ^ 3 := by
    nlinarith [pow_nonneg hH0 2, pow_nonneg hH0 3]
  have hsemi2 : ySemi α ℓ (g ∘ h) ≤ 16 * H ^ 2 * Sg + 7 * H * (1 + 2 * H) * G := hsemi.2
  calc yNorm α ℓ (g ∘ h) = ckNorm 2 ℓ (g ∘ h) + ySemi α ℓ (g ∘ h) := rfl
    _ ≤ (4 + H) * G + (16 * H ^ 2 * Sg + 7 * H * (1 + 2 * H) * G) := add_le_add hC2 hsemi2
    _ = ((4 + H) + 7 * H * (1 + 2 * H)) * G + 16 * H ^ 2 * Sg := by ring
    _ ≤ 2 ^ 4 * (1 + H) ^ 3 * G + 2 ^ 4 * (1 + H) ^ 3 * Sg := by gcongr
    _ = 2 ^ 4 * (1 + H) ^ 3 * yNorm α (h ℓ) g := by rw [yNorm]; ring

end YClass
end CriticalCollapse
