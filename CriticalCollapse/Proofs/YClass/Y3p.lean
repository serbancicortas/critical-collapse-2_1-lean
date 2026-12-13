module

public import CriticalCollapse.Proofs.YClass.Basic
public import Mathlib.Tactic.IntervalCases

/-!
# CTX-Y3′: composition differences in `𝒴¹`

Source: L.173–191 (statement L.175–179, proof L.181–187,
hypothesis `‖ϱ_i″‖ ≤ 2` L.191); the class `𝒴¹_α` is.
-/

@[expose] public section

namespace CriticalCollapse
namespace YClass

open Set

/-- `(8:ℝ)^½ ≤ 8^α` for `α ≥ ½`. -/
theorem eight_rpow_half_le {α : ℝ} (hα : 1 / 2 ≤ α) : (8 : ℝ) ^ (1 / 2 : ℝ) ≤ 8 ^ α :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) hα


/-- Helper: convex combinations of points of `[0,ρ]` lie in `[0,ρ]`. -/
theorem y3p_affine_mem {a b ρ s : ℝ} (ha : a ∈ Icc (0 : ℝ) ρ) (hb : b ∈ Icc (0 : ℝ) ρ)
    (hs : s ∈ Icc (0 : ℝ) 1) : b + s * (a - b) ∈ Icc (0 : ℝ) ρ := by
  have h1 := mul_nonneg hs.1 ha.1
  have h2 := mul_nonneg (sub_nonneg.2 hs.2) hb.1
  have h3 := mul_le_mul_of_nonneg_left ha.2 hs.1
  have h4 := mul_le_mul_of_nonneg_left hb.2 (sub_nonneg.2 hs.2)
  constructor <;> nlinarith

/-- CTX-Y3′ step 2: chaining in 8 steps of length `≤ x/16` with bases
`≥ x/8` gives `x^½|φ″(A) − φ″(B)| ≤ 8^(3/2−α)[φ]_𝒴 d^α ≤ 8[φ]_𝒴 d^α`. -/
theorem y3p_chain {α ρs x d : ℝ} (hα : 1 / 2 < α ∧ α < 1) {φ : ℝ → ℝ} (hφ : MemY α ρs φ)
    (hx : 0 < x) (hd : 0 < d) (hdx : d ≤ x / 2) {A B : ℝ} (hA : x / 8 ≤ A) (hB : x / 8 ≤ B)
    (hAL : A ≤ ρs) (hBL : B ≤ ρs) (hAB : |A - B| ≤ d) :
    x ^ (1 / 2 : ℝ) * |iteratedDerivWithin 2 φ (Icc 0 ρs) A -
      iteratedDerivWithin 2 φ (Icc 0 ρs) B| ≤ 8 * ySemi α ρs φ * d ^ α := by
  have hSφ0 : 0 ≤ ySemi α ρs φ := ySemi_nonneg
  have hc := chain_bound (G := iteratedDerivWithin 2 φ (Icc 0 ρs)) (L := ρs)
    (S := ySemi α ρs φ) (α := α) (m := x / 8) (X := A) (Y := B) (n := 8) (by norm_num) hSφ0
    (by linarith)
    (fun z w hz hzL hw hwL hzw hzw2 => le_wSemi hφ.2 hz hzL hw hwL hzw hzw2)
    hA hB hAL hBL (by push_cast; linarith)
  push_cast at hc
  have hs : (|A - B| / 8) ^ α ≤ d ^ α / 8 ^ α := by
    rw [← Real.div_rpow hd.le (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  have h8 : (x / 8) ^ (1 / 2 : ℝ) = x ^ (1 / 2 : ℝ) / 8 ^ (1 / 2 : ℝ) :=
    Real.div_rpow hx.le (by norm_num) _
  have h8pos : (0 : ℝ) < 8 ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have h8α : (0 : ℝ) < 8 ^ α := Real.rpow_pos_of_pos (by norm_num) _
  have hle := eight_rpow_half_le hα.1.le
  rw [h8] at hc
  set Δφ := |iteratedDerivWithin 2 φ (Icc 0 ρs) A - iteratedDerivWithin 2 φ (Icc 0 ρs) B|
  set Sφ := ySemi α ρs φ
  have h1 : x ^ (1 / 2 : ℝ) * Δφ ≤ 8 ^ (1 / 2 : ℝ) * (8 * (Sφ * (d ^ α / 8 ^ α))) := by
    have : x ^ (1 / 2 : ℝ) / 8 ^ (1 / 2 : ℝ) * Δφ ≤ 8 * (Sφ * (d ^ α / 8 ^ α)) :=
      hc.trans (by gcongr)
    rw [div_mul_eq_mul_div, div_le_iff₀ h8pos] at this
    linarith
  have h2 : 8 ^ (1 / 2 : ℝ) * (8 * (Sφ * (d ^ α / 8 ^ α))) ≤ 8 * Sφ * d ^ α := by
    rw [show 8 ^ (1 / 2 : ℝ) * (8 * (Sφ * (d ^ α / 8 ^ α))) =
        (8 * Sφ * d ^ α) * (8 ^ (1 / 2 : ℝ) / 8 ^ α) by field_simp]
    have : 8 ^ (1 / 2 : ℝ) / 8 ^ α ≤ (1 : ℝ) := (div_le_one h8α).2 hle
    have h0 : 0 ≤ 8 * Sφ * d ^ α := by
      have := Real.rpow_nonneg hd.le α
      positivity
    nlinarith
  linarith

/-- CTX-Y3′ step 1–3 for `q`: mean value theorem in the interpolation
parameter `s` for `Q(x) − Q(y)`, `Q = φ′∘ϱ₁ − φ′∘ϱ₂`. -/
theorem y3p_Q {ρs w G D d K : ℝ} {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Icc 0 ρs)) (hρs : 0 < ρs)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : a₁ ∈ Icc (0 : ℝ) ρs) (ha₂ : a₂ ∈ Icc (0 : ℝ) ρs)
    (hb₁ : b₁ ∈ Icc (0 : ℝ) ρs) (hb₂ : b₂ ∈ Icc (0 : ℝ) ρs) (hw : 0 ≤ w) (hG0 : 0 ≤ G)
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, w * |iteratedDerivWithin 2 φ (Icc 0 ρs) (a₂ + s * (a₁ - a₂)) -
      iteratedDerivWithin 2 φ (Icc 0 ρs) (b₂ + s * (b₁ - b₂))| ≤ K)
    (hG : ∀ z ∈ Icc (0 : ℝ) ρs, |iteratedDerivWithin 2 φ (Icc 0 ρs) z| ≤ G)
    (hD1 : |a₁ - a₂| ≤ D) (hD2 : |(a₁ - a₂) - (b₁ - b₂)| ≤ D * d) :
    w * |(iteratedDerivWithin 1 φ (Icc 0 ρs) a₁ - iteratedDerivWithin 1 φ (Icc 0 ρs) a₂) -
      (iteratedDerivWithin 1 φ (Icc 0 ρs) b₁ - iteratedDerivWithin 1 φ (Icc 0 ρs) b₂)|
      ≤ K * D + w * (G * (D * d)) := by
  set φ1 := iteratedDerivWithin 1 φ (Icc 0 ρs)
  set φ2 := iteratedDerivWithin 2 φ (Icc 0 ρs)
  have hmemA : ∀ s ∈ Icc (0 : ℝ) 1, a₂ + s * (a₁ - a₂) ∈ Icc (0 : ℝ) ρs :=
    fun s hs => y3p_affine_mem ha₁ ha₂ hs
  have hmemB : ∀ s ∈ Icc (0 : ℝ) 1, b₂ + s * (b₁ - b₂) ∈ Icc (0 : ℝ) ρs :=
    fun s hs => y3p_affine_mem hb₁ hb₂ hs
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun s => w * (φ1 (a₂ + s * (a₁ - a₂)) - φ1 (b₂ + s * (b₁ - b₂))))
      (w * (φ2 (a₂ + s * (a₁ - a₂)) * (a₁ - a₂) - φ2 (b₂ + s * (b₁ - b₂)) * (b₁ - b₂)))
      (Icc 0 1) s := by
    intro s hs
    have dA := hasDerivWithinAt_iter hφ hρs (j := 1) (by norm_num) (hmemA s hs)
    have dB := hasDerivWithinAt_iter hφ hρs (j := 1) (by norm_num) (hmemB s hs)
    have affA : HasDerivWithinAt (fun s : ℝ => a₂ + s * (a₁ - a₂)) (a₁ - a₂) (Icc 0 1) s := by
      simpa using ((hasDerivWithinAt_id s (Icc (0 : ℝ) 1)).mul_const (a₁ - a₂)).const_add a₂
    have affB : HasDerivWithinAt (fun s : ℝ => b₂ + s * (b₁ - b₂)) (b₁ - b₂) (Icc 0 1) s := by
      simpa using ((hasDerivWithinAt_id s (Icc (0 : ℝ) 1)).mul_const (b₁ - b₂)).const_add b₂
    exact ((dA.comp s affA (fun t ht => hmemA t ht)).sub
      (dB.comp s affB (fun t ht => hmemB t ht))).const_mul w
  have hbound : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖w * (φ2 (a₂ + s * (a₁ - a₂)) * (a₁ - a₂) - φ2 (b₂ + s * (b₁ - b₂)) * (b₁ - b₂))‖
        ≤ K * D + w * (G * (D * d)) := by
    intro s hs
    rw [Real.norm_eq_abs]
    set A := a₂ + s * (a₁ - a₂)
    set B := b₂ + s * (b₁ - b₂)
    have e : φ2 A * (a₁ - a₂) - φ2 B * (b₁ - b₂) =
        (φ2 A - φ2 B) * (a₁ - a₂) + φ2 B * ((a₁ - a₂) - (b₁ - b₂)) := by ring
    rw [e, abs_mul, abs_of_nonneg hw]
    have hk := hK s hs
    have hgB := hG B (hmemB s hs)
    have t1 : |(φ2 A - φ2 B) * (a₁ - a₂)| ≤ |φ2 A - φ2 B| * D := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hD1 (abs_nonneg _)
    have t2 : |φ2 B * ((a₁ - a₂) - (b₁ - b₂))| ≤ G * (D * d) := by
      rw [abs_mul]; exact mul_le_mul hgB hD2 (abs_nonneg _) hG0
    have t3 := abs_add_le ((φ2 A - φ2 B) * (a₁ - a₂)) (φ2 B * ((a₁ - a₂) - (b₁ - b₂)))
    have hD0 : 0 ≤ D := (abs_nonneg _).trans hD1
    have t4 : w * (|φ2 A - φ2 B| * D) ≤ K * D := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hk hD0
    calc w * |(φ2 A - φ2 B) * (a₁ - a₂) + φ2 B * ((a₁ - a₂) - (b₁ - b₂))|
        ≤ w * (|φ2 A - φ2 B| * D + G * (D * d)) :=
          mul_le_mul_of_nonneg_left (t3.trans (add_le_add t1 t2)) hw
      _ = w * (|φ2 A - φ2 B| * D) + w * (G * (D * d)) := by ring
      _ ≤ K * D + w * (G * (D * d)) := by linarith
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc (0 : ℝ) 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
  simp only [Real.norm_eq_abs, sub_zero, abs_one, mul_one, zero_mul, add_zero,
    one_mul] at hmvt
  have e1 : a₂ + (a₁ - a₂) = a₁ := by ring
  have e2 : b₂ + (b₁ - b₂) = b₁ := by ring
  rw [e1, e2, ← mul_sub, abs_mul, abs_of_nonneg hw] at hmvt
  calc _ = w * |(φ1 a₁ - φ1 b₁) - (φ1 a₂ - φ1 b₂)| := by ring_nf
    _ ≤ _ := hmvt

/-- CTX-Y3′ step 3: assembly of the four terms of
`g′ = qΔϱϱ₁′ + φ_c′(ϱ₂)Δϱ′`, in the form `g′ = Q ϱ₁′ + R δ`. -/
theorem y3p_assemble {Qx Qy Px Py Rx Ry δx δy w d dα G D Sφ : ℝ} (hw : 0 ≤ w) (hG0 : 0 ≤ G)
    (hD0 : 0 ≤ D) (hd : 0 ≤ d) (bPx : |Px| ≤ 1) (bQy : |Qy| ≤ G * D) (bP : |Px - Py| ≤ 2 * d)
    (bR : |Rx - Ry| ≤ G * d) (bδx : |δx| ≤ D) (bRy : |Ry| ≤ G) (bδ : |δx - δy| ≤ D * d)
    (hQ : w * |Qx - Qy| ≤ 8 * Sφ * dα * D + w * (G * (D * d))) (hconv : w * d ≤ dα) :
    w * |(Qx - Qy) * Px + Qy * (Px - Py) + (Rx - Ry) * δx + Ry * (δx - δy)| ≤
      (8 * Sφ * D + 5 * G * D) * dα := by
  have t1 : |(Qx - Qy) * Px| ≤ |Qx - Qy| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) bPx
  have t2 : |Qy * (Px - Py)| ≤ G * D * (2 * d) := by
    rw [abs_mul]; exact mul_le_mul bQy bP (abs_nonneg _) (by positivity)
  have t3 : |(Rx - Ry) * δx| ≤ G * d * D := by
    rw [abs_mul]; exact mul_le_mul bR bδx (abs_nonneg _) (by positivity)
  have t4 : |Ry * (δx - δy)| ≤ G * (D * d) := by
    rw [abs_mul]; exact mul_le_mul bRy bδ (abs_nonneg _) hG0
  have s1 := abs_add_le ((Qx - Qy) * Px + Qy * (Px - Py) + (Rx - Ry) * δx) (Ry * (δx - δy))
  have s2 := abs_add_le ((Qx - Qy) * Px + Qy * (Px - Py)) ((Rx - Ry) * δx)
  have s3 := abs_add_le ((Qx - Qy) * Px) (Qy * (Px - Py))
  have hsum : |(Qx - Qy) * Px + Qy * (Px - Py) + (Rx - Ry) * δx + Ry * (δx - δy)| ≤
      |Qx - Qy| + 4 * G * D * d := by linarith
  have h5 : 0 ≤ G * D := mul_nonneg hG0 hD0
  calc w * |(Qx - Qy) * Px + Qy * (Px - Py) + (Rx - Ry) * δx + Ry * (δx - δy)|
      ≤ w * (|Qx - Qy| + 4 * G * D * d) := mul_le_mul_of_nonneg_left hsum hw
    _ = w * |Qx - Qy| + 4 * (G * D) * (w * d) := by ring
    _ ≤ (8 * Sφ * dα * D + G * D * (w * d)) + 4 * (G * D) * (w * d) := by
        have : w * (G * (D * d)) = G * D * (w * d) := by ring
        linarith
    _ = 8 * Sφ * D * dα + 5 * (G * D) * (w * d) := by ring
    _ ≤ 8 * Sφ * D * dα + 5 * (G * D) * dα := by
        have := mul_le_mul_of_nonneg_left hconv (by positivity : (0 : ℝ) ≤ 5 * (G * D))
        linarith
    _ = (8 * Sφ * D + 5 * G * D) * dα := by ring

/-- Graph node CTX-Y3p (CTX-Y3′): let `α ∈ (½,1)`,
`φ_c ∈ 𝒴_α([0,ρ_*])` with `‖φ_c‖_𝒴 ≤ M`, and `ϱ₁, ϱ₂ ∈ C²([0,ℓ])`, `ℓ ≤ 1`, with
`ϱ_i(0) = 0`, `¼ ≤ ϱ_i′ ≤ 1`, `ϱ_i([0,ℓ]) ⊂ [0,ρ_*]`, `Δϱ := ϱ₁ − ϱ₂` with
`Δϱ(0) = Δϱ′(0) = 0`, and (L.191) `‖ϱ_i″‖ ≤ 2`. Then `g := φ_c∘ϱ₁ − φ_c∘ϱ₂ ∈ 𝒴¹_α([0,ℓ])` and
`‖g‖_𝒴¹ ≤ 16 M ‖Δϱ‖_C²`. -/
theorem ctxY3p_compositionDifference {α ℓ ρs M : ℝ} (hα : 1 / 2 < α ∧ α < 1)
    {φ ϱ₁ ϱ₂ : ℝ → ℝ} (hφ : MemY α ρs φ) (hM : yNorm α ρs φ ≤ M)
    (hϱ₁ : ContDiffOn ℝ 2 ϱ₁ (Icc 0 ℓ)) (hϱ₂ : ContDiffOn ℝ 2 ϱ₂ (Icc 0 ℓ)) (hℓ1 : ℓ ≤ 1)
    (h₁0 : ϱ₁ 0 = 0) (h₂0 : ϱ₂ 0 = 0)
    (h₁' : ∀ x ∈ Icc (0 : ℝ) ℓ, 1 / 4 ≤ derivWithin ϱ₁ (Icc 0 ℓ) x ∧
      derivWithin ϱ₁ (Icc 0 ℓ) x ≤ 1)
    (h₂' : ∀ x ∈ Icc (0 : ℝ) ℓ, 1 / 4 ≤ derivWithin ϱ₂ (Icc 0 ℓ) x ∧
      derivWithin ϱ₂ (Icc 0 ℓ) x ≤ 1)
    (h₁map : MapsTo ϱ₁ (Icc 0 ℓ) (Icc 0 ρs)) (h₂map : MapsTo ϱ₂ (Icc 0 ℓ) (Icc 0 ρs))
    (_hΔ0 : (ϱ₁ - ϱ₂) 0 = 0) (_hΔ'0 : derivWithin (ϱ₁ - ϱ₂) (Icc 0 ℓ) 0 = 0)
    (h₁'' : supNorm ℓ (iteratedDerivWithin 2 ϱ₁ (Icc 0 ℓ)) ≤ 2)
    (_h₂'' : supNorm ℓ (iteratedDerivWithin 2 ϱ₂ (Icc 0 ℓ)) ≤ 2) :
    MemY1 α ℓ (φ ∘ ϱ₁ - φ ∘ ϱ₂) ∧
      y1Norm α ℓ (φ ∘ ϱ₁ - φ ∘ ϱ₂) ≤ 16 * M * ckNorm 2 ℓ (ϱ₁ - ϱ₂) := by
  -- The source hypotheses `Δϱ(0) = 0` (implied by `ϱ_i(0) = 0`), `Δϱ′(0) = 0` and `‖ϱ₂″‖ ≤ 2`
  -- (named `_hΔ0`, `_hΔ'0`, `_h₂''`) are not needed by the argument below.
  have hM0 : 0 ≤ M := yNorm_nonneg.trans hM
  have hD0 : 0 ≤ ckNorm 2 ℓ (ϱ₁ - ϱ₂) := ckNorm_nonneg
  rcases lt_trichotomy ℓ 0 with hneg | hzero | hℓ
  · have hE : Icc (0 : ℝ) ℓ = ∅ := Icc_eq_empty (by linarith)
    have hck : ckNorm 1 ℓ (φ ∘ ϱ₁ - φ ∘ ϱ₂) = 0 := by
      refine le_antisymm (ckNorm_le le_rfl ?_) ckNorm_nonneg
      intro j _ x hx; rw [hE] at hx; exact absurd hx (notMem_empty x)
    refine ⟨⟨by rw [hE]; exact contDiffOn_empty, by
      rw [wSet_eq_empty hneg.le]; exact bddAbove_empty⟩, ?_⟩
    rw [y1Norm, hck, y1Semi, wSemi_eq_zero hneg.le, add_zero]
    positivity
  · exfalso
    subst hzero
    have := (h₁' 0 ⟨le_rfl, le_rfl⟩).1
    rw [derivWithin_Icc_self_zero] at this
    norm_num at this
  -- main case
  set D := ckNorm 2 ℓ (ϱ₁ - ϱ₂) with hDdef
  set G := ckNorm 2 ρs φ with hGdef
  set Sφ := ySemi α ρs φ with hSφdef
  have hG0 : 0 ≤ G := ckNorm_nonneg
  have hD0' : 0 ≤ D := ckNorm_nonneg
  have hSφ0 : 0 ≤ Sφ := ySemi_nonneg
  have hGS : G + Sφ ≤ M := hM
  have hρs : 0 < ρs := by
    have := h₁map ⟨hℓ.le, le_rfl⟩
    have hl := mul_sub_le_sub_of_le_deriv (hϱ₁.differentiableOn (by norm_num))
      (fun t ht => (h₁' t ht).1) le_rfl hℓ.le le_rfl
    rw [h₁0] at hl
    linarith [this.2]
  -- derivative facts for `ϱ_i`
  have hp1 : ∀ x ∈ Icc (0 : ℝ) ℓ, 1 / 4 ≤ iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) x ∧
      iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) x ≤ 1 := by
    intro x hx; rw [iteratedDerivWithin_one]; exact h₁' x hx
  have hp2 : ∀ x ∈ Icc (0 : ℝ) ℓ, 1 / 4 ≤ iteratedDerivWithin 1 ϱ₂ (Icc 0 ℓ) x ∧
      iteratedDerivWithin 1 ϱ₂ (Icc 0 ℓ) x ≤ 1 := by
    intro x hx; rw [iteratedDerivWithin_one]; exact h₂' x hx
  have hlow : ∀ (ϱ : ℝ → ℝ), ContDiffOn ℝ 2 ϱ (Icc 0 ℓ) → ϱ 0 = 0 →
      (∀ x ∈ Icc (0 : ℝ) ℓ, 1 / 4 ≤ derivWithin ϱ (Icc 0 ℓ) x ∧ derivWithin ϱ (Icc 0 ℓ) x ≤ 1) →
      ∀ x ∈ Icc (0 : ℝ) ℓ, x / 4 ≤ ϱ x := by
    intro ϱ hϱ h0 h' x hx
    have := mul_sub_le_sub_of_le_deriv (hϱ.differentiableOn (by norm_num))
      (fun t ht => (h' t ht).1) le_rfl hx.1 hx.2
    rw [h0] at this; linarith
  have hlip : ∀ (ϱ : ℝ → ℝ), ContDiffOn ℝ 2 ϱ (Icc 0 ℓ) →
      (∀ x ∈ Icc (0 : ℝ) ℓ, 1 / 4 ≤ derivWithin ϱ (Icc 0 ℓ) x ∧ derivWithin ϱ (Icc 0 ℓ) x ≤ 1) →
      ∀ x ∈ Icc (0 : ℝ) ℓ, ∀ y ∈ Icc (0 : ℝ) ℓ, |ϱ x - ϱ y| ≤ |x - y| := by
    intro ϱ hϱ h' x hx y hy
    have := abs_sub_iter_le hϱ hℓ (j := 0) (B := 1) (by norm_num) (fun t ht => by
      rw [zero_add, iteratedDerivWithin_one]
      exact abs_le.2 ⟨by linarith [(h' t ht).1], (h' t ht).2⟩) hx hy
    simpa only [iteratedDerivWithin_zero, one_mul] using this
  -- facts for `Δϱ`
  have hΔ : ContDiffOn ℝ 2 (ϱ₁ - ϱ₂) (Icc 0 ℓ) := hϱ₁.sub hϱ₂
  have hbΔ : ∀ j ≤ 2, ∀ x ∈ Icc (0 : ℝ) ℓ,
      |iteratedDerivWithin j (ϱ₁ - ϱ₂) (Icc 0 ℓ) x| ≤ D :=
    fun j hj x hx => abs_le_ckNorm hΔ hj hx
  have hΔval : ∀ x ∈ Icc (0 : ℝ) ℓ, |ϱ₁ x - ϱ₂ x| ≤ D := fun x hx => by
    have := hbΔ 0 (by norm_num) x hx
    simpa using this
  have hδ1 : ∀ x ∈ Icc (0 : ℝ) ℓ, iteratedDerivWithin 1 (ϱ₁ - ϱ₂) (Icc 0 ℓ) x =
      iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) x - iteratedDerivWithin 1 ϱ₂ (Icc 0 ℓ) x := by
    intro x hx
    have d1 := hasDerivWithinAt_iter hϱ₁ hℓ (j := 0) (by norm_num) hx
    have d2 := hasDerivWithinAt_iter hϱ₂ hℓ (j := 0) (by norm_num) hx
    simp only [iteratedDerivWithin_zero, zero_add] at d1 d2
    rw [iteratedDerivWithin_one]
    exact (d1.sub d2).derivWithin (uniqueDiffOn_Icc hℓ x hx)
  have hδ1b : ∀ x ∈ Icc (0 : ℝ) ℓ,
      |iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) x - iteratedDerivWithin 1 ϱ₂ (Icc 0 ℓ) x| ≤ D :=
    fun x hx => by rw [← hδ1 x hx]; exact hbΔ 1 (by norm_num) x hx
  have hΔsub : ∀ x ∈ Icc (0 : ℝ) ℓ, ∀ y ∈ Icc (0 : ℝ) ℓ,
      |(ϱ₁ x - ϱ₂ x) - (ϱ₁ y - ϱ₂ y)| ≤ D * |x - y| := by
    intro x hx y hy
    have := abs_sub_iter_le hΔ hℓ (j := 0) (B := D) (by norm_num)
      (fun t ht => hbΔ 1 (by norm_num) t ht) hx hy
    simpa using this
  have hδsub : ∀ x ∈ Icc (0 : ℝ) ℓ, ∀ y ∈ Icc (0 : ℝ) ℓ,
      |(iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) x - iteratedDerivWithin 1 ϱ₂ (Icc 0 ℓ) x) -
        (iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) y - iteratedDerivWithin 1 ϱ₂ (Icc 0 ℓ) y)|
        ≤ D * |x - y| := by
    intro x hx y hy
    have := abs_sub_iter_le hΔ hℓ (j := 1) (B := D) (by norm_num)
      (fun t ht => hbΔ 2 (by norm_num) t ht) hx hy
    rwa [hδ1 x hx, hδ1 y hy] at this
  -- facts for `φ`
  have hbφ : ∀ j ≤ 2, ∀ z ∈ Icc (0 : ℝ) ρs, |iteratedDerivWithin j φ (Icc 0 ρs) z| ≤ G :=
    fun j hj z hz => abs_le_ckNorm hφ.1 hj hz
  have hφlip0 : ∀ a ∈ Icc (0 : ℝ) ρs, ∀ b ∈ Icc (0 : ℝ) ρs, |φ a - φ b| ≤ G * |a - b| := by
    intro a ha b hb
    have := abs_sub_iter_le hφ.1 hρs (j := 0) (B := G) (by norm_num)
      (fun t ht => hbφ 1 (by norm_num) t ht) ha hb
    simpa using this
  have hφlip1 : ∀ a ∈ Icc (0 : ℝ) ρs, ∀ b ∈ Icc (0 : ℝ) ρs,
      |iteratedDerivWithin 1 φ (Icc 0 ρs) a - iteratedDerivWithin 1 φ (Icc 0 ρs) b|
        ≤ G * |a - b| := fun a ha b hb =>
    abs_sub_iter_le hφ.1 hρs (j := 1) (B := G) (by norm_num)
      (fun t ht => hbφ 2 (by norm_num) t ht) ha hb
  -- the derivative of `g`
  have hg' : ∀ x ∈ Icc (0 : ℝ) ℓ, iteratedDerivWithin 1 (φ ∘ ϱ₁ - φ ∘ ϱ₂) (Icc 0 ℓ) x =
      iteratedDerivWithin 1 φ (Icc 0 ρs) (ϱ₁ x) * iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) x -
        iteratedDerivWithin 1 φ (Icc 0 ρs) (ϱ₂ x) * iteratedDerivWithin 1 ϱ₂ (Icc 0 ℓ) x := by
    intro x hx
    have dφ1 := hasDerivWithinAt_iter hφ.1 hρs (j := 0) (by norm_num) (h₁map hx)
    have dφ2 := hasDerivWithinAt_iter hφ.1 hρs (j := 0) (by norm_num) (h₂map hx)
    have d1 := hasDerivWithinAt_iter hϱ₁ hℓ (j := 0) (by norm_num) hx
    have d2 := hasDerivWithinAt_iter hϱ₂ hℓ (j := 0) (by norm_num) hx
    simp only [iteratedDerivWithin_zero, zero_add] at dφ1 dφ2 d1 d2
    rw [iteratedDerivWithin_one]
    exact ((dφ1.comp x d1 h₁map).sub (dφ2.comp x d2 h₂map)).derivWithin
      (uniqueDiffOn_Icc hℓ x hx)
  have hcd : ContDiffOn ℝ 2 (φ ∘ ϱ₁ - φ ∘ ϱ₂) (Icc 0 ℓ) :=
    (hφ.1.comp hϱ₁ h₁map).sub (hφ.1.comp hϱ₂ h₂map)
  -- (1) the `C¹` part
  have hC1 : ckNorm 1 ℓ (φ ∘ ϱ₁ - φ ∘ ϱ₂) ≤ 2 * G * D := by
    refine ckNorm_le (by positivity) fun j hj x hx => ?_
    interval_cases j
    · simp only [iteratedDerivWithin_zero, Pi.sub_apply, Function.comp_apply]
      calc _ ≤ G * |ϱ₁ x - ϱ₂ x| := hφlip0 _ (h₁map hx) _ (h₂map hx)
        _ ≤ G * D := mul_le_mul_of_nonneg_left (hΔval x hx) hG0
        _ ≤ 2 * G * D := by nlinarith
    · rw [hg' x hx]
      have e : iteratedDerivWithin 1 φ (Icc 0 ρs) (ϱ₁ x) * iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) x -
          iteratedDerivWithin 1 φ (Icc 0 ρs) (ϱ₂ x) * iteratedDerivWithin 1 ϱ₂ (Icc 0 ℓ) x =
          (iteratedDerivWithin 1 φ (Icc 0 ρs) (ϱ₁ x) - iteratedDerivWithin 1 φ (Icc 0 ρs) (ϱ₂ x)) *
            iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) x + iteratedDerivWithin 1 φ (Icc 0 ρs) (ϱ₂ x) *
            (iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) x - iteratedDerivWithin 1 ϱ₂ (Icc 0 ℓ) x) := by ring
      rw [e]
      have a1 : |iteratedDerivWithin 1 φ (Icc 0 ρs) (ϱ₁ x) -
          iteratedDerivWithin 1 φ (Icc 0 ρs) (ϱ₂ x)| ≤ G * D :=
        (hφlip1 _ (h₁map hx) _ (h₂map hx)).trans (mul_le_mul_of_nonneg_left (hΔval x hx) hG0)
      have a2 : |iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) x| ≤ 1 :=
        abs_le.2 ⟨by linarith [(hp1 x hx).1], (hp1 x hx).2⟩
      calc _ ≤ |(iteratedDerivWithin 1 φ (Icc 0 ρs) (ϱ₁ x) -
              iteratedDerivWithin 1 φ (Icc 0 ρs) (ϱ₂ x)) * iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) x| +
            |iteratedDerivWithin 1 φ (Icc 0 ρs) (ϱ₂ x) *
              (iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) x - iteratedDerivWithin 1 ϱ₂ (Icc 0 ℓ) x)| :=
            abs_add_le _ _
        _ ≤ G * D * 1 + G * D := by
            rw [abs_mul, abs_mul]
            exact add_le_add (mul_le_mul a1 a2 (abs_nonneg _) (by positivity))
              (mul_le_mul (hbφ 1 (by norm_num) _ (h₂map hx)) (hδ1b x hx) (abs_nonneg _) hG0)
        _ = 2 * G * D := by ring
  -- (2) the weighted seminorm
  have hCs : 0 ≤ 8 * Sφ * D + 5 * G * D := by positivity
  have hsemi := wSemi_le (m := 1) (α := α) (ℓ := ℓ) (f := φ ∘ ϱ₁ - φ ∘ ϱ₂) hCs
    (fun x y hx0 hxl hy0 hyl hxy hxy2 => by
      have hxS : x ∈ Icc (0 : ℝ) ℓ := ⟨hx0.le, hxl⟩
      have hyS : y ∈ Icc (0 : ℝ) ℓ := ⟨hy0, hyl⟩
      have hyx : x / 2 ≤ y := by linarith [le_abs_self (x - y)]
      have hx12 : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
      have hdα : 0 ≤ |x - y| ^ α := Real.rpow_nonneg hxy.le α
      -- Lipschitz ⟹ 𝒴¹ (`x ≤ 1`)
      have hconv : x ^ (1 / 2 : ℝ) * |x - y| ≤ |x - y| ^ α := by
        have h1 := conv_lip (x := x) hxy (by linarith) hα.2.le
        have h2 : x ^ (3 / 2 - α) ≤ 1 :=
          Real.rpow_le_one hx0.le (by linarith) (by linarith)
        calc _ ≤ x ^ (3 / 2 - α) * |x - y| ^ α := h1
          _ ≤ 1 * |x - y| ^ α := mul_le_mul_of_nonneg_right h2 hdα
          _ = _ := one_mul _
      set a₁ := ϱ₁ x
      set a₂ := ϱ₂ x
      set b₁ := ϱ₁ y
      set b₂ := ϱ₂ y
      have ha₁ := h₁map hxS
      have ha₂ := h₂map hxS
      have hb₁ := h₁map hyS
      have hb₂ := h₂map hyS
      have hla₁ := hlow ϱ₁ hϱ₁ h₁0 h₁' x hxS
      have hla₂ := hlow ϱ₂ hϱ₂ h₂0 h₂' x hxS
      have hlb₁ := hlow ϱ₁ hϱ₁ h₁0 h₁' y hyS
      have hlb₂ := hlow ϱ₂ hϱ₂ h₂0 h₂' y hyS
      have hab₁ := hlip ϱ₁ hϱ₁ h₁' x hxS y hyS
      have hab₂ := hlip ϱ₂ hϱ₂ h₂' x hxS y hyS
      have hK : ∀ s ∈ Icc (0 : ℝ) 1, x ^ (1 / 2 : ℝ) *
          |iteratedDerivWithin 2 φ (Icc 0 ρs) (a₂ + s * (a₁ - a₂)) -
            iteratedDerivWithin 2 φ (Icc 0 ρs) (b₂ + s * (b₁ - b₂))| ≤ 8 * Sφ * |x - y| ^ α := by
        intro s hs
        have hAB : |(a₂ + s * (a₁ - a₂)) - (b₂ + s * (b₁ - b₂))| ≤ |x - y| := by
          have e : (a₂ + s * (a₁ - a₂)) - (b₂ + s * (b₁ - b₂)) =
              (1 - s) * (a₂ - b₂) + s * (a₁ - b₁) := by ring
          rw [e]
          have h1s : 0 ≤ 1 - s := by linarith [hs.2]
          calc _ ≤ |(1 - s) * (a₂ - b₂)| + |s * (a₁ - b₁)| := abs_add_le _ _
            _ = (1 - s) * |a₂ - b₂| + s * |a₁ - b₁| := by
                rw [abs_mul, abs_mul, abs_of_nonneg h1s, abs_of_nonneg hs.1]
            _ ≤ (1 - s) * |x - y| + s * |x - y| := by
                have := mul_le_mul_of_nonneg_left hab₂ h1s
                have := mul_le_mul_of_nonneg_left hab₁ hs.1
                linarith
            _ = |x - y| := by ring
        have hA8 : x / 8 ≤ a₂ + s * (a₁ - a₂) := by
          have := (y3p_affine_mem (a := a₁ - x / 4) (b := a₂ - x / 4) (ρ := ρs)
            ⟨by linarith, by linarith [ha₁.2, hx0]⟩ ⟨by linarith, by linarith [ha₂.2, hx0]⟩ hs).1
          nlinarith
        have hB8 : x / 8 ≤ b₂ + s * (b₁ - b₂) := by
          have := (y3p_affine_mem (a := b₁ - x / 8) (b := b₂ - x / 8) (ρ := ρs)
            ⟨by linarith, by linarith [hb₁.2, hx0]⟩ ⟨by linarith, by linarith [hb₂.2, hx0]⟩ hs).1
          nlinarith
        exact y3p_chain hα hφ hx0 hxy hxy2 hA8 hB8 (y3p_affine_mem ha₁ ha₂ hs).2
          (y3p_affine_mem hb₁ hb₂ hs).2 hAB
      have hQ := y3p_Q hφ.1 hρs ha₁ ha₂ hb₁ hb₂ hx12 hG0 hK (fun z hz => hbφ 2 (by norm_num) z hz)
        (hΔval x hxS) (hΔsub x hxS y hyS)
      rw [hg' x hxS, hg' y hyS]
      have e : iteratedDerivWithin 1 φ (Icc 0 ρs) a₁ * iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) x -
            iteratedDerivWithin 1 φ (Icc 0 ρs) a₂ * iteratedDerivWithin 1 ϱ₂ (Icc 0 ℓ) x -
          (iteratedDerivWithin 1 φ (Icc 0 ρs) b₁ * iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) y -
            iteratedDerivWithin 1 φ (Icc 0 ρs) b₂ * iteratedDerivWithin 1 ϱ₂ (Icc 0 ℓ) y) =
          ((iteratedDerivWithin 1 φ (Icc 0 ρs) a₁ - iteratedDerivWithin 1 φ (Icc 0 ρs) a₂) -
            (iteratedDerivWithin 1 φ (Icc 0 ρs) b₁ - iteratedDerivWithin 1 φ (Icc 0 ρs) b₂)) *
            iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) x +
          (iteratedDerivWithin 1 φ (Icc 0 ρs) b₁ - iteratedDerivWithin 1 φ (Icc 0 ρs) b₂) *
            (iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) x - iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) y) +
          (iteratedDerivWithin 1 φ (Icc 0 ρs) a₂ - iteratedDerivWithin 1 φ (Icc 0 ρs) b₂) *
            (iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) x - iteratedDerivWithin 1 ϱ₂ (Icc 0 ℓ) x) +
          iteratedDerivWithin 1 φ (Icc 0 ρs) b₂ *
            ((iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) x - iteratedDerivWithin 1 ϱ₂ (Icc 0 ℓ) x) -
              (iteratedDerivWithin 1 ϱ₁ (Icc 0 ℓ) y - iteratedDerivWithin 1 ϱ₂ (Icc 0 ℓ) y)) := by
        ring
      rw [e]
      exact y3p_assemble hx12 hG0 hD0' hxy.le
        (abs_le.2 ⟨by linarith [(hp1 x hxS).1], (hp1 x hxS).2⟩)
        ((hφlip1 _ hb₁ _ hb₂).trans (mul_le_mul_of_nonneg_left (hΔval y hyS) hG0))
        (abs_sub_iter_le hϱ₁ hℓ (j := 1) (B := 2) (by norm_num)
          (fun t ht => (abs_le_supNorm hϱ₁ le_rfl ht).trans h₁'') hxS hyS)
        ((hφlip1 _ ha₂ _ hb₂).trans (mul_le_mul_of_nonneg_left hab₂ hG0))
        (hδ1b x hxS) (hbφ 1 (by norm_num) _ hb₂) (hδsub x hxS y hyS) hQ hconv)
  refine ⟨⟨hcd.of_le (by norm_num), hsemi.1⟩, ?_⟩
  have hsemi2 : y1Semi α ℓ (φ ∘ ϱ₁ - φ ∘ ϱ₂) ≤ 8 * Sφ * D + 5 * G * D := hsemi.2
  calc y1Norm α ℓ (φ ∘ ϱ₁ - φ ∘ ϱ₂)
      = ckNorm 1 ℓ (φ ∘ ϱ₁ - φ ∘ ϱ₂) + y1Semi α ℓ (φ ∘ ϱ₁ - φ ∘ ϱ₂) := rfl
    _ ≤ 2 * G * D + (8 * Sφ * D + 5 * G * D) := add_le_add hC1 hsemi2
    _ = (7 * G + 8 * Sφ) * D := by ring
    _ ≤ (8 * M) * D := by
        apply mul_le_mul_of_nonneg_right _ hD0
        linarith
    _ ≤ 16 * M * D := by nlinarith

end YClass
end CriticalCollapse
