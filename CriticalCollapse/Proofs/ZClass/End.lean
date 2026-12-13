module

public import CriticalCollapse.Proofs.ZClass.EndLegs2
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# C3X-END: the arcsine averages map `C^β(J)` into `𝒵`

`T_a[G](ρ,t) = (1/π) ∫_{-1}^{1} s^a G(t+ρs) (1-s²)^{-1/2} ds` (`arcsineAvg`, `Defs.lean`).
On `Δ_J`: `‖T_a G‖₀ ≤ ‖G‖₀`, `[T_a G]_β ≤ 1.2 [G]_β`, `[T_a G]_w ≤ (18 + 9/(1-α)) [G]_β`, hence
`⟨T_a G⟩ ≤ C_A [G]_β` with `C_A = 20 + 9/(1-α)`.

Proof organisation: `G` is extended from `J` to `ℝ` by clamping (same Hölder constant); `T_a`
splits as `(1/π)(P[G](ρ,t) + (-1)^a P[G̃](ρ,-t))` with `G̃(u) = G(-u)` (the `μ₊`/`μ₋` split of
L.170); the half bounds are in `EndLegs.lean`, `EndLegs2.lean`.
-/

@[expose] public section

namespace CriticalCollapse
namespace ZClass

open scoped ENNReal
open Set intervalIntegral MeasureTheory

/-- The clamp of `u` into `[t₀, t₀+δ]`. -/
noncomputable def clampJ (t₀ δ u : ℝ) : ℝ := max t₀ (min u (t₀ + δ))

lemma clampJ_mem {t₀ δ : ℝ} (hδ : 0 ≤ δ) (u : ℝ) : clampJ t₀ δ u ∈ Icc t₀ (t₀ + δ) :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

lemma clampJ_of_mem {t₀ δ u : ℝ} (hu : u ∈ Icc t₀ (t₀ + δ)) : clampJ t₀ δ u = u := by
  unfold clampJ; rw [min_eq_left hu.2, max_eq_right hu.1]

lemma abs_clampJ_sub_le (t₀ δ u v : ℝ) : |clampJ t₀ δ u - clampJ t₀ δ v| ≤ |u - v| := by
  unfold clampJ
  rw [max_comm t₀, max_comm t₀]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  simp

lemma continuous_clampJ (t₀ δ : ℝ) : Continuous (clampJ t₀ δ) := by
  unfold clampJ; fun_prop

/-- The extension of `G` from `J` to `ℝ`. -/
noncomputable def extJ (t₀ δ : ℝ) (G : ℝ → ℝ) (u : ℝ) : ℝ := G (clampJ t₀ δ u)

section Final

variable {t₀ δ α : ℝ} {G : ℝ → ℝ}

lemma arcsine_integrand_eq {a : ℕ} {G₁ : ℝ → ℝ} (ρ t : ℝ) :
    (fun s : ℝ => s ^ a * G₁ (t + ρ * s) * (1 - s ^ 2) ^ (-(1 / 2 : ℝ)))
      = fun s => ker a s * G₁ (t + ρ * s) := by
  ext s; unfold ker; ring

/-- The `μ₊ + μ₋` split:
`∫_{-1}^{1} s^a G(t+ρs)(1-s²)^{-1/2} = P[G](ρ,t) + (-1)^a P[G̃](ρ,-t)` for continuous `G`. -/
lemma arcsine_split (a : ℕ) {G₁ : ℝ → ℝ} (hG : Continuous G₁) (ρ t : ℝ) :
    ∫ s in (-1 : ℝ)..1, s ^ a * G₁ (t + ρ * s) * (1 - s ^ 2) ^ (-(1 / 2 : ℝ))
      = halfAvg a G₁ ρ t + (-1) ^ a * halfAvg a (fun u => G₁ (-u)) ρ (-t) := by
  set f : ℝ → ℝ := fun s => s ^ a * G₁ (t + ρ * s) * (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) with hf
  have hneg : (fun s => f (-s)) = fun s => (-1) ^ a * (ker a s * (fun u => G₁ (-u)) (-t + ρ * s)) := by
    ext s; simp only [hf, ker]
    rw [neg_pow, show t + ρ * -s = -(-t + ρ * s) by ring, neg_sq]; ring
  have i1 : IntervalIntegrable f volume 0 1 := by
    rw [hf, arcsine_integrand_eq]; exact intInt_ker_mul a (by fun_prop)
  have i2 : IntervalIntegrable f volume (-1) 0 := by
    rw [IntervalIntegrable.iff_comp_neg, hneg]
    simp only [neg_neg, neg_zero]
    exact ((intInt_ker_mul a (by fun_prop :
      Continuous fun s => (fun u => G₁ (-u)) (-t + ρ * s))).const_mul _).symm
  rw [← integral_add_adjacent_intervals i2 i1]
  refine (add_comm _ _).trans ?_
  congr 1
  · rw [hf, arcsine_integrand_eq]; rfl
  · have := intervalIntegral.integral_comp_neg (a := 0) (b := 1) f
    simp only [neg_zero] at this
    rw [← this, hneg, intervalIntegral.integral_const_mul]
    rfl

/-- Graph node C3X-END (proof L.170–194): for `J = [t₀, t₀+δ]` (`δ > 0`),
`α ∈ (1/2,1)`, `β = α - 1/2`, `a ∈ {0,1,2,3}` and `G ∈ C^β(J)`, the arcsine averages
`T_a[G](ρ,t) = (1/π) ∫_{-1}^{1} s^a G(t+ρs)(1-s²)^{-1/2} ds` satisfy on `Δ_J`:
`‖T_a G‖₀ ≤ ‖G‖₀`, `[T_a G]_β ≤ 1.2 [G]_β`, `[T_a G]_w ≤ (18 + 9/(1-α)) [G]_β`, and hence
`⟨T_a G⟩ ≤ C_A [G]_β` with `C_A = 20 + 9/(1-α)`. -/
theorem c3xEnd_arcsine (t₀ δ α : ℝ) (hδ : 0 < δ) (hα : 1 / 2 < α) (hα1 : α < 1) (a : ℕ)
    (ha : a ≤ 3) (G : ℝ → ℝ) (hGc : ContinuousOn G (Icc t₀ (t₀ + δ)))
    (hGβ : holderSemi1 (α - 1 / 2) (Icc t₀ (t₀ + δ)) G < ⊤) :
    supNorm (sidewaysTriangle t₀ δ) (arcsineAvg a G) ≤ supNorm1 (Icc t₀ (t₀ + δ)) G ∧
      holderSemi (α - 1 / 2) (sidewaysTriangle t₀ δ) (arcsineAvg a G)
        ≤ ENNReal.ofReal (6 / 5) * holderSemi1 (α - 1 / 2) (Icc t₀ (t₀ + δ)) G ∧
      weightedSemi α (sidewaysTriangle t₀ δ) (arcsineAvg a G)
        ≤ ENNReal.ofReal (18 + 9 / (1 - α)) * holderSemi1 (α - 1 / 2) (Icc t₀ (t₀ + δ)) G ∧
      zSemi α (sidewaysTriangle t₀ δ) (arcsineAvg a G)
        ≤ ENNReal.ofReal (20 + 9 / (1 - α)) * holderSemi1 (α - 1 / 2) (Icc t₀ (t₀ + δ)) G := by
  set J := Icc t₀ (t₀ + δ) with hJ
  set S := sidewaysTriangle t₀ δ with hS
  set β := α - 1 / 2 with hβ
  have hβ0 : 0 ≤ β := by linarith
  have hβ1 : β ≤ 1 / 2 := by linarith
  set g := (holderSemi1 β J G).toReal with hgdef
  have hg : 0 ≤ g := ENNReal.toReal_nonneg
  -- the extension
  set Ge := extJ t₀ δ G with hGe
  have hGec : Continuous Ge :=
    hGc.comp_continuous (continuous_clampJ t₀ δ) (fun u => clampJ_mem hδ.le u)
  have hGeH : ∀ u v, |Ge u - Ge v| ≤ g * |u - v| ^ β := by
    intro u v
    refine (abs_sub_le_holderSemi1 hGβ.ne (clampJ_mem hδ.le u) (clampJ_mem hδ.le v)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) (abs_clampJ_sub_le t₀ δ u v) hβ0) hg
  set Gm : ℝ → ℝ := fun u => Ge (-u) with hGm
  have hGmc : Continuous Gm := by simp only [hGm]; fun_prop
  have hGmH : ∀ u v, |Gm u - Gm v| ≤ g * |u - v| ^ β := by
    intro u v; simp only [hGm]
    rw [show |u - v| = |-u - -v| by rw [← abs_neg]; ring_nf]; exact hGeH _ _
  -- the representation on `Δ_J`
  have hmemJ : ∀ p ∈ S, ∀ s ∈ uIcc (-1 : ℝ) 1, p.2 + p.1 * s ∈ J := by
    intro p hp s hs
    rw [uIcc_of_le (by norm_num)] at hs
    obtain ⟨h1, h2, h3, h4⟩ := hp
    have : -p.1 ≤ p.1 * s := by nlinarith [hs.1]
    have : p.1 * s ≤ p.1 := by nlinarith [hs.2]
    exact ⟨by linarith, by linarith⟩
  have hrep : ∀ p ∈ S, arcsineAvg a G p
      = 1 / Real.pi * (halfAvg a Ge p.1 p.2 + (-1) ^ a * halfAvg a Gm p.1 (-p.2)) := by
    intro p hp
    unfold arcsineAvg
    rw [← arcsine_split a hGec p.1 p.2]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    simp only [hGe, extJ, clampJ_of_mem (hmemJ p hp s hs)]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpow : |((-1 : ℝ) ^ a)| = 1 := by simp
  -- the difference of two values
  have hdiff : ∀ x ∈ S, ∀ y ∈ S, |arcsineAvg a G x - arcsineAvg a G y|
      ≤ 1 / Real.pi * (|halfAvg a Ge x.1 x.2 - halfAvg a Ge y.1 y.2|
        + |halfAvg a Gm x.1 (-x.2) - halfAvg a Gm y.1 (-y.2)|) := by
    intro x hx y hy
    rw [hrep x hx, hrep y hy, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [show halfAvg a Ge x.1 x.2 + (-1) ^ a * halfAvg a Gm x.1 (-x.2)
        - (halfAvg a Ge y.1 y.2 + (-1) ^ a * halfAvg a Gm y.1 (-y.2))
        = (halfAvg a Ge x.1 x.2 - halfAvg a Ge y.1 y.2)
          + (-1) ^ a * (halfAvg a Gm x.1 (-x.2) - halfAvg a Gm y.1 (-y.2)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, hpow, one_mul]
  -- (1) sup norm
  have hsup : supNorm S (arcsineAvg a G) ≤ supNorm1 J G := by
    by_cases htop : supNorm1 J G = ⊤
    · rw [htop]; exact le_top
    rw [← ENNReal.ofReal_toReal htop]
    apply supNorm_le_ofReal
    intro p hp
    set M := (supNorm1 J G).toReal
    have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
    have hGeb : ∀ u, |Ge u| ≤ M := fun u => abs_le_supNorm1 htop (clampJ_mem hδ.le u)
    have h1 := halfAvg_abs_le (a := a) (G := Ge) (ρ := p.1) (t := p.2) hM0 (fun s _ => hGeb _)
    have h2 := halfAvg_abs_le (a := a) (G := Gm) (ρ := p.1) (t := -p.2) hM0 (fun s _ => hGeb _)
    rw [hrep p hp, abs_mul, abs_of_pos (by positivity)]
    calc 1 / Real.pi * |halfAvg a Ge p.1 p.2 + (-1) ^ a * halfAvg a Gm p.1 (-p.2)|
        ≤ 1 / Real.pi * (Real.pi / 2 * M + Real.pi / 2 * M) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, hpow, one_mul]; exact add_le_add h1 h2
      _ = M := by field_simp; ring
  -- (2) Hölder seminorm
  have hsqrt2 : Real.sqrt 2 ^ β ≤ 6 / 5 := by
    have h1 : Real.sqrt 2 ^ β ≤ Real.sqrt 2 ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
        hβ1
    refine h1.trans ?_
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num), Real.sqrt_le_left (by norm_num)]
    norm_num
  have hhol : holderSemi β S (arcsineAvg a G) ≤ ENNReal.ofReal (6 / 5 * g) := by
    apply holderSemi_le_ofReal
    intro x hx y hy _
    set d := zDist x y
    have hsum : |x.1 - y.1| + |x.2 - y.2| ≤ Real.sqrt 2 * d := by
      have h2 : d = Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := rfl
      rw [h2, ← Real.sqrt_mul (by norm_num)]
      apply Real.le_sqrt_of_sq_le
      nlinarith [sq_abs (x.1 - y.1), sq_abs (x.2 - y.2), sq_nonneg (|x.1 - y.1| - |x.2 - y.2|)]
    have hC : g * (|x.1 - y.1| + |x.2 - y.2|) ^ β ≤ 6 / 5 * g * d ^ β := by
      have := Real.rpow_le_rpow (by positivity) hsum hβ0
      rw [Real.mul_rpow (by positivity) (zDist_nonneg x y)] at this
      have hdβ : 0 ≤ d ^ β := Real.rpow_nonneg (zDist_nonneg x y) _
      calc g * (|x.1 - y.1| + |x.2 - y.2|) ^ β ≤ g * (Real.sqrt 2 ^ β * d ^ β) :=
            mul_le_mul_of_nonneg_left this hg
        _ ≤ g * (6 / 5 * d ^ β) := by gcongr
        _ = 6 / 5 * g * d ^ β := by ring
    have hC0 : 0 ≤ g * (|x.1 - y.1| + |x.2 - y.2|) ^ β := by positivity
    have e1 := halfAvg_sub_le (a := a) hGec (ρ := y.1) (t := y.2) (ρ' := x.1) (t' := x.2) hC0
      (fun s hs => by
        refine (hGeH _ _).trans (mul_le_mul_of_nonneg_left ?_ hg)
        apply Real.rpow_le_rpow (abs_nonneg _) _ hβ0
        rw [show x.2 + x.1 * s - (y.2 + y.1 * s) = (x.2 - y.2) + s * (x.1 - y.1) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hs.1]
        nlinarith [abs_nonneg (x.1 - y.1), hs.2])
    have e2 := halfAvg_sub_le (a := a) hGmc (ρ := y.1) (t := -y.2) (ρ' := x.1) (t' := -x.2) hC0
      (fun s hs => by
        refine (hGmH _ _).trans (mul_le_mul_of_nonneg_left ?_ hg)
        apply Real.rpow_le_rpow (abs_nonneg _) _ hβ0
        rw [show -x.2 + x.1 * s - (-y.2 + y.1 * s) = -(x.2 - y.2) + s * (x.1 - y.1) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hs.1, abs_neg]
        nlinarith [abs_nonneg (x.1 - y.1), hs.2])
    calc |arcsineAvg a G x - arcsineAvg a G y|
        ≤ 1 / Real.pi * (|halfAvg a Ge x.1 x.2 - halfAvg a Ge y.1 y.2|
          + |halfAvg a Gm x.1 (-x.2) - halfAvg a Gm y.1 (-y.2)|) := hdiff x hx y hy
      _ ≤ 1 / Real.pi * (Real.pi / 2 * (g * (|x.1 - y.1| + |x.2 - y.2|) ^ β)
          + Real.pi / 2 * (g * (|x.1 - y.1| + |x.2 - y.2|) ^ β)) := by gcongr
      _ = g * (|x.1 - y.1| + |x.2 - y.2|) ^ β := by field_simp; ring
      _ ≤ 6 / 5 * g * d ^ β := hC
  -- (3) weighted seminorm
  have hwt : weightedSemi α S (arcsineAvg a G) ≤ ENNReal.ofReal ((18 + 9 / (1 - α)) * g) := by
    apply weightedSemi_le_ofReal
    intro x hx y hy hd hdle
    set d := zDist x y
    have w1 := half_weighted (a := a) hGec hGeH hg hα hα1 ha hd hdle
    have hd' : zDist (x.1, -x.2) (y.1, -y.2) = d := by
      simp only [zDist, d]; congr 1; ring
    have w2 := half_weighted (a := a) hGmc hGmH hg hα hα1 ha (x := (x.1, -x.2)) (y := (y.1, -y.2))
      (by rw [hd']; exact hd) (by rw [hd']; exact hdle)
    rw [hd'] at w2
    simp only at w2
    have hx0 : 0 ≤ x.1 ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith [zDist_nonneg x y]) _
    have hdα : 0 ≤ d ^ α := Real.rpow_nonneg (zDist_nonneg x y) _
    have hcT := four_le_cT hα1
    have hcR := four_le_cR hα1
    -- the numerical constant
    have hnum : 2 / Real.pi * Real.sqrt 2 * (cT α + cR α) ≤ 18 + 9 / (1 - α) := by
      unfold cT cR
      have h1α : 0 < 1 - α := by linarith
      have hq : 0 < 9 / (1 - α) := by positivity
      have hs2 : Real.sqrt 2 < 1.415 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      have hpi' := Real.pi_gt_d2
      rw [show 21 / 2 + 4 / (1 - α) + (9 + 5 / (1 - α)) = 39 / 2 + 9 / (1 - α) by ring,
        div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hpi]
      nlinarith
    calc x.1 ^ (1 / 2 : ℝ) * |arcsineAvg a G x - arcsineAvg a G y|
        ≤ x.1 ^ (1 / 2 : ℝ) * (1 / Real.pi * (|halfAvg a Ge x.1 x.2 - halfAvg a Ge y.1 y.2|
          + |halfAvg a Gm x.1 (-x.2) - halfAvg a Gm y.1 (-y.2)|)) :=
          mul_le_mul_of_nonneg_left (hdiff x hx y hy) hx0
      _ = 1 / Real.pi * (x.1 ^ (1 / 2 : ℝ) * |halfAvg a Ge x.1 x.2 - halfAvg a Ge y.1 y.2|
          + x.1 ^ (1 / 2 : ℝ) * |halfAvg a Gm x.1 (-x.2) - halfAvg a Gm y.1 (-y.2)|) := by ring
      _ ≤ 1 / Real.pi * (Real.sqrt 2 * (cT α + cR α) * g * d ^ α
          + Real.sqrt 2 * (cT α + cR α) * g * d ^ α) := by gcongr
      _ = (2 / Real.pi * Real.sqrt 2 * (cT α + cR α)) * (g * d ^ α) := by ring
      _ ≤ (18 + 9 / (1 - α)) * (g * d ^ α) :=
          mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = (18 + 9 / (1 - α)) * g * d ^ α := by ring
  -- conversion to `ℝ≥0∞`
  have eg : ENNReal.ofReal g = holderSemi1 β J G := ENNReal.ofReal_toReal hGβ.ne
  have hc1 : 0 ≤ 18 + 9 / (1 - α) := by
    have : 0 < 9 / (1 - α) := div_pos (by norm_num) (by linarith); linarith
  have hhol' : holderSemi β S (arcsineAvg a G) ≤ ENNReal.ofReal (6 / 5) * holderSemi1 β J G := by
    rw [← eg, ← ENNReal.ofReal_mul (by norm_num)]; exact hhol
  have hwt' : weightedSemi α S (arcsineAvg a G)
      ≤ ENNReal.ofReal (18 + 9 / (1 - α)) * holderSemi1 β J G := by
    rw [← eg, ← ENNReal.ofReal_mul hc1]; exact hwt
  refine ⟨hsup, hhol', hwt', ?_⟩
  calc zSemi α S (arcsineAvg a G)
      = holderSemi β S (arcsineAvg a G) + weightedSemi α S (arcsineAvg a G) := rfl
    _ ≤ ENNReal.ofReal (6 / 5 * g) + ENNReal.ofReal ((18 + 9 / (1 - α)) * g) := add_le_add hhol hwt
    _ = ENNReal.ofReal ((6 / 5 + (18 + 9 / (1 - α))) * g) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    _ ≤ ENNReal.ofReal ((20 + 9 / (1 - α)) * g) := by
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_right _ hg
        linarith
    _ = ENNReal.ofReal (20 + 9 / (1 - α)) * holderSemi1 β J G := by
        rw [ENNReal.ofReal_mul (by linarith), eg]

end Final

end ZClass
end CriticalCollapse
