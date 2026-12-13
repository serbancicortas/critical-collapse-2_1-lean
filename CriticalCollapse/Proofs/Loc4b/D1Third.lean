module

public import Mathlib
public import CriticalCollapse.Proofs.Loc4b.D1Bounds

/-!
# GT-CT-D1, third-order bound (`k ≥ 2`): `‖∂³D‖ ≤ ‖H‖_{C¹} + ρ‖H‖_{C²}`
 

With `F[g] = P₊[g] + P₋[g]`, `G[g] = P₊[g] − P₋[g]` and `V = ∂_tH`:
`∂_ρF[g] = 2g + G[∂_tg]`, `∂_tF[g] = F[∂_tg]`, `∂_ρG[g] = F[∂_tg]`, `∂_tG[g] = G[∂_tg]`, so
`D_ρρ = H + ½G[V]`, `D_tρ = D_ρt = ½F[V]`, `D_tt = ½G[V]`, and every third derivative is
`(∂H or 0) + ½(F or G)[∂_t²H]`, with `|P_c[g]| ≤ ρ sup|g|`.
-/

@[expose] public section

namespace CriticalCollapse
namespace Loc4b

open Set Loc4 Abel

variable {D : Set (ℝ × ℝ)}

theorem pU_charP (hDD : D1Dom D) {c : ℝ} (hc : |c| ≤ 1) (hstar : CharStar c D) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (charP c g) p = g p + c * charP c (partialV D g) p := by
  have h := charP_transport hDD.compact hDD.convex hc hstar hDD.udiff hg hp
  rw [partialV_charP hDD.compact hDD.convex hc hstar hDD.udiff hg hp] at h
  rw [charP]; linarith

theorem pV_charP (hDD : D1Dom D) {c : ℝ} (hc : |c| ≤ 1) (hstar : CharStar c D) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (charP c g) p = charP c (partialV D g) p :=
  partialV_charP hDD.compact hDD.convex hc hstar hDD.udiff hg hp

theorem pU_charF (hDD : D1Dom D) {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g D) {p : ℝ × ℝ}
    (hp : p ∈ D) : partialU D (charF g) p = 2 * g p + charG (partialV D g) p := by
  rw [partialU_charF hDD hg hp, pU_charP hDD abs_one_le hDD.cplus hg hp,
    pU_charP hDD abs_neg_one_le hDD.cminus hg hp, charG]; ring

theorem pV_charF (hDD : D1Dom D) {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g D) {p : ℝ × ℝ}
    (hp : p ∈ D) : partialV D (charF g) p = charF (partialV D g) p := by
  rw [partialV_charF hDD hg hp, pV_charP hDD abs_one_le hDD.cplus hg hp,
    pV_charP hDD abs_neg_one_le hDD.cminus hg hp, charF]

theorem pU_charG (hDD : D1Dom D) {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g D) {p : ℝ × ℝ}
    (hp : p ∈ D) : partialU D (charG g) p = charF (partialV D g) p := by
  rw [partialU_charG hDD hg hp, pU_charP hDD abs_one_le hDD.cplus hg hp,
    pU_charP hDD abs_neg_one_le hDD.cminus hg hp, charF]; ring

theorem pV_charG (hDD : D1Dom D) {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g D) {p : ℝ × ℝ}
    (hp : p ∈ D) : partialV D (charG g) p = charG (partialV D g) p := by
  rw [partialV_charG hDD hg hp, pV_charP hDD abs_one_le hDD.cplus hg hp,
    pV_charP hDD abs_neg_one_le hDD.cminus hg hp, charG]

theorem abs_charP_le {c : ℝ} (hstar : CharStar c D) {g : ℝ × ℝ → ℝ} {M : ℝ}
    (hM : ∀ z ∈ D, |g z| ≤ M) {p : ℝ × ℝ} (hp : p ∈ D) (hρ : 0 ≤ p.1) :
    |charP c g p| ≤ p.1 * M := by
  rw [charP, abs_mul, abs_of_nonneg hρ]
  have := abs_chI_le hstar 1 0 0 hM hp
  rw [abs_one, one_mul] at this
  exact mul_le_mul_of_nonneg_left this hρ

theorem abs_charF_le (hDD : D1Dom D) {g : ℝ × ℝ → ℝ} {M : ℝ} (hM : ∀ z ∈ D, |g z| ≤ M)
    {p : ℝ × ℝ} (hp : p ∈ D) (hρ : 0 ≤ p.1) : |charF g p| ≤ 2 * (p.1 * M) := by
  have h1 := abs_charP_le hDD.cplus hM hp hρ
  have h2 := abs_charP_le hDD.cminus hM hp hρ
  rw [charF]
  calc _ ≤ |charP 1 g p| + |charP (-1) g p| := abs_add_le _ _
    _ ≤ _ := by linarith

theorem abs_charG_le (hDD : D1Dom D) {g : ℝ × ℝ → ℝ} {M : ℝ} (hM : ∀ z ∈ D, |g z| ≤ M)
    {p : ℝ × ℝ} (hp : p ∈ D) (hρ : 0 ≤ p.1) : |charG g p| ≤ 2 * (p.1 * M) := by
  have h1 := abs_charP_le hDD.cplus hM hp hρ
  have h2 := abs_charP_le hDD.cminus hM hp hρ
  rw [charG]
  calc _ ≤ |charP 1 g p| + |charP (-1) g p| := abs_sub _ _
    _ ≤ _ := by linarith

theorem diff_charF (hDD : D1Dom D) {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g D) :
    DifferentiableOn ℝ (charF g) D :=
  (contDiffOn_charF hDD 1 hg).differentiableOn one_ne_zero

theorem diff_charG (hDD : D1Dom D) {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g D) :
    DifferentiableOn ℝ (charG g) D :=
  (contDiffOn_charG hDD 1 hg).differentiableOn one_ne_zero

/-- `pd D true = ∂_ρ = partialU D`, `pd D false = ∂_t = partialV D`. -/
noncomputable def pd (D : Set (ℝ × ℝ)) (b : Bool) : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ :=
  if b then partialU D else partialV D

/-- Graph node GT-CT-D1 ( clause `k ≥ 2`), third-order bound:
on `Δ_J = sideTriangle t₀ δ` (`0 < δ`), for `H ∈ C^k(Δ_J)`, `k = n+2 ≥ 2`, with
`|∂_ρH|, |∂_tH| ≤ M₁` and `|∂_t²H| ≤ M₂` on `Δ_J` (`M₁ ≤ ‖H‖_{C¹}`, `M₂ ≤ ‖H‖_{C²}`), every
third derivative `∂_a∂_b∂_c D[H]` (`a, b, c ∈ {ρ, t}`, within `Δ_J`) is bounded at `(ρ,t)` by
`M₁ + ρ M₂`. -/
theorem gtCtD1_thirdOrderBound (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) {H : ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ (n + 2 : ℕ) H (sideTriangle t₀ δ)) {M₁ M₂ : ℝ}
    (hM₁ : ∀ q ∈ sideTriangle t₀ δ, |partialU (sideTriangle t₀ δ) H q| ≤ M₁ ∧
      |partialV (sideTriangle t₀ δ) H q| ≤ M₁)
    (hM₂ : ∀ q ∈ sideTriangle t₀ δ,
      |partialV (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) H) q| ≤ M₂)
    {p : ℝ × ℝ} (hp : p ∈ sideTriangle t₀ δ) :
    ∀ d₁ d₂ d₃ : Bool, |pd (sideTriangle t₀ δ) d₁ (pd (sideTriangle t₀ δ) d₂
      (pd (sideTriangle t₀ δ) d₃ (sideD H))) p| ≤ M₁ + p.1 * M₂ := by
  set Δ := sideTriangle t₀ δ with hΔ
  have hDD := d1Dom_sideTriangle t₀ hδ
  have hs := hDD.udiff
  have hH1 : ContDiffOn ℝ 1 H Δ := hH.of_le (by exact_mod_cast (by omega : 1 ≤ n + 2))
  have hH2 : ContDiffOn ℝ (1 + 1 : ℕ) H Δ := hH.of_le (by exact_mod_cast (by omega : 1 + 1 ≤ n + 2))
  have hV1 : ContDiffOn ℝ 1 (partialV Δ H) Δ := contDiffOn_dirD (e := (0, 1)) (n := 1) hs hH2
  have hρ : 0 ≤ p.1 := hp.1
  have dH : DifferentiableOn ℝ H Δ := hH1.differentiableOn one_ne_zero
  set V := partialV Δ H with hVdef
  have heq : EqOn (sideD H) (solW H) Δ := fun q hq => sideD_eq_solW hH1.continuousOn hq
  -- first derivatives
  have hU1 : EqOn (partialU Δ (sideD H)) (fun q => 1 / 2 * charF H q) Δ :=
    fun q hq => (partialU_congr heq hq).trans (partialU_solW hDD hH1 hq)
  have hV1' : EqOn (partialV Δ (sideD H)) (fun q => 1 / 2 * charG H q) Δ :=
    fun q hq => (partialV_congr heq hq).trans (partialV_solW hDD hH1 hq)
  -- second derivatives
  have sUU : EqOn (partialU Δ (partialU Δ (sideD H))) (fun q => H q + 1 / 2 * charG V q) Δ := by
    intro q hq
    rw [partialU_congr hU1 hq, partialU_const_mul hs (diff_charF hDD hH1) _ hq]
    dsimp only; rw [pU_charF hDD hH1 hq]; ring
  have sVU : EqOn (partialV Δ (partialU Δ (sideD H))) (fun q => 1 / 2 * charF V q) Δ := by
    intro q hq
    rw [partialV_congr hU1 hq, partialV_const_mul hs (diff_charF hDD hH1) _ hq]
    dsimp only; rw [pV_charF hDD hH1 hq]
  have sUV : EqOn (partialU Δ (partialV Δ (sideD H))) (fun q => 1 / 2 * charF V q) Δ := by
    intro q hq
    rw [partialU_congr hV1' hq, partialU_const_mul hs (diff_charG hDD hH1) _ hq]
    dsimp only; rw [pU_charG hDD hH1 hq]
  have sVV : EqOn (partialV Δ (partialV Δ (sideD H))) (fun q => 1 / 2 * charG V q) Δ := by
    intro q hq
    rw [partialV_congr hV1' hq, partialV_const_mul hs (diff_charG hDD hH1) _ hq]
    dsimp only; rw [pV_charG hDD hH1 hq]
  -- third-derivative values at `p`
  have dGV : DifferentiableOn ℝ (fun q => 1 / 2 * charG V q) Δ := (diff_charG hDD hV1).const_mul _
  have dFV : DifferentiableOn ℝ (fun q => 1 / 2 * charF V q) Δ := (diff_charF hDD hV1).const_mul _
  have tU_UU : partialU Δ (partialU Δ (partialU Δ (sideD H))) p =
      partialU Δ H p + 1 / 2 * charF (partialV Δ V) p := by
    rw [partialU_congr sUU hp, partialU_add hs dH dGV hp]
    dsimp only
    rw [partialU_const_mul hs (diff_charG hDD hV1) _ hp]
    dsimp only; rw [pU_charG hDD hV1 hp]
  have tV_UU : partialV Δ (partialU Δ (partialU Δ (sideD H))) p =
      V p + 1 / 2 * charG (partialV Δ V) p := by
    rw [partialV_congr sUU hp, partialV_add hs dH dGV hp]
    dsimp only
    rw [partialV_const_mul hs (diff_charG hDD hV1) _ hp]
    dsimp only; rw [pV_charG hDD hV1 hp]
  have tU_F : ∀ {f : ℝ × ℝ → ℝ}, EqOn f (fun q => 1 / 2 * charF V q) Δ →
      partialU Δ f p = V p + 1 / 2 * charG (partialV Δ V) p := by
    intro f hf
    rw [partialU_congr hf hp, partialU_const_mul hs (diff_charF hDD hV1) _ hp]
    dsimp only; rw [pU_charF hDD hV1 hp]; ring
  have tV_F : ∀ {f : ℝ × ℝ → ℝ}, EqOn f (fun q => 1 / 2 * charF V q) Δ →
      partialV Δ f p = 1 / 2 * charF (partialV Δ V) p := by
    intro f hf
    rw [partialV_congr hf hp, partialV_const_mul hs (diff_charF hDD hV1) _ hp]
    dsimp only; rw [pV_charF hDD hV1 hp]
  have tU_G : ∀ {f : ℝ × ℝ → ℝ}, EqOn f (fun q => 1 / 2 * charG V q) Δ →
      partialU Δ f p = 1 / 2 * charF (partialV Δ V) p := by
    intro f hf
    rw [partialU_congr hf hp, partialU_const_mul hs (diff_charG hDD hV1) _ hp]
    dsimp only; rw [pU_charG hDD hV1 hp]
  have tV_G : ∀ {f : ℝ × ℝ → ℝ}, EqOn f (fun q => 1 / 2 * charG V q) Δ →
      partialV Δ f p = 1 / 2 * charG (partialV Δ V) p := by
    intro f hf
    rw [partialV_congr hf hp, partialV_const_mul hs (diff_charG hDD hV1) _ hp]
    dsimp only; rw [pV_charG hDD hV1 hp]
  -- bounds
  have bF := abs_charF_le hDD hM₂ hp hρ
  have bG := abs_charG_le hDD hM₂ hp hρ
  have bU := (hM₁ p hp).1
  have bV := (hM₁ p hp).2
  have hM₂0 : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ p hp)
  have hM₁0 : 0 ≤ M₁ := (abs_nonneg _).trans bU
  have k1 : ∀ x : ℝ, |x| ≤ M₁ → ∀ y : ℝ, |y| ≤ 2 * (p.1 * M₂) → |x + 1 / 2 * y| ≤ M₁ + p.1 * M₂ :=
    fun x hx y hy => (abs_add_le _ _).trans (by rw [abs_mul]; norm_num; linarith)
  have k2 : ∀ y : ℝ, |y| ≤ 2 * (p.1 * M₂) → |1 / 2 * y| ≤ M₁ + p.1 * M₂ :=
    fun y hy => by rw [abs_mul]; norm_num; linarith
  intro d₁ d₂ d₃
  cases d₁ <;> cases d₂ <;> cases d₃ <;> simp only [pd, Bool.false_eq_true, ↓reduceIte]
  · rw [tV_G sVV]; exact k2 _ bG
  · rw [tV_F sVU]; exact k2 _ bF
  · rw [tV_F sUV]; exact k2 _ bF
  · rw [tV_UU]; exact k1 _ bV _ bG
  · rw [tU_G sVV]; exact k2 _ bF
  · rw [tU_F sVU]; exact k1 _ bV _ bG
  · rw [tU_F sUV]; exact k1 _ bV _ bG
  · rw [tU_UU]; exact k1 _ bU _ bF

end Loc4b
end CriticalCollapse
