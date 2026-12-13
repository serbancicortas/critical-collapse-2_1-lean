module

public import Mathlib
public import CriticalCollapse.Proofs.Loc4b.D1Exist

/-!
# GT-CT-D1: the solution `W = ½∫₀^ρ (P₊ + P₋)(r,t) dr`

On a compact convex `D` with unique derivatives, star-shaped along `ρ` and containing both
characteristic segments: `∂_ρW = ½F`, `∂_tW = ½G`; `W ∈ C^{k+1}` for `H ∈ C^k`, `k ≥ 1`;
`W_ρρ − W_tt = H`; `W = W_ρ = 0` and `W_ρρ = H` at `ρ = 0`.
-/

@[expose] public section

namespace CriticalCollapse
namespace Loc4b

open Set Filter Topology Loc4

variable {D : Set (ℝ × ℝ)}

/-- Domain hypotheses used for `D[H]`. -/
structure D1Dom (D : Set (ℝ × ℝ)) : Prop where
  compact : IsCompact D
  convex : Convex ℝ D
  udiff : UniqueDiffOn ℝ D
  rstar : RhoStar D
  cplus : CharStar 1 D
  cminus : CharStar (-1) D

theorem abs_one_le : |(1 : ℝ)| ≤ 1 := by simp
theorem abs_neg_one_le : |(-1 : ℝ)| ≤ 1 := by simp

theorem contDiffOn_charP (hDD : D1Dom D) {c : ℝ} (hc : |c| ≤ 1) (hstar : CharStar c D)
    (n : ℕ) {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ n H D) : ContDiffOn ℝ n (charP c H) D :=
  contDiffOn_fst.mul (contDiffOn_chI hDD.compact hDD.convex hc hstar hDD.udiff n 1 0 0 hH)

theorem contDiffOn_charF (hDD : D1Dom D) (n : ℕ) {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ n H D) :
    ContDiffOn ℝ n (charF H) D :=
  (contDiffOn_charP hDD abs_one_le hDD.cplus n hH).add
    (contDiffOn_charP hDD abs_neg_one_le hDD.cminus n hH)

theorem contDiffOn_charG (hDD : D1Dom D) (n : ℕ) {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ n H D) :
    ContDiffOn ℝ n (charG H) D :=
  (contDiffOn_charP hDD abs_one_le hDD.cplus n hH).sub
    (contDiffOn_charP hDD abs_neg_one_le hDD.cminus n hH)

theorem partialU_add (hs : UniqueDiffOn ℝ D) {u v : ℝ × ℝ → ℝ} (hu : DifferentiableOn ℝ u D)
    (hv : DifferentiableOn ℝ v D) :
    EqOn (partialU D (fun q => u q + v q)) (fun q => partialU D u q + partialU D v q) D := by
  intro p hp
  simp [partialU, fderivWithin_fun_add (hs p hp) (hu p hp) (hv p hp)]

theorem partialV_add (hs : UniqueDiffOn ℝ D) {u v : ℝ × ℝ → ℝ} (hu : DifferentiableOn ℝ u D)
    (hv : DifferentiableOn ℝ v D) :
    EqOn (partialV D (fun q => u q + v q)) (fun q => partialV D u q + partialV D v q) D := by
  intro p hp
  simp [partialV, fderivWithin_fun_add (hs p hp) (hu p hp) (hv p hp)]

theorem partialU_const_mul (hs : UniqueDiffOn ℝ D) {u : ℝ × ℝ → ℝ} (hu : DifferentiableOn ℝ u D)
    (a : ℝ) : EqOn (partialU D (fun q => a * u q)) (fun q => a * partialU D u q) D := by
  intro p hp
  simp [partialU, fderivWithin_const_mul (hs p hp) (hu p hp)]

theorem partialV_const_mul (hs : UniqueDiffOn ℝ D) {u : ℝ × ℝ → ℝ} (hu : DifferentiableOn ℝ u D)
    (a : ℝ) : EqOn (partialV D (fun q => a * u q)) (fun q => a * partialV D u q) D := by
  intro p hp
  simp [partialV, fderivWithin_const_mul (hs p hp) (hu p hp)]

theorem diff_charP (hDD : D1Dom D) {c : ℝ} (hc : |c| ≤ 1) (hstar : CharStar c D)
    {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ 1 H D) : DifferentiableOn ℝ (charP c H) D :=
  fun _ hp => (hasFDerivWithinAt_charP hDD.compact hDD.convex hc hstar hDD.udiff hH hp).differentiableWithinAt

theorem transport_plus (hDD : D1Dom D) {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ 1 H D) {p : ℝ × ℝ}
    (hp : p ∈ D) : partialU D (charP 1 H) p - partialV D (charP 1 H) p = H p := by
  have := charP_transport hDD.compact hDD.convex abs_one_le hDD.cplus hDD.udiff hH hp
  simpa using this

theorem transport_minus (hDD : D1Dom D) {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ 1 H D) {p : ℝ × ℝ}
    (hp : p ∈ D) : partialU D (charP (-1) H) p + partialV D (charP (-1) H) p = H p := by
  have := charP_transport hDD.compact hDD.convex abs_neg_one_le hDD.cminus hDD.udiff hH hp
  linarith

theorem partialU_charF (hDD : D1Dom D) {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ 1 H D) {p : ℝ × ℝ}
    (hp : p ∈ D) : partialU D (charF H) p =
      partialU D (charP 1 H) p + partialU D (charP (-1) H) p :=
  partialU_add hDD.udiff (diff_charP hDD abs_one_le hDD.cplus hH)
    (diff_charP hDD abs_neg_one_le hDD.cminus hH) hp

theorem partialV_charF (hDD : D1Dom D) {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ 1 H D) {p : ℝ × ℝ}
    (hp : p ∈ D) : partialV D (charF H) p =
      partialV D (charP 1 H) p + partialV D (charP (-1) H) p :=
  partialV_add hDD.udiff (diff_charP hDD abs_one_le hDD.cplus hH)
    (diff_charP hDD abs_neg_one_le hDD.cminus hH) hp

theorem partialU_charG (hDD : D1Dom D) {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ 1 H D) {p : ℝ × ℝ}
    (hp : p ∈ D) : partialU D (charG H) p =
      partialU D (charP 1 H) p - partialU D (charP (-1) H) p :=
  partialU_sub hDD.udiff (diff_charP hDD abs_one_le hDD.cplus hH)
    (diff_charP hDD abs_neg_one_le hDD.cminus hH) hp

theorem partialV_charG (hDD : D1Dom D) {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ 1 H D) {p : ℝ × ℝ}
    (hp : p ∈ D) : partialV D (charG H) p =
      partialV D (charP 1 H) p - partialV D (charP (-1) H) p :=
  partialV_sub hDD.udiff (diff_charP hDD abs_one_le hDD.cplus hH)
    (diff_charP hDD abs_neg_one_le hDD.cminus hH) hp

/-- `∂_ρ G = ∂_t F`. -/
theorem partialU_charG_eq (hDD : D1Dom D) {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ 1 H D)
    {p : ℝ × ℝ} (hp : p ∈ D) : partialU D (charG H) p = partialV D (charF H) p := by
  rw [partialU_charG hDD hH hp, partialV_charF hDD hH hp]
  have h1 := transport_plus hDD hH hp
  have h2 := transport_minus hDD hH hp
  linarith

theorem scaleRho_eq (s : ℝ) (p : ℝ × ℝ) :
    scaleRho s p = ((0 : ℝ), p.2) + s • (p.1, (0 : ℝ)) := by
  ext <;> simp [scaleRho]

/-- `∫₀¹ F(sρ,t) ds + ρ ∫₀¹ s ∂_ρF(sρ,t) ds = F(ρ,t)`. -/
theorem ftc_charF (hDD : D1Dom D) {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ 1 H D) {p : ℝ × ℝ}
    (hp : p ∈ D) :
    avgI 0 (charF H) p + p.1 * avgI 1 (partialU D (charF H)) p = charF H p := by
  have hF := contDiffOn_charF hDD 1 hH
  have hs := hDD.udiff
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, ((0 : ℝ), p.2) + s • (p.1, (0 : ℝ)) ∈ D :=
    fun s hs' => by rw [← scaleRho_eq]; exact hDD.rstar p hp s hs'
  have hftc := ftc_seg hs hF _ _ hseg (w := fun s => s) (w' := fun _ => 1)
    (fun s => hasDerivAt_id s) continuous_const
  have hend : ((0 : ℝ), p.2) + (p.1, (0 : ℝ)) = p := by ext <;> simp
  simp only [one_mul, zero_mul, sub_zero, hend] at hftc
  rw [← hftc]
  have hF'c : ContinuousOn (fderivWithin ℝ (charF H) D) D :=
    hF.continuousOn_fderivWithin hs le_rfl
  have hUc : ContinuousOn (partialU D (charF H)) D := fun z hz =>
    (hF'c z hz).clm_apply continuousWithinAt_const
  have I0 := intI hDD.rstar 0 hF.continuousOn hp
  have I1 := intI hDD.rstar 1 hUc hp
  have hpt : ∀ s : ℝ, charF H (((0 : ℝ), p.2) + s • (p.1, (0 : ℝ))) +
      s * fderivWithin ℝ (charF H) D (((0 : ℝ), p.2) + s • (p.1, (0 : ℝ))) (p.1, (0 : ℝ)) =
      s ^ 0 * charF H (scaleRho s p) + p.1 * (s ^ 1 * partialU D (charF H) (scaleRho s p)) := by
    intro s
    rw [← scaleRho_eq, fderivWithin_apply_eq]
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_add I0 (I1.const_mul _), intervalIntegral.integral_const_mul]
  rfl

/-- `ρ ∫₀¹ ∂_tF(sρ,t) ds = G(ρ,t)`. -/
theorem ftc_charG (hDD : D1Dom D) {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ 1 H D) {p : ℝ × ℝ}
    (hp : p ∈ D) : p.1 * avgI 0 (partialV D (charF H)) p = charG H p := by
  have hG := contDiffOn_charG hDD 1 hH
  have hF := contDiffOn_charF hDD 1 hH
  have hs := hDD.udiff
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, ((0 : ℝ), p.2) + s • (p.1, (0 : ℝ)) ∈ D :=
    fun s hs' => by rw [← scaleRho_eq]; exact hDD.rstar p hp s hs'
  have hftc := ftc_seg hs hG _ _ hseg (w := fun _ => (1 : ℝ)) (w' := fun _ => 0)
    (fun s => hasDerivAt_const s 1) continuous_const
  have hend : ((0 : ℝ), p.2) + (p.1, (0 : ℝ)) = p := by ext <;> simp
  have hG0 : charG H ((0 : ℝ), p.2) = 0 := by simp [charG, charP]
  simp only [zero_mul, one_mul, zero_add, hend, hG0, sub_zero] at hftc
  rw [← hftc]
  have hF'c : ContinuousOn (fderivWithin ℝ (charF H) D) D :=
    hF.continuousOn_fderivWithin hs le_rfl
  have hVc : ContinuousOn (partialV D (charF H)) D := fun z hz =>
    (hF'c z hz).clm_apply continuousWithinAt_const
  rw [avgI, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs' => ?_
  rw [uIcc_of_le zero_le_one] at hs'
  have hz : scaleRho s p ∈ D := hDD.rstar p hp s hs'
  rw [← scaleRho_eq, fderivWithin_apply_eq, partialU_charG_eq hDD hH hz]
  ring

/-- `dW = ½F dρ + ½G dt`. -/
theorem hasFDerivWithinAt_solW (hDD : D1Dom D) {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ 1 H D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    HasFDerivWithinAt (solW H) ((1 / 2 * charF H p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (1 / 2 * charG H p) • ContinuousLinearMap.snd ℝ ℝ ℝ) D p := by
  have hF := contDiffOn_charF hDD 1 hH
  have hA := hasFDerivWithinAt_avgI hDD.compact hDD.convex hDD.rstar hDD.udiff 0 hF hp
  have h1 : HasFDerivWithinAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) D p :=
    hasFDerivWithinAt_fst
  have h2 := (h1.mul hA).const_mul (1 / 2)
  refine h2.congr_fderiv ?_
  have e1 := ftc_charF hDD hH hp
  have e2 := ftc_charG hDD hH hp
  ext
  · simp; linarith
  · simp; linarith

theorem partialU_solW (hDD : D1Dom D) {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ 1 H D) :
    EqOn (partialU D (solW H)) (fun p => 1 / 2 * charF H p) D := by
  intro p hp
  rw [partialU, (hasFDerivWithinAt_solW hDD hH hp).fderivWithin (hDD.udiff p hp)]
  simp

theorem partialV_solW (hDD : D1Dom D) {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ 1 H D) :
    EqOn (partialV D (solW H)) (fun p => 1 / 2 * charG H p) D := by
  intro p hp
  rw [partialV, (hasFDerivWithinAt_solW hDD hH hp).fderivWithin (hDD.udiff p hp)]
  simp

/-- `W ∈ C^{k+1}` for `H ∈ C^k`, `k ≥ 1`. -/
theorem contDiffOn_solW (hDD : D1Dom D) (n : ℕ) {H : ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ (n + 1 : ℕ) H D) : ContDiffOn ℝ (n + 1 + 1 : ℕ) (solW H) D := by
  have hH1 : ContDiffOn ℝ 1 H D := hH.of_le (by exact_mod_cast Nat.le_add_left 1 n)
  have hcast : ((n + 1 + 1 : ℕ) : WithTop ℕ∞) = ((n + 1 : ℕ) : WithTop ℕ∞) + 1 := by
    push_cast; rfl
  rw [hcast, contDiffOn_succ_iff_fderivWithin hDD.udiff]
  refine ⟨fun p hp => (hasFDerivWithinAt_solW hDD hH1 hp).differentiableWithinAt, by simp, ?_⟩
  have hrhs : ContDiffOn ℝ (n + 1 : ℕ) (fun p => (1 / 2 * charF H p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (1 / 2 * charG H p) • ContinuousLinearMap.snd ℝ ℝ ℝ) D :=
    ((contDiffOn_const.mul (contDiffOn_charF hDD (n + 1) hH)).smul contDiffOn_const).add
      ((contDiffOn_const.mul (contDiffOn_charG hDD (n + 1) hH)).smul contDiffOn_const)
  exact hrhs.congr fun p hp => (hasFDerivWithinAt_solW hDD hH1 hp).fderivWithin (hDD.udiff p hp)

/-- `W_ρρ − W_tt = H` on `D`. -/
theorem solW_wave (hDD : D1Dom D) {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ 1 H D) {p : ℝ × ℝ}
    (hp : p ∈ D) :
    partialU D (partialU D (solW H)) p - partialV D (partialV D (solW H)) p = H p := by
  have hs := hDD.udiff
  have dF : DifferentiableOn ℝ (charF H) D :=
    (contDiffOn_charF hDD 1 hH).differentiableOn one_ne_zero
  have dG : DifferentiableOn ℝ (charG H) D :=
    (contDiffOn_charG hDD 1 hH).differentiableOn one_ne_zero
  rw [partialU_congr (partialU_solW hDD hH) hp, partialV_congr (partialV_solW hDD hH) hp,
    partialU_const_mul hs dF _ hp, partialV_const_mul hs dG _ hp]
  dsimp only
  rw [partialU_charF hDD hH hp, partialV_charG hDD hH hp]
  have h1 := transport_plus hDD hH hp
  have h2 := transport_minus hDD hH hp
  linarith

theorem solW_zero (H : ℝ × ℝ → ℝ) (t : ℝ) : solW H ((0 : ℝ), t) = 0 := by
  simp [solW]

theorem partialU_solW_zero (hDD : D1Dom D) {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ 1 H D) {t : ℝ}
    (ht : ((0 : ℝ), t) ∈ D) : partialU D (solW H) ((0 : ℝ), t) = 0 := by
  rw [partialU_solW hDD hH ht]
  simp [charF, charP]

theorem chI_one_zero (c : ℝ) (H : ℝ × ℝ → ℝ) (t : ℝ) : chI c 1 0 0 H ((0 : ℝ), t) = H (0, t) := by
  simp [chI, chW, charMap]

/-- `W_ρρ = H` on `Γ`. -/
theorem solW_gamma (hDD : D1Dom D) {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ 1 H D) {t : ℝ}
    (ht : ((0 : ℝ), t) ∈ D) :
    partialU D (partialU D (solW H)) ((0 : ℝ), t) = H (0, t) := by
  have hs := hDD.udiff
  have dF : DifferentiableOn ℝ (charF H) D :=
    (contDiffOn_charF hDD 1 hH).differentiableOn one_ne_zero
  rw [partialU_congr (partialU_solW hDD hH) ht, partialU_const_mul hs dF _ ht]
  dsimp only
  rw [partialU_charF hDD hH ht,
    partialU_charP hDD.compact hDD.convex abs_one_le hDD.cplus hs hH ht,
    partialU_charP hDD.compact hDD.convex abs_neg_one_le hDD.cminus hs hH ht,
    chI_one_zero, chI_one_zero]
  ring

end Loc4b
end CriticalCollapse
