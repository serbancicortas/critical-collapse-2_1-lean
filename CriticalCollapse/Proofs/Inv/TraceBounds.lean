module

public import CriticalCollapse.Proofs.Inv.FieldClasses
public import CriticalCollapse.Proofs.YClass.Basic

/-!
# Outgoing traces of interior-weighted fields: derivative identities and weighted bounds

Common machinery for GT-CT-INVp ( L.487–493) and
C3-INVp ( L.400–410).

* Along the outgoing ray `u = u₁` the point is `(rho,t) = (x/2, u₁ + x/2)` with `x = v - u₁`,
  so `f^(j) = 2^{-j} (∂_t + ∂_rho)^j φ j`-th
  within-domain derivative of the trace is the `j`-th within-domain Fréchet derivative of `φ`
  on the triangle applied to `(1/2,1/2)`, and expand it into the `2^j` coordinate partials.
* The weighted quotient of the trace is bounded by `1.81 ⟨φ⟩_j`. For `8|x-y|² ≤ x²` one
  weighted step with base `P` suffices (constant `√2`); otherwise the unweighted `β`-Hölder
  term gives the constant `(x/|x-y|)^{1/2} ≤ √3`. Both are `≤ 1.81`.
-/

@[expose] public section

namespace CriticalCollapse
namespace Inv

open Set YClass

/-- The triangle `Δ(t₀,t₀+δ)` is convex. -/
theorem convex_triangle (t₀ δ : ℝ) : Convex ℝ (triangle t₀ δ) := by
  intro x hx y hy a b ha hb hab
  simp only [triangle, Set.mem_ofPred_eq] at hx hy ⊢
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
  obtain ⟨hy1, hy2, hy3, hy4⟩ := hy
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg ha hx1, mul_nonneg hb hy1]
  · nlinarith [mul_nonneg ha (sub_nonneg.2 hx2), mul_nonneg hb (sub_nonneg.2 hy2)]
  · nlinarith [mul_nonneg ha (sub_nonneg.2 hx3), mul_nonneg hb (sub_nonneg.2 hy3)]
  · nlinarith [mul_nonneg ha (sub_nonneg.2 hx4), mul_nonneg hb (sub_nonneg.2 hy4)]

/-- The triangle has nonempty interior when `δ > 0`. -/
theorem interior_triangle_nonempty {t₀ δ : ℝ} (hδ : 0 < δ) :
    (interior (triangle t₀ δ)).Nonempty := by
  let U : Set (ℝ × ℝ) := {p | 0 < p.1} ∩ {p | p.1 < δ / 2} ∩ {p | t₀ + p.1 < p.2} ∩
    {p | p.2 < t₀ + δ - p.1}
  have hU : IsOpen U := by
    refine ((IsOpen.inter (IsOpen.inter ?_ ?_) ?_)).inter ?_
    · exact isOpen_lt continuous_const continuous_fst
    · exact isOpen_lt continuous_fst continuous_const
    · exact isOpen_lt (continuous_const.add continuous_fst) continuous_snd
    · exact isOpen_lt continuous_snd (continuous_const.sub continuous_fst)
  have hsub : U ⊆ triangle t₀ δ := by
    rintro p ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    simp only [triangle, Set.mem_ofPred_eq] at h1 h2 h3 h4 ⊢
    exact ⟨h1.le, h2.le, h3.le, h4.le⟩
  refine ⟨(δ / 4, t₀ + δ / 2), interior_maximal hsub hU ?_⟩
  simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, by linarith⟩

/-- Within-domain derivatives on the triangle are unique. -/
theorem uniqueDiffOn_triangle {t₀ δ : ℝ} (hδ : 0 < δ) : UniqueDiffOn ℝ (triangle t₀ δ) :=
  uniqueDiffOn_convex (convex_triangle t₀ δ) (interior_triangle_nonempty hδ)

/-- Higher within-domain derivatives of `φ ∘ A` along an affine line `A` with velocity `w`. -/
theorem iteratedDerivWithin_comp_affine {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {φ : ℝ × ℝ → ℝ} {k : ℕ} (hφ : ContDiffOn ℝ k φ D) {A : ℝ → ℝ × ℝ} {w : ℝ × ℝ}
    (hA : ∀ y, HasDerivAt A w y) {ℓ : ℝ} (hℓ : 0 < ℓ) (hmaps : MapsTo A (Icc 0 ℓ) D) :
    ∀ n ≤ k, ∀ x ∈ Icc (0 : ℝ) ℓ,
      iteratedDerivWithin n (φ ∘ A) (Icc 0 ℓ) x =
        iteratedFDerivWithin ℝ n φ D (A x) (fun _ => w) := by
  intro n
  induction n with
  | zero =>
    intro _ x _
    simp
  | succ n ih =>
    intro hn x hx
    have hn' : n ≤ k := Nat.le_of_succ_le hn
    rw [iteratedDerivWithin_succ]
    rw [derivWithin_congr (fun y hy => ih hn' y hy) (ih hn' x hx)]
    have hlt : ((n : ℕ) : WithTop ℕ∞) < (k : WithTop ℕ∞) := by
      exact_mod_cast Nat.lt_of_succ_le hn
    have hGdiff : DifferentiableOn ℝ (iteratedFDerivWithin ℝ n φ D) D :=
      hφ.differentiableOn_iteratedFDerivWithin hlt hD
    have hG : HasFDerivWithinAt (iteratedFDerivWithin ℝ n φ D)
        (fderivWithin ℝ (iteratedFDerivWithin ℝ n φ D) D (A x)) D (A x) :=
      (hGdiff (A x) (hmaps hx)).hasFDerivWithinAt
    have hcomp := hG.comp_hasDerivWithinAt x (hA x).hasDerivWithinAt hmaps
    have hev := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℝ × ℝ) ℝ
      (fun _ => w)).hasFDerivAt.comp_hasDerivWithinAt x hcomp
    have hev' : HasDerivWithinAt (fun y => iteratedFDerivWithin ℝ n φ D (A y) (fun _ => w))
        ((fderivWithin ℝ (iteratedFDerivWithin ℝ n φ D) D (A x) w) (fun _ => w))
        (Icc 0 ℓ) x := hev
    rw [hev'.derivWithin (uniqueDiffOn_Icc hℓ x hx), iteratedFDerivWithin_succ_apply_left]
    rfl

/-- Expansion of a multilinear map on the diagonal `(1/2,1/2)` into coordinate partials:
`M(w,…,w) = 2^{-n} ∑_r M(e_{r 0},…,e_{r (n-1)})`. -/
theorem multilinear_halfDiag {n : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × ℝ) ℝ) :
    M (fun _ => ((1 / 2 : ℝ), (1 / 2 : ℝ))) =
      (1 / 2 : ℝ) ^ n * ∑ r : Fin n → Fin 2, M (fun i => coordDir (r i)) := by
  have hw : ((1 / 2 : ℝ), (1 / 2 : ℝ)) = ∑ j : Fin 2, (1 / 2 : ℝ) • coordDir j := by
    simp [Fin.sum_univ_two, coordDir]
  rw [hw, M.map_sum (fun _ j => (1 / 2 : ℝ) • coordDir j), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [M.map_smul_univ (fun _ => (1 / 2 : ℝ)) (fun i => coordDir (r i))]
  simp [Finset.prod_const]

/-- An average over the `2^n` index maps is bounded by a uniform bound on the terms. -/
theorem abs_half_pow_sum_le {n : ℕ} {a : (Fin n → Fin 2) → ℝ} {B : ℝ}
    (h : ∀ r, |a r| ≤ B) : |(1 / 2 : ℝ) ^ n * ∑ r, a r| ≤ B := by
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc (1 / 2 : ℝ) ^ n * |∑ r, a r| ≤ (1 / 2 : ℝ) ^ n * ∑ r, |a r| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (1 / 2 : ℝ) ^ n * ∑ _r : Fin n → Fin 2, B := by
        gcongr with r; exact h r
    _ = B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rw [← mul_assoc, ← mul_pow]
        norm_num

/-- The outgoing ray `u = u₁` with vertex parameter `x = v - u₁`:
`(rho,t) = (x/2, u₁ + x/2)`. -/
noncomputable def traceLine (u₁ x : ℝ) : ℝ × ℝ := (x / 2, u₁ + x / 2)

theorem outgoingTraceData_eq (φ : ℝ × ℝ → ℝ) (u₁ : ℝ) :
    outgoingTraceData φ u₁ = φ ∘ traceLine u₁ := by
  funext x
  simp only [outgoingTraceData, outgoingTrace, outgoingTracePoint, traceLine, Function.comp]
  congr 1
  ext <;> ring

theorem hasDerivAt_traceLine (u₁ y : ℝ) :
    HasDerivAt (traceLine u₁) ((1 / 2 : ℝ), (1 / 2 : ℝ)) y := by
  have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) y := (hasDerivAt_id' y).div_const 2
  have h2 : HasDerivAt (fun x : ℝ => u₁ + x / 2) (1 / 2) y := h1.const_add u₁
  exact h1.prodMk h2

theorem mapsTo_traceLine {t₀ δ u₁ : ℝ} (ht : t₀ ≤ u₁) :
    MapsTo (traceLine u₁) (Icc 0 (t₀ + δ - u₁)) (triangle t₀ δ) := by
  intro x hx
  simp only [traceLine, triangle, Set.mem_ofPred_eq]
  refine ⟨by linarith [hx.1], by linarith [hx.2], by linarith, by linarith [hx.2]⟩

/-- Euclidean distance between two points of the outgoing ray. -/
theorem euclDist_traceLine (u₁ x y : ℝ) :
    euclDist (traceLine u₁ x) (traceLine u₁ y) = Real.sqrt ((x - y) ^ 2 / 2) := by
  unfold euclDist traceLine
  congr 1
  ring

/-- Per-partial step estimate on the ray (the core of, with the constant
`1.81`): an unweighted `β`-Hölder bound and a weighted `α`-bound for `g` give
`x^{1/2} |g(P) - g(Q)| ≤ 1.81 (H + W) |x-y|^α`. -/
theorem ray_step_bound {α t₀ δ u₁ H W : ℝ} (hα : 1 / 2 < α) {g : ℝ × ℝ → ℝ}
    (hH0 : 0 ≤ H) (hW0 : 0 ≤ W)
    (hHol : ∀ p ∈ triangle t₀ δ, ∀ q ∈ triangle t₀ δ, p ≠ q →
      |g p - g q| ≤ H * euclDist p q ^ (α - 1 / 2))
    (hWt : ∀ p ∈ triangle t₀ δ, ∀ q ∈ triangle t₀ δ, 0 < p.1 → 0 < euclDist p q →
      euclDist p q ≤ p.1 / 2 → p.1 ^ (1 / 2 : ℝ) * |g p - g q| ≤ W * euclDist p q ^ α)
    (ht : t₀ ≤ u₁) {x y : ℝ} (hx0 : 0 < x) (hxl : x ≤ t₀ + δ - u₁) (hy0 : 0 ≤ y)
    (hyl : y ≤ t₀ + δ - u₁) (hxy : 0 < |x - y|) (hxy2 : |x - y| ≤ x / 2) :
    x ^ (1 / 2 : ℝ) * |g (traceLine u₁ x) - g (traceLine u₁ y)| ≤
      (181 / 100) * (H + W) * |x - y| ^ α := by
  set s := |x - y| with hs
  set P := traceLine u₁ x
  set Q := traceLine u₁ y
  have hP : P ∈ triangle t₀ δ := mapsTo_traceLine ht ⟨hx0.le, hxl⟩
  have hQ : Q ∈ triangle t₀ δ := mapsTo_traceLine ht ⟨hy0, hyl⟩
  set d := euclDist P Q with hd
  have hdform : d = Real.sqrt ((x - y) ^ 2 / 2) := euclDist_traceLine u₁ x y
  have hs2 : s ^ 2 = (x - y) ^ 2 := by rw [hs, sq_abs]
  have hd0 : 0 ≤ d := by rw [hdform]; exact Real.sqrt_nonneg _
  have hdsq : d ^ 2 = s ^ 2 / 2 := by
    rw [hdform, Real.sq_sqrt (by positivity), hs2]
  have hdpos : 0 < d := by
    rw [hdform]; apply Real.sqrt_pos.mpr
    have : 0 < s ^ 2 := by positivity
    rw [hs2] at this; positivity
  have hds : d ≤ s := by nlinarith
  have hPQ : P ≠ Q := by
    intro h; rw [← h] at hd; simp [euclDist] at hd; linarith
  have hP1 : P.1 = x / 2 := rfl
  have hx2 : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
  have hsα : 0 ≤ s ^ α := Real.rpow_nonneg hxy.le _
  by_cases hnear : 8 * s ^ 2 ≤ x ^ 2
  · -- one weighted step with base `P`
    have hdP : d ≤ P.1 / 2 := by rw [hP1]; nlinarith
    have hw := hWt P hP Q hQ (by rw [hP1]; linarith) hdpos hdP
    have hdα : d ^ α ≤ s ^ α := Real.rpow_le_rpow hd0 hds (by linarith)
    have hroot : x ^ (1 / 2 : ℝ) ≤ (181 / 100) * (x / 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      have h1 : Real.sqrt x ≤ Real.sqrt ((181 / 100) ^ 2 * (x / 2)) :=
        Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at h1
    calc x ^ (1 / 2 : ℝ) * |g P - g Q|
        ≤ (181 / 100) * (x / 2) ^ (1 / 2 : ℝ) * |g P - g Q| := by
          gcongr
      _ = (181 / 100) * (P.1 ^ (1 / 2 : ℝ) * |g P - g Q|) := by rw [hP1]; ring
      _ ≤ (181 / 100) * (W * d ^ α) := by gcongr
      _ ≤ (181 / 100) * (W * s ^ α) := by gcongr
      _ ≤ (181 / 100) * (H + W) * s ^ α := by nlinarith
  · -- the unweighted `β`-Hölder term
    replace hnear := lt_of_not_ge hnear
    have hx3 : x ≤ 3 * s := by nlinarith
    have hh := hHol P hP Q hQ hPQ
    have hβ : 0 ≤ α - 1 / 2 := by linarith
    have hdβ : d ^ (α - 1 / 2) ≤ s ^ (α - 1 / 2) := Real.rpow_le_rpow hd0 hds hβ
    have hsplit : s ^ α = s ^ (α - 1 / 2) * s ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hxy]; ring_nf
    have hroot : x ^ (1 / 2 : ℝ) ≤ (181 / 100) * s ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      have h1 : Real.sqrt x ≤ Real.sqrt ((181 / 100) ^ 2 * s) :=
        Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at h1
    have hsβ : 0 ≤ s ^ (α - 1 / 2) := Real.rpow_nonneg hxy.le _
    calc x ^ (1 / 2 : ℝ) * |g P - g Q|
        ≤ x ^ (1 / 2 : ℝ) * (H * s ^ (α - 1 / 2)) := by
          gcongr; exact hh.trans (by gcongr)
      _ ≤ (181 / 100) * s ^ (1 / 2 : ℝ) * (H * s ^ (α - 1 / 2)) := by gcongr
      _ = (181 / 100) * H * s ^ α := by rw [hsplit]; ring
      _ ≤ (181 / 100) * (H + W) * s ^ α := by nlinarith

end Inv
end CriticalCollapse
