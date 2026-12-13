module

public import CriticalCollapse.Proofs.Inv.TraceBounds
public import CriticalCollapse.Proofs.Ctx202.GaugeCarriers
public import CriticalCollapse.Proofs.Gc226.ConeBarThird
public import CriticalCollapse.Proofs.ZClass.Basic

@[expose] public section
namespace CriticalCollapse.Near256
open Set ZClass Ctx202
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-NEAR: the landed INV trace argument
restricted to any set containing the cone segment. Per-partial step estimate on the ray (the core of, with the constant
`1.81`): an unweighted `β`-Hölder bound and a weighted `α`-bound for `g` give
`x^{1/2} |g(P) - g(Q)| ≤ 1.81 (H + W) |x-y|^α`. -/
theorem ray_step_bound_on {α ℓ u₁ H W : ℝ} {S : Set (ℝ × ℝ)} (hα : 1 / 2 < α) {g : ℝ × ℝ → ℝ}
    (hH0 : 0 ≤ H) (hW0 : 0 ≤ W)
    (hHol : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      |g p - g q| ≤ H * euclDist p q ^ (α - 1 / 2))
    (hWt : ∀ p ∈ S, ∀ q ∈ S, 0 < p.1 → 0 < euclDist p q →
      euclDist p q ≤ p.1 / 2 → p.1 ^ (1 / 2 : ℝ) * |g p - g q| ≤ W * euclDist p q ^ α)
    (hmap : MapsTo (traceLine u₁) (Icc 0 ℓ) S) {x y : ℝ} (hx0 : 0 < x) (hxl : x ≤ ℓ) (hy0 : 0 ≤ y)
    (hyl : y ≤ ℓ) (hxy : 0 < |x - y|) (hxy2 : |x - y| ≤ x / 2) :
    x ^ (1 / 2 : ℝ) * |g (traceLine u₁ x) - g (traceLine u₁ y)| ≤
      (181 / 100) * (H + W) * |x - y| ^ α := by
  set s := |x - y| with hs
  set P := traceLine u₁ x
  set Q := traceLine u₁ y
  have hP : P ∈ S := hmap ⟨hx0.le, hxl⟩
  have hQ : Q ∈ S := hmap ⟨hy0, hyl⟩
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


/-- Graph node CTX-NEAR: INV chaining on the
cone, with all field seminorms restricted to the segment. -/
theorem coneWeightedSize_le_of_partials {n : ℕ} {α ℓ u N : ℝ}
    {S E : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
    (hα : 1/2 < α) (hℓ : 0 < ℓ) (hN : 0 ≤ N)
    (hE : UniqueDiffOn ℝ E) (hF : ContDiffOn ℝ n F E)
    (hmap : MapsTo (traceLine u) (Icc 0 ℓ) E)
    (hseg : MapsTo (traceLine u) (Icc 0 ℓ) S)
    (hZ : ∀ d : Fin n → Fin 2,
      zSemi α S (fun p => fieldPartial n E F p d) ≤ ENNReal.ofReal N) :
    coneWeightedSize n α ℓ (F ∘ traceLine u) ≤ ENNReal.ofReal (4*N) := by
  have hchain := iteratedDerivWithin_comp_affine hE hF (hasDerivAt_traceLine u) hℓ hmap
  have hexp : ∀ x ∈ Icc (0:ℝ) ℓ,
      iteratedDerivWithin n (F ∘ traceLine u) (Icc 0 ℓ) x =
        (1/2:ℝ)^n * ∑ d : Fin n → Fin 2, fieldPartial n E F (traceLine u x) d := by
    intro x hx
    rw [hchain n le_rfl x hx, multilinear_halfDiag]
    rfl
  apply iSup₂_le
  intro x hx
  apply iSup₂_le
  intro y hy
  apply iSup_le
  intro hxy
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hxy.1 _)).mpr
  have hsα : 0 ≤ |x-y|^α := Real.rpow_nonneg hxy.1.le _
  have hp : x^(1/2:ℝ) *
      |iteratedDerivWithin n (F ∘ traceLine u) (Icc 0 ℓ) x -
        iteratedDerivWithin n (F ∘ traceLine u) (Icc 0 ℓ) y| ≤
        (181/100)*(N+N)*|x-y|^α := by
    rw [hexp x ⟨hx.1.le,hx.2⟩, hexp y hy, ← mul_sub, ← Finset.sum_sub_distrib]
    have hroot : 0 < x^(1/2:ℝ) := Real.rpow_pos_of_pos hx.1 _
    rw [← le_div_iff₀' hroot]
    apply abs_half_pow_sum_le
    intro d
    rw [le_div_iff₀' hroot]
    have hH : holderSemi (α-1/2) S (fun p => fieldPartial n E F p d) ≤ ENNReal.ofReal N :=
      le_self_add.trans (hZ d)
    have hW : weightedSemi α S (fun p => fieldPartial n E F p d) ≤ ENNReal.ofReal N :=
      le_add_self.trans (hZ d)
    have hHol : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
        |fieldPartial n E F p d-fieldPartial n E F q d| ≤ N*euclDist p q^(α-1/2) := by
      intro p hp q hq _
      exact (abs_sub_le_holderSemi (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hH) hp hq).trans
        (mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal hN hH)
          (Real.rpow_nonneg (zDist_nonneg _ _) _))
    have hWt : ∀ p ∈ S, ∀ q ∈ S, 0 < p.1 → 0 < euclDist p q → euclDist p q ≤ p.1/2 →
        p.1^(1/2:ℝ)*|fieldPartial n E F p d-fieldPartial n E F q d| ≤ N*euclDist p q^α := by
      intro p hp q hq _ hd hsmall
      exact (weighted_le_weightedSemi (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW)
        hp hq hd hsmall).trans
        (mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal hN hW)
          (Real.rpow_nonneg (zDist_nonneg _ _) _))
    exact ray_step_bound_on hα hN hN hHol hWt hseg hx.1 hx.2 hy.1 hy.2 hxy.1 hxy.2
  nlinarith only [hp, mul_nonneg hN hsα]

/-- Graph node CTX-NEAR: diagonal line jets
inherit pointwise bounds of all exact-order coordinate partials. -/
theorem line_sup_of_partials {n : ℕ} {a b M : ℝ} {E : Set (ℝ × ℝ)}
    {F : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} (hab : a < b)
    (hE : UniqueDiffOn ℝ E) (hF : ContDiffOn ℝ n F E)
    (hγ : ∀ s, HasDerivAt γ ((1/2:ℝ),(1/2:ℝ)) s)
    (hmap : MapsTo γ (Icc a b) E)
    (hM : ∀ d : Fin n → Fin 2, ∀ s ∈ Icc a b, |fieldPartial n E F (γ s) d| ≤ M) :
    supNorm1 (Icc a b) (iteratedDerivWithin n (F ∘ γ) (Icc a b)) ≤ ENNReal.ofReal M := by
  apply iSup₂_le
  intro s hs
  apply ENNReal.ofReal_le_ofReal
  rw [Gc226.line_iteratedDerivWithin hE hF hab hγ hmap n le_rfl s hs, multilinear_halfDiag]
  exact abs_half_pow_sum_le (fun d => hM d s hs)

/-- Graph node CTX-NEAR: unweighted cone
Holder control needs only the restricted coordinate Holder bounds. -/
theorem line_holder_of_partials {n : ℕ} {β a b N : ℝ} {E S : Set (ℝ × ℝ)}
    {F : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} (hβ : 0 ≤ β) (hab : a < b) (hN : 0 ≤ N)
    (hE : UniqueDiffOn ℝ E) (hF : ContDiffOn ℝ n F E)
    (hγ : ∀ s, HasDerivAt γ ((1/2:ℝ),(1/2:ℝ)) s)
    (hmap : MapsTo γ (Icc a b) E) (hseg : MapsTo γ (Icc a b) S)
    (hdist : ∀ x y, zDist (γ x) (γ y) ≤ |x-y|)
    (hH : ∀ d : Fin n → Fin 2,
      holderSemi β S (fun p => fieldPartial n E F p d) ≤ ENNReal.ofReal N) :
    holderSemi1 β (Icc a b) (iteratedDerivWithin n (F ∘ γ) (Icc a b)) ≤ ENNReal.ofReal N := by
  have hexp : ∀ s ∈ Icc a b, iteratedDerivWithin n (F ∘ γ) (Icc a b) s =
      (1/2:ℝ)^n * ∑ d : Fin n → Fin 2, fieldPartial n E F (γ s) d := by
    intro s hs
    rw [Gc226.line_iteratedDerivWithin hE hF hab hγ hmap n le_rfl s hs, multilinear_halfDiag]
    rfl
  apply iSup₂_le
  intro x hx
  apply iSup₂_le
  intro y hy
  apply iSup_le
  intro hxy
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) _)).mpr
  rw [hexp x hx,hexp y hy,← mul_sub,← Finset.sum_sub_distrib]
  apply abs_half_pow_sum_le
  intro d
  have hh := abs_sub_le_holderSemi (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hH d)) (hseg hx) (hseg hy)
  exact hh.trans (mul_le_mul (ENNReal.toReal_le_of_le_ofReal hN (hH d))
    (Real.rpow_le_rpow (zDist_nonneg _ _) (hdist x y) hβ)
    (Real.rpow_nonneg (zDist_nonneg _ _) _) hN)

end CriticalCollapse.Near256
