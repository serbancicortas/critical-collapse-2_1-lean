module

public import CriticalCollapse.Proofs.YClass.Defs
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Bookkeeping and calculus for the classes `𝒴`

Elementary facts used by the proofs of GT-CT-Y1, GT-CT-Y2, C3-Y2cube and CTX-Y3p:
* attainment/upper bounds for the `sSup`-defined norms of `Defs.lean`;
* mean value bounds for within-derivatives on `[0,ℓ]`;
* the chain rule for `iteratedDerivWithin` up to order three;
* the chaining lemma (split a segment into `n` equal steps);
* the "Lipschitz ⟹ 𝒴" conversion `x^½|x−y| ≤ x^(3/2−α)|x−y|^α`.
-/

@[expose] public section

namespace CriticalCollapse
namespace YClass

open Set

/-! ### Norm bookkeeping -/

/-- Helper: an admissible pair obeys `x^½|f^(m)(x) − f^(m)(y)| ≤ [f] |x−y|^α` when the
weighted quotient set is bounded. -/
theorem le_wSemi {m : ℕ} {α ℓ : ℝ} {f : ℝ → ℝ} (hb : BddAbove (wSet m α ℓ f))
    {x y : ℝ} (hx0 : 0 < x) (hxl : x ≤ ℓ) (hy0 : 0 ≤ y) (hyl : y ≤ ℓ) (hxy : 0 < |x - y|)
    (hxy2 : |x - y| ≤ x / 2) :
    x ^ (1 / 2 : ℝ) *
        |iteratedDerivWithin m f (Icc 0 ℓ) x - iteratedDerivWithin m f (Icc 0 ℓ) y|
      ≤ wSemi m α ℓ f * |x - y| ^ α := by
  have hpos : 0 < |x - y| ^ α := Real.rpow_pos_of_pos hxy α
  rw [← div_le_iff₀ hpos]
  exact le_csSup hb ⟨x, y, hx0, hxl, hy0, hyl, hxy, hxy2, rfl⟩

/-- Helper: a uniform weighted bound gives boundedness of the quotient set and `[f] ≤ C`. -/
theorem wSemi_le {m : ℕ} {α ℓ C : ℝ} {f : ℝ → ℝ} (hC : 0 ≤ C)
    (h : ∀ x y : ℝ, 0 < x → x ≤ ℓ → 0 ≤ y → y ≤ ℓ → 0 < |x - y| → |x - y| ≤ x / 2 →
      x ^ (1 / 2 : ℝ) *
          |iteratedDerivWithin m f (Icc 0 ℓ) x - iteratedDerivWithin m f (Icc 0 ℓ) y|
        ≤ C * |x - y| ^ α) :
    BddAbove (wSet m α ℓ f) ∧ wSemi m α ℓ f ≤ C := by
  have key : ∀ r ∈ wSet m α ℓ f, r ≤ C := by
    rintro r ⟨x, y, hx0, hxl, hy0, hyl, hxy, hxy2, rfl⟩
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hxy α)]
    exact h x y hx0 hxl hy0 hyl hxy hxy2
  exact ⟨⟨C, key⟩, Real.sSup_le key hC⟩

/-- Helper: the weighted seminorm is nonnegative. -/
theorem wSemi_nonneg {m : ℕ} {α ℓ : ℝ} {f : ℝ → ℝ} : 0 ≤ wSemi m α ℓ f := by
  refine Real.sSup_nonneg ?_
  rintro r ⟨x, y, hx0, -, -, -, hxy, -, rfl⟩
  have := Real.rpow_nonneg hx0.le (1 / 2 : ℝ)
  have := Real.rpow_nonneg hxy.le α
  positivity

/-- Helper: for `ℓ ≤ 0` there are no admissible pairs. -/
theorem wSet_eq_empty {m : ℕ} {α ℓ : ℝ} {f : ℝ → ℝ} (hℓ : ℓ ≤ 0) : wSet m α ℓ f = ∅ := by
  ext r
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨x, y, hx0, hxl, -⟩
  linarith

/-- Helper: for `ℓ ≤ 0` the weighted seminorm vanishes. -/
theorem wSemi_eq_zero {m : ℕ} {α ℓ : ℝ} {f : ℝ → ℝ} (hℓ : ℓ ≤ 0) : wSemi m α ℓ f = 0 := by
  rw [wSemi, wSet_eq_empty hℓ, Real.sSup_empty]

/-- Helper: the derivatives of order `≤ k` of a `C^k` function on `[0,ℓ]` are bounded. -/
theorem exists_bound_iteratedDerivWithin {k j : ℕ} {ℓ : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Icc 0 ℓ)) (hj : j ≤ k) :
    ∃ B, ∀ x ∈ Icc (0 : ℝ) ℓ, |iteratedDerivWithin j f (Icc 0 ℓ) x| ≤ B := by
  rcases lt_or_ge 0 ℓ with hℓ | hℓ
  · have hc := hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) (uniqueDiffOn_Icc hℓ)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact ⟨C, fun x hx => by simpa [Real.norm_eq_abs] using hC x hx⟩
  · refine ⟨|iteratedDerivWithin j f (Icc 0 ℓ) 0|, fun x hx => ?_⟩
    have : x = 0 := le_antisymm (hx.2.trans hℓ) hx.1
    rw [this]

/-- Helper: the set defining `‖f‖_(C^k)` is bounded for `f ∈ C^k([0,ℓ])`. -/
theorem bddAbove_ckSet {k : ℕ} {ℓ : ℝ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ k f (Icc 0 ℓ)) :
    BddAbove (ckSet k ℓ f) := by
  have hsub : ckSet k ℓ f ⊆
      ⋃ j ∈ Iic k, (fun x => |iteratedDerivWithin j f (Icc 0 ℓ) x|) '' Icc 0 ℓ := by
    rintro r ⟨j, hj, x, hx, rfl⟩
    exact mem_biUnion (x := j) hj ⟨x, hx, rfl⟩
  refine BddAbove.mono hsub ((finite_Iic k).bddAbove_biUnion.2 fun j hj => ?_)
  obtain ⟨B, hB⟩ := exists_bound_iteratedDerivWithin hf hj
  exact ⟨B, by rintro r ⟨x, hx, rfl⟩; exact hB x hx⟩

/-- Helper: pointwise bound `|f^(j)(x)| ≤ ‖f‖_(C^k)` for `j ≤ k`. -/
theorem abs_le_ckNorm {k j : ℕ} {ℓ x : ℝ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ k f (Icc 0 ℓ))
    (hj : j ≤ k) (hx : x ∈ Icc (0 : ℝ) ℓ) :
    |iteratedDerivWithin j f (Icc 0 ℓ) x| ≤ ckNorm k ℓ f :=
  le_csSup (bddAbove_ckSet hf) ⟨j, hj, x, hx, rfl⟩

/-- Helper: a uniform bound on the derivatives of order `≤ k` bounds `‖f‖_(C^k)`. -/
theorem ckNorm_le {k : ℕ} {ℓ C : ℝ} {f : ℝ → ℝ} (hC : 0 ≤ C)
    (h : ∀ j ≤ k, ∀ x ∈ Icc (0 : ℝ) ℓ, |iteratedDerivWithin j f (Icc 0 ℓ) x| ≤ C) :
    ckNorm k ℓ f ≤ C :=
  Real.sSup_le (by rintro r ⟨j, hj, x, hx, rfl⟩; exact h j hj x hx) hC

/-- Helper: `‖f‖_(C^k) ≥ 0`. -/
theorem ckNorm_nonneg {k : ℕ} {ℓ : ℝ} {f : ℝ → ℝ} : 0 ≤ ckNorm k ℓ f :=
  Real.sSup_nonneg (by rintro r ⟨j, -, x, -, rfl⟩; exact abs_nonneg _)

/-- Helper: `‖f‖_(C^j) ≤ ‖f‖_(C^k)` for `j ≤ k`. -/
theorem ckNorm_mono {k j : ℕ} {ℓ : ℝ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ k f (Icc 0 ℓ))
    (hjk : j ≤ k) : ckNorm j ℓ f ≤ ckNorm k ℓ f :=
  ckNorm_le ckNorm_nonneg (fun _ hi _ hx => abs_le_ckNorm hf (hi.trans hjk) hx)

/-- Helper: pointwise bound `|f^(j)(x)| ≤ ‖f^(j)‖` for `f ∈ C^k`, `j ≤ k`. -/
theorem abs_le_supNorm {k j : ℕ} {ℓ x : ℝ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ k f (Icc 0 ℓ))
    (hj : j ≤ k) (hx : x ∈ Icc (0 : ℝ) ℓ) :
    |iteratedDerivWithin j f (Icc 0 ℓ) x| ≤ supNorm ℓ (iteratedDerivWithin j f (Icc 0 ℓ)) := by
  obtain ⟨B, hB⟩ := exists_bound_iteratedDerivWithin hf hj
  exact le_csSup ⟨B, by rintro r ⟨y, hy, rfl⟩; exact hB y hy⟩ ⟨x, hx, rfl⟩

/-- Helper: the sup-norm is nonnegative. -/
theorem supNorm_nonneg {ℓ : ℝ} {F : ℝ → ℝ} : 0 ≤ supNorm ℓ F :=
  Real.sSup_nonneg (by rintro r ⟨x, -, rfl⟩; exact abs_nonneg _)

/-- Helper: `[f]_𝒴 ≥ 0`. -/
theorem ySemi_nonneg {α ℓ : ℝ} {f : ℝ → ℝ} : 0 ≤ ySemi α ℓ f := wSemi_nonneg

/-- Helper: `‖f‖_𝒴 ≥ 0`. -/
theorem yNorm_nonneg {α ℓ : ℝ} {f : ℝ → ℝ} : 0 ≤ yNorm α ℓ f :=
  add_nonneg ckNorm_nonneg ySemi_nonneg

/-- Helper: `‖f‖_𝒴¹ ≥ 0`. -/
theorem y1Norm_nonneg {α ℓ : ℝ} {f : ℝ → ℝ} : 0 ≤ y1Norm α ℓ f :=
  add_nonneg ckNorm_nonneg wSemi_nonneg

/-- Helper: `‖f‖_𝒴³ ≥ 0`. -/
theorem y3Norm_nonneg {α ℓ : ℝ} {f : ℝ → ℝ} : 0 ≤ y3Norm α ℓ f :=
  add_nonneg ckNorm_nonneg wSemi_nonneg

/-! ### Calculus on `[0, ℓ]` -/

/-- Helper: the `j`-th within-derivative of a `C^n` function on `[0,ℓ]` has derivative the
`(j+1)`-th, for `j < n`. -/
theorem hasDerivWithinAt_iter {n : ℕ} {ℓ x : ℝ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ n f (Icc 0 ℓ))
    (hℓ : 0 < ℓ) {j : ℕ} (hj : j < n) (hx : x ∈ Icc (0 : ℝ) ℓ) :
    HasDerivWithinAt (iteratedDerivWithin j f (Icc 0 ℓ))
      (iteratedDerivWithin (j + 1) f (Icc 0 ℓ) x) (Icc 0 ℓ) x := by
  rw [iteratedDerivWithin_succ]
  exact ((hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hj)
    (uniqueDiffOn_Icc hℓ)) x hx).hasDerivWithinAt

/-- Mean value bound for the `j`-th within-derivative. -/
theorem abs_sub_iter_le {n : ℕ} {ℓ B x y : ℝ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ n f (Icc 0 ℓ))
    (hℓ : 0 < ℓ) {j : ℕ} (hj : j < n)
    (hB : ∀ t ∈ Icc (0 : ℝ) ℓ, |iteratedDerivWithin (j + 1) f (Icc 0 ℓ) t| ≤ B)
    (hx : x ∈ Icc (0 : ℝ) ℓ) (hy : y ∈ Icc (0 : ℝ) ℓ) :
    |iteratedDerivWithin j f (Icc 0 ℓ) x - iteratedDerivWithin j f (Icc 0 ℓ) y| ≤ B * |x - y| := by
  have := (convex_Icc (0 : ℝ) ℓ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := iteratedDerivWithin j f (Icc 0 ℓ))
    (fun t ht => hasDerivWithinAt_iter hf hℓ hj ht) (fun t ht => by
      simpa [Real.norm_eq_abs] using hB t ht) hy hx
  simpa [Real.norm_eq_abs] using this

/-- Lower mean value bound: if `m ≤ F'` on `[0,ℓ]` then `m (b − a) ≤ F b − F a` for `a ≤ b`. -/
theorem mul_sub_le_sub_of_le_deriv {ℓ m a b : ℝ} {F : ℝ → ℝ}
    (hF : DifferentiableOn ℝ F (Icc 0 ℓ))
    (hm : ∀ t ∈ Icc (0 : ℝ) ℓ, m ≤ derivWithin F (Icc 0 ℓ) t)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ ℓ) : m * (b - a) ≤ F b - F a := by
  rcases hab.lt_or_eq with hab | rfl
  · obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_slope F hab
      (hF.continuousOn.mono (Icc_subset_Icc ha hb))
      (fun t ht => ((hF t ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩).differentiableAt
        (Icc_mem_nhds (ha.trans_lt ht.1) (ht.2.trans_le hb))).differentiableWithinAt)
    have hcd : derivWithin F (Icc 0 ℓ) c = deriv F c :=
      derivWithin_of_mem_nhds (Icc_mem_nhds (ha.trans_lt hc.1) (hc.2.trans_le hb))
    have hmc := hm c ⟨ha.trans hc.1.le, hc.2.le.trans hb⟩
    rw [hcd, hc'] at hmc
    have hba : 0 < b - a := sub_pos.2 hab
    rwa [le_div_iff₀ hba] at hmc
  · simp

/-- Upper mean value bound: if `F' ≤ M` on `[0,ℓ]` then `F b − F a ≤ M (b − a)` for `a ≤ b`. -/
theorem sub_le_mul_sub_of_deriv_le {ℓ M a b : ℝ} {F : ℝ → ℝ}
    (hF : DifferentiableOn ℝ F (Icc 0 ℓ))
    (hM : ∀ t ∈ Icc (0 : ℝ) ℓ, derivWithin F (Icc 0 ℓ) t ≤ M)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ ℓ) : F b - F a ≤ M * (b - a) := by
  have hF' : DifferentiableOn ℝ (fun t => -F t) (Icc 0 ℓ) := hF.neg
  have := mul_sub_le_sub_of_le_deriv (m := -M) hF' (fun t ht => by
    rw [derivWithin.fun_neg]
    linarith [hM t ht]) ha hab hb
  linarith

/-- Derivative of a within-derivative at a point of `[0,0]`: `[0,0]` is a single point. -/
theorem derivWithin_Icc_self_zero {F : ℝ → ℝ} : derivWithin F (Icc (0 : ℝ) 0) 0 = 0 := by
  apply derivWithin_zero_of_not_accPt
  rw [Icc_self, accPt_principal_iff_nhdsWithin, sdiff_self, nhdsWithin_empty]
  exact fun h => h.ne rfl

/-! ### Chain rule up to order three -/

section Chain

variable {ℓ L : ℝ} {g h : ℝ → ℝ}

/-- Helper: chain rule at order zero. -/
theorem iter0_comp (x : ℝ) :
    iteratedDerivWithin 0 (g ∘ h) (Icc 0 ℓ) x = iteratedDerivWithin 0 g (Icc 0 L) (h x) := by
  simp

/-- Helper: chain rule `(g∘h)′ = g′(h)h′` on `[0,ℓ]`. -/
theorem iter1_comp {n : ℕ} (hn : 1 ≤ n) (hg : ContDiffOn ℝ n g (Icc 0 L))
    (hh : ContDiffOn ℝ n h (Icc 0 ℓ)) (hmap : MapsTo h (Icc 0 ℓ) (Icc 0 L)) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) ℓ) :
    iteratedDerivWithin 1 (g ∘ h) (Icc 0 ℓ) x =
      iteratedDerivWithin 1 g (Icc 0 L) (h x) * iteratedDerivWithin 1 h (Icc 0 ℓ) x := by
  simp only [iteratedDerivWithin_one]
  have hn' : ((n : ℕ) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  exact derivWithin_comp x ((hg.differentiableOn hn') (h x) (hmap hx))
    ((hh.differentiableOn hn') x hx) hmap

/-- Helper: chain rule `(g∘h)″ = g″(h)h′² + g′(h)h″` on `[0,ℓ]`. -/
theorem iter2_comp {n : ℕ} (hn : 2 ≤ n) (hℓ : 0 < ℓ) (hL : 0 < L)
    (hg : ContDiffOn ℝ n g (Icc 0 L))
    (hh : ContDiffOn ℝ n h (Icc 0 ℓ)) (hmap : MapsTo h (Icc 0 ℓ) (Icc 0 L)) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) ℓ) :
    iteratedDerivWithin 2 (g ∘ h) (Icc 0 ℓ) x =
      iteratedDerivWithin 2 g (Icc 0 L) (h x) * iteratedDerivWithin 1 h (Icc 0 ℓ) x ^ 2 +
        iteratedDerivWithin 1 g (Icc 0 L) (h x) * iteratedDerivWithin 2 h (Icc 0 ℓ) x := by
  have e1 : EqOn (iteratedDerivWithin 1 (g ∘ h) (Icc 0 ℓ))
      (fun y => iteratedDerivWithin 1 g (Icc 0 L) (h y) * iteratedDerivWithin 1 h (Icc 0 ℓ) y)
      (Icc 0 ℓ) := fun y hy => iter1_comp (by omega) hg hh hmap hy
  rw [iteratedDerivWithin_succ, derivWithin_congr e1 (e1 hx)]
  have dg := hasDerivWithinAt_iter hg hL (j := 1) (by omega) (hmap hx)
  have dh1 := hasDerivWithinAt_iter hh hℓ (j := 1) (by omega) hx
  have dh0 := hasDerivWithinAt_iter hh hℓ (j := 0) (by omega) hx
  simp only [iteratedDerivWithin_zero, zero_add] at dh0
  have := (dg.comp x dh0 hmap).mul dh1
  refine (this.derivWithin (uniqueDiffOn_Icc hℓ x hx)).trans ?_
  simp only [Function.comp_apply, Nat.reduceAdd]
  ring

/-- Helper: chain rule `(g∘h)‴ = g‴(h)h′³ + 3g″(h)h′h″ + g′(h)h‴` on `[0,ℓ]`. -/
theorem iter3_comp {n : ℕ} (hn : 3 ≤ n) (hℓ : 0 < ℓ) (hL : 0 < L)
    (hg : ContDiffOn ℝ n g (Icc 0 L))
    (hh : ContDiffOn ℝ n h (Icc 0 ℓ)) (hmap : MapsTo h (Icc 0 ℓ) (Icc 0 L)) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) ℓ) :
    iteratedDerivWithin 3 (g ∘ h) (Icc 0 ℓ) x =
      iteratedDerivWithin 3 g (Icc 0 L) (h x) * iteratedDerivWithin 1 h (Icc 0 ℓ) x ^ 3 +
        3 * iteratedDerivWithin 2 g (Icc 0 L) (h x) * iteratedDerivWithin 1 h (Icc 0 ℓ) x *
          iteratedDerivWithin 2 h (Icc 0 ℓ) x +
        iteratedDerivWithin 1 g (Icc 0 L) (h x) * iteratedDerivWithin 3 h (Icc 0 ℓ) x := by
  have e2 : EqOn (iteratedDerivWithin 2 (g ∘ h) (Icc 0 ℓ))
      (fun y => iteratedDerivWithin 2 g (Icc 0 L) (h y) * iteratedDerivWithin 1 h (Icc 0 ℓ) y ^ 2 +
        iteratedDerivWithin 1 g (Icc 0 L) (h y) * iteratedDerivWithin 2 h (Icc 0 ℓ) y)
      (Icc 0 ℓ) := fun y hy => iter2_comp (by omega) hℓ hL hg hh hmap hy
  rw [iteratedDerivWithin_succ, derivWithin_congr e2 (e2 hx)]
  have dg2 := hasDerivWithinAt_iter hg hL (j := 2) (by omega) (hmap hx)
  have dg1 := hasDerivWithinAt_iter hg hL (j := 1) (by omega) (hmap hx)
  have dh2 := hasDerivWithinAt_iter hh hℓ (j := 2) (by omega) hx
  have dh1 := hasDerivWithinAt_iter hh hℓ (j := 1) (by omega) hx
  have dh0 := hasDerivWithinAt_iter hh hℓ (j := 0) (by omega) hx
  simp only [iteratedDerivWithin_zero, zero_add] at dh0
  have := ((dg2.comp x dh0 hmap).mul (dh1.fun_pow 2)).add ((dg1.comp x dh0 hmap).mul dh2)
  refine (this.derivWithin (uniqueDiffOn_Icc hℓ x hx)).trans ?_
  simp only [Function.comp_apply, Nat.reduceAdd]
  push_cast
  ring

end Chain

/-! ### Chaining and conversion -/

/-- Chaining: if the weighted bound
`z^½|G z − G w| ≤ S|z−w|^α` holds for `0 < z ≤ L`, `w ∈ [0,L]`, `0 < |z−w| ≤ z/2`, and
`X, Y ∈ [m, L]` with `|X−Y|/n ≤ m/2`, then splitting `[X,Y]` into `n` equal steps gives
`m^½|G X − G Y| ≤ n S (|X−Y|/n)^α`. -/
theorem chain_bound {G : ℝ → ℝ} {L S α m X Y : ℝ} {n : ℕ} (hn : 0 < n)
    (hS : 0 ≤ S) (hm : 0 < m)
    (hP : ∀ z w : ℝ, 0 < z → z ≤ L → 0 ≤ w → w ≤ L → 0 < |z - w| → |z - w| ≤ z / 2 →
      z ^ (1 / 2 : ℝ) * |G z - G w| ≤ S * |z - w| ^ α)
    (hX : m ≤ X) (hY : m ≤ Y) (hXL : X ≤ L) (hYL : Y ≤ L) (hstep : |X - Y| / n ≤ m / 2) :
    m ^ (1 / 2 : ℝ) * |G X - G Y| ≤ n * (S * (|X - Y| / n) ^ α) := by
  set Z : ℕ → ℝ := fun i => X + (i : ℝ) * (Y - X) / n with hZ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hZ0 : Z 0 = X := by simp [hZ]
  have hZn : Z n = Y := by simp only [hZ]; field_simp; ring
  -- each `Z i`, `i ≤ n`, lies between `X` and `Y`
  have hZmem : ∀ i ≤ n, m ≤ Z i ∧ Z i ≤ L := by
    intro i hi
    have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi
    have ht0 : 0 ≤ (i : ℝ) / n := by positivity
    have ht1 : (i : ℝ) / n ≤ 1 := (div_le_one hnR).2 hi'
    have : Z i = X + (i / n) * (Y - X) := by simp only [hZ]; ring
    rw [this]
    constructor
    · rcases le_total X Y with h | h <;> nlinarith
    · rcases le_total X Y with h | h <;> nlinarith
  have hstepZ : ∀ i, Z i - Z (i + 1) = (X - Y) / n := by
    intro i; simp only [hZ]; push_cast; field_simp; ring
  have hm2 : 0 ≤ m ^ (1 / 2 : ℝ) := Real.rpow_nonneg hm.le _
  -- per-step bound
  have hstep_bd : ∀ i < n, m ^ (1 / 2 : ℝ) * |G (Z i) - G (Z (i + 1))| ≤
      S * (|X - Y| / n) ^ α := by
    intro i hi
    obtain ⟨hZi, hZiL⟩ := hZmem i hi.le
    obtain ⟨hZj, hZjL⟩ := hZmem (i + 1) hi
    have hd : |Z i - Z (i + 1)| = |X - Y| / n := by
      rw [hstepZ, abs_div, abs_of_pos hnR]
    rcases eq_or_lt_of_le (abs_nonneg (X - Y)) with h0 | h0
    · have : Z i = Z (i + 1) := by
        have : |Z i - Z (i + 1)| = 0 := by rw [hd, ← h0, zero_div]
        exact sub_eq_zero.1 (abs_eq_zero.1 this)
      rw [this, sub_self, abs_zero, mul_zero]
      exact mul_nonneg hS (Real.rpow_nonneg (by positivity) _)
    · have hdpos : 0 < |Z i - Z (i + 1)| := by rw [hd]; positivity
      rcases le_total (Z (i + 1)) (Z i) with hle | hle
      · have hb := hP (Z i) (Z (i + 1)) (hm.trans_le hZi) hZiL (hm.le.trans hZj) hZjL hdpos
          (by rw [hd]; linarith)
        rw [hd] at hb
        calc m ^ (1 / 2 : ℝ) * |G (Z i) - G (Z (i + 1))|
            ≤ Z i ^ (1 / 2 : ℝ) * |G (Z i) - G (Z (i + 1))| := by
              gcongr
          _ ≤ _ := hb
      · have hdpos' : 0 < |Z (i + 1) - Z i| := by rwa [abs_sub_comm]
        have hb := hP (Z (i + 1)) (Z i) (hm.trans_le hZj) hZjL (hm.le.trans hZi) hZiL hdpos'
          (by rw [abs_sub_comm, hd]; linarith)
        rw [show |Z (i + 1) - Z i| = |X - Y| / n by rw [abs_sub_comm]; exact hd] at hb
        calc m ^ (1 / 2 : ℝ) * |G (Z i) - G (Z (i + 1))|
            = m ^ (1 / 2 : ℝ) * |G (Z (i + 1)) - G (Z i)| := by rw [abs_sub_comm]
          _ ≤ Z (i + 1) ^ (1 / 2 : ℝ) * |G (Z (i + 1)) - G (Z i)| := by
              gcongr
          _ ≤ _ := hb
  have htel : G X - G Y = ∑ i ∈ Finset.range n, (G (Z i) - G (Z (i + 1))) := by
    rw [Finset.sum_range_sub' (fun i => G (Z i)) n, hZ0, hZn]
  calc m ^ (1 / 2 : ℝ) * |G X - G Y|
      ≤ m ^ (1 / 2 : ℝ) * ∑ i ∈ Finset.range n, |G (Z i) - G (Z (i + 1))| := by
        rw [htel]; gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range n, m ^ (1 / 2 : ℝ) * |G (Z i) - G (Z (i + 1))| := by
        rw [Finset.mul_sum]
    _ ≤ ∑ _i ∈ Finset.range n, S * (|X - Y| / n) ^ α :=
        Finset.sum_le_sum fun i hi => hstep_bd i (Finset.mem_range.1 hi)
    _ = n * (S * (|X - Y| / n) ^ α) := by simp

/-- Lipschitz ⟹ weighted Hölder: for `0 < d ≤ x` and `α ≤ 1`,
`x^½ d ≤ x^(3/2−α) d^α`. -/
theorem conv_lip {x d α : ℝ} (hd : 0 < d) (hdx : d ≤ x) (hα : α ≤ 1) :
    x ^ (1 / 2 : ℝ) * d ≤ x ^ (3 / 2 - α) * d ^ α := by
  have hx : 0 < x := hd.trans_le hdx
  have h1 : d = d ^ (1 - α) * d ^ α := by
    rw [← Real.rpow_add hd]; simp
  have h2 : d ^ (1 - α) ≤ x ^ (1 - α) := Real.rpow_le_rpow hd.le hdx (by linarith)
  have h3 : x ^ (3 / 2 - α) = x ^ (1 / 2 : ℝ) * x ^ (1 - α) := by
    rw [← Real.rpow_add hx]; ring_nf
  rw [h3]
  conv_lhs => rw [h1]
  have := Real.rpow_nonneg hx.le (1 / 2 : ℝ)
  have := Real.rpow_nonneg hd.le α
  calc x ^ (1 / 2 : ℝ) * (d ^ (1 - α) * d ^ α) = x ^ (1 / 2 : ℝ) * d ^ (1 - α) * d ^ α := by ring
    _ ≤ x ^ (1 / 2 : ℝ) * x ^ (1 - α) * d ^ α := by gcongr

/-- `x^p ≤ 1 + x` for `x ≥ 0` and `0 ≤ p ≤ 1`. -/
theorem rpow_le_one_add {x p : ℝ} (hx : 0 ≤ x) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    x ^ p ≤ 1 + x := by
  rcases le_total x 1 with h | h
  · linarith [Real.rpow_le_one hx h hp0]
  · have := Real.rpow_le_rpow_of_exponent_le h hp1
    rw [Real.rpow_one] at this
    linarith

/-- `ℓ^½ = 0` for `ℓ ≤ 0` (real power of a nonpositive base, Mathlib convention). -/
theorem rpow_half_of_nonpos {ℓ : ℝ} (hℓ : ℓ ≤ 0) : ℓ ^ (1 / 2 : ℝ) = 0 := by
  rcases hℓ.lt_or_eq with h | h
  · rw [Real.rpow_def_of_neg h]
    have : (1 / 2 : ℝ) * Real.pi = Real.pi / 2 := by ring
    rw [this, Real.cos_pi_div_two, mul_zero]
  · rw [h, Real.zero_rpow (by norm_num)]

end YClass
end CriticalCollapse
