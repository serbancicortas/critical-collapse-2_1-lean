module

public import CriticalCollapse.Proofs.Loc4b.C3xGC
public import CriticalCollapse.Proofs.ZClass.Z1Z2
public import CriticalCollapse.Proofs.ZClass.Basic
public import CriticalCollapse.Proofs.ZClass.Z4

/-!
# C3X-GC clauses (ii) and (iii), termwise finiteness reductions

The order-j carriers in `Loc4b.C3xGC` are suprema over the finite family of Boolean
multi-indices ( and L.565–568). This file records the exact reduction from
finiteness of those carriers to the finite collection of individual seminorm goals. It is useful
when discharging the third-order weighted chain-rule estimates in clause (ii) and the fourth-order
and third-order Hölder estimates in clause (iii).
-/

@[expose] public section

namespace CriticalCollapse
namespace GC2

open scoped ENNReal
open Set DoubleNull

private theorem abs_sub_le_sum_range (x : ℕ → ℝ) (n : ℕ) :
    |x 0 - x n| ≤ ∑ k ∈ Finset.range n, |x k - x (k + 1)| := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      calc |x 0 - x (n + 1)|
          ≤ |x 0 - x n| + |x n - x (n + 1)| := abs_sub_le _ _ _
        _ ≤ (∑ k ∈ Finset.range n, |x k - x (k + 1)|) + |x n - x (n + 1)| :=
          add_le_add ih le_rfl

/-- Graph node C3X-GC, order-j reduction for clause (ii): the source
weighted derivative size is finite exactly when every Boolean order-j derivative has finite
`zSemi` seminorm. -/
theorem c3xGC2_weightedDerivativeSize_lt_top_iff
    (j : ℕ) (α : ℝ) (Ω : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    Loc4b.c3xWeightedDerivativeSize j α Ω f < ⊤ ↔
      ∀ d : Fin j → Bool,
        ZClass.zSemi α Ω ((List.ofFn d).foldr (fun b g => Loc4b.pd Ω b g) f) < ⊤ := by
  unfold Loc4b.c3xWeightedDerivativeSize
  constructor
  · intro h d
    exact lt_of_le_of_lt (le_iSup (fun e : Fin j → Bool =>
      ZClass.zSemi α Ω ((List.ofFn e).foldr (fun b g => Loc4b.pd Ω b g) f)) d) h
  · intro h
    apply lt_top_iff_ne_top.mpr
    exact iSup_ne_top (fun d : Fin j → Bool => (h d).ne)

/-- Graph node C3X-GC, order-j reduction for clause (iii): the source
unweighted Hölder derivative size is finite exactly when every Boolean order-j derivative has
finite `holderSemi` seminorm. -/
theorem c3xGC2_holderDerivativeSize_lt_top_iff
    (j : ℕ) (β : ℝ) (Ω : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    Loc4b.c3xHolderDerivativeSize j β Ω f < ⊤ ↔
      ∀ d : Fin j → Bool,
        ZClass.holderSemi β Ω ((List.ofFn d).foldr (fun b g => Loc4b.pd Ω b g) f) < ⊤ := by
  unfold Loc4b.c3xHolderDerivativeSize
  constructor
  · intro h d
    exact lt_of_le_of_lt (le_iSup (fun e : Fin j → Bool =>
      ZClass.holderSemi β Ω ((List.ofFn e).foldr (fun b g => Loc4b.pd Ω b g) f)) d) h
  · intro h
    apply lt_top_iff_ne_top.mpr
    exact iSup_ne_top (fun d : Fin j → Bool => (h d).ne)

/-- Graph node C3X-GC, product step for clause (iii): two factors with
finite source `𝒵` norms have a product with finite `𝒵` norm. The quantitative estimate is the
landed C3X-Z2 Banach algebra inequality. -/
theorem c3xGC2_zNorm_mul_lt_top
    (α : ℝ) (Ω : Set (ℝ × ℝ)) (f g : ℝ × ℝ → ℝ)
    (hf : ZClass.zNorm α Ω f < ⊤) (hg : ZClass.zNorm α Ω g < ⊤) :
    ZClass.zNorm α Ω (f * g) < ⊤ := by
  have hmul := ZClass.zSemi_mul_le α Ω f g hf hg
  exact lt_of_le_of_lt hmul.2 (ENNReal.mul_lt_top hf hg)

/-- Graph node C3X-GC, finite-subdivision step for clause (ii). If every
weighted pair can be joined by the same finite number of locally admissible image steps, with
uniform distance and radial-weight control, then composition preserves finiteness of the weighted
seminorm. The source's diagonal geometry is meant to supply `hchain`; the lemma itself proves the
telescoping and seminorm estimate. -/
theorem c3xGC2_weightedSemi_comp_of_finite_chain
    {α C W : ℝ} {S T : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ × ℝ} {f : ℝ × ℝ → ℝ}
    (hα : 0 ≤ α) (hC : 0 ≤ C) (hW : 0 ≤ W) (N : ℕ)
    (hmap : ∀ z ∈ S, F z ∈ T)
    (hf : ZClass.weightedSemi α T f < ⊤)
    (hchain : ∀ x ∈ S, ∀ y ∈ S,
      0 < ZClass.zDist x y → ZClass.zDist x y ≤ x.1 / 2 →
      ∃ path : ℕ → ℝ × ℝ,
        path 0 = x ∧ path N = y ∧
        (∀ k ≤ N, path k ∈ S ∧
          x.1 ^ (1 / 2 : ℝ) ≤ W * (F (path k)).1 ^ (1 / 2 : ℝ)) ∧
        (∀ k < N,
          0 < ZClass.zDist (F (path k)) (F (path (k + 1))) ∧
          ZClass.zDist (F (path k)) (F (path (k + 1))) ≤ (F (path k)).1 / 2 ∧
          ZClass.zDist (F (path k)) (F (path (k + 1))) ≤ C * ZClass.zDist x y)) :
    ZClass.weightedSemi α S (f ∘ F) ≤
      ENNReal.ofReal (W * N * C ^ α * (ZClass.weightedSemi α T f).toReal) := by
  apply ZClass.weightedSemi_le_ofReal
  intro x hx y hy hxy hxySmall
  obtain ⟨path, hstart, hend, hpath, hstep⟩ := hchain x hx y hy hxy hxySmall
  have hfin : ZClass.weightedSemi α T f ≠ ⊤ := ne_of_lt hf
  have hterm : ∀ k < N,
      x.1 ^ (1 / 2 : ℝ) * |f (F (path k)) - f (F (path (k + 1)))| ≤
        W * (ZClass.weightedSemi α T f).toReal * C ^ α *
          ZClass.zDist x y ^ α := by
    intro k hk
    have hkN : k ≤ N := Nat.le_of_lt hk
    have hkpath := hpath k hkN
    have hkstep := hstep k hk
    have hlocal := ZClass.weighted_le_weightedSemi hfin
      (hmap (path k) hkpath.1) (hmap (path (k + 1)) (hpath (k + 1) (by omega)).1)
      hkstep.1 hkstep.2.1
    have hdistpow : ZClass.zDist (F (path k)) (F (path (k + 1))) ^ α ≤
        (C * ZClass.zDist x y) ^ α :=
      Real.rpow_le_rpow (ZClass.zDist_nonneg _ _) hkstep.2.2 hα
    calc x.1 ^ (1 / 2 : ℝ) * |f (F (path k)) - f (F (path (k + 1)))|
        ≤ (W * (F (path k)).1 ^ (1 / 2 : ℝ)) *
            |f (F (path k)) - f (F (path (k + 1)))| :=
              mul_le_mul_of_nonneg_right hkpath.2 (abs_nonneg _)
      _ = W * ((F (path k)).1 ^ (1 / 2 : ℝ) *
            |f (F (path k)) - f (F (path (k + 1)))|) := by ring
      _ ≤ W * ((ZClass.weightedSemi α T f).toReal *
            ZClass.zDist (F (path k)) (F (path (k + 1))) ^ α) :=
              mul_le_mul_of_nonneg_left hlocal hW
      _ ≤ W * ((ZClass.weightedSemi α T f).toReal *
            (C * ZClass.zDist x y) ^ α) := by
              gcongr
      _ = W * (ZClass.weightedSemi α T f).toReal * C ^ α *
            ZClass.zDist x y ^ α := by
              rw [Real.mul_rpow hC (ZClass.zDist_nonneg _ _)]
              ring
  have htel := abs_sub_le_sum_range (fun k => f (F (path k))) N
  have hsqrt : 0 ≤ x.1 ^ (1 / 2 : ℝ) := by
    apply Real.rpow_nonneg
    have hxρ : 0 ≤ x.1 := by linarith [ZClass.zDist_nonneg x y]
    exact hxρ
  have hsum := Finset.sum_le_sum (s := Finset.range N) (fun k hk => hterm k (Finset.mem_range.mp hk))
  have hconst : 0 ≤ W * (ZClass.weightedSemi α T f).toReal * C ^ α *
      ZClass.zDist x y ^ α := by positivity
  have hNsum : (∑ k ∈ Finset.range N,
      (W * (ZClass.weightedSemi α T f).toReal * C ^ α * ZClass.zDist x y ^ α)) =
      N * (W * (ZClass.weightedSemi α T f).toReal * C ^ α * ZClass.zDist x y ^ α) := by
    simp [Finset.sum_const, Finset.card_range]
  have hbound := calc
      x.1 ^ (1 / 2 : ℝ) * |(f ∘ F) x - (f ∘ F) y|
          = x.1 ^ (1 / 2 : ℝ) * |f (F (path 0)) - f (F (path N))| := by
              rw [Function.comp_apply, Function.comp_apply, hstart, hend]
      _ ≤ x.1 ^ (1 / 2 : ℝ) *
          (∑ k ∈ Finset.range N, |f (F (path k)) - f (F (path (k + 1)))|) :=
            mul_le_mul_of_nonneg_left htel hsqrt
      _ = ∑ k ∈ Finset.range N,
          x.1 ^ (1 / 2 : ℝ) * |f (F (path k)) - f (F (path (k + 1)))| := by
            simp_rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.range N,
          (W * (ZClass.weightedSemi α T f).toReal * C ^ α * ZClass.zDist x y ^ α) := hsum
      _ = N * (W * (ZClass.weightedSemi α T f).toReal * C ^ α *
          ZClass.zDist x y ^ α) := hNsum
      _ = (W * N * C ^ α * (ZClass.weightedSemi α T f).toReal) *
          ZClass.zDist x y ^ α := by ring
  exact hbound

private theorem strictMonoOn_injective {G : ℝ → ℝ} {I : Set ℝ}
    (hG : StrictMonoOn G I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (hab : G a = G b) : a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · have h := hG ha hb hlt
    linarith
  · exact heq
  · have h := hG hb ha hgt
    linarith

/-- Graph node C3X-GC ( 's convex-domain requirement), the finite
subdivision required for weighted composition. On a convex source domain whose points have their
two null coordinates in `I`, the diagonal gauge's radial and Lipschitz bounds construct one
uniform chain of `N` segments. The numerical condition `2 ≤ c²N` is the explicit subdivision
size condition (one may take an integer ceiling of `2c⁻²`). -/
theorem c3xGC2_diagonal_weighted_chain
    {G Gi : ℝ → ℝ} {I I' : Set ℝ} {S : Set (ℝ × ℝ)} {c : ℝ}
    (hc0 : 0 < c) (hG : IsIncrDiffeoOn 4 G Gi I I')
    (hc : ∀ z ∈ I, c ≤ derivWithin G I z ∧ derivWithin G I z ≤ c⁻¹)
    (hS : Convex ℝ S)
    (hcoord : ∀ q ∈ S, q.2 - q.1 ∈ I ∧ q.2 + q.1 ∈ I)
    (N : ℕ) (hN : 2 ≤ c ^ 2 * (N : ℝ))
    {x y : ℝ × ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : 0 < ZClass.zDist x y) (hsmall : ZClass.zDist x y ≤ x.1 / 2) :
    ∃ path : ℕ → ℝ × ℝ,
      path 0 = x ∧ path N = y ∧
      (∀ k ≤ N, path k ∈ S ∧
        x.1 ^ (1 / 2 : ℝ) ≤ Real.sqrt 2 * (c⁻¹) ^ (1 / 2 : ℝ) *
          (Loc4b.diagonalGaugeRhoT G (path k)).1 ^ (1 / 2 : ℝ)) ∧
      (∀ k < N,
        0 < ZClass.zDist (Loc4b.diagonalGaugeRhoT G (path k))
          (Loc4b.diagonalGaugeRhoT G (path (k + 1))) ∧
        ZClass.zDist (Loc4b.diagonalGaugeRhoT G (path k))
          (Loc4b.diagonalGaugeRhoT G (path (k + 1))) ≤
            (Loc4b.diagonalGaugeRhoT G (path k)).1 / 2 ∧
        ZClass.zDist (Loc4b.diagonalGaugeRhoT G (path k))
          (Loc4b.diagonalGaugeRhoT G (path (k + 1))) ≤
            c⁻¹ * ZClass.zDist x y) := by
  have hNnat : 0 < N := by
    by_contra hn
    have hNzero : N = 0 := Nat.eq_zero_of_not_pos hn
    subst N
    norm_num at hN
  have hNreal : 0 < (N : ℝ) := Nat.cast_pos.mpr hNnat
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hNnat.ne')
  let path : ℕ → ℝ × ℝ := fun k =>
    ZClass.segPt x y ((k : ℝ) / (N : ℝ))
  have hstart : path 0 = x := by
    simp [path, ZClass.segPt]
  have hend : path N = y := by
    dsimp [path]
    rw [div_self hNreal.ne', ZClass.segPt_one]
  have htau : ∀ k ≤ N, (k : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 := by
    intro k hk
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) hNreal.le
    · rw [div_le_one hNreal]
      exact_mod_cast hk
  have hpath : ∀ k ≤ N, path k ∈ S ∧
      x.1 ^ (1 / 2 : ℝ) ≤ Real.sqrt 2 * (c⁻¹) ^ (1 / 2 : ℝ) *
        (Loc4b.diagonalGaugeRhoT G (path k)).1 ^ (1 / 2 : ℝ) := by
    intro k hk
    have htk := htau k hk
    have hmem := hS.add_smul_sub_mem hx hy htk
    have hpathEq : x + ((k : ℝ) / (N : ℝ)) • (y - x) = path k := by
      rfl
    have hmem' : path k ∈ S := hpathEq ▸ hmem
    have hI := hcoord (path k) hmem'
    have hρ : 0 ≤ (path k).1 := by
      have hbase := ZClass.segPt_fst_ge x y htk.1
      nlinarith [hbase, hsmall, htk.2]
    have hweight := Loc4b.c3xGC_diagonalWeight_le hc0 hG hc hI hρ
    have hrad : x.1 ≤ 2 * (path k).1 := by
      have hbase := ZClass.segPt_fst_ge x y htk.1
      nlinarith [hbase, hsmall, htk.2]
    have hpow := Real.rpow_le_rpow (by
      have hxρ : 0 ≤ x.1 := by linarith [ZClass.zDist_nonneg x y, hsmall]
      exact hxρ) hrad (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ))
    have htwosqrt : (2 * (path k).1) ^ (1 / 2 : ℝ) =
        Real.sqrt 2 * (path k).1 ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hρ]
      norm_num [Real.sqrt_eq_rpow]
    have hweight' : x.1 ^ (1 / 2 : ℝ) ≤ Real.sqrt 2 * (c⁻¹) ^ (1 / 2 : ℝ) *
        (Loc4b.diagonalGaugeRhoT G (path k)).1 ^ (1 / 2 : ℝ) := by
      calc x.1 ^ (1 / 2 : ℝ)
          ≤ (2 * (path k).1) ^ (1 / 2 : ℝ) := hpow
        _ = Real.sqrt 2 * (path k).1 ^ (1 / 2 : ℝ) := htwosqrt
        _ ≤ Real.sqrt 2 * ((c⁻¹) ^ (1 / 2 : ℝ) *
            (Loc4b.diagonalGaugeRhoT G (path k)).1 ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hweight (Real.sqrt_nonneg _)
        _ = _ := by ring
    exact ⟨hmem', hweight'⟩
  have hstep : ∀ k < N,
      0 < ZClass.zDist (Loc4b.diagonalGaugeRhoT G (path k))
        (Loc4b.diagonalGaugeRhoT G (path (k + 1))) ∧
      ZClass.zDist (Loc4b.diagonalGaugeRhoT G (path k))
        (Loc4b.diagonalGaugeRhoT G (path (k + 1))) ≤
          (Loc4b.diagonalGaugeRhoT G (path k)).1 / 2 ∧
      ZClass.zDist (Loc4b.diagonalGaugeRhoT G (path k))
        (Loc4b.diagonalGaugeRhoT G (path (k + 1))) ≤
          c⁻¹ * ZClass.zDist x y := by
    intro k hk
    have hkN : k + 1 ≤ N := by omega
    have hpk := hpath k (Nat.le_of_lt hk)
    have hpk' := hpath (k + 1) hkN
    have hI := hcoord (path k) hpk.1
    have hI' := hcoord (path (k + 1)) hpk'.1
    have hparamk : (k : ℝ) / (N : ℝ) ≤ 1 := (htau k (Nat.le_of_lt hk)).2
    have hparamk0 : 0 ≤ (k : ℝ) / (N : ℝ) := (htau k (Nat.le_of_lt hk)).1
    have hparamNext : 0 ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) :=
      (htau (k + 1) hkN).1
    have hparamDiff : ((k + 1 : ℕ) : ℝ) / (N : ℝ) -
        (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
      push_cast
      field_simp [ne_of_gt hNreal]
      ring
    have hdistSource : ZClass.zDist (path k) (path (k + 1)) =
        (1 / (N : ℝ)) * ZClass.zDist x y := by
      dsimp [path]
      rw [ZClass.zDist_segPt, hparamDiff, abs_of_nonneg (by positivity)]
    have hdistSourceBound : ZClass.zDist (path k) (path (k + 1)) ≤
        c ^ 2 * (path k).1 / 2 := by
      rw [hdistSource]
      have hfirst : (1 / (N : ℝ)) * ZClass.zDist x y ≤
          (x.1 / 2) / (N : ℝ) := by
        calc (1 / (N : ℝ)) * ZClass.zDist x y =
            ZClass.zDist x y / (N : ℝ) := by
              field_simp [ne_of_gt hNreal]
          _ ≤ (x.1 / 2) / (N : ℝ) := div_le_div_of_nonneg_right hsmall hNreal.le
      have hsecond : (x.1 / 2) / (N : ℝ) ≤ c ^ 2 * x.1 / 4 := by
        have hx0 : 0 ≤ x.1 := by linarith [hsmall, ZClass.zDist_nonneg x y]
        have hscale := mul_le_mul_of_nonneg_right hN
          (div_nonneg hx0 (by positivity : (0 : ℝ) ≤ 4 * (N : ℝ)))
        field_simp [ne_of_gt hNreal] at hscale ⊢
        nlinarith
      have hthird : c ^ 2 * x.1 / 4 ≤ c ^ 2 * (path k).1 / 2 := by
        have hrad : x.1 - (k : ℝ) / (N : ℝ) * ZClass.zDist x y ≤ (path k).1 := by
          simpa [path] using ZClass.segPt_fst_ge x y hparamk0
        have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
        have hprod : (k : ℝ) / (N : ℝ) * ZClass.zDist x y ≤ ZClass.zDist x y := by
          have ht0 : 0 ≤ 1 - (k : ℝ) / (N : ℝ) := by linarith
          nlinarith [mul_nonneg ht0 (ZClass.zDist_nonneg x y)]
        have hradlower : x.1 / 2 ≤ (path k).1 := by
          nlinarith [hrad, hsmall, hprod]
        nlinarith [hradlower, hc2]
      exact hfirst.trans (hsecond.trans hthird)
    have hlocal := Loc4b.c3xGC_diagonal_smallPair_local hc0 hG hc hI hI'
      (by
        have hrad : x.1 - (k : ℝ) / (N : ℝ) * ZClass.zDist x y ≤ (path k).1 := by
          simpa [path] using ZClass.segPt_fst_ge x y hparamk0
        nlinarith [hsmall, hparamk, ZClass.zDist_nonneg x y]) hdistSourceBound
    have hgeom := Loc4b.c3xGC_diagonalGeometry hc0 hG hc hI hI' (by
      have hrad : x.1 - (k : ℝ) / (N : ℝ) * ZClass.zDist x y ≤ (path k).1 := by
        simpa [path] using ZClass.segPt_fst_ge x y hparamk0
      nlinarith [hsmall, hparamk, ZClass.zDist_nonneg x y])
    have hdistBound : ZClass.zDist (Loc4b.diagonalGaugeRhoT G (path k))
        (Loc4b.diagonalGaugeRhoT G (path (k + 1))) ≤ c⁻¹ * ZClass.zDist x y := by
      calc _ ≤ c⁻¹ * ZClass.zDist (path k) (path (k + 1)) := hgeom.1
        _ = c⁻¹ * ((1 / (N : ℝ)) * ZClass.zDist x y) := by rw [hdistSource]
        _ ≤ c⁻¹ * ZClass.zDist x y := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc0.le)
          have : (1 / (N : ℝ)) ≤ 1 := (div_le_one hNreal).2 hNge1
          nlinarith [ZClass.zDist_nonneg x y]
    have hne : Loc4b.diagonalGaugeRhoT G (path k) ≠
        Loc4b.diagonalGaugeRhoT G (path (k + 1)) := by
      intro heq
      have hplus : (path k).2 + (path k).1 =
          (path (k + 1)).2 + (path (k + 1)).1 := by
        have hfst := congrArg Prod.fst heq
        have hsnd := congrArg Prod.snd heq
        dsimp [Loc4b.diagonalGaugeRhoT] at hfst hsnd
        have hplusG : G ((path k).2 + (path k).1) =
            G ((path (k + 1)).2 + (path (k + 1)).1) := by linarith
        exact strictMonoOn_injective hG.strictMonoOn hI.2 hI'.2 hplusG
      have hminus : (path k).2 - (path k).1 =
          (path (k + 1)).2 - (path (k + 1)).1 := by
        have hfst := congrArg Prod.fst heq
        have hsnd := congrArg Prod.snd heq
        dsimp [Loc4b.diagonalGaugeRhoT] at hfst hsnd
        have hminusG : G ((path k).2 - (path k).1) =
            G ((path (k + 1)).2 - (path (k + 1)).1) := by linarith
        exact strictMonoOn_injective hG.strictMonoOn hI.1 hI'.1 hminusG
      have hpair : path k = path (k + 1) := by
        ext <;> linarith
      have hdistZero : ZClass.zDist (path k) (path (k + 1)) = 0 := by rw [hpair]; simp [ZClass.zDist]
      rw [hdistSource] at hdistZero
      have hpos : 0 < (1 / (N : ℝ)) * ZClass.zDist x y :=
        mul_pos (by positivity) hxy
      linarith
    exact ⟨ZClass.zDist_pos hne, hlocal, hdistBound⟩
  exact ⟨path, hstart, hend, hpath, hstep⟩

/-- Graph node C3X-GC, global weighted composition for the diagonal gauge.
This applies the convex-domain subdivision above and the proved finite-chain estimate, so the
source weighted constraint is handled for arbitrary weighted pairs, not just short pairs. -/
theorem c3xGC2_weightedSemi_diagonal_comp
    {G Gi : ℝ → ℝ} {I I' : Set ℝ} {S T : Set (ℝ × ℝ)} {c α : ℝ}
    (hc0 : 0 < c)
    (hα : 0 ≤ α)
    (hG : IsIncrDiffeoOn 4 G Gi I I')
    (hc : ∀ z ∈ I, c ≤ derivWithin G I z ∧ derivWithin G I z ≤ c⁻¹)
    (hS : Convex ℝ S)
    (hcoord : ∀ q ∈ S, q.2 - q.1 ∈ I ∧ q.2 + q.1 ∈ I)
    (N : ℕ) (hN : 2 ≤ c ^ 2 * (N : ℝ))
    (hmap : ∀ q ∈ S, Loc4b.diagonalGaugeRhoT G q ∈ T)
    {f : ℝ × ℝ → ℝ} (hf : ZClass.weightedSemi α T f < ⊤) :
    ZClass.weightedSemi α S (f ∘ Loc4b.diagonalGaugeRhoT G) ≤
      ENNReal.ofReal (Real.sqrt 2 * (c⁻¹) ^ (1 / 2 : ℝ) * N *
        (c⁻¹) ^ α * (ZClass.weightedSemi α T f).toReal) := by
  apply c3xGC2_weightedSemi_comp_of_finite_chain
      (hα := hα) (hC := inv_nonneg.mpr hc0.le)
      (hW := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (inv_nonneg.mpr hc0.le) _))
      (N := N) hmap hf
  · intro x hx y hy hxy hsmall
    obtain ⟨path, hp0, hpN, hpall, hpstep⟩ :=
      c3xGC2_diagonal_weighted_chain hc0 hG hc hS hcoord N hN hx hy hxy hsmall
    exact ⟨path, hp0, hpN, hpall, hpstep⟩

/-- Graph node C3X-GC, global composition of the source seminorm `zSemi`
under the diagonal gauge. The estimate combines Lipschitz composition of the unweighted Hölder
part with the finite convex-domain chain for the weighted part. -/
theorem c3xGC2_zSemi_diagonal_comp
    {G Gi : ℝ → ℝ} {I I' : Set ℝ} {S T : Set (ℝ × ℝ)} {c α : ℝ}
    (hc0 : 0 < c)
    (hα : 1 / 2 ≤ α)
    (hG : IsIncrDiffeoOn 4 G Gi I I')
    (hc : ∀ z ∈ I, c ≤ derivWithin G I z ∧ derivWithin G I z ≤ c⁻¹)
    (hS : Convex ℝ S)
    (hcoord : ∀ q ∈ S, q.2 - q.1 ∈ I ∧ q.2 + q.1 ∈ I)
    (hρ : ∀ q ∈ S, 0 ≤ q.1)
    (N : ℕ) (hN : 2 ≤ c ^ 2 * (N : ℝ))
    (hmap : ∀ q ∈ S, Loc4b.diagonalGaugeRhoT G q ∈ T)
    {f : ℝ × ℝ → ℝ} (hf : ZClass.zSemi α T f < ⊤) :
    ZClass.zSemi α S (f ∘ Loc4b.diagonalGaugeRhoT G) ≤
      ENNReal.ofReal ((c⁻¹) ^ (α - 1 / 2) *
          (ZClass.holderSemi (α - 1 / 2) T f).toReal) +
        ENNReal.ofReal (Real.sqrt 2 * (c⁻¹) ^ (1 / 2 : ℝ) * N *
          (c⁻¹) ^ α * (ZClass.weightedSemi α T f).toReal) := by
  have hβ : 0 ≤ α - 1 / 2 := by linarith [hα]
  have hH : ZClass.holderSemi (α - 1 / 2) T f < ⊤ :=
    lt_of_le_of_lt le_self_add hf
  have hW : ZClass.weightedSemi α T f < ⊤ :=
    lt_of_le_of_lt le_add_self hf
  have hcompW := c3xGC2_weightedSemi_diagonal_comp hc0 (by linarith [hα])
    hG hc hS hcoord N hN hmap hW
  have hcompH := Loc4b.c3xGC_holderSemi_comp_lipschitz hβ
      (inv_nonneg.mpr hc0.le) hmap
      (by
        intro x hx y hy
        exact (Loc4b.c3xGC_diagonalGeometry hc0 hG hc (hcoord x hx) (hcoord y hy)
          (hρ x hx)).1)
      hH
  calc ZClass.zSemi α S (f ∘ Loc4b.diagonalGaugeRhoT G)
      = ZClass.holderSemi (α - 1 / 2) S (f ∘ Loc4b.diagonalGaugeRhoT G) +
          ZClass.weightedSemi α S (f ∘ Loc4b.diagonalGaugeRhoT G) := rfl
      _ ≤ ENNReal.ofReal ((c⁻¹) ^ (α - 1 / 2) *
            (ZClass.holderSemi (α - 1 / 2) T f).toReal) +
          ENNReal.ofReal (Real.sqrt 2 * (c⁻¹) ^ (1 / 2 : ℝ) * N *
            (c⁻¹) ^ α * (ZClass.weightedSemi α T f).toReal) :=
              add_le_add hcompH hcompW

end GC2
end CriticalCollapse
