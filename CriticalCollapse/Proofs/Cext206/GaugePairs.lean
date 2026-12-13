module

public import CriticalCollapse.Proofs.Cext206.GaugeGeometry

@[expose] public section
namespace CriticalCollapse.Cext206.Gauge3
open Set DoubleNull
open scoped ENNReal

/-- Graph node CTX-GC:
diagonal weighted chain with the actual source C³
gauge. The finite subdivision handles every weighted pair on the convex domain. -/
theorem ctxGc_diagonal_weighted_chain
    {G Gi : ℝ → ℝ} {I I' : Set ℝ} {S : Set (ℝ × ℝ)} {c : ℝ}
    (hc0 : 0 < c) (hG : IsIncrDiffeoOn 3 G Gi I I')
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
    have hweight := ctxGc_diagonalWeight_le hc0 hG hc hI hρ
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
    have hlocal := ctxGc_diagonal_smallPair_local hc0 hG hc hI hI'
      (by
        have hrad : x.1 - (k : ℝ) / (N : ℝ) * ZClass.zDist x y ≤ (path k).1 := by
          simpa [path] using ZClass.segPt_fst_ge x y hparamk0
        nlinarith [hsmall, hparamk, ZClass.zDist_nonneg x y]) hdistSourceBound
    have hgeom := ctxGc_diagonalGeometry hc0 hG hc hI hI' (by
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
        exact hG.strictMonoOn.injOn hI.2 hI'.2 hplusG
      have hminus : (path k).2 - (path k).1 =
          (path (k + 1)).2 - (path (k + 1)).1 := by
        have hfst := congrArg Prod.fst heq
        have hsnd := congrArg Prod.snd heq
        dsimp [Loc4b.diagonalGaugeRhoT] at hfst hsnd
        have hminusG : G ((path k).2 - (path k).1) =
            G ((path (k + 1)).2 - (path (k + 1)).1) := by linarith
        exact hG.strictMonoOn.injOn hI.1 hI'.1 hminusG
      have hpair : path k = path (k + 1) := by
        ext <;> linarith
      have hdistZero : ZClass.zDist (path k) (path (k + 1)) = 0 := by rw [hpair]; simp [ZClass.zDist]
      rw [hdistSource] at hdistZero
      have hpos : 0 < (1 / (N : ℝ)) * ZClass.zDist x y :=
        mul_pos (by positivity) hxy
      linarith
    exact ⟨ZClass.zDist_pos hne, hlocal, hdistBound⟩
  exact ⟨path, hstart, hend, hpath, hstep⟩

/-- Graph node CTX-GC:
weightedSemi diagonal comp with the actual source C³
gauge. The finite subdivision handles every weighted pair on the convex domain. -/
theorem ctxGc_weightedSemi_diagonal_comp
    {G Gi : ℝ → ℝ} {I I' : Set ℝ} {S T : Set (ℝ × ℝ)} {c α : ℝ}
    (hc0 : 0 < c)
    (hα : 0 ≤ α)
    (hG : IsIncrDiffeoOn 3 G Gi I I')
    (hc : ∀ z ∈ I, c ≤ derivWithin G I z ∧ derivWithin G I z ≤ c⁻¹)
    (hS : Convex ℝ S)
    (hcoord : ∀ q ∈ S, q.2 - q.1 ∈ I ∧ q.2 + q.1 ∈ I)
    (N : ℕ) (hN : 2 ≤ c ^ 2 * (N : ℝ))
    (hmap : ∀ q ∈ S, Loc4b.diagonalGaugeRhoT G q ∈ T)
    {f : ℝ × ℝ → ℝ} (hf : ZClass.weightedSemi α T f < ⊤) :
    ZClass.weightedSemi α S (f ∘ Loc4b.diagonalGaugeRhoT G) ≤
      ENNReal.ofReal (Real.sqrt 2 * (c⁻¹) ^ (1 / 2 : ℝ) * N *
        (c⁻¹) ^ α * (ZClass.weightedSemi α T f).toReal) := by
  apply GC2.c3xGC2_weightedSemi_comp_of_finite_chain
      (hα := hα) (hC := inv_nonneg.mpr hc0.le)
      (hW := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (inv_nonneg.mpr hc0.le) _))
      (N := N) hmap hf
  · intro x hx y hy hxy hsmall
    obtain ⟨path, hp0, hpN, hpall, hpstep⟩ :=
      ctxGc_diagonal_weighted_chain hc0 hG hc hS hcoord N hN hx hy hxy hsmall
    exact ⟨path, hp0, hpN, hpall, hpstep⟩

/-- Graph node CTX-GC:
zSemi diagonal comp with the actual source C³
gauge. The finite subdivision handles every weighted pair on the convex domain. -/
theorem ctxGc_zSemi_diagonal_comp
    {G Gi : ℝ → ℝ} {I I' : Set ℝ} {S T : Set (ℝ × ℝ)} {c α : ℝ}
    (hc0 : 0 < c)
    (hα : 1 / 2 ≤ α)
    (hG : IsIncrDiffeoOn 3 G Gi I I')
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
  have hcompW := ctxGc_weightedSemi_diagonal_comp hc0 (by linarith [hα])
    hG hc hS hcoord N hN hmap hW
  have hcompH := Loc4b.c3xGC_holderSemi_comp_lipschitz hβ
      (inv_nonneg.mpr hc0.le) hmap
      (by
        intro x hx y hy
        exact (ctxGc_diagonalGeometry hc0 hG hc (hcoord x hx) (hcoord y hy)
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

end CriticalCollapse.Cext206.Gauge3
