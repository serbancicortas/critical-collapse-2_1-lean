module

public import CriticalCollapse.Proofs.YClass.Basic

/-!
# GT-CT-Y1: vertex chaining in `𝒴_α`; `𝒴_α ⊂ C^(2,β)`; `C^(2,α), C³ ⊂ 𝒴_α`

Source: §1.2(b) L.101–108 (class and embeddings) and
GT-CT-Y1 L.113–124 (statement and proof). `β = α − ½`.
-/

@[expose] public section

namespace CriticalCollapse
namespace YClass

open Set Filter Topology

/-- Helper: `c₁ ≥ 0` for `α > ½`. -/
theorem yc1_nonneg {α : ℝ} (hα : 1 / 2 < α) : 0 ≤ yc1 α := by
  have hr1 : (2 : ℝ) ^ (-(α - 1 / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have : 0 < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos (by norm_num) _
  unfold yc1
  exact div_nonneg this.le (by linarith)

/-- Helper: `c₂ ≥ 1`. -/
theorem one_le_yc2 {α : ℝ} : 1 ≤ yc2 α := le_max_left _ _

/-- Graph node GT-CT-Y1 (proof L.119–121), first clause:
for `f ∈ 𝒴_α([0,ℓ])`, `α ∈ (½,1)`, and `x ∈ [0,ℓ]`,
`|f″(x) − f″(0)| ≤ c₁ [f]_𝒴 x^β` with `c₁ = 2^(−α)/(1 − 2^(−β))`, `β = α − ½`. -/
theorem gtCtY1_vertexBound {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) {f : ℝ → ℝ} (hf : MemY α ℓ f)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) ℓ) :
    |iteratedDerivWithin 2 f (Icc 0 ℓ) x - iteratedDerivWithin 2 f (Icc 0 ℓ) 0|
      ≤ yc1 α * ySemi α ℓ f * x ^ (α - 1 / 2) := by
  set F := iteratedDerivWithin 2 f (Icc 0 ℓ) with hFdef
  set S := ySemi α ℓ f with hSdef
  have hβ : 0 < α - 1 / 2 := by linarith
  rcases hx.1.eq_or_lt with h0 | hxpos
  · rw [← h0, sub_self, abs_zero, Real.zero_rpow hβ.ne', mul_zero]
  have hℓ : 0 < ℓ := hxpos.trans_le hx.2
  have hS : 0 ≤ S := ySemi_nonneg
  set r : ℝ := (2 : ℝ) ^ (-(α - 1 / 2)) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set xs : ℕ → ℝ := fun k => x * ((2 : ℝ)⁻¹) ^ k with hxs
  have hxs_pos : ∀ k, 0 < xs k := fun k => by positivity
  have hxs_le : ∀ k, xs k ≤ x := fun k =>
    mul_le_of_le_one_right hxpos.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hxs_succ : ∀ k, xs (k + 1) = xs k / 2 := fun k => by
    simp only [hxs, pow_succ]; ring
  have hxsβ : ∀ k, xs k ^ (α - 1 / 2) = x ^ (α - 1 / 2) * r ^ k := by
    intro k
    simp only [hxs]
    rw [Real.mul_rpow hxpos.le (by positivity), ← Real.rpow_pow_comm (by norm_num),
      Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
  have h2α : (0 : ℝ) < 2 ^ (-α) := Real.rpow_pos_of_pos (by norm_num) _
  -- one chaining step
  have hstep : ∀ k, |F (xs k) - F (xs (k + 1))| ≤ 2 ^ (-α) * S * (x ^ (α - 1 / 2) * r ^ k) := by
    intro k
    have hk := hxs_pos k
    have hb := le_wSemi hf.2 (x := xs k) (y := xs (k + 1)) hk ((hxs_le k).trans hx.2)
      (hxs_pos (k + 1)).le (((hxs_le (k + 1))).trans hx.2)
      (by rw [hxs_succ]; rw [abs_of_pos (by linarith)]; linarith)
      (by rw [hxs_succ, abs_of_pos (by linarith)]; linarith)
    have hpos' : 0 < xs k - xs (k + 1) := by rw [hxs_succ]; linarith
    rw [abs_of_pos hpos', show wSemi 2 α ℓ f = S from rfl] at hb
    have hsplit : (xs k - xs (k + 1)) ^ α =
        xs k ^ (1 / 2 : ℝ) * (2 ^ (-α) * xs k ^ (α - 1 / 2)) := by
      rw [hxs_succ, show xs k - xs k / 2 = xs k / 2 by ring, Real.div_rpow hk.le (by norm_num),
        Real.rpow_neg (by norm_num), ← mul_assoc, mul_comm (xs k ^ (1 / 2 : ℝ)), mul_assoc,
        ← Real.rpow_add hk]
      ring_nf
    rw [hsplit] at hb
    have hpos : 0 < xs k ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hk _
    rw [← hxsβ]
    have : xs k ^ (1 / 2 : ℝ) * |F (xs k) - F (xs (k + 1))| ≤
        xs k ^ (1 / 2 : ℝ) * (2 ^ (-α) * S * xs k ^ (α - 1 / 2)) := by
      calc _ ≤ _ := hb
        _ = _ := by ring
    exact le_of_mul_le_mul_left this hpos
  -- partial sums
  have hpartial : ∀ N, |F x - F (xs N)| ≤ yc1 α * S * x ^ (α - 1 / 2) := by
    intro N
    have hx0 : xs 0 = x := by simp [hxs]
    have htel : F x - F (xs N) = ∑ k ∈ Finset.range N, (F (xs k) - F (xs (k + 1))) := by
      rw [Finset.sum_range_sub' (fun k => F (xs k)) N, hx0]
    have hgeom : ∑ k ∈ Finset.range N, r ^ k ≤ 1 / (1 - r) := by
      rw [le_div_iff₀ (by linarith), mul_comm, mul_neg_geom_sum]
      linarith [pow_nonneg hr0 N]
    have hxβ : 0 ≤ x ^ (α - 1 / 2) := Real.rpow_nonneg hxpos.le _
    calc |F x - F (xs N)| ≤ ∑ k ∈ Finset.range N, |F (xs k) - F (xs (k + 1))| := by
          rw [htel]; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N, 2 ^ (-α) * S * (x ^ (α - 1 / 2) * r ^ k) :=
          Finset.sum_le_sum fun k _ => hstep k
      _ = 2 ^ (-α) * S * x ^ (α - 1 / 2) * ∑ k ∈ Finset.range N, r ^ k := by
          rw [Finset.mul_sum]; congr 1; ext k; ring
      _ ≤ 2 ^ (-α) * S * x ^ (α - 1 / 2) * (1 / (1 - r)) := by gcongr
      _ = yc1 α * S * x ^ (α - 1 / 2) := by
          rw [yc1, ← hr]; field_simp
  -- limit `N → ∞`
  have hcont : ContinuousWithinAt F (Icc 0 ℓ) 0 :=
    (hf.1.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hℓ)) 0
      ⟨le_rfl, hℓ.le⟩
  have hlim0 : Tendsto xs atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul x
    simpa [hxs] using this
  have hlim : Tendsto xs atTop (𝓝[Icc 0 ℓ] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim0, Eventually.of_forall fun k =>
      ⟨(hxs_pos k).le, (hxs_le k).trans hx.2⟩⟩
  have hFlim : Tendsto (fun N => |F x - F (xs N)|) atTop (𝓝 |F x - F 0|) :=
    (tendsto_const_nhds.sub (hcont.tendsto.comp hlim)).abs
  exact le_of_tendsto' hFlim hpartial

/-- Graph node GT-CT-Y1 (proof L.122–124), second clause:
for `f ∈ 𝒴_α([0,ℓ])`, `α ∈ (½,1)`, and `x, y ∈ [0,ℓ]`,
`|f″(x) − f″(y)| ≤ c₂ [f]_𝒴 |x−y|^β` with `c₂ = max(1, 2^(1+β)c₁)`. -/
theorem gtCtY1_holder {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) {f : ℝ → ℝ} (hf : MemY α ℓ f)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) ℓ) (hy : y ∈ Icc (0 : ℝ) ℓ) :
    |iteratedDerivWithin 2 f (Icc 0 ℓ) x - iteratedDerivWithin 2 f (Icc 0 ℓ) y|
      ≤ yc2 α * ySemi α ℓ f * |x - y| ^ (α - 1 / 2) := by
  wlog hxy : y < x generalizing x y
  · rcases (not_lt.1 hxy).eq_or_lt with h | h
    · rw [h, sub_self, abs_zero, sub_self, abs_zero, Real.zero_rpow (by linarith), mul_zero]
    · rw [abs_sub_comm, abs_sub_comm x y]; exact this hy hx h
  set F := iteratedDerivWithin 2 f (Icc 0 ℓ) with hFdef
  set S := ySemi α ℓ f with hSdef
  have hS : 0 ≤ S := ySemi_nonneg
  have hβ : 0 < α - 1 / 2 := by linarith
  set d := x - y with hd
  have hdpos : 0 < d := sub_pos.2 hxy
  rw [abs_of_pos hdpos]
  have hdβ : 0 ≤ d ^ (α - 1 / 2) := Real.rpow_nonneg hdpos.le _
  rcases le_or_gt d (x / 2) with hcase | hcase
  · have hxpos : 0 < x := lt_of_le_of_lt hy.1 hxy
    have hb := le_wSemi hf.2 hxpos hx.2 hy.1 hy.2 (by rw [abs_of_pos hdpos]; exact hdpos)
      (by rw [abs_of_pos hdpos]; exact hcase)
    rw [abs_of_pos hdpos, show wSemi 2 α ℓ f = S from rfl] at hb
    have hsplit : d ^ α = d ^ (1 / 2 : ℝ) * d ^ (α - 1 / 2) := by
      rw [← Real.rpow_add hdpos]; ring_nf
    have hdx : d ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hdpos.le (by linarith [hy.1]) (by norm_num)
    have hpos : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hxpos _
    have h1 : x ^ (1 / 2 : ℝ) * |F x - F y| ≤ x ^ (1 / 2 : ℝ) * (S * d ^ (α - 1 / 2)) := by
      calc _ ≤ S * d ^ α := hb
        _ = S * d ^ (α - 1 / 2) * d ^ (1 / 2 : ℝ) := by rw [hsplit]; ring
        _ ≤ S * d ^ (α - 1 / 2) * x ^ (1 / 2 : ℝ) := by gcongr
        _ = _ := by ring
    have h2 := le_of_mul_le_mul_left h1 hpos
    calc |F x - F y| ≤ S * d ^ (α - 1 / 2) := h2
      _ ≤ yc2 α * S * d ^ (α - 1 / 2) := by
        rw [mul_assoc]; exact le_mul_of_one_le_left (mul_nonneg hS hdβ) one_le_yc2
  · have hx0 := gtCtY1_vertexBound hα hf hx
    have hy0 := gtCtY1_vertexBound hα hf hy
    rw [← hFdef, ← hSdef] at hx0 hy0
    have hc1 := yc1_nonneg hα.1
    have hxd : x ^ (α - 1 / 2) ≤ (2 * d) ^ (α - 1 / 2) :=
      Real.rpow_le_rpow hx.1 (by linarith) hβ.le
    have hyd : y ^ (α - 1 / 2) ≤ (2 * d) ^ (α - 1 / 2) :=
      Real.rpow_le_rpow hy.1 (by linarith [hy.1]) hβ.le
    have h2d : (2 * d) ^ (α - 1 / 2) = 2 ^ (α - 1 / 2) * d ^ (α - 1 / 2) :=
      Real.mul_rpow (by norm_num) hdpos.le
    have h2p : (2 : ℝ) ^ (1 + (α - 1 / 2)) = 2 * 2 ^ (α - 1 / 2) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
    calc |F x - F y| ≤ |F x - F 0| + |F y - F 0| := by
          have := abs_sub_le (F x) (F 0) (F y)
          rwa [abs_sub_comm (F 0) (F y)] at this
      _ ≤ yc1 α * S * x ^ (α - 1 / 2) + yc1 α * S * y ^ (α - 1 / 2) := add_le_add hx0 hy0
      _ ≤ yc1 α * S * (2 * d) ^ (α - 1 / 2) + yc1 α * S * (2 * d) ^ (α - 1 / 2) := by
          gcongr
      _ = (2 : ℝ) ^ (1 + (α - 1 / 2)) * yc1 α * S * d ^ (α - 1 / 2) := by
          rw [h2d, h2p]; ring
      _ ≤ yc2 α * S * d ^ (α - 1 / 2) := by
          gcongr
          exact le_max_right _ _

/-- Graph node GT-CT-Y1, "so `𝒴_α ⊂ C^(2,β)`":
`f ∈ 𝒴_α([0,ℓ])` lies in `C^(2,β)([0,ℓ])`, `β = α − ½`, with `[f″]_β ≤ c₂[f]_𝒴`. -/
theorem gtCtY1_memC2Holder {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) {f : ℝ → ℝ} (hf : MemY α ℓ f) :
    MemC2Holder (α - 1 / 2) ℓ f ∧
      holderSemi (α - 1 / 2) ℓ (iteratedDerivWithin 2 f (Icc 0 ℓ)) ≤ yc2 α * ySemi α ℓ f := by
  have hC : 0 ≤ yc2 α * ySemi α ℓ f :=
    mul_nonneg (zero_le_one.trans one_le_yc2) ySemi_nonneg
  have key : ∀ r ∈ holderSet (α - 1 / 2) ℓ (iteratedDerivWithin 2 f (Icc 0 ℓ)),
      r ≤ yc2 α * ySemi α ℓ f := by
    rintro r ⟨x, hx, y, hy, hne, rfl⟩
    have hpos : 0 < |x - y| ^ (α - 1 / 2) :=
      Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 hne)) _
    rw [div_le_iff₀ hpos]
    exact gtCtY1_holder hα hf hx hy
  exact ⟨⟨hf.1, ⟨_, key⟩⟩, Real.sSup_le key hC⟩

/-- Graph node GT-CT-Y1, embedding `C^(2,α)([0,ℓ]) ⊂ 𝒴_α` with
`[f]_𝒴 ≤ ℓ^½[f″]_α`. -/
theorem gtCtY1_c2alpha_subset {α ℓ : ℝ} {f : ℝ → ℝ} (hf : MemC2Holder α ℓ f) :
    MemY α ℓ f ∧
      ySemi α ℓ f ≤ ℓ ^ (1 / 2 : ℝ) * holderSemi α ℓ (iteratedDerivWithin 2 f (Icc 0 ℓ)) := by
  set F := iteratedDerivWithin 2 f (Icc 0 ℓ)
  have hH : 0 ≤ holderSemi α ℓ F :=
    Real.sSup_nonneg (by rintro r ⟨x, -, y, -, -, rfl⟩; positivity)
  have hℓ2 : 0 ≤ ℓ ^ (1 / 2 : ℝ) := by
    rcases le_total 0 ℓ with h | h
    · exact Real.rpow_nonneg h _
    · rw [rpow_half_of_nonpos h]
  have := wSemi_le (m := 2) (α := α) (ℓ := ℓ) (f := f) (mul_nonneg hℓ2 hH)
    (fun x y hx0 hxl hy0 hyl hxy hxy2 => by
      have hb : |F x - F y| ≤ holderSemi α ℓ F * |x - y| ^ α := by
        rw [← div_le_iff₀ (Real.rpow_pos_of_pos hxy α)]
        exact le_csSup hf.2 ⟨x, ⟨hx0.le, hxl⟩, y, ⟨hy0, hyl⟩,
          fun h => by simp [h] at hxy, rfl⟩
      have hxl2 : x ^ (1 / 2 : ℝ) ≤ ℓ ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hx0.le hxl (by norm_num)
      calc x ^ (1 / 2 : ℝ) * |F x - F y| ≤ ℓ ^ (1 / 2 : ℝ) * (holderSemi α ℓ F * |x - y| ^ α) :=
            mul_le_mul hxl2 hb (abs_nonneg _) hℓ2
        _ = _ := by ring)
  exact ⟨⟨hf.1, this.1⟩, this.2⟩

/-- Graph node GT-CT-Y1 (the clause consumed at MASS-GAP L.1311):
`C³([0,ℓ]) ⊂ 𝒴_α` with `[f]_𝒴 ≤ ℓ^½(ℓ/2)^(1−α)‖f‴‖` (here for every `α ≤ 1`). -/
theorem gtCtY1_c3_subset {α ℓ : ℝ} (hα : α ≤ 1) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Icc 0 ℓ)) :
    MemY α ℓ f ∧
      ySemi α ℓ f ≤ ℓ ^ (1 / 2 : ℝ) * (ℓ / 2) ^ (1 - α) *
        supNorm ℓ (iteratedDerivWithin 3 f (Icc 0 ℓ)) := by
  have hf2 : ContDiffOn ℝ 2 f (Icc 0 ℓ) := hf.of_le (by norm_num)
  rcases le_or_gt ℓ 0 with hℓ | hℓ
  · refine ⟨⟨hf2, ?_⟩, ?_⟩
    · rw [wSet_eq_empty hℓ]; exact bddAbove_empty
    · rw [ySemi, wSemi_eq_zero hℓ, rpow_half_of_nonpos hℓ, zero_mul, zero_mul]
  set T := supNorm ℓ (iteratedDerivWithin 3 f (Icc 0 ℓ))
  have hT : 0 ≤ T := supNorm_nonneg
  have hC : 0 ≤ ℓ ^ (1 / 2 : ℝ) * (ℓ / 2) ^ (1 - α) * T := by
    have := Real.rpow_nonneg hℓ.le (1 / 2 : ℝ)
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ ℓ / 2) (1 - α)
    positivity
  have := wSemi_le (m := 2) (α := α) (ℓ := ℓ) (f := f) hC
    (fun x y hx0 hxl hy0 hyl hxy hxy2 => by
      have hlip := abs_sub_iter_le hf hℓ (j := 2) (by norm_num)
        (fun t ht => abs_le_supNorm hf le_rfl ht) ⟨hx0.le, hxl⟩ ⟨hy0, hyl⟩
      have hd1 : |x - y| = |x - y| ^ (1 - α) * |x - y| ^ α := by
        rw [← Real.rpow_add hxy]; simp
      have hd2 : |x - y| ^ (1 - α) ≤ (ℓ / 2) ^ (1 - α) :=
        Real.rpow_le_rpow hxy.le (by linarith) (by linarith)
      have hxl2 : x ^ (1 / 2 : ℝ) ≤ ℓ ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hx0.le hxl (by norm_num)
      have h0 := Real.rpow_nonneg hx0.le (1 / 2 : ℝ)
      have h1 := Real.rpow_nonneg hxy.le α
      have h3 := Real.rpow_nonneg hxy.le (1 - α)
      calc x ^ (1 / 2 : ℝ) * |iteratedDerivWithin 2 f (Icc 0 ℓ) x -
            iteratedDerivWithin 2 f (Icc 0 ℓ) y|
          ≤ x ^ (1 / 2 : ℝ) * (T * (|x - y| ^ (1 - α) * |x - y| ^ α)) := by
            rw [← hd1]; gcongr
        _ ≤ ℓ ^ (1 / 2 : ℝ) * (T * ((ℓ / 2) ^ (1 - α) * |x - y| ^ α)) := by
            gcongr
        _ = _ := by ring)
  exact ⟨⟨hf2, this.1⟩, this.2⟩

/-- Graph node GT-CT-Y1: the frozen data class `C³` lies in
`𝒴_α` for every `α < 1`. -/
theorem gtCtY1_c3_mem {ℓ : ℝ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (Icc 0 ℓ)) :
    ∀ α : ℝ, α < 1 → MemY α ℓ f :=
  fun _ hα => (gtCtY1_c3_subset hα.le hf).1

/-- Graph node GT-CT-Y1, all clauses for `α ∈ (½,1)`,
`β = α − ½`:
(1) `|f″(x) − f″(0)| ≤ c₁[f]_𝒴 x^β` and (2) `|f″(x) − f″(y)| ≤ c₂[f]_𝒴|x−y|^β` for
`f ∈ 𝒴_α` and `x, y ∈ [0,ℓ]`, so (3) `𝒴_α ⊂ C^(2,β)`; (4) `C^(2,α) ⊂ 𝒴_α` with
`[f]_𝒴 ≤ ℓ^½[f″]_α`; (5) `C³ ⊂ 𝒴_α` with `[f]_𝒴 ≤ ℓ^½(ℓ/2)^(1−α)‖f‴‖`. -/
theorem gtCtY1 {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) :
    (∀ f : ℝ → ℝ, MemY α ℓ f → ∀ x ∈ Icc (0 : ℝ) ℓ,
      |iteratedDerivWithin 2 f (Icc 0 ℓ) x - iteratedDerivWithin 2 f (Icc 0 ℓ) 0|
        ≤ yc1 α * ySemi α ℓ f * x ^ (α - 1 / 2)) ∧
    (∀ f : ℝ → ℝ, MemY α ℓ f → ∀ x ∈ Icc (0 : ℝ) ℓ, ∀ y ∈ Icc (0 : ℝ) ℓ,
      |iteratedDerivWithin 2 f (Icc 0 ℓ) x - iteratedDerivWithin 2 f (Icc 0 ℓ) y|
        ≤ yc2 α * ySemi α ℓ f * |x - y| ^ (α - 1 / 2)) ∧
    (∀ f : ℝ → ℝ, MemY α ℓ f → MemC2Holder (α - 1 / 2) ℓ f) ∧
    (∀ f : ℝ → ℝ, MemC2Holder α ℓ f → MemY α ℓ f ∧
      ySemi α ℓ f ≤ ℓ ^ (1 / 2 : ℝ) * holderSemi α ℓ (iteratedDerivWithin 2 f (Icc 0 ℓ))) ∧
    (∀ f : ℝ → ℝ, ContDiffOn ℝ 3 f (Icc 0 ℓ) → MemY α ℓ f ∧
      ySemi α ℓ f ≤ ℓ ^ (1 / 2 : ℝ) * (ℓ / 2) ^ (1 - α) *
        supNorm ℓ (iteratedDerivWithin 3 f (Icc 0 ℓ))) :=
  ⟨fun _ hf _ hx => gtCtY1_vertexBound hα hf hx,
   fun _ hf _ hx _ hy => gtCtY1_holder hα hf hx hy,
   fun _ hf => (gtCtY1_memC2Holder hα hf).1,
   fun _ hf => gtCtY1_c2alpha_subset hf,
   fun _ hf => gtCtY1_c3_subset hα.2.le hf⟩

end YClass
end CriticalCollapse
