module

public import CriticalCollapse.Proofs.Loc4b.D1Main
public import CriticalCollapse.Proofs.D1K0.Leibniz

/-!
# GT-CT-D1, clauses `k ≥ 0`: `D[H] ∈ C¹(Δ_J)` and first-order formulas for `H ∈ C⁰`

Source: L.311–317, with the conclusion
(k ≥ 0): `D[H] ∈ C¹(Δ_J)`;
`∂_ρD = ½∫₀^ρ [H(σ,t+ρ−σ) + H(σ,t−ρ+σ)] dσ`, `∂_tD = ½∫₀^ρ [H(σ,t+ρ−σ) − H(σ,t−ρ+σ)] dσ`;
`D = ∂_ρD = 0` at `ρ = 0`; `|D| ≤ ½ρ²‖H‖`, `|∂D| ≤ ρ‖H‖`.

Route (no derivative of `H` is used). `H` is extended from the closed triangle to a continuous
`K` on the plane (Tietze); `D[K] = D[H]` on `Δ_J`. With `A(σ,y) = ∫₀^y K(σ,τ) dτ`,
`D[K](ρ,t) = ½ (Φ₊(ρ, t+ρ) − Φ₋(ρ, t−ρ))`, where `Φ₊(x,u) = ∫₀^x A(σ, u−σ) dσ` and
`Φ₋(x,v) = ∫₀^x A(σ, v+σ) dσ`. Each `Φ_±` is a parametric primitive whose integrand is
continuous and `C¹` in the parameter only (`D1K0.Leibniz`), so `D[K]` is `C¹` on the plane.
Within-`Δ_J` partials of `D[H]` are then the plane partials of `D[K]`.
-/

@[expose] public section

namespace CriticalCollapse
namespace D1K0

open Set Filter Topology MeasureTheory Loc4 Abel Loc4b

/-- `A(σ,y) = ∫₀^y K(σ,τ) dτ` (internal). -/
noncomputable def primTau (K : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..q.2, K (q.1, τ)

/-- `A` is continuous on the plane (internal). -/
theorem continuous_primTau {K : ℝ × ℝ → ℝ} (hK : Continuous K) : Continuous (primTau K) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun q τ => K (q.1, τ)) (by fun_prop) continuous_snd

/-- `∂_y A(σ,y) = K(σ,y)` (FTC, internal). -/
theorem hasDerivAt_primTau {K : ℝ × ℝ → ℝ} (hK : Continuous K) (σ y : ℝ) :
    HasDerivAt (fun y => primTau K (σ, y)) (K (σ, y)) y := by
  have hc : Continuous fun τ => K (σ, τ) := by fun_prop
  simpa [primTau] using (hc.integral_hasStrictDerivAt 0 y).hasDerivAt

/-- `B₊(σ,u) = A(σ, u − σ)` (internal). -/
noncomputable def bPlus (K : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := primTau K (q.1, q.2 - q.1)

/-- `B₋(σ,v) = A(σ, v + σ)` (internal). -/
noncomputable def bMinus (K : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := primTau K (q.1, q.2 + q.1)

/-- `∂_u B₊(σ,u) = K(σ,u−σ)` (internal). -/
theorem hasDerivAt_bPlus {K : ℝ × ℝ → ℝ} (hK : Continuous K) (σ u : ℝ) :
    HasDerivAt (fun u => bPlus K (σ, u)) ((fun q : ℝ × ℝ => K (q.1, q.2 - q.1)) (σ, u)) u := by
  have := (hasDerivAt_primTau hK σ (u - σ)).comp u ((hasDerivAt_id u).sub_const σ)
  simpa [bPlus, Function.comp_def] using this

/-- `∂_v B₋(σ,v) = K(σ,v+σ)` (internal). -/
theorem hasDerivAt_bMinus {K : ℝ × ℝ → ℝ} (hK : Continuous K) (σ u : ℝ) :
    HasDerivAt (fun u => bMinus K (σ, u)) ((fun q : ℝ × ℝ => K (q.1, q.2 + q.1)) (σ, u)) u := by
  have := (hasDerivAt_primTau hK σ (u + σ)).comp u ((hasDerivAt_id u).add_const σ)
  simpa [bMinus, Function.comp_def] using this

/-- `B₊` is continuous (internal). -/
theorem continuous_bPlus {K : ℝ × ℝ → ℝ} (hK : Continuous K) : Continuous (bPlus K) :=
  (continuous_primTau hK).comp (by fun_prop)

/-- `B₋` is continuous (internal). -/
theorem continuous_bMinus {K : ℝ × ℝ → ℝ} (hK : Continuous K) : Continuous (bMinus K) :=
  (continuous_primTau hK).comp (by fun_prop)

/-- Characteristic splitting of `D[K]` for continuous `K` on the plane (internal). -/
theorem sideD_eq_primParam {K : ℝ × ℝ → ℝ} (hK : Continuous K) (p : ℝ × ℝ) :
    sideD K p = (1 / 2) * (primParam (bPlus K) (p.1, p.2 + p.1) -
      primParam (bMinus K) (p.1, p.2 - p.1)) := by
  obtain ⟨ρ, t⟩ := p
  simp only [sideD, primParam, bPlus, bMinus]
  congr 1
  have hA := continuous_primTau hK
  have i1 : IntervalIntegrable (fun σ => primTau K (σ, t + ρ - σ)) volume 0 ρ :=
    (hA.comp (by fun_prop : Continuous fun σ : ℝ => (σ, t + ρ - σ))).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun σ => primTau K (σ, t - ρ + σ)) volume 0 ρ :=
    (hA.comp (by fun_prop : Continuous fun σ : ℝ => (σ, t - ρ + σ))).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub i1 i2]
  refine intervalIntegral.integral_congr fun σ _ => ?_
  have hc : Continuous fun τ => K (σ, τ) := by fun_prop
  have e1 : t + ρ - σ = t + (ρ - σ) := by ring
  have e2 : t - ρ + σ = t - (ρ - σ) := by ring
  simp only [e1, e2, primTau]
  exact (intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 _)
    (hc.intervalIntegrable 0 _)).symm

/-- `D[K]` is `C¹` on the plane for continuous `K` (internal). -/
theorem contDiff_sideD_global {K : ℝ × ℝ → ℝ} (hK : Continuous K) :
    ContDiff ℝ 1 (sideD K) := by
  have cP : Continuous fun q : ℝ × ℝ => K (q.1, q.2 - q.1) := by fun_prop
  have cM : Continuous fun q : ℝ × ℝ => K (q.1, q.2 + q.1) := by fun_prop
  have hP := contDiff_primParam (continuous_bPlus hK) cP (hasDerivAt_bPlus hK)
  have hM := contDiff_primParam (continuous_bMinus hK) cM (hasDerivAt_bMinus hK)
  have h : sideD K = fun p => (1 / 2) * (primParam (bPlus K) (p.1, p.2 + p.1) -
      primParam (bMinus K) (p.1, p.2 - p.1)) := funext (sideD_eq_primParam hK)
  rw [h]
  exact contDiff_const.mul ((hP.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_fst))).sub
    (hM.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_fst))))

/-- Fréchet derivative of `D[K]` on the plane for continuous `K` (internal). -/
theorem hasFDerivAt_sideD_global {K : ℝ × ℝ → ℝ} (hK : Continuous K) (p : ℝ × ℝ) :
    HasFDerivAt (sideD K)
      ((1 / 2 * ((∫ σ in (0 : ℝ)..p.1, K (σ, p.2 + p.1 - σ)) +
          ∫ σ in (0 : ℝ)..p.1, K (σ, p.2 - p.1 + σ))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 / 2 * ((∫ σ in (0 : ℝ)..p.1, K (σ, p.2 + p.1 - σ)) -
          ∫ σ in (0 : ℝ)..p.1, K (σ, p.2 - p.1 + σ))) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hgP : HasFDerivAt (fun q : ℝ × ℝ => (q.1, q.2 + q.1))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ + ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add hasFDerivAt_fst)
  have hgM : HasFDerivAt (fun q : ℝ × ℝ => (q.1, q.2 - q.1))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub hasFDerivAt_fst)
  have cP : Continuous fun q : ℝ × ℝ => K (q.1, q.2 - q.1) := by fun_prop
  have cM : Continuous fun q : ℝ × ℝ => K (q.1, q.2 + q.1) := by fun_prop
  have hP := (hasFDerivAt_primParam (continuous_bPlus hK) cP (hasDerivAt_bPlus hK)
    (p.1, p.2 + p.1)).comp p hgP
  have hM := (hasFDerivAt_primParam (continuous_bMinus hK) cM (hasDerivAt_bMinus hK)
    (p.1, p.2 - p.1)).comp p hgM
  have hD := (hP.sub hM).const_mul (1 / 2 : ℝ)
  have hD' := hD.congr_of_eventuallyEq (Eventually.of_forall fun q => sideD_eq_primParam hK q)
  refine hD'.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
  simp [bPlus, bMinus]
  ring

/-- Tietze: continuous data on the closed triangle extend continuously to the plane (internal). -/
theorem exists_continuous_extension {t₀ δ : ℝ} (hδ : 0 < δ) {H : ℝ × ℝ → ℝ}
    (hH : ContinuousOn H (sideTriangle t₀ δ)) :
    ∃ K : ℝ × ℝ → ℝ, Continuous K ∧ EqOn K H (sideTriangle t₀ δ) := by
  have hcl : IsClosed (sideTriangle t₀ δ) := (sideTriangle_facts t₀ hδ).1.isClosed
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hcl
    (⟨(sideTriangle t₀ δ).domRestrict H, hH.domRestrict⟩ : C(sideTriangle t₀ δ, ℝ))
  refine ⟨g, g.continuous, fun x hx => ?_⟩
  exact congrArg (fun F : C(sideTriangle t₀ δ, ℝ) => F ⟨x, hx⟩) hg

/-- `D[·]` on `Δ_J` reads its data only on `Δ_J` (internal). -/
theorem sideD_congr_on {t₀ δ : ℝ} {H K : ℝ × ℝ → ℝ} (h : EqOn K H (sideTriangle t₀ δ))
    {p : ℝ × ℝ} (hp : p ∈ sideTriangle t₀ δ) : sideD K p = sideD H p := by
  obtain ⟨ρ, t⟩ := p
  have hρ : 0 ≤ ρ := hp.1
  simp only [sideD]
  congr 1
  refine intervalIntegral.integral_congr fun σ hσ => ?_
  rw [uIcc_of_le hρ] at hσ
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le (by linarith [hσ.2])] at hτ
  have hmem := sideTriangle_cone (s := t - τ) hp hσ
    (abs_le.2 ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
  rw [sub_sub_cancel] at hmem
  exact h hmem

/-- The characteristic lines `σ ↦ (σ, t ± (ρ − σ))`, `0 ≤ σ ≤ ρ`, lie in `Δ_J` (internal). -/
theorem lines_mem {t₀ δ : ℝ} {p : ℝ × ℝ} (hp : p ∈ sideTriangle t₀ δ) {σ : ℝ}
    (hσ : σ ∈ uIcc 0 p.1) :
    (σ, p.2 + p.1 - σ) ∈ sideTriangle t₀ δ ∧ (σ, p.2 - p.1 + σ) ∈ sideTriangle t₀ δ := by
  obtain ⟨ρ, t⟩ := p
  rw [uIcc_of_le hp.1] at hσ
  have e1 : t + ρ - σ = t + (ρ - σ) := by ring
  have e2 : t - ρ + σ = t - (ρ - σ) := by ring
  refine ⟨?_, ?_⟩
  · rw [e1]; exact mem_side_plus hp hσ.1 hσ.2 le_rfl
  · rw [e2]; exact mem_side_minus hp hσ.1 hσ.2 le_rfl

/-- Within-`Δ_J` partials of `D[H]` for continuous `H`, both at once (internal). -/
theorem partials_sideD {t₀ δ : ℝ} (hδ : 0 < δ) {H : ℝ × ℝ → ℝ}
    (hH : ContinuousOn H (sideTriangle t₀ δ)) {p : ℝ × ℝ} (hp : p ∈ sideTriangle t₀ δ) :
    partialU (sideTriangle t₀ δ) (sideD H) p =
        (1 / 2) * ∫ σ in (0 : ℝ)..p.1, (H (σ, p.2 + p.1 - σ) + H (σ, p.2 - p.1 + σ)) ∧
    partialV (sideTriangle t₀ δ) (sideD H) p =
        (1 / 2) * ∫ σ in (0 : ℝ)..p.1, (H (σ, p.2 + p.1 - σ) - H (σ, p.2 - p.1 + σ)) := by
  obtain ⟨K, hK, hKH⟩ := exists_continuous_extension hδ hH
  have heq : EqOn (sideD K) (sideD H) (sideTriangle t₀ δ) := fun q hq => sideD_congr_on hKH hq
  have hU := Loc4b.partialU_congr heq hp
  have hV := Loc4b.partialV_congr heq hp
  have hfd := (hasFDerivAt_sideD_global hK p).hasFDerivWithinAt.fderivWithin
    ((sideTriangle_facts t₀ hδ).2.2.1 p hp)
  have hiP : IntervalIntegrable (fun σ => K (σ, p.2 + p.1 - σ)) volume 0 p.1 :=
    (by fun_prop : Continuous fun σ => K (σ, p.2 + p.1 - σ)).intervalIntegrable _ _
  have hiM : IntervalIntegrable (fun σ => K (σ, p.2 - p.1 + σ)) volume 0 p.1 :=
    (by fun_prop : Continuous fun σ => K (σ, p.2 - p.1 + σ)).intervalIntegrable _ _
  have hcP : ∫ σ in (0 : ℝ)..p.1, (K (σ, p.2 + p.1 - σ) + K (σ, p.2 - p.1 + σ)) =
      ∫ σ in (0 : ℝ)..p.1, (H (σ, p.2 + p.1 - σ) + H (σ, p.2 - p.1 + σ)) :=
    intervalIntegral.integral_congr fun σ hσ => by
      simp only [hKH (lines_mem hp hσ).1, hKH (lines_mem hp hσ).2]
  have hcM : ∫ σ in (0 : ℝ)..p.1, (K (σ, p.2 + p.1 - σ) - K (σ, p.2 - p.1 + σ)) =
      ∫ σ in (0 : ℝ)..p.1, (H (σ, p.2 + p.1 - σ) - H (σ, p.2 - p.1 + σ)) :=
    intervalIntegral.integral_congr fun σ hσ => by
      simp only [hKH (lines_mem hp hσ).1, hKH (lines_mem hp hσ).2]
  refine ⟨?_, ?_⟩
  · rw [← hU, partialU, hfd, ← hcP, intervalIntegral.integral_add hiP hiM]
    simp
  · rw [← hV, partialV, hfd, ← hcM, intervalIntegral.integral_sub hiP hiM]
    simp

/-- Graph node GT-CT-D1 ( clause `k ≥ 0`):
for `H ∈ C⁰(Δ_J)`, `D[H] ∈ C¹(Δ_J)` (classical `C¹` on the closed triangle, derivatives within
`Δ_J`). -/
theorem gtCtD1_k0_contDiffOn (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) {H : ℝ × ℝ → ℝ}
    (hH : ContinuousOn H (sideTriangle t₀ δ)) :
    ContDiffOn ℝ 1 (sideD H) (sideTriangle t₀ δ) := by
  obtain ⟨K, hK, hKH⟩ := exists_continuous_extension hδ hH
  exact (contDiff_sideD_global hK).contDiffOn.congr fun p hp => (sideD_congr_on hKH hp).symm

/-- Graph node GT-CT-D1 ( clause `k ≥ 0`):
for `H ∈ C⁰(Δ_J)` and `(ρ,t) ∈ Δ_J`,
`∂_ρD[H](ρ,t) = ½∫₀^ρ [H(σ,t+ρ−σ) + H(σ,t−ρ+σ)] dσ` (within-`Δ_J` partial). -/
theorem gtCtD1_k0_partialU (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) {H : ℝ × ℝ → ℝ}
    (hH : ContinuousOn H (sideTriangle t₀ δ)) {p : ℝ × ℝ} (hp : p ∈ sideTriangle t₀ δ) :
    partialU (sideTriangle t₀ δ) (sideD H) p =
      (1 / 2) * ∫ σ in (0 : ℝ)..p.1, (H (σ, p.2 + p.1 - σ) + H (σ, p.2 - p.1 + σ)) :=
  (partials_sideD hδ hH hp).1

/-- Graph node GT-CT-D1 ( clause `k ≥ 0`):
for `H ∈ C⁰(Δ_J)` and `(ρ,t) ∈ Δ_J`,
`∂_tD[H](ρ,t) = ½∫₀^ρ [H(σ,t+ρ−σ) − H(σ,t−ρ+σ)] dσ` (within-`Δ_J` partial). -/
theorem gtCtD1_k0_partialV (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) {H : ℝ × ℝ → ℝ}
    (hH : ContinuousOn H (sideTriangle t₀ δ)) {p : ℝ × ℝ} (hp : p ∈ sideTriangle t₀ δ) :
    partialV (sideTriangle t₀ δ) (sideD H) p =
      (1 / 2) * ∫ σ in (0 : ℝ)..p.1, (H (σ, p.2 + p.1 - σ) - H (σ, p.2 - p.1 + σ)) :=
  (partials_sideD hδ hH hp).2

/-- Graph node GT-CT-D1 ( clause `k ≥ 0`):
for `H ∈ C⁰(Δ_J)` with `|H| ≤ M` on `Δ_J` (e.g. `M = ‖H‖_{C⁰(Δ_J)}`) and `(ρ,t) ∈ Δ_J`,
`|∂_ρD[H](ρ,t)| ≤ ρM` and `|∂_tD[H](ρ,t)| ≤ ρM` (within-`Δ_J` partials). -/
theorem gtCtD1_k0_firstOrderBound (t₀ : ℝ) {δ M : ℝ} (hδ : 0 < δ) {H : ℝ × ℝ → ℝ}
    (hH : ContinuousOn H (sideTriangle t₀ δ)) (hM : ∀ q ∈ sideTriangle t₀ δ, |H q| ≤ M)
    {p : ℝ × ℝ} (hp : p ∈ sideTriangle t₀ δ) :
    |partialU (sideTriangle t₀ δ) (sideD H) p| ≤ p.1 * M ∧
    |partialV (sideTriangle t₀ δ) (sideD H) p| ≤ p.1 * M := by
  have hρ : 0 ≤ p.1 := hp.1
  have key : ∀ s : ℝ, |s| ≤ 1 →
      |(1 / 2) * ∫ σ in (0 : ℝ)..p.1, (H (σ, p.2 + p.1 - σ) + s * H (σ, p.2 - p.1 + σ))| ≤
        p.1 * M := by
    intro s hs
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := p.1)
      (C := 2 * M) (f := fun σ => H (σ, p.2 + p.1 - σ) + s * H (σ, p.2 - p.1 + σ))
      fun σ hσ => by
        have hm := lines_mem hp (uIoc_subset_uIcc hσ)
        have h1 := hM _ hm.1
        have h2 := hM _ hm.2
        rw [Real.norm_eq_abs]
        calc |H (σ, p.2 + p.1 - σ) + s * H (σ, p.2 - p.1 + σ)|
            ≤ |H (σ, p.2 + p.1 - σ)| + |s| * |H (σ, p.2 - p.1 + σ)| := by
              rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ M + 1 * M := by gcongr
          _ = 2 * M := by ring
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hρ] at hb
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith [hb]
  refine ⟨?_, ?_⟩
  · rw [gtCtD1_k0_partialU t₀ hδ hH hp]
    simpa using key 1 (by norm_num)
  · rw [gtCtD1_k0_partialV t₀ hδ hH hp]
    have := key (-1) (by norm_num)
    simpa [sub_eq_add_neg] using this

/-- Graph node GT-CT-D1 (clauses `k ≥ 0`),
bundled: let `Δ_J = sideTriangle t₀ δ` (`0 < δ`) and `H ∈ C⁰(Δ_J)`. Then
(a) `D[H] ∈ C¹(Δ_J)`;
(b) `∂_ρD = ½∫₀^ρ [H(σ,t+ρ−σ) + H(σ,t−ρ+σ)] dσ` and `∂_tD = ½∫₀^ρ [H(σ,t+ρ−σ) − H(σ,t−ρ+σ)] dσ`
  on `Δ_J`;
(c) `D = ∂_ρD = 0` at every `(0,t) ∈ Δ_J`;
(d) for every bound `|H| ≤ M` on `Δ_J` (e.g. `M = ‖H‖`): `|D| ≤ ½ρ²M`, `|∂_ρD| ≤ ρM`,
  `|∂_tD| ≤ ρM` on `Δ_J`.
All derivatives are taken within `Δ_J`. -/
theorem gtCtD1_k0 (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) {H : ℝ × ℝ → ℝ}
    (hH : ContinuousOn H (sideTriangle t₀ δ)) :
    ContDiffOn ℝ 1 (sideD H) (sideTriangle t₀ δ) ∧
    (∀ p ∈ sideTriangle t₀ δ,
      partialU (sideTriangle t₀ δ) (sideD H) p =
        (1 / 2) * ∫ σ in (0 : ℝ)..p.1, (H (σ, p.2 + p.1 - σ) + H (σ, p.2 - p.1 + σ)) ∧
      partialV (sideTriangle t₀ δ) (sideD H) p =
        (1 / 2) * ∫ σ in (0 : ℝ)..p.1, (H (σ, p.2 + p.1 - σ) - H (σ, p.2 - p.1 + σ))) ∧
    (∀ t : ℝ, ((0 : ℝ), t) ∈ sideTriangle t₀ δ →
      sideD H (0, t) = 0 ∧ partialU (sideTriangle t₀ δ) (sideD H) (0, t) = 0) ∧
    (∀ M : ℝ, (∀ q ∈ sideTriangle t₀ δ, |H q| ≤ M) → ∀ p ∈ sideTriangle t₀ δ,
      |sideD H p| ≤ (1 / 2) * p.1 ^ 2 * M ∧
      |partialU (sideTriangle t₀ δ) (sideD H) p| ≤ p.1 * M ∧
      |partialV (sideTriangle t₀ δ) (sideD H) p| ≤ p.1 * M) := by
  refine ⟨gtCtD1_k0_contDiffOn t₀ hδ hH, fun p hp => partials_sideD hδ hH hp,
    fun t ht => ⟨by simp [sideD], ?_⟩, fun M hM p hp => ⟨gtCtD1_order0 hM hp,
      gtCtD1_k0_firstOrderBound t₀ hδ hH hM hp⟩⟩
  rw [gtCtD1_k0_partialU t₀ hδ hH ht]
  simp

end D1K0
end CriticalCollapse
