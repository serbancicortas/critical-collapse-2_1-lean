module

public import CriticalCollapse.Proofs.Flat.GTCTAB2
public import CriticalCollapse.Proofs.Abel.MarchaudHolder

/-!
# GT-CT-AB2, step 3: the exact formula `F″ = 𝔐[f″]` away from the vertex

Source: L.421–432 (steps 1–3 of the proof of GT-CT-AB2).
For `f ∈ 𝒴_α([0,ℓ])`, `ℓ ≤ 1`, and `F := 𝔄⁻¹f`, the derivative `F′` (within `[0,ℓ]`) is
differentiable within `[0,ℓ]` at every `τ ∈ (0,ℓ]`, with derivative `𝔐[f″](τ)`.
-/

@[expose] public section

namespace CriticalCollapse.Flat

open Real Set MeasureTheory intervalIntegral Filter Topology YClass CriticalCollapse.Abel
  CriticalCollapse.Abel2

/-- Graph node GT-CT-AB2, step 3: for `α ∈ (1/2,1)`,
`f ∈ 𝒴_α([0,ℓ])`, `0 < ℓ ≤ 1` and `F := 𝔄⁻¹f`, at every `τ ∈ (0,ℓ]` the derivative `F′`
(within `[0,ℓ]`) has derivative `𝔐[f″](τ)` within `[0,ℓ]`. Moreover, with `h(σ) := σ f″(σ)`,
`𝔐[f″](τ) = ½τ^{−3/2} I[h](τ) + τ^{−1/2}(I[h])′(τ)` (Marchaud form, used for continuity). -/
theorem gtCtAb2_secondDerivative_pos {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hℓ : 0 < ℓ)
    (hℓ1 : ℓ ≤ 1) {f : ℝ → ℝ} (hf : MemY α ℓ f) :
    ∀ τ ∈ Ioc 0 ℓ, HasDerivWithinAt (derivWithin (abelInverse ℓ f) (Icc 0 ℓ))
      (gtCtAb2M (iteratedDerivWithin 2 f (Icc 0 ℓ)) τ) (Icc 0 ℓ) τ ∧
      gtCtAb2M (iteratedDerivWithin 2 f (Icc 0 ℓ)) τ =
        (1 / 2) * τ ^ (-(3 / 2 : ℝ)) *
          abelI (fun σ => σ * iteratedDerivWithin 2 f (Icc 0 ℓ) σ) τ +
        τ ^ (-(1 / 2 : ℝ)) *
          marchaudRHS (fun σ => σ * iteratedDerivWithin 2 f (Icc 0 ℓ) σ) τ := by
  intro τ hτ
  have hτ0 : 0 < τ := hτ.1
  have hτI : τ ∈ Icc 0 ℓ := ⟨hτ0.le, hτ.2⟩
  have hU : UniqueDiffOn ℝ (Icc 0 ℓ) := uniqueDiffOn_Icc hℓ
  set g := derivWithin f (Icc 0 ℓ) with hgdef
  set q := iteratedDerivWithin 2 f (Icc 0 ℓ) with hqdef
  have h1 : iteratedDerivWithin 1 f (Icc 0 ℓ) = g := iteratedDerivWithin_one
  have hq2 : derivWithin g (Icc 0 ℓ) = q := by
    funext x; rw [hqdef, iteratedDerivWithin_succ, h1]
  set k : ℝ → ℝ := fun x => (1 - x) ^ (-(1 / 2 : ℝ)) with hk
  set G1 : ℝ → ℝ := fun σ => ∫ x in (0 : ℝ)..1, g (σ * x) * k x with hG1def
  set G2 : ℝ → ℝ := fun σ => ∫ x in (0 : ℝ)..1, x * q (σ * x) * k x with hG2def
  -- Step 1: `F′ = G1 + τ G2` on `[0,ℓ]` (GT-CT-AB2#sup-bounds)
  obtain ⟨hder, -, -⟩ := (gtCtAb2_supBounds hℓ hℓ1 f).2 hf.1
  have hFd : ∀ σ ∈ Icc 0 ℓ, derivWithin (abelInverse ℓ f) (Icc 0 ℓ) σ = G1 σ + σ * G2 σ := by
    intro σ hσ
    have := (hder σ hσ).derivWithin (hU σ hσ)
    rw [this, hq2]
  -- derivative of `G1`
  have hg1 : ContDiffOn ℝ 1 g (Icc 0 ℓ) := hf.1.derivWithin hU (by norm_num)
  have hgd : ∀ y ∈ Icc 0 ℓ, HasDerivWithinAt g (q y) (Icc 0 ℓ) y := fun y hy => by
    rw [← hq2]; exact ((hg1.differentiableOn (by norm_num)) y hy).hasDerivWithinAt
  have hqc : ContinuousOn q (Icc 0 ℓ) := by
    rw [← hq2]; exact hg1.continuousOn_derivWithin hU le_rfl
  set he : ℝ → ℝ := fun y => q (projIcc 0 ℓ hℓ.le y) with hhe
  have hec : Continuous he :=
    hqc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun y => (projIcc 0 ℓ hℓ.le y).2)
  have hD : ∀ y, HasDerivAt (c1Extend ℓ g q) (he y) y := hasDerivAt_c1Extend hℓ hgd
  have hmem : ∀ σ ∈ Icc 0 ℓ, ∀ x ∈ uIcc (0 : ℝ) 1, σ * x ∈ Icc 0 ℓ := by
    intro σ hσ x hx
    rw [uIcc_of_le zero_le_one] at hx
    exact ⟨mul_nonneg hσ.1 hx.1, by nlinarith [hσ.1, hσ.2, hx.1, hx.2]⟩
  have hG1d : HasDerivWithinAt G1 (G2 τ) (Icc 0 ℓ) τ := by
    have h0 := hasDerivAt_kernelIntegral hD hec τ
    have e1 : ∀ σ ∈ Icc 0 ℓ,
        (∫ x in (0 : ℝ)..1, c1Extend ℓ g q (σ * x) * (1 - x) ^ (-(1 / 2 : ℝ))) = G1 σ :=
      fun σ hσ => intervalIntegral.integral_congr fun x hx => by
        simp only [c1Extend_eq (hmem σ hσ x hx), k]
    have e2 : (∫ x in (0 : ℝ)..1, x * he (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ))) = G2 τ :=
      intervalIntegral.integral_congr fun x hx => by
        simp only [hhe, projIcc_of_mem hℓ.le (hmem τ hτI x hx), k]
    rw [e2] at h0
    exact h0.hasDerivWithinAt.congr (fun y hy => (e1 y hy).symm) (e1 τ hτI).symm
  -- Step 2: `h(σ) = σ f″(σ)` is α-Hölder; Step 3: AB1 (Marchaud)
  set h : ℝ → ℝ := fun σ => σ * q σ with hhdef
  have hH : ∃ C, ∀ x ∈ Icc 0 ℓ, ∀ y ∈ Icc 0 ℓ, |h x - h y| ≤ C * |x - y| ^ α := by
    obtain ⟨C, -, hC⟩ := gtCtAb2_scaledSecondHolder hα hℓ1 hf
    exact ⟨C, hC⟩
  obtain ⟨-, -, hIder, hIint⟩ := gtCtAb1_marchaud hα.1 hH
  -- `σ G2(σ) = σ^{-1/2} I[h](σ)` for `σ > 0`
  have hpsi : ∀ σ, abelPsi h σ = σ * G2 σ := by
    intro σ
    simp only [abelPsi, hG2def, hhdef]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [k]; ring
  have hIform : ∀ σ, 0 < σ → abelI h σ = σ ^ (1 / 2 : ℝ) * (σ * G2 σ) := fun σ hσ => by
    rw [abelI_eq_psi h hσ, hpsi]
  have hPeq : ∀ σ ∈ Ioc 0 ℓ, σ * G2 σ = σ ^ (-(1 / 2 : ℝ)) * abelI h σ := by
    intro σ hσ
    rw [hIform σ hσ.1, ← mul_assoc, mul_comm (σ ^ (-(1 / 2 : ℝ))),
      rpow_half_mul_rpow_neg_half hσ.1, one_mul]
  -- derivative of `σ^{-1/2} I[h](σ)` within `(0,ℓ]`
  have hpow : HasDerivAt (fun σ : ℝ => σ ^ (-(1 / 2 : ℝ)))
      (-(1 / 2 : ℝ) * τ ^ (-(1 / 2 : ℝ) - 1)) τ :=
    Real.hasDerivAt_rpow_const (Or.inl hτ0.ne')
  have hP : HasDerivWithinAt (fun σ => σ ^ (-(1 / 2 : ℝ)) * abelI h σ)
      (-(1 / 2 : ℝ) * τ ^ (-(1 / 2 : ℝ) - 1) * abelI h τ +
        τ ^ (-(1 / 2 : ℝ)) * marchaudRHS h τ) (Ioc 0 ℓ) τ :=
    hpow.hasDerivWithinAt.mul (hIder τ hτ)
  have hsum : HasDerivWithinAt (derivWithin (abelInverse ℓ f) (Icc 0 ℓ))
      (G2 τ + (-(1 / 2 : ℝ) * τ ^ (-(1 / 2 : ℝ) - 1) * abelI h τ +
        τ ^ (-(1 / 2 : ℝ)) * marchaudRHS h τ)) (Ioc 0 ℓ) τ := by
    refine ((hG1d.mono Ioc_subset_Icc_self).add hP).congr (fun y hy => ?_) ?_
    · rw [hFd y (Ioc_subset_Icc_self hy), hPeq y hy]; rfl
    · rw [hFd τ hτI, hPeq τ hτ]; rfl
  have hnhds : Ioc 0 ℓ ∈ 𝓝[Icc 0 ℓ] τ :=
    mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, hτ0, fun y hy => ⟨hy.1, hy.2.2⟩⟩
  suffices hval : G2 τ + (-(1 / 2 : ℝ) * τ ^ (-(1 / 2 : ℝ) - 1) * abelI h τ +
      τ ^ (-(1 / 2 : ℝ)) * marchaudRHS h τ) = gtCtAb2M q τ by
    refine ⟨(hsum.mono_of_mem_nhdsWithin hnhds).congr_deriv hval, ?_⟩
    rw [← hval, hIform τ hτ0, show τ ^ (-(1 / 2 : ℝ) - 1) = τ ^ (-(3 / 2 : ℝ)) by norm_num]
    have hab : τ ^ (1 / 2 : ℝ) * τ ^ (-(1 / 2 : ℝ)) = 1 := rpow_half_mul_rpow_neg_half hτ0
    have hc : τ * τ ^ (-(3 / 2 : ℝ)) = τ ^ (-(1 / 2 : ℝ)) := by
      have := Real.rpow_add hτ0 1 (-(3 / 2 : ℝ))
      rw [Real.rpow_one] at this
      rw [← this]; norm_num
    linear_combination (-(G2 τ) * τ ^ (1 / 2 : ℝ)) * hc + (-(G2 τ)) * hab
  -- the value: substitution `σ = τx` in the Marchaud integral
  set K1 : ℝ := ∫ x in (0 : ℝ)..1, x * (q τ - q (τ * x)) * (1 - x) ^ (-(3 / 2 : ℝ)) with hK1
  set Φ : ℝ → ℝ := fun σ => (h τ - h σ) * (τ - σ) ^ (-(3 / 2 : ℝ)) with hΦ
  set Ψ : ℝ → ℝ := fun x => (q τ - x * q (τ * x)) * (1 - x) ^ (-(3 / 2 : ℝ)) with hΨ
  set a : ℝ := τ ^ (1 / 2 : ℝ)
  set b : ℝ := τ ^ (-(1 / 2 : ℝ))
  set c : ℝ := τ ^ (-(3 / 2 : ℝ))
  have hab : a * b = 1 := rpow_half_mul_rpow_neg_half hτ0
  have haa : a * a = τ := rpow_half_mul_self hτ0
  have hc : τ * c = b := by
    show τ * τ ^ (-(3 / 2 : ℝ)) = τ ^ (-(1 / 2 : ℝ))
    have := Real.rpow_add hτ0 1 (-(3 / 2 : ℝ))
    rw [Real.rpow_one] at this
    rw [← this]; norm_num
  have hΦΨ : ∀ x ∈ uIcc (0 : ℝ) 1, Φ (τ * x) = b * Ψ x := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    simp only [hΦ, hΨ, hhdef]
    rw [show τ - τ * x = τ * (1 - x) by ring, Real.mul_rpow hτ0.le (by linarith [hx.2])]
    rw [← hc]; ring
  have hsubst : (∫ σ in (0 : ℝ)..τ, Φ σ) = a * ∫ x in (0 : ℝ)..1, Ψ x := by
    have e := intervalIntegral.integral_comp_mul_left (f := Φ) (a := 0) (b := 1) hτ0.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at e
    rw [intervalIntegral.integral_congr hΦΨ, intervalIntegral.integral_const_mul] at e
    have hinv : τ * τ⁻¹ = 1 := mul_inv_cancel₀ hτ0.ne'
    calc (∫ σ in (0 : ℝ)..τ, Φ σ) = τ * (τ⁻¹ * ∫ σ in (0 : ℝ)..τ, Φ σ) := by
          rw [← mul_assoc, hinv, one_mul]
      _ = τ * (b * ∫ x in (0 : ℝ)..1, Ψ x) := by rw [e]
      _ = a * ∫ x in (0 : ℝ)..1, Ψ x := by
          have : τ * b = a := by
            calc τ * b = (a * a) * b := by rw [haa]
              _ = a * (a * b) := by ring
              _ = a := by rw [hab, mul_one]
          rw [← mul_assoc, this]
  -- integrability of `Ψ` from AB1, and the splitting `Ψ = x(q τ - q(τx))(1-x)^{-3/2} + q τ k`
  have hΨint : IntervalIntegrable Ψ volume 0 1 := by
    have hΦi := (hIint τ hτ).comp_mul_left (c := τ)
    simp only [zero_div, div_self hτ0.ne'] at hΦi
    have hΦi' : IntervalIntegrable (fun x => a * Φ (τ * x)) volume 0 1 := hΦi.const_mul a
    refine hΦi'.congr ?_
    intro x hx
    rw [uIoc_of_le zero_le_one] at hx
    show a * Φ (τ * x) = Ψ x
    rw [hΦΨ x (by rw [uIcc_of_le zero_le_one]; exact ⟨hx.1.le, hx.2⟩), ← mul_assoc, hab,
      one_mul]
  have hsplit : ∀ x ∈ uIcc (0 : ℝ) 1, Ψ x =
      x * (q τ - q (τ * x)) * (1 - x) ^ (-(3 / 2 : ℝ)) + q τ * k x := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    simp only [hΨ, k]
    rcases hx.2.lt_or_eq with hx1 | hx1
    · have hpos : 0 < 1 - x := by linarith
      have e : (1 - x) ^ (-(1 / 2 : ℝ)) = (1 - x) * (1 - x) ^ (-(3 / 2 : ℝ)) := by
        have := Real.rpow_add hpos 1 (-(3 / 2 : ℝ))
        rw [Real.rpow_one] at this
        rw [← this]; norm_num
      rw [e]; ring
    · subst hx1
      simp [Real.zero_rpow (show (-(3 / 2 : ℝ)) ≠ 0 by norm_num)]
  have hkint : IntervalIntegrable (fun x => q τ * k x) volume 0 1 :=
    intervalIntegrable_one_sub_rpow.const_mul (q τ)
  have hK1int : IntervalIntegrable
      (fun x => x * (q τ - q (τ * x)) * (1 - x) ^ (-(3 / 2 : ℝ))) volume 0 1 := by
    have := hΨint.sub hkint
    refine this.congr ?_
    intro x hx
    rw [uIoc_of_le zero_le_one] at hx
    show Ψ x - q τ * k x = x * (q τ - q (τ * x)) * (1 - x) ^ (-(3 / 2 : ℝ))
    rw [hsplit x (by rw [uIcc_of_le zero_le_one]; exact ⟨hx.1.le, hx.2⟩)]
    ring
  have hKsplit : (∫ x in (0 : ℝ)..1, Ψ x) = K1 + 2 * q τ := by
    rw [intervalIntegral.integral_congr hsplit, intervalIntegral.integral_add hK1int hkint,
      intervalIntegral.integral_const_mul, integral_kernel_eq_two]
    ring
  -- assemble
  have hIval : abelI h τ = a * (τ * G2 τ) := hIform τ hτ0
  have hexp : τ ^ (-(1 / 2 : ℝ) - 1) = c := by norm_num [c]
  have hM : marchaudRHS h τ = h τ * b + (1 / 2) * (a * (K1 + 2 * q τ)) := by
    simp only [marchaudRHS]
    rw [show (∫ σ in (0 : ℝ)..τ, (h τ - h σ) * (τ - σ) ^ (-(3 / 2 : ℝ))) =
      ∫ σ in (0 : ℝ)..τ, Φ σ from rfl, hsubst, hKsplit]
  have hgt : gtCtAb2M q τ = 2 * q τ + (1 / 2) * G2 τ + (1 / 2) * K1 := by
    simp only [gtCtAb2M, hτ0.ne', ite_false, hG2def, hK1, k]
  rw [hgt, hIval, hexp, hM]
  simp only [hhdef]
  linear_combination (-(1 / 2) * G2 τ * a) * hc + (-(1 / 2) * G2 τ) * hab +
    (-(q τ * b ^ 2)) * haa + (q τ * (a * b + 1)) * hab + (1 / 2 * K1) * hab + q τ * hab

end CriticalCollapse.Flat
