module

public import CriticalCollapse.Proofs.LocexW168.RadiusCoefficients
public import CriticalCollapse.Proofs.LocexW168.TraceJets
public import CriticalCollapse.Proofs.LocexLean.Energy

/-!
Clause (W-b) of LOCEX-W (proof L.285-L.292) on the sideways trapezoid `T = T(u,v)`
of LOCEX-E/LOCEX-W, with the source regularized radius `R(ρ,t) = ∫₀¹ r_ρ(sρ,t) ds` written out directly.
-/

@[expose] public section

namespace CriticalCollapse.Locex173

open Set Loc4 Loc4b CriticalCollapse.LocexLean CriticalCollapse.GtCt14

/-- The sideways trapezoid `T(u,v)` of LOCEX-E is the closed triangle `Δ_J` with
`J = [u, v]` (`t₀ = u`, `δ = v - u`). -/
theorem energyTrapezoid_eq_deltaJ (u v : ℝ) : energyTrapezoid u v = deltaJ u (v - u) := by
  ext p
  simp only [energyTrapezoid, deltaJ, mem_ofPred_eq]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, by linarith, h1, by linarith⟩
  · rintro ⟨h0, -, h1, h2⟩
    exact ⟨h0, h1, by linarith⟩

theorem Icc_u_add_sub (u v : ℝ) : Icc u (u + (v - u)) = Icc u v := by
  rw [add_sub_cancel]

/-- Graph node LOCEX-W, clause (W-b) (proof L.285-L.292), finite
regularity: let `u < v`, `T = T(u,v)`, `k ∈ ℕ`, `r ∈ C^(k+2)(T)` with `r = 0` and `r_ρ = 1` on
`Γ ∩ T`, and `r > 0` on `T ∖ Γ` (the positivity hypothesis of LOCEX-W, supplied for
proposition-class solutions by LOCEX-POS). Then
* `∂_t^i r = 0` on `Γ` for `0 ≤ i ≤ k+2` and `∂_t^j ∂_ρ r = 0` on `Γ` for `1 ≤ j ≤ k+1`;
* `R := ∫₀¹ r_ρ(sρ,t) ds` is `C^(k+1)(T)`, `R = 1` on `Γ`, `∂_t^j R = 0` on `Γ` for
  `1 ≤ j ≤ k+1`, `r = ρR` and `R > 0` on `T`;
* on `T ∖ Γ`: `r_ρ/r = 1/ρ + R_ρ/R` and `r_t/r = R_t/R` (the singular part `1/ρ` is
  independent of `t`).
All derivatives are within-`T` partials (`partialU` = `∂_ρ`, `partialV` = `∂_t`). -/
theorem locexW_radiusFactorization {u v : ℝ} (huv : u < v) (k : ℕ) {r : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ (k + 2 : ℕ) r (energyTrapezoid u v))
    (hr0 : ∀ t ∈ Icc u v, r (0, t) = 0)
    (hr1 : ∀ t ∈ Icc u v, partialU (energyTrapezoid u v) r (0, t) = 1)
    (hrpos : ∀ p ∈ energyTrapezoid u v, 0 < p.1 → 0 < r p) :
    (∀ i ≤ k + 2, ∀ t ∈ Icc u v, (partialV (energyTrapezoid u v))^[i] r (0, t) = 0) ∧
    (∀ j, 1 ≤ j → j ≤ k + 1 → ∀ t ∈ Icc u v,
      (partialV (energyTrapezoid u v))^[j] (partialU (energyTrapezoid u v) r) (0, t) = 0) ∧
    ContDiffOn ℝ (k + 1 : ℕ)
      (fun p => ∫ s in (0 : ℝ)..1, partialU (energyTrapezoid u v) r (s * p.1, p.2))
      (energyTrapezoid u v) ∧
    (∀ t ∈ Icc u v,
      (fun p => ∫ s in (0 : ℝ)..1, partialU (energyTrapezoid u v) r (s * p.1, p.2)) (0, t)
        = 1) ∧
    (∀ j, 1 ≤ j → j ≤ k + 1 → ∀ t ∈ Icc u v,
      (partialV (energyTrapezoid u v))^[j]
        (fun p => ∫ s in (0 : ℝ)..1, partialU (energyTrapezoid u v) r (s * p.1, p.2))
        (0, t) = 0) ∧
    (∀ p ∈ energyTrapezoid u v,
      r p = p.1 * ∫ s in (0 : ℝ)..1, partialU (energyTrapezoid u v) r (s * p.1, p.2)) ∧
    (∀ p ∈ energyTrapezoid u v,
      0 < ∫ s in (0 : ℝ)..1, partialU (energyTrapezoid u v) r (s * p.1, p.2)) ∧
    (∀ p ∈ energyTrapezoid u v, 0 < p.1 →
      partialU (energyTrapezoid u v) r p / r p =
          1 / p.1 + partialU (energyTrapezoid u v)
            (fun q => ∫ s in (0 : ℝ)..1, partialU (energyTrapezoid u v) r (s * q.1, q.2)) p /
            (∫ s in (0 : ℝ)..1, partialU (energyTrapezoid u v) r (s * p.1, p.2)) ∧
        partialV (energyTrapezoid u v) r p / r p =
          partialV (energyTrapezoid u v)
            (fun q => ∫ s in (0 : ℝ)..1, partialU (energyTrapezoid u v) r (s * q.1, q.2)) p /
            (∫ s in (0 : ℝ)..1, partialU (energyTrapezoid u v) r (s * p.1, p.2))) := by
  have hT := energyTrapezoid_eq_deltaJ u v
  have hδ : 0 < v - u := by linarith
  have hRdef : (fun p => ∫ s in (0 : ℝ)..1, partialU (energyTrapezoid u v) r (s * p.1, p.2))
      = loc4R u (v - u) r := by
    funext p
    simp only [loc4R, hT]
  rw [hRdef]
  rw [hT] at hr hr1 hrpos ⊢
  rw [← Icc_u_add_sub u v] at hr0 hr1 ⊢
  obtain ⟨hreg, hcentre, hfactor⟩ := LocexW168.locexW_radiusFactorRegularity hδ k hr hr0 hr1
  obtain ⟨htr, htrU, htrR⟩ := LocexW168.locexW_radiusFiniteCentreTraces hδ k hr hr0 hr1
  have hRpos := LocexW168.locexW_regularizedRadiusPositive hcentre hfactor hrpos
  have hR1 : ContDiffOn ℝ 1 (loc4R u (v - u) r) (deltaJ u (v - u)) :=
    hreg.of_le (by exact_mod_cast (by omega : 1 ≤ k + 1))
  refine ⟨htr, htrU, hreg, hcentre, htrR, hfactor, hRpos, fun p hp hρ => ?_⟩
  exact LocexW168.locexW_radiusFactorCoefficients hδ hR1 hfactor hRpos hp hρ

end CriticalCollapse.Locex173
