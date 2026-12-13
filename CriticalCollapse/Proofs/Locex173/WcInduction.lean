module

public import CriticalCollapse.Proofs.Locex173.WcBound

/-!
Induction on `k` in clause (W-c) of LOCEX-W
(proof L.315).
-/

@[expose] public section

namespace CriticalCollapse.Locex173

open Set Finset MeasureTheory Loc4 CriticalCollapse.LocexLean CriticalCollapse.Locex161

/-- Graph node LOCEX-W, clause (W-c), induction on `k` (proof L.315):
under the (W-c) hypotheses at the top order `K` (so `r, φ ∈ C^{K+2}(T)`), with `A` bounding
`r_t²/(r r_ρ)` on `T ∖ Γ` and `A_K` bounding `|∂_t^a(R_t/R)| + |∂_t^a(R_ρ/R)|` on `T` for
`1 ≤ a ≤ K`, and `0 ≤ ρ' ≤ (v-u)/2`: there are numbers `B_0, …, B_K`, given recursively from
the data norms `∫_u^v (F^{(j+1)})²` and the constants `A`, `A_K`, `ρ'` by
`B_j = e^{(A+1)ρ'} (∫_u^v (F^{(j+1)})² + 2j·4^j·A_K²·ρ'·Σ_{i<j} B_i)`,
such that `E[ψ_j](ρ) ≤ B_j` for all `j ≤ K` and `0 ≤ ρ ≤ ρ'`. -/
theorem locexW_commutedInduction {u v : ℝ} (huv : u < v) (K : ℕ)
    {r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hr : ContDiffOn ℝ (K + 2 : ℕ) r (energyTrapezoid u v))
    (hφ : ContDiffOn ℝ (K + 2 : ℕ) φ (energyTrapezoid u v))
    (hrpos : ∀ p ∈ energyTrapezoid u v, 0 < p.1 → 0 < r p)
    (hrρpos : ∀ p ∈ energyTrapezoid u v, 0 < p.1 → 0 < partialU (energyTrapezoid u v) r p)
    (hwave : ∀ p ∈ energyTrapezoid u v, 0 < p.1 →
      partialU (energyTrapezoid u v) (partialU (energyTrapezoid u v) φ) p
          - partialV (energyTrapezoid u v) (partialV (energyTrapezoid u v) φ) p
          + (partialU (energyTrapezoid u v) r p / r p) * partialU (energyTrapezoid u v) φ p
        = (partialV (energyTrapezoid u v) r p / r p) * partialV (energyTrapezoid u v) φ p)
    (hr0 : ∀ t ∈ Icc u v, r (0, t) = 0)
    (hr1 : ∀ t ∈ Icc u v, partialU (energyTrapezoid u v) r (0, t) = 1)
    (hφ0 : ∀ t ∈ Icc u v, φ (0, t) = F t)
    (hφ1 : ∀ t ∈ Icc u v, partialU (energyTrapezoid u v) φ (0, t) = 0)
    {A : ℝ} (hA : ∀ p ∈ energyTrapezoid u v, 0 < p.1 →
      partialV (energyTrapezoid u v) r p ^ 2 / (r p * partialU (energyTrapezoid u v) r p) ≤ A)
    {Ak : ℝ} (hAk : ∀ a ∈ Finset.Icc 1 K, ∀ p ∈ energyTrapezoid u v,
      |(partialV (energyTrapezoid u v))^[a]
          (fun q => partialV (energyTrapezoid u v) (locexR u v r) q / locexR u v r q) p| +
        |(partialV (energyTrapezoid u v))^[a]
          (fun q => partialU (energyTrapezoid u v) (locexR u v r) q / locexR u v r q) p| ≤ Ak)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ (v - u) / 2) :
    ∃ B : ℕ → ℝ,
      (∀ j ≤ K, B j = Real.exp ((A + 1) * s) *
        ((∫ t in u..v, iteratedDerivWithin (j + 1) F (Icc u v) t ^ 2) +
          2 * j * 4 ^ j * Ak ^ 2 * s * ∑ i ∈ range j, B i)) ∧
      (∀ j ≤ K, ∀ ρ ∈ Icc 0 s,
        realSliceEnergy u v ((partialV (energyTrapezoid u v))^[j] φ) ρ ≤ B j) := by
  set e := Real.exp ((A + 1) * s) with he
  set D : ℕ → ℝ := fun j => ∫ t in u..v, iteratedDerivWithin (j + 1) F (Icc u v) t ^ 2 with hD
  set c : ℕ → ℝ := fun j => 2 * j * 4 ^ j * Ak ^ 2 * s with hc
  have hDnn : ∀ j, 0 ≤ D j := fun j =>
    intervalIntegral.integral_nonneg huv.le (fun _ _ => sq_nonneg _)
  have hcnn : ∀ j, 0 ≤ c j := fun j => by simp only [hc]; positivity
  have hent : 0 ≤ e := (Real.exp_pos _).le
  let S : ℕ → ℝ := fun j => Nat.rec 0 (fun i Si => Si + e * (D i + c i * Si)) j
  have hS0 : S 0 = 0 := rfl
  have hSsucc : ∀ j, S (j + 1) = S j + e * (D j + c j * S j) := fun j => rfl
  set B : ℕ → ℝ := fun j => e * (D j + c j * S j) with hB
  have hSsum : ∀ j, S j = ∑ i ∈ range j, B i := by
    intro j
    induction j with
    | zero => simp [hS0]
    | succ j ih => rw [hSsucc, sum_range_succ, ← ih]
  have hSnn : ∀ j, 0 ≤ S j := by
    intro j
    induction j with
    | zero => simp [hS0]
    | succ j ih =>
        rw [hSsucc]
        have := mul_nonneg hent (add_nonneg (hDnn j) (mul_nonneg (hcnn j) ih))
        linarith
  refine ⟨B, fun j _ => ?_, ?_⟩
  · change e * (D j + c j * S j) = e * (D j + c j * ∑ i ∈ range j, B i)
    rw [hSsum j]
  -- `A ≥ 0`
  have hp0 : ((v - u) / 4, (u + v) / 2) ∈ energyTrapezoid u v :=
    ⟨by linarith, by linarith, by linarith⟩
  have hA0 : 0 ≤ A := by
    have h1 := hA _ hp0 (by simp only; linarith)
    have h2 := hrpos _ hp0 (by simp only; linarith)
    have h3 := hrρpos _ hp0 (by simp only; linarith)
    exact le_trans (by positivity) h1
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hjK ρ hρ
    have hρs : ρ ≤ (v - u) / 2 := hρ.2.trans hs
    have hrj : ContDiffOn ℝ (j + 2 : ℕ) r (energyTrapezoid u v) :=
      hr.of_le (by exact_mod_cast (by omega : j + 2 ≤ K + 2))
    have hφj : ContDiffOn ℝ (j + 2 : ℕ) φ (energyTrapezoid u v) :=
      hφ.of_le (by exact_mod_cast (by omega : j + 2 ≤ K + 2))
    have hAkj : ∀ a ∈ Finset.Icc 1 j, ∀ p ∈ energyTrapezoid u v,
        |(partialV (energyTrapezoid u v))^[a]
            (fun q => partialV (energyTrapezoid u v) (locexR u v r) q / locexR u v r q) p| +
          |(partialV (energyTrapezoid u v))^[a]
            (fun q => partialU (energyTrapezoid u v) (locexR u v r) q / locexR u v r q) p|
          ≤ Ak := by
      intro a ha p hp
      exact hAk a (by simp only [Finset.mem_Icc] at ha ⊢; omega) p hp
    have hℰ : ∀ i < j, ∀ ρ' ∈ Icc 0 ρ,
        realSliceEnergy u v ((partialV (energyTrapezoid u v))^[i] φ) ρ' ≤ B i :=
      fun i hi ρ' hρ' => ih i hi (by omega) ρ' ⟨hρ'.1, hρ'.2.trans hρ.2⟩
    have hbound := locexW_commutedEnergyBound huv j hrj hφj hrpos hrρpos hwave hr0 hr1 hφ0
      hφ1 hA hAkj hρ.1 hρs hℰ
    refine hbound.trans ?_
    have hsumB : ∑ i ∈ range j, B i = S j := (hSsum j).symm
    rw [hsumB]
    have hexp : Real.exp ((A + 1) * ρ) ≤ e :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hρ.2 (by linarith))
    have hin : D j + 2 * j * 4 ^ j * Ak ^ 2 * ρ * S j ≤ D j + c j * S j := by
      have : 2 * (j : ℝ) * 4 ^ j * Ak ^ 2 * ρ ≤ c j := by
        simp only [hc]
        exact mul_le_mul_of_nonneg_left hρ.2 (by positivity)
      nlinarith [hSnn j]
    have hin0 : 0 ≤ D j + 2 * j * 4 ^ j * Ak ^ 2 * ρ * S j := by
      have := hρ.1
      have := hSnn j
      have := hDnn j
      positivity
    exact mul_le_mul hexp hin hin0 hent

end CriticalCollapse.Locex173
