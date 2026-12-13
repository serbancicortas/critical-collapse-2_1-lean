module

public import CriticalCollapse.Proofs.Locex173.WcEnergy
public import CriticalCollapse.Proofs.Locex173.WcGkBound

/-!
The displayed commuted energy bound in clause (W-c) of LOCEX-W
(proof L.303-L.315).
-/

@[expose] public section

namespace CriticalCollapse.Locex173

open Set Finset MeasureTheory Loc4 CriticalCollapse.LocexLean CriticalCollapse.Locex161

/-- Graph node LOCEX-W, clause (W-c), displayed bound (proof
L.303-L.315): under the (W-c) hypotheses, let `A` bound `r_t²/(r r_ρ)` on `T ∖ Γ`, let `A_k`
bound `|∂_t^a(R_t/R)| + |∂_t^a(R_ρ/R)|` on `T` for `1 ≤ a ≤ k`, and let `𝓔_j` bound
`E[ψ_j]` on `[0,ρ']` for `j < k` (the source's suprema are such bounds). Then
`E[ψ_k](ρ') ≤ e^{(A+1)ρ'} (∫_u^v (F^{(k+1)})² + 2k·4^k·A_k²·ρ'·Σ_{j<k} 𝓔_j)`. -/
theorem locexW_commutedEnergyBound {u v : ℝ} (huv : u < v) (k : ℕ)
    {r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hr : ContDiffOn ℝ (k + 2 : ℕ) r (energyTrapezoid u v))
    (hφ : ContDiffOn ℝ (k + 2 : ℕ) φ (energyTrapezoid u v))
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
    {Ak : ℝ} (hAk : ∀ a ∈ Finset.Icc 1 k, ∀ p ∈ energyTrapezoid u v,
      |(partialV (energyTrapezoid u v))^[a]
          (fun q => partialV (energyTrapezoid u v) (locexR u v r) q / locexR u v r q) p| +
        |(partialV (energyTrapezoid u v))^[a]
          (fun q => partialU (energyTrapezoid u v) (locexR u v r) q / locexR u v r q) p| ≤ Ak)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ (v - u) / 2)
    {ℰ : ℕ → ℝ} (hℰ : ∀ j < k, ∀ ρ ∈ Icc 0 s,
      realSliceEnergy u v ((partialV (energyTrapezoid u v))^[j] φ) ρ ≤ ℰ j) :
    realSliceEnergy u v ((partialV (energyTrapezoid u v))^[k] φ) s ≤
      Real.exp ((A + 1) * s) *
        ((∫ t in u..v, iteratedDerivWithin (k + 1) F (Icc u v) t ^ 2) +
          2 * k * 4 ^ k * Ak ^ 2 * s * ∑ j ∈ range k, ℰ j) := by
  have hest := locexW_commutedEnergy huv k hr hφ hrpos hrρpos hwave hr0 hr1 hφ0 hφ1 hA hs0 hs
  obtain ⟨-, hGc, -, -⟩ :=
    locexW_commutedEquation huv k hr hφ hrpos hrρpos hwave hr0 hr1 hφ0 hφ1
  refine hest.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (Real.exp_pos _).le)
  set T := energyTrapezoid u v with hTdef
  have hs' : UniqueDiffOn ℝ T := trapezoid_uniqueDiffOn huv
  set c : ℝ := 2 * k * 4 ^ k * Ak ^ 2 with hcdef
  have hc : 0 ≤ c := by positivity
  set G : ℝ × ℝ → ℝ := fun p => ∑ a ∈ Icc 1 k, (k.choose a : ℝ) *
      ((partialV T)^[a] (fun q => partialV T (locexR u v r) q / locexR u v r q) p
          * partialV T ((partialV T)^[k - a] φ) p
        - (partialV T)^[a] (fun q => partialU T (locexR u v r) q / locexR u v r q) p
          * partialU T ((partialV T)^[k - a] φ) p) with hGdef
  have hGc' : ContinuousOn G T := hGc
  -- regularity of the lower-order iterates
  have hψj : ∀ j < k, ContDiffOn ℝ (1 : ℕ) ((partialV T)^[j] φ) T := by
    intro j hj
    have := contDiffOn_iterate_partialV hs' j 1 (g := φ)
      (hφ.of_le (by exact_mod_cast (by omega : 1 + j ≤ k + 2)))
    exact this
  have hdensc : ∀ j < k, ContinuousOn (energyDensity T ((partialV T)^[j] φ)) T := by
    intro j hj
    have hU := (contDiffOn_dirD (e := (1, 0)) (n := 0) hs' (hψj j hj)).continuousOn
    have hV := (contDiffOn_dirD (e := (0, 1)) (n := 0) hs' (hψj j hj)).continuousOn
    exact (hU.pow 2).add (hV.pow 2)
  set Dsum : ℝ × ℝ → ℝ := fun q => ∑ j ∈ range k, energyDensity T ((partialV T)^[j] φ) q
    with hDdef
  have hDc : ContinuousOn Dsum T :=
    continuousOn_finsetSum _ fun j hj => hdensc j (mem_range.mp hj)
  -- pointwise `G_k² ≤ c Σ_{j<k} e_j`
  have hpt : ∀ q ∈ T, G q ^ 2 ≤ c * Dsum q := by
    intro q hq
    have h := gk_sq_bound k
      (fun a => (partialV T)^[a] (fun q => partialV T (locexR u v r) q / locexR u v r q) q)
      (fun a => partialV T ((partialV T)^[k - a] φ) q)
      (fun a => (partialV T)^[a] (fun q => partialU T (locexR u v r) q / locexR u v r q) q)
      (fun a => partialU T ((partialV T)^[k - a] φ) q) (fun a ha => hAk a ha q hq)
    have hre := sum_Icc_reflect k (fun j => energyDensity T ((partialV T)^[j] φ) q)
    have hsum : ∑ a ∈ Icc 1 k, (partialV T ((partialV T)^[k - a] φ) q ^ 2 +
        partialU T ((partialV T)^[k - a] φ) q ^ 2) = Dsum q := by
      show _ = ∑ j ∈ range k, energyDensity T ((partialV T)^[j] φ) q
      rw [← hre]
      refine sum_congr rfl fun a _ => ?_
      simp only [energyDensity]; ring
    rw [hsum] at h
    exact h
  have hmaps : MapsTo (trapezoidMap u v) (Icc (0 : ℝ) s ×ˢ Icc (0 : ℝ) 1) T := by
    intro q hq
    have hqp : q ∈ Icc ((0 : ℝ), (0 : ℝ)) (s, 1) := ⟨⟨hq.1.1, hq.2.1⟩, hq.1.2, hq.2.2⟩
    obtain ⟨h1, -, h3, h4⟩ := locexE_trapezoidMap_mem hs hqp
    exact ⟨h1, h3, h4⟩
  have hcD : ContinuousOn (fun q => c * Dsum q) T := continuousOn_const.mul hDc
  have h1 := locexE_cutoffBulk_mono (f := fun q => G q ^ 2) (g := fun q => c * Dsum q)
    hs0 hs hmaps (hGc'.pow 2) hcD hpt
  unfold cutoffBulk at h1
  refine h1.trans ?_
  -- integrate the slice energies
  have hEc : ∀ j < k, ContinuousOn (realSliceEnergy u v ((partialV T)^[j] φ)) (Icc 0 s) :=
    fun j hj => (locexE_slice_energy_continuous huv (hψj j hj)).mono
      (Icc_subset_Icc le_rfl hs)
  have hinner : ∀ ρ ∈ uIcc 0 s, (∫ t in (u + ρ)..(v - ρ), c * Dsum (ρ, t)) =
      c * ∑ j ∈ range k, realSliceEnergy u v ((partialV T)^[j] φ) ρ := by
    intro ρ hρ
    rw [uIcc_of_le hs0] at hρ
    rw [intervalIntegral.integral_const_mul]
    congr 1
    simp only [hDdef]
    rw [intervalIntegral.integral_finsetSum]
    · rfl
    · intro j hj
      have hle : u + ρ ≤ v - ρ := by linarith [hρ.2]
      exact ((hdensc j (mem_range.mp hj)).comp (by fun_prop)
        (fun t ht => ⟨hρ.1, ht.1, ht.2⟩)).intervalIntegrable_of_Icc hle
  rw [intervalIntegral.integral_congr hinner]
  have hLc : ContinuousOn (fun ρ => c * ∑ j ∈ range k,
      realSliceEnergy u v ((partialV T)^[j] φ) ρ) (Icc 0 s) :=
    continuousOn_const.mul (continuousOn_finsetSum _ fun j hj => hEc j (mem_range.mp hj))
  have hmono : (∫ ρ in (0 : ℝ)..s, c * ∑ j ∈ range k,
      realSliceEnergy u v ((partialV T)^[j] φ) ρ) ≤
      ∫ ρ in (0 : ℝ)..s, c * ∑ j ∈ range k, ℰ j := by
    apply intervalIntegral.integral_mono_on hs0 (hLc.intervalIntegrable_of_Icc hs0)
      intervalIntegrable_const
    intro ρ hρ
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum fun j hj => hℰ j (mem_range.mp hj) ρ hρ) hc
  refine hmono.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

end CriticalCollapse.Locex173
