module

public import CriticalCollapse.Proofs.Locex173.WcCommuted
public import CriticalCollapse.Proofs.Locex173.WcEnergyCore

/-!
The commuted energy inequality before the `G_k` bound in part 2 of LOCEX-W, clause (W-c).
-/

@[expose] public section

namespace CriticalCollapse.Locex173

open Set Finset Loc4 CriticalCollapse.LocexLean CriticalCollapse.Locex161

/-- Graph node LOCEX-W, clause (W-c), commuted energy inequality:
under the (W-c) hypotheses, for every `A` bounding `r_t²/(r r_ρ)` on `T ∖ Γ` (in particular for
`A = sup_{T∖Γ} r_t²/(r r_ρ)` when finite) and `0 ≤ ρ' ≤ (v-u)/2`,
`E[ψ_k](ρ') ≤ e^{(A+1)ρ'} (∫_u^v (F^{(k+1)})² + ∫∫_{T_{ρ'}} G_k²)`,
with `ψ_k = ∂_t^k φ`, `F^{(k+1)}` the within-`[u,v]` iterated derivative and `G_k` as in
`locexW_commutedEquation`. -/
theorem locexW_commutedEnergy {u v : ℝ} (huv : u < v) (k : ℕ)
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
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ (v - u) / 2) :
    realSliceEnergy u v ((partialV (energyTrapezoid u v))^[k] φ) s ≤
      Real.exp ((A + 1) * s) *
        ((∫ t in u..v, iteratedDerivWithin (k + 1) F (Icc u v) t ^ 2) +
          ∫ ρ in (0 : ℝ)..s, ∫ t in (u + ρ)..(v - ρ),
            (∑ a ∈ Icc 1 k, (k.choose a : ℝ) *
              ((partialV (energyTrapezoid u v))^[a]
                  (fun q => partialV (energyTrapezoid u v) (locexR u v r) q / locexR u v r q)
                  (ρ, t)
                * partialV (energyTrapezoid u v)
                    ((partialV (energyTrapezoid u v))^[k - a] φ) (ρ, t)
               - (partialV (energyTrapezoid u v))^[a]
                  (fun q => partialU (energyTrapezoid u v) (locexR u v r) q / locexR u v r q)
                  (ρ, t)
                * partialU (energyTrapezoid u v)
                    ((partialV (energyTrapezoid u v))^[k - a] φ) (ρ, t))) ^ 2) := by
  obtain ⟨heq, hGc, hdata, hψρ0⟩ :=
    locexW_commutedEquation huv k hr hφ hrpos hrρpos hwave hr0 hr1 hφ0 hφ1
  set T := energyTrapezoid u v with hTdef
  have hs' : UniqueDiffOn ℝ T := trapezoid_uniqueDiffOn huv
  set ψ := (partialV T)^[k] φ with hψdef
  set G : ℝ × ℝ → ℝ := fun p => ∑ a ∈ Icc 1 k, (k.choose a : ℝ) *
      ((partialV T)^[a] (fun q => partialV T (locexR u v r) q / locexR u v r q) p
          * partialV T ((partialV T)^[k - a] φ) p
        - (partialV T)^[a] (fun q => partialU T (locexR u v r) q / locexR u v r q) p
          * partialU T ((partialV T)^[k - a] φ) p) with hGdef
  have hψ2 : ContDiffOn ℝ 2 ψ T := by
    have := contDiffOn_iterate_partialV hs' k 2 (g := φ) (by
      rw [show 2 + k = k + 2 by omega]; exact hφ)
    exact_mod_cast this
  have hU : ∀ {n : ℕ} {g : ℝ × ℝ → ℝ}, ContDiffOn ℝ (n + 1 : ℕ) g T →
      ContDiffOn ℝ n (partialU T g) T := by
    intro n g hg; rw [Loc4b.partialU_eq_dirD]; exact contDiffOn_dirD hs' hg
  have hV : ∀ {n : ℕ} {g : ℝ × ℝ → ℝ}, ContDiffOn ℝ (n + 1 : ℕ) g T →
      ContDiffOn ℝ n (partialV T g) T := by
    intro n g hg; rw [Loc4b.partialV_eq_dirD]; exact contDiffOn_dirD hs' hg
  have hψU1 : ContDiffOn ℝ (1 : ℕ) (partialU T ψ) T := hU hψ2
  have hψV1 : ContDiffOn ℝ (1 : ℕ) (partialV T ψ) T := hV hψ2
  have hψUc : ContinuousOn (partialU T ψ) T := hψU1.continuousOn
  have hψVc : ContinuousOn (partialV T ψ) T := hψV1.continuousOn
  set H : ℝ × ℝ → ℝ := fun q => partialU T (partialU T ψ) q - partialV T (partialV T ψ) q
    with hHdef
  have hHc : ContinuousOn H T := (hU hψU1).continuousOn.sub (hV hψV1).continuousOn
  have hGc' : ContinuousOn G T := hGc
  -- `A ≥ 0`
  have hp0 : ((v - u) / 4, (u + v) / 2) ∈ T := ⟨by linarith, by linarith, by linarith⟩
  have hA0 : 0 ≤ A := by
    have h1 := hA _ hp0 (by simp only; linarith)
    have h2 := hrpos _ hp0 (by simp only; linarith)
    have h3 := hrρpos _ hp0 (by simp only; linarith)
    exact le_trans (by positivity) h1
  -- pointwise multiplier bound off the centre
  have hoff : ∀ q ∈ {q | q ∈ T ∧ 0 < q.1},
      2 * (partialU T ψ q * H q) ≤
        (A + 1) * energyDensity T ψ q + G q ^ 2 := by
    rintro q ⟨hq, hρ⟩
    have he := heq q hq hρ
    have hrq := hrpos q hq hρ
    have hrρq := hrρpos q hq hρ
    have habs := locexE_absorption (rt := partialV T r q) (φρ := partialU T ψ q)
      (φt := partialV T ψ q) hrq hrρq
    have hAq : partialV T r q ^ 2 / (r q * partialU T r q) * partialV T ψ q ^ 2 ≤
        A * partialV T ψ q ^ 2 := mul_le_mul_of_nonneg_right (hA q hq hρ) (sq_nonneg _)
    have hX : 0 ≤ partialU T r q / r q * partialU T ψ q ^ 2 := by positivity
    have hHq : H q = -(partialU T r q / r q) * partialU T ψ q
        + (partialV T r q / r q) * partialV T ψ q + G q := by
      simp only [hHdef]; linarith
    rw [hHq]
    unfold energyDensity
    nlinarith [sq_nonneg (partialU T ψ q - G q), mul_nonneg hA0 (sq_nonneg (partialU T ψ q))]
  have hpt : ∀ q ∈ T, 2 * (partialU T ψ q * H q) ≤
      (A + 1) * energyDensity T ψ q + G q ^ 2 := by
    intro q hq
    have hcl := trapezoid_subset_closure_offCentre huv hq
    have hsub : {q | q ∈ T ∧ 0 < q.1} ⊆ T := fun q hq => hq.1
    have hPc : ContinuousOn (energyDensity T ψ) T := (hψUc.pow 2).add (hψVc.pow 2)
    refine ContinuousWithinAt.closure_le hcl ?_ ?_ hoff
    · exact ((continuousOn_const.mul (hψUc.mul hHc)) q hq).mono hsub
    · exact (((continuousOn_const.mul hPc).add (hGc'.pow 2)) q hq).mono hsub
  have hest := energy_of_pointwise huv hψ2 hHc (hGc'.pow 2) (fun q _ => sq_nonneg _)
    (by linarith) (fun q _ => rfl) hpt hs0 hs
  -- the initial energy is the datum integral
  have hm : ∀ t ∈ Icc u v, ((0 : ℝ), t) ∈ T :=
    fun t ht => ⟨le_rfl, by simpa using ht.1, by simpa using ht.2⟩
  have hI : UniqueDiffOn ℝ (Icc u v) := uniqueDiffOn_Icc huv
  have hψt : ∀ t ∈ Icc u v, partialV T ψ (0, t) = iteratedDerivWithin (k + 1) F (Icc u v) t := by
    intro t ht
    rw [← locexJet_trace_derivWithin hI hm (hψ2.differentiableOn (by norm_num)) ht,
      iteratedDerivWithin_succ]
    exact derivWithin_congr (fun s hs' => hdata s hs') (hdata t ht)
  have hE0 : realSliceEnergy u v ψ 0 = ∫ t in u..v, iteratedDerivWithin (k + 1) F (Icc u v) t ^ 2 := by
    unfold realSliceEnergy
    simp only [add_zero, sub_zero]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le huv.le] at ht
    simp only [energyDensity]
    rw [hψρ0 t ht, hψt t ht]
    ring
  rw [hE0] at hest
  exact hest

end CriticalCollapse.Locex173
