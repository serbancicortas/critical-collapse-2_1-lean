module

public import CriticalCollapse.Proofs.Bnc293.RayJets

@[expose] public section

namespace CriticalCollapse.Bnc293

open Set Finset LocexLean

/-- Graph node BN-06: the first three
Raychaudhuri recursions determine the log-lapse jets from the radius/scalar
jets and the vertex normalization. This is the finite jet algebra only. -/
theorem bn06_ray_jets_agree {r₀ r₁ p₀ p₁ w₀ w₁ : ℕ → ℝ}
    (hr : ∀ k ≤ 4, r₁ k = r₀ k) (hp : ∀ k ≤ 3, p₁ k = p₀ k)
    (hslope : r₀ 1 = 1/2) (hw : w₁ 0 = w₀ 0)
    (hRay₀ : ∀ n ≤ 2,
      jetProduct (fun k => w₀ (k+1)) (fun k => r₀ (k+1)) n =
        r₀ (n+2) + jetProduct r₀
          (jetProduct (fun k => p₀ (k+1)) (fun k => p₀ (k+1))) n)
    (hRay₁ : ∀ n ≤ 2,
      jetProduct (fun k => w₁ (k+1)) (fun k => r₁ (k+1)) n =
        r₁ (n+2) + jetProduct r₁
          (jetProduct (fun k => p₁ (k+1)) (fun k => p₁ (k+1))) n) :
    ∀ k ≤ 3, w₁ k = w₀ k := by
  have r0 := hr 0 (by decide)
  have r1 := hr 1 (by decide)
  have r2 := hr 2 (by decide)
  have r3 := hr 3 (by decide)
  have r4 := hr 4 (by decide)
  have p1 := hp 1 (by decide)
  have p2 := hp 2 (by decide)
  have p3 := hp 3 (by decide)
  have hw1 : w₁ 1 = w₀ 1 := by
    have h0 := hRay₀ 0 (by decide)
    have h1 := hRay₁ 0 (by decide)
    norm_num [jetProduct, sum_range_succ, r0, r1, r2, p1, hslope] at h0 h1
    linarith
  have hw2 : w₁ 2 = w₀ 2 := by
    have h0 := hRay₀ 1 (by decide)
    have h1 := hRay₁ 1 (by decide)
    norm_num [jetProduct, sum_range_succ, r0, r1, r2, r3, p1, p2, hslope, hw1] at h0 h1
    linarith
  have hw3 : w₁ 3 = w₀ 3 := by
    have h0 := hRay₀ 2 (by decide)
    have h1 := hRay₁ 2 (by decide)
    norm_num [jetProduct, sum_range_succ, r0, r1, r2, r3, r4,
      p1, p2, p3, hslope, hw1, hw2] at h0 h1
    linarith
  intro k hk
  interval_cases k <;> assumption

/-- Graph node BN-06: actual C³ log-lapses
satisfying Raychaudhuri on the cone have identical jets through order three
when the scalar/radius data match through orders three/four. -/
theorem bn06_logLapse_agreement {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {ω₀ r₀ φ₀ ω₁ r₁ φ₁ : ℝ → ℝ}
    (hω₀ : ContDiffOn ℝ 3 ω₀ I) (hr₀ : ContDiffOn ℝ 4 r₀ I)
    (hφ₀ : ContDiffOn ℝ 3 φ₀ I)
    (hω₁ : ContDiffOn ℝ 3 ω₁ I) (hr₁ : ContDiffOn ℝ 4 r₁ I)
    (hφ₁ : ContDiffOn ℝ 3 φ₁ I)
    (hRay₀ : ∀ t ∈ I, derivWithin ω₀ I t * derivWithin r₀ I t =
      iteratedDerivWithin 2 r₀ I t + r₀ t * (derivWithin φ₀ I t * derivWithin φ₀ I t))
    (hRay₁ : ∀ t ∈ I, derivWithin ω₁ I t * derivWithin r₁ I t =
      iteratedDerivWithin 2 r₁ I t + r₁ t * (derivWithin φ₁ I t * derivWithin φ₁ I t))
    {t : ℝ} (ht : t ∈ I)
    (hr : ∀ k ≤ 4, iteratedDerivWithin k r₁ I t = iteratedDerivWithin k r₀ I t)
    (hp : ∀ k ≤ 3, iteratedDerivWithin k φ₁ I t = iteratedDerivWithin k φ₀ I t)
    (hslope : derivWithin r₀ I t = 1/2) (hw : ω₁ t = ω₀ t) :
    ∀ k ≤ 3, iteratedDerivWithin k ω₁ I t = iteratedDerivWithin k ω₀ I t := by
  apply bn06_ray_jets_agree hr hp (by simpa only [iteratedDerivWithin_one] using hslope) hw
  · intro n hn
    exact bn06_ray_jet_recursion hI n
      (hω₀.of_le (by exact_mod_cast (show n+1 ≤ 3 by omega)))
      (hr₀.of_le (by exact_mod_cast (show n+2 ≤ 4 by omega)))
      (hφ₀.of_le (by exact_mod_cast (show n+1 ≤ 3 by omega))) hRay₀ ht
  · intro n hn
    exact bn06_ray_jet_recursion hI n
      (hω₁.of_le (by exact_mod_cast (show n+1 ≤ 3 by omega)))
      (hr₁.of_le (by exact_mod_cast (show n+2 ≤ 4 by omega)))
      (hφ₁.of_le (by exact_mod_cast (show n+1 ≤ 3 by omega))) hRay₁ ht

end CriticalCollapse.Bnc293
