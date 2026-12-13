module

public import CriticalCollapse.Proofs.Ode4.BN08RadiusJets

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter
open scoped Topology

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4). For the solution on the
open sides, the within-domain Ray v identities yield joint traces for
the second, third and fourth outgoing radius derivatives. The limits
of the first radius derivative and of the scalar and lapse jets fix
these values even when the reference point is outside the side domain. -/
theorem seamC3S1_radiusTraces {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} {r₀ r₁ φ₁ φ₂ φ₃ L₁ L₂ L₃ : ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hr₀ : Tendsto r (𝓝[D] p) (𝓝 r₀))
    (hr₁ : Tendsto (partialV D r) (𝓝[D] p) (𝓝 r₁))
    (hφ₁ : Tendsto (partialV D φ) (𝓝[D] p) (𝓝 φ₁))
    (hφ₂ : Tendsto (partialV D (partialV D φ)) (𝓝[D] p) (𝓝 φ₂))
    (hφ₃ : Tendsto (partialV D (partialV D (partialV D φ))) (𝓝[D] p) (𝓝 φ₃))
    (hL₁ : Tendsto (partialV D (fun q => Real.log (Ω q))) (𝓝[D] p) (𝓝 L₁))
    (hL₂ : Tendsto (partialV D (partialV D (fun q => Real.log (Ω q))))
      (𝓝[D] p) (𝓝 L₂))
    (hL₃ : Tendsto (partialV D (partialV D (partialV D (fun q => Real.log (Ω q)))))
      (𝓝[D] p) (𝓝 L₃)) :
    let V := partialV D
    let r₂ := L₁ * r₁ - r₀ * φ₁ ^ 2
    let r₃ := L₂ * r₁ + L₁ * r₂ - r₁ * φ₁ ^ 2 - 2 * r₀ * φ₁ * φ₂
    let r₄ := L₃ * r₁ + 2 * L₂ * r₂ + L₁ * r₃ -
      r₂ * φ₁ ^ 2 - 4 * r₁ * φ₁ * φ₂ - 2 * r₀ * φ₂ ^ 2 - 2 * r₀ * φ₁ * φ₃
    Tendsto (V (V r)) (𝓝[D] p) (𝓝 r₂) ∧
    Tendsto (V (V (V r))) (𝓝[D] p) (𝓝 r₃) ∧
    Tendsto (V (V (V (V r)))) (𝓝[D] p) (𝓝 r₄) := by
  have hRay : ∀ᶠ q in 𝓝[D] p, q ∈ D := self_mem_nhdsWithin
  have hr₂ := ((hL₁.mul hr₁).sub (hr₀.mul (hφ₁.pow 2))).congr'
    (hRay.mono (fun _ hq => (Ode4.bn08_radius_recursion hsol (by norm_num) hq).1.symm))
  have hr₃ := (((hL₂.mul hr₁).add (hL₁.mul hr₂)).sub (hr₁.mul (hφ₁.pow 2))).sub
    (((tendsto_const_nhds (x := (2 : ℝ))).mul hr₀).mul hφ₁ |>.mul hφ₂)
  have hr₃ := hr₃.congr'
    (hRay.mono (fun _ hq => (Ode4.bn08_radius_recursion hsol (by norm_num) hq).2.1.symm))
  have h₂ : Tendsto (fun _ : ℝ × ℝ => (2 : ℝ)) (𝓝[D] p) (𝓝 2) := tendsto_const_nhds
  have h₄ : Tendsto (fun _ : ℝ × ℝ => (4 : ℝ)) (𝓝[D] p) (𝓝 4) := tendsto_const_nhds
  have hr₄ := ((((((hL₃.mul hr₁).add ((h₂.mul hL₂).mul hr₂)).add (hL₁.mul hr₃)).sub
    (hr₂.mul (hφ₁.pow 2))).sub (((h₄.mul hr₁).mul hφ₁).mul hφ₂)).sub
    ((h₂.mul hr₀).mul (hφ₂.pow 2))).sub (((h₂.mul hr₀).mul hφ₁).mul hφ₃)
  refine ⟨hr₂, hr₃, hr₄.congr' ?_⟩
  exact hRay.mono (fun _ hq => (Ode4.bn08_radius_recursion hsol (by norm_num) hq).2.2.symm)

end CriticalCollapse.NonColl
