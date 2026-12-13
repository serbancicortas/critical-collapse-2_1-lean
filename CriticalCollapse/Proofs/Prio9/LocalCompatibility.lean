module

public import CriticalCollapse.Proofs.Prio9.TriangleCompatibility
public import CriticalCollapse.Proofs.Prio9.ReferenceGerm

@[expose] public section
namespace CriticalCollapse.Prio9
open Set CentreExt
open scoped ContDiff

/-- Graph node BN-06, local source calculation:
construct the smooth rescaled-centre reference and prove all four actual
cone-jet conclusions. The width depends only on the datum and the prescribed
cap and precedes the background and cone fields. Only the smooth source
background germ and prescribed cone equations are assumptions. Application
to the B0-BG background chart requires a separate argument. -/
theorem bn06_localCompatibility {Λ c q ε cap : ℝ}
    (hΛ : Λ < 0) (hc : c < 0) (hcap : 0 < cap)
    (hε : 0 < ε) (hε2 : ε < 2) (hq : q ≠ 0) :
    ∃ H : ℝ, 0 < H ∧ H ≤ cap ∧ c+H < 0 ∧
    ∀ (W₀ r₀ φ₀ : ℝ × ℝ → ℝ)
    (hs₀ : IsDoubleNullSolution 2 Λ (centreTriangle c (c+H)) W₀ r₀ φ₀)
    (hd₀ : HasCenterData (centreTriangle c (c+H)) (fun t => -q*Real.log (-t)) W₀ r₀ φ₀)
    (hr₀ : ContDiffOn ℝ ∞ r₀ (centreTriangle c (c+H)))
    (hW₀ : ContDiffOn ℝ ∞ W₀ (centreTriangle c (c+H)))
    (hφ₀ : ContDiffOn ℝ ∞ φ₀ (centreTriangle c (c+H)))
    {rC φC ωC : ℝ → ℝ}
    (hrC : EqOn rC (fun v => r₀ (c,v)) (Icc c (c+H)))
    (hφC : EqOn φC (fun v => (1-ε)*φ₀ (c,v)) (Icc c (c+H)))
    (hωC : ContDiffOn ℝ 3 ωC (Icc c (c+H))) (hωC0 : ωC c = 0)
    (hRayC : ∀ v ∈ Icc c (c+H),
      derivWithin ωC (Icc c (c+H)) v * derivWithin rC (Icc c (c+H)) v =
      iteratedDerivWithin 2 rC (Icc c (c+H)) v + rC v *
        (derivWithin φC (Icc c (c+H)) v * derivWithin φC (Icc c (c+H)) v)),
    ∃ W₁ r₁ φ₁ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (centreTriangle c (c+H)) W₁ r₁ φ₁ ∧
      HasCenterData (centreTriangle c (c+H))
        (fun t => (1-ε)*(-q*Real.log (-t))) W₁ r₁ φ₁ ∧
      ContDiffOn ℝ ∞ r₁ (centreTriangle c (c+H)) ∧
      ContDiffOn ℝ ∞ W₁ (centreTriangle c (c+H)) ∧
      ContDiffOn ℝ ∞ φ₁ (centreTriangle c (c+H)) ∧
    (∀ j ≤ 5, iteratedDerivWithin j φC (Icc c (c+H)) c =
      iteratedDerivWithin j (fun v => φ₁ (c,v)) (Icc c (c+H)) c) ∧
    (∀ j ≤ 4, iteratedDerivWithin j rC (Icc c (c+H)) c =
      iteratedDerivWithin j (fun v => r₁ (c,v)) (Icc c (c+H)) c) ∧
    (∀ j ≤ 3, iteratedDerivWithin j ωC (Icc c (c+H)) c =
      iteratedDerivWithin j (fun v => Real.log (W₁ (c,v))) (Icc c (c+H)) c) ∧
    (iteratedDerivWithin 5 rC (Icc c (c+H)) c -
        iteratedDerivWithin 5 (fun v => r₁ (c,v)) (Icc c (c+H)) c =
      (3*|Λ|/16)*ε*(2-ε)*q^2/c^2 ∧
      iteratedDerivWithin 5 rC (Icc c (c+H)) c ≠
        iteratedDerivWithin 5 (fun v => r₁ (c,v)) (Icc c (c+H)) c) := by
  obtain ⟨H,hH,hHcap,hHc,W₁,r₁,φ₁,hs₁,hd₁,hr₁,hW₁,hφ₁⟩ :=
    bn06_referenceGerm (q := q) (ε := ε) hΛ hc hcap
  refine ⟨H,hH,hHcap,hHc,?_⟩
  intro W₀ r₀ φ₀ hs₀ hd₀ hr₀ hW₀ hφ₀ rC φC ωC hrC hφC hωC hωC0 hRayC
  refine ⟨W₁,r₁,φ₁,hs₁,hd₁,hr₁,hW₁,hφ₁,?_⟩
  exact bn06_cornerCompatibility_of_smoothSolutions hH le_rfl le_rfl hc hΛ hε hε2 hq
    hs₀ hs₁ hd₀ hd₁ hr₀ hW₀ hφ₀ hr₁ hW₁ hφ₁ hrC hφC hωC hωC0 hRayC

end CriticalCollapse.Prio9
