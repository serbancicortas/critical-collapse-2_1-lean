module

public import CriticalCollapse.Proofs.Prio9.NullJets

@[expose] public section
namespace CriticalCollapse.Prio9
open Set CentreExt LocexJet2 LocexLean Loc4 Loc4b Bnc293
open scoped ContDiff

/-- Graph node BN-06, local physical-solution calculation: all four corner conclusions for actual
smooth centre solutions and prescribed cone data. This helper derives
radial equations, domain geometry and the reference cone constraint from
the frozen carriers. Constructing the background requires a separate argument. -/
theorem bn06_cornerCompatibility_of_smoothSolutions
    {a b c H Λ ε q : ℝ} (hH : 0 < H) (hac : a ≤ c) (hcb : c+H ≤ b)
    (hc : c < 0) (hΛ : Λ < 0) (hε : 0 < ε) (hε2 : ε < 2) (hq : q ≠ 0)
    {r₀ W₀ φ₀ r₁ W₁ φ₁ : ℝ × ℝ → ℝ}
    (hs₀ : IsDoubleNullSolution 2 Λ (centreTriangle a b) W₀ r₀ φ₀)
    (hs₁ : IsDoubleNullSolution 2 Λ (centreTriangle a b) W₁ r₁ φ₁)
    (hd₀ : HasCenterData (centreTriangle a b) (fun t => -q*Real.log (-t)) W₀ r₀ φ₀)
    (hd₁ : HasCenterData (centreTriangle a b)
      (fun t => (1-ε)*(-q*Real.log (-t))) W₁ r₁ φ₁)
    (hr₀ : ContDiffOn ℝ ∞ r₀ (centreTriangle a b))
    (hW₀ : ContDiffOn ℝ ∞ W₀ (centreTriangle a b))
    (hφ₀ : ContDiffOn ℝ ∞ φ₀ (centreTriangle a b))
    (hr₁ : ContDiffOn ℝ ∞ r₁ (centreTriangle a b))
    (hW₁ : ContDiffOn ℝ ∞ W₁ (centreTriangle a b))
    (hφ₁ : ContDiffOn ℝ ∞ φ₁ (centreTriangle a b))
    {rC φC ωC : ℝ → ℝ}
    (hrC : EqOn rC (fun v => r₀ (c,v)) (Icc c (c+H)))
    (hφC : EqOn φC (fun v => (1-ε)*φ₀ (c,v)) (Icc c (c+H)))
    (hωC : ContDiffOn ℝ 3 ωC (Icc c (c+H))) (hωC0 : ωC c = 0)
    (hRayC : ∀ v ∈ Icc c (c+H),
      derivWithin ωC (Icc c (c+H)) v * derivWithin rC (Icc c (c+H)) v =
      iteratedDerivWithin 2 rC (Icc c (c+H)) v + rC v *
        (derivWithin φC (Icc c (c+H)) v * derivWithin φC (Icc c (c+H)) v)) :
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
  have hab : a < b := by linarith
  have hJ := uniqueDiffOn_Icc (show c < c+H by linarith)
  have hcI : c ∈ Icc a b := ⟨hac,by linarith⟩
  have hcJ : c ∈ Icc c (c+H) := ⟨le_rfl,by linarith⟩
  have nullmem : MapsTo (fun v : ℝ => (c,v)) (Icc c (c+H)) (centreTriangle a b) := by
    intro v hv
    exact ⟨hac,hv.1,hv.2.trans hcb⟩
  have invline (v : ℝ) : rhoTInv (outgoingPhysicalLine c v) = (c,v) := by
    ext <;> dsimp [rhoTInv,outgoingPhysicalLine] <;> ring
  have line (f : ℝ × ℝ → ℝ) :
      (fun v => pullbackRhoT f (outgoingPhysicalLine c v)) = (fun v => f (c,v)) := by
    funext v
    exact congrArg f (invline v)
  have mapline : MapsTo (outgoingPhysicalLine c) (Icc c (c+H))
      (rhoTDomain (centreTriangle a b)) := by
    intro v hv
    change rhoTInv (outgoingPhysicalLine c v) ∈ centreTriangle a b
    rw [invline]
    exact nullmem hv
  have hEq₀ := bn06_radial_equations hab hΛ hs₀ hd₀
  have hEq₁ := bn06_radial_equations hab hΛ hs₁ hd₁
  have hRay := bn06_cone_ray_unshifted hs₁ hJ nullmem
  have hRay' : ∀ v ∈ Icc c (c+H),
      derivWithin (fun s => Real.log (pullbackRhoT W₁ (outgoingPhysicalLine c s)))
          (Icc c (c+H)) v *
        derivWithin (fun s => pullbackRhoT r₁ (outgoingPhysicalLine c s)) (Icc c (c+H)) v =
      iteratedDerivWithin 2 (fun s => pullbackRhoT r₁ (outgoingPhysicalLine c s))
          (Icc c (c+H)) v +
        pullbackRhoT r₁ (outgoingPhysicalLine c v) *
          (derivWithin (fun s => pullbackRhoT φ₁ (outgoingPhysicalLine c s)) (Icc c (c+H)) v *
           derivWithin (fun s => pullbackRhoT φ₁ (outgoingPhysicalLine c s)) (Icc c (c+H)) v) := by
    simpa only [pullbackRhoT_apply,invline] using hRay
  have result := bn06_corner_compatibility_of_germs
    (bn06_jet_domain hab) (bn06_jet_domain hab) hJ hΛ hε hε2 hq hcI hcJ hc
    hEq₀ hEq₁
    (contDiffOn_pullbackRhoT hr₀) (contDiffOn_pullbackRhoT hW₀) (contDiffOn_pullbackRhoT hφ₀)
    (contDiffOn_pullbackRhoT hr₁) (contDiffOn_pullbackRhoT hW₁) (contDiffOn_pullbackRhoT hφ₁)
    mapline mapline
    (by simpa only [line] using hrC) (by simpa only [pullbackRhoT_apply,invline] using hφC)
    hωC hωC0 hRayC hRay'
  simpa only [pullbackRhoT_apply,invline] using result

end CriticalCollapse.Prio9
