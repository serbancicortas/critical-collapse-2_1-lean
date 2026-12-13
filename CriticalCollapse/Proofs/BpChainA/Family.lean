module

public import CriticalCollapse.Proofs.Bpx292.Family

@[expose] public section
namespace CriticalCollapse.BpChainA
open Set Filter Topology YClass Bpx292

/-- Graph node BP-FAM: the source family with
fixed exponent five is exactly the exterior-supported integral perturbation. -/
theorem bpFam (φ₀ : ℝ → ℝ) (vStar : ℝ) :
    (∀ x : ℝ, Chi.profile 5 (vStar / 2) x =
      if vStar / 2 ≤ x then
        (2 : ℝ)^5 * ∫ s in (vStar / 2)..x, (s - vStar / 2)^5 / Real.sqrt s
      else 0) ∧
    (∀ lam : ℝ, 0 ≤ lam → ∀ x : ℝ,
      phiLam φ₀ vStar lam x = φ₀ x + lam * Chi.profile 5 (vStar / 2) x) := by
  exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩

/-- Graph node BP-REG, source interface:
B0-DATA is supplied as its full source conclusion; BP-FAM is proved by the imported definition
. The bounds and derivative convergence use
ContDiffOn and within-domain derivatives throughout. -/
theorem bpReg_of_inputs {rIn vStar eps : ℝ}
    (hvStar : vStar ∈ Ioo 0 (2 * rIn)) (heps : 0 < eps) {φ₀ : ℝ → ℝ}
    (uIn Vflat V₀ c : ℝ) (φBackground rBackground : ℝ × ℝ → ℝ) (FInv : ℝ → ℝ)
    (B0_DATA : (∀ ρ ∈ Icc 0 rIn, φ₀ ρ = φBackground (uIn, FInv (2 * ρ))) ∧
      ContDiffOn ℝ 3 φ₀ (Icc 0 rIn) ∧
      (Vflat < V₀ → rIn ∈ Ioo 0 (rBackground (uIn, V₀))) ∧
      derivWithin φ₀ (Icc 0 rIn) 0 = c / |uIn|) :
    ((∀ lam ∈ Ico 0 eps, ContDiffOn ℝ 3 (phiLam φ₀ vStar lam) (Icc 0 rIn)) ∧
    (∀ lam ∈ Ico 0 eps, ckNorm 3 rIn (phiLam φ₀ vStar lam) ≤
      ckNorm 3 rIn φ₀ + eps * ckNorm 3 rIn (Chi.profile 5 (vStar / 2))) ∧
    (∀ lam ∈ Ico 0 eps, ∀ lam₀ ∈ Ico 0 eps,
      ckNorm 2 rIn (fun x => phiLam φ₀ vStar lam x - phiLam φ₀ vStar lam₀ x) ≤
        |lam - lam₀| * ckNorm 3 rIn (Chi.profile 5 (vStar / 2)))) ∧
    (∀ j ≤ 2, ∀ lam₀ ∈ Ico 0 eps,
      TendstoUniformlyOn (fun lam => iteratedDerivWithin j (phiLam φ₀ vStar lam) (Icc 0 rIn))
        (iteratedDerivWithin j (phiLam φ₀ vStar lam₀) (Icc 0 rIn))
        (𝓝[Ico 0 eps] lam₀) (Icc 0 rIn)) := by
  exact ⟨Bpx292.bpReg_of_inputs hvStar.1 hvStar.2 heps B0_DATA.2.1,
    fun j hj lam₀ _ => bpReg_continuity_of_inputs hvStar.1 hvStar.2 B0_DATA.2.1 hj lam₀⟩

end CriticalCollapse.BpChainA
