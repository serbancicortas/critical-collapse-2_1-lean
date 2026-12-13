module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring

@[expose] public section

namespace CriticalCollapse.NonColl

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, physical-chart forcing).
The scalar and lapse commuted sources obey the second- and third-order
chain polynomials. In the lapse sources the transformed metric carries
one additional Jacobian. These identities give the terms needed to
transport each corrected-chart majorant to the physical chart. -/
theorem seamC3S1_commutedForcingChangeOfChart
    (Λ j j₁ j₂ r p p₂ p₃ q q₂ q₃ ψ M M₁ N N₁ O O₁ O₂ : ℝ) :
    let G₁ := -(p * ψ) / (2 * Real.sqrt r)
    let G₂ := (-3*p*M - N*q - p₂*ψ) / (2 * Real.sqrt r)
    let G₃ := (-5*p*M₁ - 4*p₂*M - 2*N*q₂ - N₁*q - p₃*ψ) / (2 * Real.sqrt r)
    let L₁ := -(ψ*q) + Λ/2*O
    let L₂ := -(ψ*q₂ + M*q) + Λ/2*O₁
    let L₃ := -(ψ*q₃ + 2*M*q₂ + M₁*q) + Λ/2*O₂
    let P := j*p
    let P₂ := j^2*p₂ + j₁*p
    let P₃ := j^3*p₃ + 3*j*j₁*p₂ + j₂*p
    let Q := j*q
    let Q₂ := j^2*q₂ + j₁*q
    let Q₃ := j^3*q₃ + 3*j*j₁*q₂ + j₂*q
    let Mp := j*M
    let Mp₁ := j^2*M₁ + j₁*M
    let Np := j*N
    let Np₁ := j^2*N₁ + j₁*N
    let Op₁ := j^2*O₁ + j₁*O
    let Op₂ := j^3*O₂ + 3*j*j₁*O₁ + j₂*O
    (-3*P*Mp - Np*Q - P₂*ψ) / (2 * Real.sqrt r) = j^2*G₂ + j₁*G₁ ∧
    (-(ψ*Q₂ + Mp*Q) + Λ/2*Op₁) = j^2*L₂ + j₁*L₁ ∧
    (-5*P*Mp₁ - 4*P₂*Mp - 2*Np*Q₂ - Np₁*Q - P₃*ψ) /
      (2 * Real.sqrt r) = j^3*G₃ + 3*j*j₁*G₂ + j₂*G₁ ∧
    (-(ψ*Q₃ + 2*Mp*Q₂ + Mp₁*Q) + Λ/2*Op₂) = j^3*L₃ + 3*j*j₁*L₂ + j₂*L₁ := by
  dsimp only
  exact ⟨by ring, by ring, by ring, by ring⟩

end CriticalCollapse.NonColl
