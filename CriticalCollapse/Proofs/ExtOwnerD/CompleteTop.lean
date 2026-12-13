module

public import CriticalCollapse.Proofs.ExtOwnerD.GeneralExterior
public import CriticalCollapse.Proofs.ExtOwnerD.PrimeTop

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set Geom LocRi191 C3xCont212

/-- Graph node P52P-TOP:
qualitative class-three data on both edges and outgoing L4 give the
class-three solution and all four top estimates. The COMPLETE k=2
P52P predecessor, including E/A/P1–P5/BS3/N, is instantiated internally;
no quantitative third-order ingoing datum is assumed. -/
theorem p52pTop (Λ β δ₁ δ₂ C_H C_L : ℝ)
    (hΛ : Λ < 0) (hβ : 1 ≤ β) (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ < δ₂) (hδ₂ : δ₂ < β)
    (hCH : 1 ≤ C_H) (hCL : 1 ≤ C_L) :
    ∃ C_T U : ℝ, 0 < C_T ∧ 0 < U ∧ U ≤ 1 ∧
    ∀ (a b T : ℝ) (XB XL : ℝ → ℝ × ℝ × ℝ), b < 0 →
    ∀ _hdata : RectangleData 3 a b 0 T XB XL,
    ∀ d : BackwardDevelopment 2 Λ (kR a b 0 T) (dataR a b 0 T) ∅ (fun _ => 0)
      (fun p => Real.exp (rectangleDatum b XB XL p).2.1)
      (fun p => (rectangleDatum b XB XL p).1)
      (fun p => (rectangleDatum b XB XL p).2.2),
    IsMaximalBackwardDevelopment d → |a| ≤ U → T ≤ 1 →
    let D := d.domain
    let ω := fun p => Real.log (d.lapse p)
    let c := fun j u => ((partialV D)^[j] d.scalar) (u,0)
    let ψ := fun p => d.scalar p-Ren227.taylorVPart 2 c 0 p
    (∀ u ∈ Icc a b,
      |partialU D d.scalar (u,0)| ≤ C_H*|u|⁻¹ ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 → |((partialV D)^[j] d.scalar) (u,0)| ≤ C_H*|u|^((j:ℝ)*β)) ∧
      (C_H⁻¹*|u| ≤ d.radius (u,0) ∧ d.radius (u,0) ≤ C_H*|u|) ∧
      (C_H⁻¹ ≤ -partialU D d.radius (u,0) ∧ -partialU D d.radius (u,0) ≤ C_H) ∧
      (C_H⁻¹*|u|^(β+1) ≤ partialV D d.radius (u,0) ∧ partialV D d.radius (u,0) ≤ C_H*|u|^(β+1)) ∧
      (∀ i : ℕ, 2 ≤ i → i ≤ 2+1 → |((partialV D)^[i] d.radius) (u,0)| ≤ C_H*|u|^((i:ℝ)*β+1)) ∧
      (C_H⁻¹*|u|^(β-1) ≤ d.lapse (u,0) ∧ d.lapse (u,0) ≤ C_H*|u|^(β-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 → |((partialV D)^[j] (fun p => Real.log (d.lapse p))) (u,0)| ≤ C_H*|u|^((j:ℝ)*β))) →
    (∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
      |((partialV D)^[j] ψ) (b,V)| ≤ C_L*V^(2+1-j)*|b|^(((2:ℝ)+1)*β)) →
    (∀ V ∈ Icc 0 T, ∀ i ≤ 2-1,
      |((partialV D)^[i] (fun p => Real.log (d.lapse p))) (b,V)-
        ((partialV D)^[i] (fun p => Real.log (d.lapse p))) (b,0)| ≤ C_L*V*|b|^(((i:ℝ)+1)*β)) →
    (∀ V ∈ Icc 0 T, ∀ i ≤ 2-1,
      |((partialV D)^[i+1] d.radius) (b,V)-((partialV D)^[i+1] d.radius) (b,0)| ≤
        C_L*V*|b|^(((i:ℝ)+2)*β+1)) →
    (∀ V ∈ Icc 0 T, |((partialV D)^[2] (fun p => Real.log (d.lapse p))) (b,V)| ≤ C_L*|b|^((2:ℝ)*β)) →
    (∀ V ∈ Icc 0 T,
      |iteratedDerivWithin 3 (fun V => (XL V).2.2) (Icc 0 T) V| ≤ C_L*|b|^(3*β) ∧
      |iteratedDerivWithin 3 (fun V => (XL V).2.1) (Icc 0 T) V| ≤ C_L*|b|^(3*β)) →
    IsDoubleNullSolution 3 Λ (kR a b 0 T) d.lapse d.radius d.scalar ∧
    ∀ p ∈ kR a b 0 T,
      |((partialV (kR a b 0 T))^[3] d.scalar) p| ≤ C_T*|p.1|^(3*β) ∧
      |((partialV (kR a b 0 T))^[3] ω) p| ≤ C_T*|p.1|^(3*β) ∧
      |((partialV (kR a b 0 T))^[4] d.radius) p| ≤ C_T*|p.1|^(4*β+1) ∧
      |Cm232.mixedV (Icc a b) (kR a b 0 T) 2 d.scalar p| ≤ C_T*|p.1|^(2*β-1) := by
  obtain ⟨CP,U,hCP,hU,hU1,hP⟩ := p52p 2 Λ β δ₁ δ₂ C_H C_L (by norm_num)
    hΛ hβ hδ₁ hδ₁₂ hδ₂ hCH hCL
  obtain ⟨CT,hCT,hTop⟩ := p52pTop_of_inputs Λ β δ₁ δ₂ C_H C_L CP hΛ hβ hCH hCL
  refine ⟨CT,U,hCT,hU,hU1,?_⟩
  intro a b T XB XL hb hdata d hmax haU hT1
  dsimp only
  intro hB hL1 hL2 hL3 hL5 hL4
  exact hTop a b T XB XL hb hdata d
    (hP a b T _ _ _ hdata.u_lt hb haU hdata.xi_lt hT1 d hmax hB hL1 hL2 hL3 hL5) hL4

end CriticalCollapse.ExtOwnerD
