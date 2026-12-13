module

public import CriticalCollapse.Proofs.ExtOwnerB.DifferenceSmallness

@[expose] public section
namespace CriticalCollapse.ExtOwnerB

/-- Graph node P5IMP-DA2, numerical closing step
(P51-P52-IMPROVE section 4.3): the common six-power SM51 condition
with coefficient 2M implies the exact three-term lapse absorption. -/
theorem difference_lapse_sm51 {M ε χ V x U w η₁ η₂ η₃ η₄ z : ℝ} {i : ℕ}
    (hM : 0 ≤ M) (hε : 0 < ε) (hεx : ε ≤ x) (hx : 0 < x)
    (hxU : x ≤ U) (hU : U ≤ 1) (hV : V ∈ Set.Icc 0 1)
    (hw : 0 ≤ w) (hχ : 0 ≤ χ) (hη₂ : 0 ≤ η₂)
    (hgap : χ+η₂ ≤ w) (hη₂₄ : η₂ ≤ η₄)
    (hsmall : (2*M)*(U^(2*(w-χ-η₄))+U^(η₄-η₃)+U^(w-χ-η₂)+
      U^(η₄-η₂)+U^(η₂-η₁)+U^w) ≤ 1/2)
    (hz : |z| ≤ M*(V*ε^(((i:ℝ)+1)*w)+ε^χ*V^2*x^(((i:ℝ)+1)*w)+
      ε^χ*V^(3/2:ℝ)*x^((i:ℝ)*w+η₄))) :
    |z| ≤ (1/2:ℝ)*ε^χ*V*x^((i:ℝ)*w+η₂) := by
  apply difference_a2_absorption hM hε hεx hx hxU hU hV hw hχ hη₂ hgap hη₂₄ ?_ hz
  have hUp : 0 ≤ U := hx.le.trans hxU
  have h1 := Real.rpow_nonneg hUp (2*(w-χ-η₄))
  have h2 := Real.rpow_nonneg hUp (η₄-η₃)
  have h3 := Real.rpow_nonneg hUp (w-χ-η₂)
  have h4 := Real.rpow_nonneg hUp (η₄-η₂)
  have h5 := Real.rpow_nonneg hUp (η₂-η₁)
  have h6 := Real.rpow_nonneg hUp w
  apply le_trans _ hsmall
  nlinarith

end CriticalCollapse.ExtOwnerB
