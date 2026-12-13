module

public import CriticalCollapse.Proofs.Upg277.ModelSobolevScale
public import CriticalCollapse.Proofs.CextO2.DataClass

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CextO YClass MeasureTheory
open scoped ENNReal

/-- Graph node C3-D1, full conclusion from the area predecessors
(502): the exact
model datum has the source Holder exponent, the amended Y3 seminorm
bound, smoothness on [0,2rho1] including the centre, and all W4p clauses
for n=4, 0<p<23/9. The premises are the H4-AREA/interior-smooth outputs
on this same concrete datum; no stronger classical regularity is assumed. -/
theorem c3D1_full_of_area_inputs {n : ℕ} {V0 ε ρ1 : ℝ} {rbg φbg : ℝ × ℝ → ℝ}
    (hR : 0 < forwardRadius rbg V0 ε)
    (hd : ContDiffOn ℝ 3 (forwardDatum n rbg φbg V0 ε) (Icc 0 (forwardRadius rbg V0 ε)))
    (hHol : ∃ K : ℝ, ∀ x ∈ Icc 0 (forwardRadius rbg V0 ε), ∀ y ∈ Icc 0 (forwardRadius rbg V0 ε),
      |iteratedDerivWithin 3 (forwardDatum n rbg φbg V0 ε) (Icc 0 (forwardRadius rbg V0 ε)) x-
        iteratedDerivWithin 3 (forwardDatum n rbg φbg V0 ε) (Icc 0 (forwardRadius rbg V0 ε)) y| ≤
      K*|x-y|^forwardHolderExponent n)
    (hac : AbsolutelyContinuousOnInterval
      (iteratedDerivWithin 3 (forwardDatum n rbg φbg V0 ε) (Icc 0 (forwardRadius rbg V0 ε)))
      0 (forwardRadius rbg V0 ε))
    (hp : n=4 → ∀ p : ℝ, 0 < p → p < 23/9 →
      MemLp (iteratedDerivWithin 4 (forwardDatum n rbg φbg V0 ε) (Icc 0 (forwardRadius rbg V0 ε)))
        (ENNReal.ofReal p) (volume.restrict (Icc 0 (forwardRadius rbg V0 ε))))
    (hs : ContDiffOn ℝ (⊤ : ℕ∞) (forwardDatum n rbg φbg V0 ε) (Ico 0 (rbg (Elem.uEps ε,0))))
    (hρ1 : ρ1 ∈ Ioo 0 (rbg (Elem.uEps ε,0))) :
    let R := forwardRadius rbg V0 ε
    let f := fun v => forwardDatum n rbg φbg V0 ε (v/2)
    let I := Icc 0 (2*R)
    let α := min (forwardHolderExponent n) (3/4)
    ContDiffOn ℝ 3 f I ∧ ∃ K : ℝ,
      (∀ x ∈ I, ∀ y ∈ I,
        |iteratedDerivWithin 3 f I x-iteratedDerivWithin 3 f I y| ≤ K*|x-y|^forwardHolderExponent n) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) f (Icc 0 (2*ρ1)) ∧
      1/2 < α ∧ α < 1 ∧ MemY3 α (2*R) f ∧
      y3Semi α (2*R) f ≤ max K 0*(2*R)^(forwardHolderExponent n-α+1/2) ∧
      (n=4 → AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 f I) 0 (2*R) ∧
        (∀ j : ℕ, j ≤ 4 → ∀ p : ℝ, 0 < p → p < 23/9 →
          MemLp (iteratedDerivWithin j f I) (ENNReal.ofReal p) (volume.restrict I)) ∧
        (∀ j : ℕ, j < 4 → ∀ ψ : ℝ → ℝ, ContDiffOn ℝ 1 ψ I → ψ 0=0 → ψ (2*R)=0 →
          (∫ x in 0..2*R, iteratedDerivWithin j f I x*derivWithin ψ I x) =
            -(∫ x in 0..2*R, iteratedDerivWithin (j+1) f I x*ψ x))) := by
  dsimp only
  obtain ⟨hc,K,hK⟩ := CextO3.c3D1_of_area_input hR hd hHol
  have hα : 1/2 < forwardHolderExponent n := by
    unfold forwardHolderExponent
    split <;> norm_num
  obtain ⟨hα0,hα1,hY,hYbound⟩ := CextO2.classicalContinuation_dataClass
    (by positivity : 0 < 2*forwardRadius rbg V0 ε) hα hc hK
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (fun v => forwardDatum n rbg φbg V0 ε (v/2)) (Icc 0 (2*ρ1)) :=
    hs.comp (by fun_prop) (fun v hv => ⟨by linarith only [hv.1],by linarith only [hv.2,hρ1.2]⟩)
  refine ⟨hc,K,hK,hsm,hα0,hα1,hY,hYbound,?_⟩
  intro hn
  exact (c3D1_model_sobolev_of_area_inputs hR hd hac (hp hn)).2

end CriticalCollapse.Upg277
