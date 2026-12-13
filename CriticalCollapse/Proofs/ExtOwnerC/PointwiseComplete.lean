module

public import CriticalCollapse.Proofs.ExtOwnerC.DifferenceComplete
public import CriticalCollapse.Proofs.ExtOwnerC.DvkFromBootstrapStrong

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set P51x289

/-- Graph nodes exterior difference-pointwise-low/du/dvk
(main-2026-12-04.tex L2263–2284): all source pointwise conclusions
for the actual family, with the full bootstrap, all four improvements,
PSI, DPRE and auxiliary predecessors instantiated internally. The source
exponent chain fixes both thresholds before the domains and family.
The top residual and edge-plus-bulk clauses are retained. -/
theorem exteriorDifference_pointwise
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H χ η₁ η₂ η₃ η₄ : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H)
    (hχ : 0 < χ) (hη₃ : 0 < η₃) (hη₃₁ : η₃ < η₁) (hη₁₂ : η₁ < η₂)
    (hη₂₄ : η₂ < η₄) (hη₄ : η₄ < Elem.b0c n^2+1-χ) :
    ∃ C_du C_dvk U Vstar : ℝ, 0 < C_du ∧ 0 < C_dvk ∧ 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ a δ ε T : ℝ, 0 < δ → δ < ε → ε < -a → |a| ≤ U → 0 < T → T ≤ Vstar →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    let D := exteriorAux a ε T
    let w := Elem.b0c n^2+1
    let Φ := fun p => F.scalar δ p-F.scalar ε p
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i] Φ) (u,V)| ≤ ε^χ*V^(3/2:ℝ)*|u|^((i:ℝ)*w+η₄)) ∧
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
      |partialU D ((partialV D)^[i] Φ) (u,V)| ≤ C_du*ε^χ*V^(3/2:ℝ)*|u|^((i:ℝ)*w+η₄-1)) ∧
    (∀ p ∈ D,
      |2*Cm232.mixedV (Icc a (-ε)) D k Φ p+
        partialU D (fun q => Real.log ((F.radius δ) q)) p*((partialV D)^[k] Φ) p| ≤
          C_dvk*ε^χ*p.2*|p.1|^((k:ℝ)*w+η₁-1) ∧
      |((partialV D)^[k] Φ) p| ≤
        2*|((partialV (Icc a (-δ) ×ˢ Icc 0 T))^[k] (F.scalar δ)) (-ε,p.2)-
          ((partialV B.domain)^[k] B.scalar) (-ε,0)|+C_dvk*ε^χ*p.2*|p.1|^((k:ℝ)*w+η₁) ∧
      |((partialV D)^[k] Φ) p| ≤ C_dvk*ε^χ*p.2*|p.1|^((k:ℝ)*w+η₁)) := by
  have hη₁ : 0 < η₁ := hη₃.trans hη₃₁
  have hηdu : η₄ ≤ Elem.b0c n^2+1+η₁ := by linarith
  obtain ⟨C_PRE,Cd,Ub,Vb,hPRE,_hCd,hUb,hUb1,hVb,hVb1,hboot⟩ :=
    exteriorDifference_bootstrap n k hn hk Λ κ C_H χ η₁ η₂ η₃ η₄
      hΛ hκ hCH hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  obtain ⟨C_du,Ud,Vd,hdu,hUd,_hUd1,hVd,_hVd1,hduBound⟩ := differencePointwiseDu_of_bootstrap
    n k hn hk Λ κ C_H C_PRE η₁ η₂ η₃ η₄ hΛ hκ hCH (by linarith) hηdu
  obtain ⟨C_dvk,Ut,Vt,hdvk,hUt,_hUt1,hVt,_hVt1,hdvkBound⟩ := differencePointwiseDvk_of_bootstrap_strong
    n k hn hk Λ κ C_H C_PRE η₁ η₂ η₃ η₄ hΛ hκ hCH (by linarith)
    hη₁.le (hη₁₂.trans hη₂₄).le hηdu
  let U := min Ub (min Ud Ut)
  let Vstar := min Vb (min Vd Vt)
  refine ⟨C_du,C_dvk,U,Vstar,hdu,hdvk,lt_min hUb (lt_min hUd hUt),
    (min_le_left _ _).trans hUb1,lt_min hVb (lt_min hVd hVt),(min_le_left _ _).trans hVb1,?_⟩
  intro a δ ε T hδ hδε hεin haU hT hTV B F
  dsimp only
  have hb := hboot a δ ε T hδ hδε hεin (haU.trans (min_le_left _ _)) hT
    (hTV.trans (min_le_left _ _)) B F
  refine ⟨hb.2.2,?_,?_⟩
  · exact hduBound a δ ε T χ hδ hδε hεin
      (haU.trans ((min_le_right _ _).trans (min_le_left _ _))) hT
      (hTV.trans ((min_le_right _ _).trans (min_le_left _ _))) B F hb.2.1
  · exact hdvkBound a δ ε T χ hδ hδε hεin
      (haU.trans ((min_le_right _ _).trans (min_le_right _ _))) hT
      (hTV.trans ((min_le_right _ _).trans (min_le_right _ _))) (by linarith) B F hb.2.1

end CriticalCollapse.ExtOwnerC
