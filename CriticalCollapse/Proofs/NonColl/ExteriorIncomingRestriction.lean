module

public import CriticalCollapse.Proofs.NonColl.ExteriorIncomingScalar
public import CriticalCollapse.Proofs.P66ExtA.DevelopmentIdentification

@[expose] public section

namespace CriticalCollapse.NonColl

open Set P66ExtA

set_option autoImplicit false

/-- Graph node BN-05e, exterior component (BNASM-CLOSE §5.2 and TeX
L.2830–2845). Null estimates verified on the common comparison rectangle
supply the exterior rows on the full incoming-cone radial domains.
The radial-coordinate inverses use the entire respective cone intervals. -/
theorem bn05e_exteriorIncoming_fromFixedRectangleJets
    {Λ a b W l l₀ V₀ β η ε S B : ℝ}
    {D DE : Set (ℝ × ℝ)} {Ω r φ ΩE rE φE : ℝ × ℝ → ℝ}
    (hab : a < b) (hb : b < 0) (ha : |a| ≤ 1) (hW : W ∈ Ioc (0 : ℝ) 1)
    (hWV : W ≤ V₀) (hl : l ≤ 0) (hl₀ : l₀ ≤ 0)
    (hη : 0 ≤ η) (hε : ε ∈ Icc (0 : ℝ) 1) (hS : 0 < S) (hB : 0 ≤ B)
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hSolE : IsDoubleNullSolution 3 Λ DE ΩE rE φE)
    (hCone : MapsTo (fun w => (a,w)) (Icc l₀ V₀) D)
    (hConeE : MapsTo (fun w => (a,w)) (Icc l W) DE)
    (hSlope : ∀ w ∈ Icc l₀ V₀, 0 < partialV D r (a,w))
    (hSlopeE : ∀ w ∈ Icc l W, 0 < partialV DE rE (a,w)) :
    let Q := exteriorRectangle a b W
    Q ⊆ D → Q ⊆ DE →
    let x := |a|
    let p₀ := (a,(0 : ℝ))
    |rE p₀ - r p₀| ≤ B * ε * x^(β+1-η) →
    (∀ w ∈ Icc 0 W, let p := (a,w)
      S⁻¹*x^(β+1) ≤ partialV Q r p ∧ S⁻¹*x^(β+1) ≤ partialV Q rE p ∧
      |partialV Q φ p| ≤ S*x^β ∧ |partialV Q (partialV Q φ) p| ≤ S*x^(2*β) ∧
      |partialV Q (partialV Q r) p| ≤ S*x^(2*β+1) ∧
      |partialV Q (partialV Q rE) p| ≤ S*x^(2*β+1) ∧
      |partialV Q rE p - partialV Q r p| ≤ B*ε*x^(β+1-η) ∧
      |partialV Q (partialV Q rE) p - partialV Q (partialV Q r) p| ≤ B*ε*x^(2*β+1-η) ∧
      |partialV Q φE p - (1-ε)*partialV Q φ p| ≤ B*ε*x^(β-η) ∧
      |partialV Q (partialV Q φE) p - (1-ε)*partialV Q (partialV Q φ) p| ≤ B*ε*x^(2*β-η)) →
    let J := Icc (r (a,l₀)) (r (a,V₀))
    let JE := Icc (rE (a,l)) (rE (a,W))
    let f := BnChainB.coneDatum a l₀ V₀ r φ
    let fE := BnChainB.coneDatum a l W rE φE
    let K := max ((S+S*S^2)*B*x^(-1-η)) ((S^2+4*S*S^3+3*S^2*S^4)*B*x^(-2-η))
    ∀ w ∈ Icc 0 W,
      |rE (a,w) - r (a,w)| ≤ (B+B)*ε*x^(β+1-2*η) ∧
      ∀ j ∈ Icc (1 : ℕ) 2,
      |iteratedDerivWithin j fE JE (rE (a,w)) -
        (1-ε)*iteratedDerivWithin j f J (r (a,w))| ≤ K*ε := by
  intro Q hQD hQDE x p₀ hZero hRows J JE f fE K
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hW.1)
  have hjets {T : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
      (hQT : Q ⊆ T) (hT : UniqueDiffOn ℝ T) (hf : ContDiffOn ℝ 2 f T)
      {p : ℝ × ℝ} (hp : p ∈ Q) :
      partialV Q f p = partialV T f p ∧
      partialV Q (partialV Q f) p = partialV T (partialV T f) p := by
    have h := exterior_iterate_partialV_subset hQT hQ hT hf
    exact ⟨by simpa only [Function.iterate_one] using h 1 (by decide) hp,
      by simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply] using h 2 le_rfl hp⟩
  have hr := hSol.2.2.2.1
  have hrE := hSolE.2.2.2.1
  have hφ := hSol.2.2.2.2.1
  have hφE := hSolE.2.2.2.2.1
  have hwRows (w : ℝ) (hw : w ∈ Icc 0 W) := by
    have hp : (a,w) ∈ Q := ⟨⟨le_rfl,hab.le⟩,hw⟩
    have hR := hjets hQD hSol.2.1 (hr.of_le (by norm_num)) hp
    have hRE := hjets hQDE hSolE.2.1 (hrE.of_le (by norm_num)) hp
    have hF := hjets hQD hSol.2.1 (hφ.of_le (by norm_num)) hp
    have hFE := hjets hQDE hSolE.2.1 (hφE.of_le (by norm_num)) hp
    have h := hRows w hw
    dsimp only at h
    rwa [hR.1,hR.2,hRE.1,hRE.2,hF.1,hF.2,hFE.1,hFE.2] at h
  simpa only [inv_inv] using bn05e_exteriorIncomingPaired_fromNullJets (β := β) (κ := S⁻¹)
    (hab.trans hb) ha hη (inv_pos.mpr hS) hS.le hB hB hε hl hl₀ hW hWV
    hSol.2.1 hSolE.2.1 hCone hConeE (hr.of_le (by norm_num)) (hrE.of_le (by norm_num))
    (hφ.of_le (by norm_num)) (hφE.of_le (by norm_num)) hSlope hSlopeE hZero hwRows

end CriticalCollapse.NonColl
