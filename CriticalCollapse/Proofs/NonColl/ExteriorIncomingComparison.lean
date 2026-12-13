module

public import CriticalCollapse.Proofs.NonColl.ExteriorFixedComparison
public import CriticalCollapse.Proofs.NonColl.ExteriorIncomingRestriction

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Elem P66ExtA

set_option autoImplicit false

/-- Graph node BN-05e, exterior component (BNASM-CLOSE §§5.2–5.3).
The two zero-edge input rows give the paired incoming scalar and
radius estimates on the full cone radial intervals of the given
solutions. The comparison rectangle is a restriction of these
solutions. The cutoff and the exterior comparison constants are
chosen before the cone and the fields. -/
theorem bn05e_exteriorIncoming_ofZeroEdge
    (n : ℕ) (hn : 4 ≤ n) {Λ η A CD S : ℝ}
    (hΛ : Λ < 0) (hη : 0 < η) (hηsmall : η ≤ (2 - b0alpha n) / 4)
    (hA : 4 ≤ A) (hCD : 0 < CD) (hS : 0 < S) :
    let q := b0c n ^ 2
    let α := b0alpha n
    ∃ U ∈ Ioc (0 : ℝ) 1, ∃ δ ∈ Ioc (0 : ℝ) 1, ∃ B > 0,
    ∀ {a W ε l l₀ V₀ : ℝ}, a < uEps ε → |a| ≤ U → W ∈ Ioc (0 : ℝ) 1 → ε ∈ Ioo 0 δ →
    W ≤ V₀ → l ≤ 0 → l₀ ≤ 0 →
    ∀ {D DE : Set (ℝ × ℝ)} {Ω r φ ΩE rE φE : ℝ × ℝ → ℝ},
    let b := uEps ε
    let Q := exteriorRectangle a b W
    Q ⊆ D → Q ⊆ DE →
    IsDoubleNullSolution 3 Λ D Ω r φ → IsDoubleNullSolution 3 Λ DE ΩE rE φE →
    MapsTo (fun w => (a,w)) (Icc l₀ V₀) D → MapsTo (fun w => (a,w)) (Icc l W) DE →
    (∀ w ∈ Icc l₀ V₀, 0 < partialV D r (a,w)) →
    (∀ w ∈ Icc l W, 0 < partialV DE rE (a,w)) →
    (∀ O R F : ℝ × ℝ → ℝ,
      (O,R,F) = (Ω,r,φ) ∨ (O,R,F) = (ΩE,rE,φE) → ∀ p ∈ Q,
      |p.1| / S ≤ R p ∧ |R p| ≤ S * |p.1| ∧
      |p.1| ^ (q+2) / S ≤ partialV Q R p ∧ |partialV Q R p| ≤ S * |p.1| ^ (q+2) ∧
      |partialV Q (partialV Q R) p| ≤ S * |p.1| ^ (2*(q+1)+1) ∧
      |O p| ≤ S * |p.1| ^ q ∧
      |partialV Q F p| ≤ S * |p.1| ^ (q+1) ∧
      |partialV Q (partialV Q F) p| ≤ S * |p.1| ^ (2*(q+1)) ∧
      |partialU Q F p| ≤ S / |p.1| ∧ |partialU Q R p| ≤ S ∧
      |partialV Q (fun z => Real.log (O z)) p| ≤ S * |p.1| ^ (q+1)) →
    (∀ u ∈ Icc a b,
      |r (u,0) + u/2| ≤ A * |u| ^ (q+2) ∧
      |partialU Q r (u,0) + 1/2| ≤ A * |u| ^ (q+1) ∧
      abs (partialU Q φ (u,0) - b0c n / |u|) ≤ A * |u| ^ (1-α)) →
    rE (b,0) = r (b,0) →
    Real.log (ΩE (b,0)) = -ε*q*(2-ε)*Real.log |b| + Real.log (Ω (b,0)) →
    (∀ u ∈ Icc a b,
      |Gt36.bondiGammabar Q rE (u,0) - Gt36.bondiGammabar Q r (u,0)| ≤
        CD * ε * |u| ^ (2-η) ∧
      |partialU Q φE (u,0) - (1-ε)*partialU Q φ (u,0)| ≤
        CD * ε * |u| ^ (1-α-η)) →
    let J := Icc (r (a,l₀)) (r (a,V₀))
    let JE := Icc (rE (a,l)) (rE (a,W))
    let f := BnChainB.coneDatum a l₀ V₀ r φ
    let fE := BnChainB.coneDatum a l W rE φE
    let x := |a|
    let K := max ((S+S*S^2)*B*x^(-1-η)) ((S^2+4*S*S^3+3*S^2*S^4)*B*x^(-2-η))
    ∀ w ∈ Icc 0 W,
      |rE (a,w) - r (a,w)| ≤ B*ε*x^(q+2-2*η) ∧
      ∀ j ∈ Icc (1 : ℕ) 2,
      |iteratedDerivWithin j fE JE (rE (a,w)) -
        (1-ε)*iteratedDerivWithin j f J (r (a,w))| ≤ K*ε := by
  intro q α
  obtain ⟨U,hU,δ,hδ,KC,hKC,KB,hKB,hCompare⟩ :=
    exteriorFixedRectangle_bondiFromIncomingRows n hn hΛ hη hηsmall hA hCD hS
  let B := max KC KB
  have hB : 0 < B := hKC.trans_le (le_max_left _ _)
  refine ⟨U,hU,δ,hδ,B,hB,?_⟩
  intro a W ε l l₀ V₀ hab ha hW hε hWV hl hl₀ D DE Ω r φ ΩE rE φE b Q hQD hQDE
    hSol hSolE hCone hConeE hSlope hSlopeE hSize hLead hTrace hLog hEdges J JE f fE x K
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hW.1)
  have hQSol := Model2.isDoubleNullSolution_mono hSol hQD hQ
  have hQSolE := Model2.isDoubleNullSolution_mono hSolE hQDE hQ
  obtain ⟨hNull,hC1,_⟩ := hCompare hab ha hW hε hQSol hQSolE hSize hLead hTrace hLog hEdges
  have hb : b < 0 := uEps_neg hε.1
  have he : ε ∈ Icc (0 : ℝ) 1 := ⟨hε.1.le,hε.2.le.trans hδ.2⟩
  have hp (w : ℝ) (hw : w ∈ Icc 0 W) : (a,w) ∈ Q := ⟨⟨le_rfl,hab.le⟩,hw⟩
  have hp₀ := hp 0 ⟨le_rfl,hW.1.le⟩
  have up {y C t : ℝ} (hC : C ≤ B) (ht : 0 ≤ t) (h : y ≤ C*ε*t) :
      y ≤ B*ε*t :=
    h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC he.1) ht)
  have hKCB : KC ≤ B := le_max_left _ _
  have hKBB : KB ≤ B := le_max_right _ _
  have hZero : |rE (a,0)-r (a,0)| ≤ B*ε*x^((q+1)+1-η) := by
    rw [show q+1+1 = q+2 by ring]
    exact up hKCB (by positivity) (hC1 η (Or.inl rfl) _ hp₀).1
  have hConeRows (w : ℝ) (hw : w ∈ Icc 0 W) :
      let p := (a,w)
      S⁻¹*x^(q+1+1) ≤ partialV Q r p ∧ S⁻¹*x^(q+1+1) ≤ partialV Q rE p ∧
      |partialV Q φ p| ≤ S*x^(q+1) ∧
      |partialV Q (partialV Q φ) p| ≤ S*x^(2*(q+1)) ∧
      |partialV Q (partialV Q r) p| ≤ S*x^(2*(q+1)+1) ∧
      |partialV Q (partialV Q rE) p| ≤ S*x^(2*(q+1)+1) ∧
      |partialV Q rE p - partialV Q r p| ≤ B*ε*x^(q+1+1-η) ∧
      |partialV Q (partialV Q rE) p - partialV Q (partialV Q r) p| ≤ B*ε*x^(2*(q+1)+1-η) ∧
      |partialV Q φE p - (1-ε)*partialV Q φ p| ≤ B*ε*x^(q+1-η) ∧
      |partialV Q (partialV Q φE) p - (1-ε)*partialV Q (partialV Q φ) p| ≤ B*ε*x^(2*(q+1)-η) := by
    obtain ⟨_,_,hrLo,_,hr₂,_,hf₁,hf₂,_⟩ := hSize Ω r φ (Or.inl rfl) _ (hp w hw)
    obtain ⟨_,_,hrELo,_,hrE₂,_⟩ := hSize ΩE rE φE (Or.inr rfl) _ (hp w hw)
    obtain ⟨hd₁,hd₂,hdφ₂⟩ := hNull _ (hp w hw)
    have hFirst := (hC1 η (Or.inl rfl) _ (hp w hw)).2.2.2
    refine ⟨?_,?_,hf₁,hf₂,hr₂,hrE₂,?_,up hKBB (by positivity) hd₂,
      up hKCB (by positivity) hFirst,up hKBB (by positivity) hdφ₂⟩
    · simpa only [show q+1+1 = q+2 by ring,div_eq_mul_inv,mul_comm S⁻¹] using hrLo
    · simpa only [show q+1+1 = q+2 by ring,div_eq_mul_inv,mul_comm S⁻¹] using hrELo
    · simpa only [show q+1+1 = q+2 by ring] using up hKBB (by positivity) hd₁
  have hPaired := bn05e_exteriorIncoming_fromFixedRectangleJets (β := q+1) hab hb
    (ha.trans hU.2) hW hWV hl hl₀ hη.le he hS hB.le hSol hSolE hCone hConeE
    hSlope hSlopeE hQD hQDE hZero hConeRows
  intro w hw
  refine ⟨?_,(hPaired w hw).2⟩
  exact up hKCB (by positivity) (hC1 (2*η) (Or.inr rfl) _ (hp w hw)).1

end CriticalCollapse.NonColl
