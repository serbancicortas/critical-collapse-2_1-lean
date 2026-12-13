module

public import CriticalCollapse.Proofs.RrChainD.FirstStripFiniteCoveredResidual
public import CriticalCollapse.Proofs.RrChainD.FirstStripFiniteTraceWeights

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set MeasureTheory NCData DoubleNull Elem EpsChainB

/-- RR64B-CLOSE §§3.2–3.3. The finite physical matching rows on the
ambient development imply the two covered residual energy bounds.
The standing coefficient A is fixed before the cone and epsilon. -/
theorem rr64b1_ambientFiniteResidual
    (n c Λ A : ℝ) (hn : 4 ≤ n) (hc : c^2 = 1-1/(2*n))
    (hΛ : Λ < 0) (hA : 0 ≤ A) :
    ∃ U > 0, ∃ E₀ > 0, ∃ B > 0,
      ∀ eps ∈ Ioo (0:ℝ) E₀,
      let ce := cEps c eps
      let a := ce^2
      let b := 1-a
      let m := 1/(2*b)
      let α := alphaC ce
      let β := 2-α
      let K := (curveCoeffEps c Λ eps)^b
      let VC := fun u : ℝ => -(K*|u|^β)
      let uC := fun W : ℝ => -(|W|/K)^(1/β)
      ∀ uIn ∈ Ico (-U) 0, ∀ {D₀ : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ},
      let t := uEps eps
      let I := Icc uIn t
      let D := {q : ℝ × ℝ | q ∈ regionIIEps uIn t c Λ eps ∧ q.2 ≤ vCurveEps c Λ eps t}
      let Full := (fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)) '' D
      ∀ {E : Set (ℝ × ℝ)}, E ⊆ Full → UniqueDiffOn ℝ E →
      let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
      let v := vCurve ce Λ
      let θC := fun y => Real.sqrt (r (uCurve ce Λ y,y)) *
        partialV D₀ φ (uCurve ce Λ y,y) / partialV D₀ r (uCurve ce Λ y,y)
      let φC := fun x => φ (x,v x)
      let Φ := phiA ce Λ θC φC ∘ w
      let ψ := fun q => φ (w q)-Φ q
      let f := partialU E ψ
      let g := partialV E ψ
      let J := fun q : ℝ × ℝ => 2*m*|q.2|^(2*m-1)
      let κ := m*(4 : ℝ)^(-2*a)*|Λ| *(a+2)⁻¹
      let F := fun q : ℝ × ℝ =>
        2*partialU E (partialV E Φ) q-|q.1|⁻¹*partialV E Φ q+
          (|q.1|⁻¹*J q+κ*|q.1|^(a+1))*partialU E Φ q
      UniqueDiffOn ℝ D₀ → ContDiffOn ℝ 2 r D₀ → ContDiffOn ℝ 2 φ D₀ →
      (∀ u ∈ I, let p := (u,v u)
        p ∈ D₀ ∧ u ≤ v u ∧ 0 < r p ∧ 1/4 ≤ partialV D₀ r p ∧
        |partialU D₀ φ p-(-ce/u)*(1-Real.sqrt (p.2/u))| ≤ A*|u|^(1-α+α/(2*ce^2)) ∧
        |partialV D₀ φ p-ce/(|p.2|+Real.sqrt (u*p.2))| ≤ A*|u|^(1-α) ∧
        abs (θC (v u)^2*partialV D₀ r p-ce^2/|p.2|) ≤ A*(|u|^(2-α)*|p.2|^(-1:ℝ))) →
      uIn < t → ContDiffOn ℝ 2 Φ Full → ContDiffOn ℝ 2 ψ E →
      ∀ p ∈ E, ∀ δ₁ δ₂ : ℝ,
      let Q := {q : ℝ × ℝ | q.1 ∈ Icc p.1 (uC p.2) ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ p.2}
      Q ⊆ E →
      (∫ q in Q, |q.1|⁻¹*(g q)^2 ∂(volume.prod volume)) ≤ |p.1|^δ₁ →
      (∀ W ∈ Icc (VC p.1) p.2, (∫ u in p.1..uC W, |u|^a*(f (u,W))^2) ≤ |p.1|^δ₂) →
      (∫ q in Q, |F q*g q| ∂(volume.prod volume)) ≤ B*|p.1|^(δ₁/2+1+(4*m-1)/(8*m^2)) ∧
      (∫ q in Q, |q.1|^a*|F q*f q| ∂(volume.prod volume)) ≤ B*|p.1|^(δ₂/2+a+2-α) := by
  let T := 2*Real.sqrt (1+A)
  let L := 4*(1+A)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨UR,hUR,ER,hER,B,hB,HR⟩ := rr64b1_finiteCoveredResidual n c Λ T L hn hc hΛ hT hL
  obtain ⟨EW,hEW,_,HW⟩ := firstStrip_perturbedIndexWindow n hn
  refine ⟨min UR 1,lt_min hUR one_pos,min ER EW,lt_min hER hEW,B,hB,?_⟩
  intro eps he ce a b m α β K VC uC uIn hu D₀ r φ t I D Full E hEF hE w v θC φC Φ ψ f g J κ F
    hD₀ hr hφ hCurve hIn hFull hψ p hp δ₁ δ₂ Q hQE hBoot₁ hBoot₂
  have heW : eps ∈ Icc (0:ℝ) EW := ⟨he.1.le,he.2.le.trans (min_le_right _ _)⟩
  obtain ⟨ha,ha₁,_,_,_⟩ := HW c hc eps heW
  have ha₀ : 0 < ce^2 := (by norm_num : (0:ℝ) < 3/4).trans_le ha
  have hu₁ : -1 ≤ uIn := (neg_le_neg (min_le_right UR 1)).trans hu.1
  obtain ⟨hθReg,hφReg,hθ,hφC⟩ :=
    rr64b1_finiteTraceWeights hΛ ha₀ ha₁ hIn (uEps_neg he.1) hu₁ hA hD₀ hr hφ hCurve
  exact HR eps ⟨he.1,he.2.trans_le (min_le_left _ _)⟩ uIn
    ⟨(neg_le_neg (min_le_left UR 1)).trans hu.1,hu.2⟩ φ θC φC hEF hE
    hθReg hφReg hθ hφC hIn hFull hψ p hp δ₁ δ₂ hQE hBoot₁ hBoot₂

end CriticalCollapse.RrChainD
