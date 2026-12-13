module

public import CriticalCollapse.Proofs.CondRR_64_B2.SideDomains
public import CriticalCollapse.Proofs.CondRR_64_B2.SideJets

@[expose] public section

namespace CriticalCollapse.Cond

open Set NCData Elem EpsChainB GammaCe RrChainB RrChainC Rrx294

set_option autoImplicit false

/-- Specialize the outgoing chain rules to the target's exact open and
closed side domains and label intervals. -/
theorem rr64B2_firstStripSideJets {c Λ eps uIn z : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hIn : uIn < uEps eps)
    (ha₀ : 3/4 ≤ (cEps c eps)^2) (ha₁ : (cEps c eps)^2 < 1)
    (source : NonCollapsingSolutionData (uEps eps) (epsilonSeam c Λ eps) eps Λ)
    (Ω r φ : ℝ × ℝ → ℝ) :
    let t := uEps eps
    let B := firstStrip c Λ uIn eps
    let b := 1-(cEps c eps)^2
    let m := firstStripIndex c eps
    let Q := firstStripPowerV c eps
    let σ := Q t
    let Vend := Q (epsilonSeam c Λ eps)
    let J := Icc z Vend
    let H := FrontierSIDES.conePowerAnomaly source m
    let χ := renormalizedV H Vend
    let P := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
    let F := fun p : ℝ × ℝ => (p.1,χ p.2)
    let T := P '' B
    let w := fun p : ℝ × ℝ => (p.1,negativePowerChart b⁻¹ p.2)
    let inv := Function.invFunOn χ J
    let wHat := fun p : ℝ × ℝ => (p.1,inv p.2)
    let R := r ∘ w
    let Φ := φ ∘ w
    let O := fun q => Ω (w q)/(b*(-(w q).2)^(b-1))
    let L := fun q => Real.log (O q)-H q.2
    let rHat := R ∘ wHat
    let φHat := Φ ∘ wHat
    let LHat := fun q => Real.log (O (wHat q)*Real.exp (-H (inv q.2)))
    z < σ → ContDiffOn ℝ 1 H J → MapsTo Prod.snd T J →
    IsDoubleNullSolution 3 Λ T O R Φ →
    ∀ (right closed : Bool),
      let S := B ∩ Prod.snd ⁻¹' (if right then Ioi t else Iio t)
      let I := if right then Icc σ Vend else Icc z σ
      let Tside := P '' (if closed then closure S else S)
      let D := F '' Tside
      ContDiffOn ℝ 3 LHat D ∧ ContDiffOn ℝ 4 rHat D ∧ ContDiffOn ℝ 3 φHat D ∧
      UniqueDiffOn ℝ D ∧
      ∀ q ∈ Tside,
        let g := Real.exp (-H q.2)
        let h₁ := derivWithin H I q.2
        let h₂ := iteratedDerivWithin 2 H I q.2
        let h₃ := iteratedDerivWithin 3 H I q.2
        let V := partialV Tside
        let Vhat := partialV D
        let third := fun f => g^3*(V (V (V f)) q-3*h₁*V (V f) q+(2*h₁^2-h₂)*V f q)
        Vhat (Vhat LHat) (F q) = g^2*(V (V L) q-h₁*V L q) ∧
        Vhat (Vhat (Vhat rHat)) (F q) = third R ∧
        Vhat (Vhat (Vhat φHat)) (F q) = third Φ ∧
        Vhat (Vhat (Vhat LHat)) (F q) = third L ∧
        Vhat (Vhat (Vhat (Vhat rHat))) (F q) =
          g^4*(V (V (V (V R))) q-6*h₁*V (V (V R)) q+
            (11*h₁^2-4*h₂)*V (V R) q+(-6*h₁^3+7*h₁*h₂-h₃)*V R q) := by
  intro t B b m Q σ Vend J H χ P F T w inv wHat R Φ O L rHat φHat LHat
    hz hH hMap hSol right closed S I Tside D
  have hd : cEps c eps ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha₀)
  have hX : epsilonSeam c Λ eps < 0 := vCurveEps_neg c Λ eps t hΛ hd (uEps_neg he)
  obtain ⟨hEnd,hLeft,hRight⟩ := rr64B2_sideAnomalyRegularity (c := c) (z := z) ha₁ hX source
  obtain ⟨hOpen,hClosed,hOC,hCT,_,hRange⟩ :=
    rr64B2_sideDomains hΛ he hIn ha₀ ha₁ hMap right
  have hTside : Tside ⊆ T := by
    cases closed
    · exact hOC.trans hCT
    · exact hCT
  have hSideUD : UniqueDiffOn ℝ Tside := by
    cases closed
    · exact hOpen
    · exact hClosed
  have hSideMap : MapsTo Prod.snd Tside I := by
    cases closed
    · exact fun _ hq => hRange (hOC hq)
    · exact hRange
  have hSol' := Model2.isDoubleNullSolution_mono hSol hTside hSideUD
  cases right
  · exact rr64B2_sideJets le_rfl hz hEnd.le hH hLeft hSideMap hSol'
  · exact rr64B2_sideJets hz.le hEnd le_rfl hH hRight hSideMap hSol'

end CriticalCollapse.Cond
