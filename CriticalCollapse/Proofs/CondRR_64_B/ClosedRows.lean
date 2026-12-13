module

public import CriticalCollapse.Proofs.Skel.RR_64_B2
public import CriticalCollapse.Proofs.EpsChainB.SourcePowerJacobian
public import CriticalCollapse.Proofs.CondRR_64_B.ClosedSides

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter B0 B0x287 NCData Elem EpsChainB GammaCe Ri211 RrChainA RrChainB RrChainC Rrx294 Gt36

open scoped Topology

set_option autoImplicit false

private theorem partialV_singleton (p q : ℝ × ℝ) (f : ℝ × ℝ → ℝ) :
    partialV {p} f q = 0 := by
  by_cases h : q = p
  · subst q
    unfold partialV
    rw [fderivWithin, ite_eq_left (hasFDerivWithinAt_singleton f p)]
    rfl
  · unfold partialV
    rw [fderivWithin_zero_of_notMem_closure (by simpa only [closure_singleton, mem_singleton_iff] using h)]
    rfl

/-- Transfer the closed-side estimates and chain rules from the closures of the
strict half-strips to the literal closed half-strips, using the same bound. -/
theorem rr64b_closedRows_of_closures {c Λ uIn eps C d m z σ Vend : ℝ}
    {P F : ℝ × ℝ → ℝ × ℝ} {H uC : ℝ → ℝ}
    {L LHat R rHat Φ φHat : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hd : cEps c eps ≠ 0)
    (hTop : uEps eps < epsilonSeam c Λ eps) (hC : 0 ≤ C) :
    let B := firstStrip c Λ uIn eps
    let rows := fun (S : Set (ℝ × ℝ)) (I : Set ℝ) =>
      let Tside := P '' S
      let D := F '' Tside
      ∀ q ∈ Tside,
        let p := F q
        let U := |q.1|
        let V := |p.2|
        let Y := |uC q.2|
        let h₁ := derivWithin H I q.2
        let h₂ := iteratedDerivWithin 2 H I q.2
        let g := Real.exp (-H q.2)
        let J := partialV Tside
        let Vhat := partialV D
        |Vhat (Vhat LHat) p| ≤ C*(U^(2*d^2+2)+V^(m-2)*Y^(-(1/2):ℝ)) ∧
        |Vhat (Vhat (Vhat rHat)) p| ≤
          C*(U^(3*d^2+4)+U^(d^2+2)*V^(m-2)*Y^(-(1/2):ℝ)+V^(2*m-3)) ∧
        |Real.sqrt (rHat p)*Vhat (Vhat (Vhat φHat)) p| ≤
          C*(U^(3*d^2+7/2)+V^(m-3)+V^(m-2)*Y^(-(1/2):ℝ)*U^(d^2+3/2)) ∧
        Vhat (Vhat LHat) p = g^2*(J (J L) q-h₁*J L q) ∧
        (∀ f fHat : ℝ × ℝ → ℝ, (f = R ∧ fHat = rHat) ∨ (f = Φ ∧ fHat = φHat) →
          Vhat (Vhat (Vhat fHat)) p =
            g^3*(J (J (J f)) q-3*h₁*J (J f) q+(2*h₁^2-h₂)*J f q))
    (∀ right : Bool,
      rows (if right then closure (B ∩ Prod.snd ⁻¹' Ioi (uEps eps))
        else closure (B ∩ Prod.snd ⁻¹' Iio (uEps eps))) (if right then Icc σ Vend else Icc z σ)) →
    ∀ right : Bool,
      rows (if right then B ∩ Prod.snd ⁻¹' Ici (uEps eps)
        else B ∩ Prod.snd ⁻¹' Iic (uEps eps)) (if right then Icc σ Vend else Icc z σ) := by
  intro B rows hRows right
  cases right
  · simp only [Bool.false_eq_true, ite_false]
    by_cases h : vCurveEps c Λ eps uIn = uEps eps
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := hq
      have hpB : p ∈ B := hp.1
      have hS := (rr64b_leftAtIncomingCrossing hΛ he hd
        (hpB.1.1.trans hpB.1.2.1) hTop.le h).2
      change B ∩ Prod.snd ⁻¹' Iic (uEps eps) = {(uIn, uEps eps)} at hS
      simp only [hS, image_singleton, partialV_singleton, abs_zero, mul_zero,
        sub_zero, zero_add]
      exact ⟨mul_nonneg hC (by positivity), mul_nonneg hC (by positivity),
        mul_nonneg hC (by positivity), trivial, fun _ _ _ => trivial⟩
    · have hEq : closure (B ∩ Prod.snd ⁻¹' Iio (uEps eps)) =
          B ∩ Prod.snd ⁻¹' Iic (uEps eps) := rr64b_leftClosure hΛ he hd h
      simpa only [Bool.false_eq_true, ite_false, hEq] using hRows false
  · have hEq : closure (B ∩ Prod.snd ⁻¹' Ioi (uEps eps)) =
        B ∩ Prod.snd ⁻¹' Ici (uEps eps) := rr64b_rightClosure hΛ he hd hTop
    simpa only [ite_true, hEq] using hRows true

end CriticalCollapse.Cond
