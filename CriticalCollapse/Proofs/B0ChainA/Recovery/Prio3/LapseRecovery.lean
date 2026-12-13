module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedRecovery
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedJetBounds

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3
open Set RiiOwnerC

/-- Uncombine the scalar from the cancelled third jet at arXiv v1 L.1872.
The three resulting weights are exactly the printed lapse estimate. -/
theorem lapseThird_uncombine {n : ℕ} (hn : 4 ≤ n) {c Λ uIn C S : ℝ}
    (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) (hΛ : Λ < 0)
    (huIn : uIn ∈ Ico (-1:ℝ) 0) (hC : 0 ≤ C) (hS : 0 ≤ S)
    {O r φ F H : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 4 Λ (regionIIV n c Λ uIn) O r φ)
    (hF : ContinuousOn F (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hH : ContinuousOn H (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (eF : EqOn F ((partialV (regionIIV n c Λ uIn))^[3]
      (fun q => Real.log (O q)+2*c*φ q)) (regionIIV n c Λ uIn))
    (eH : EqOn H (partialV (regionIIV n c Λ uIn)
      (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) φ)))
      (regionIIV n c Λ uIn))
    (hcomb : ∀ p ∈ regionIIV n c Λ uIn,
      |(partialV (regionIIV n c Λ uIn))^[3] (fun q => Real.log (O q)+2*c*φ q) p| ≤
        C*(|p.1|^(3*c^2+3)+|p.2|^((n:ℝ)-2)*|uCurve c Λ (-|p.2|^(2*n))|^(-1/2:ℝ)))
    (hscalar : ∀ p ∈ regionIIV n c Λ uIn,
      |partialV (regionIIV n c Λ uIn)
        (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) φ)) p| ≤
        S*(|p.1|^(3*c^2+3)+|p.2|^((n:ℝ)-3)*|p.1|^(-1/2:ℝ)+
          |p.2|^((n:ℝ)-2)*|uCurve c Λ (-|p.2|^(2*n))|^(-1/2:ℝ)*|p.1|^(c^2+1))) :
    let P := regionIIV n c Λ uIn
    (∀ p ∈ P, |partialV P (partialV P (partialV P (fun q => Real.log (O q)))) p| ≤
      (C+2*S)*(|p.1|^(3*c^2+3)+|p.2|^((n:ℝ)-2)*|uCurve c Λ (-|p.2|^(2*n))|^(-1/2:ℝ)+
        |p.2|^((n:ℝ)-3)*|p.1|^(-1/2:ℝ))) ∧
    ∃ L : ℝ × ℝ → ℝ, ContinuousOn L (P ∪ coneC0Minus uIn) ∧
      EqOn L (partialV P (partialV P (partialV P (fun q => Real.log (O q))))) P := by
  intro P
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hcn : |c| ≤ 1 := by
    have hh : c^2 < 1 := by rw [hc]; exact (div_lt_one (by positivity)).2 (by linarith)
    exact abs_le.2 ⟨by nlinarith only [hh],by nlinarith only [hh]⟩
  have hl : ContDiffOn ℝ 3 (fun q => Real.log (O q)) P :=
    (hsol.2.2.1.of_le (by norm_num)).log (fun q hq => (hsol.2.2.2.2.2.1 q hq).ne')
  have heq (p : ℝ × ℝ) (hp : p ∈ P) :
      (partialV P)^[3] (fun q => Real.log (O q)+2*c*φ q) p =
      partialV P (partialV P (partialV P (fun q => Real.log (O q)))) p+
        2*c*partialV P (partialV P (partialV P φ)) p := by
    have HH := outgoingJet_linear hsol.2.1 hl (hsol.2.2.2.2.1.of_le (by norm_num)) (2*c) (k:=3) hp
    simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply] using HH
  constructor
  · intro p hp
    obtain ⟨hX,hX1,_,_,_,_⟩ :=
      (Classical.choose_spec (regionII_monomial_geometry n hn Λ hΛ)).2 c hc uIn huIn p hp
    have hx : |p.1|^(c^2+1) ≤ 1 := Real.rpow_le_one hX.le hX1 (by positivity)
    have hs := hscalar p hp
    have hc0 := hcomb p hp
    have habs : |partialV P (partialV P (partialV P (fun q => Real.log (O q)))) p| ≤
        |(partialV P)^[3] (fun q => Real.log (O q)+2*c*φ q) p|+
        2*|partialV P (partialV P (partialV P φ)) p| := by
      have HE : partialV P (partialV P (partialV P (fun q => Real.log (O q)))) p =
          (partialV P)^[3] (fun q => Real.log (O q)+2*c*φ q) p-
            2*c*partialV P (partialV P (partialV P φ)) p := by
        linarith only [heq p hp]
      rw [HE]
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact add_le_add le_rfl (by
        have HH := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcn (abs_nonneg (partialV P (partialV P (partialV P φ)) p)))
          (by norm_num : (0:ℝ) ≤ 2)
        simpa only [mul_assoc,one_mul] using HH)
    have hw := mul_le_mul_of_nonneg_left hx
      (by positivity : 0 ≤ |p.2|^((n:ℝ)-2)*|uCurve c Λ (-|p.2|^(2*n))|^(-1/2:ℝ))
    have hws := mul_le_mul_of_nonneg_left hw hS
    nlinarith only [habs,hs,hc0,hws,mul_nonneg hS (by positivity : 0 ≤ |p.2|^((n:ℝ)-2)*|uCurve c Λ (-|p.2|^(2*n))|^(-1/2:ℝ)),
      mul_nonneg hC (by positivity : 0 ≤ |p.2|^((n:ℝ)-3)*|p.1|^(-1/2:ℝ))]
  · refine ⟨fun p => F p-2*c*H p,hF.sub (hH.const_mul (2*c)),?_⟩
    intro p hp
    change F p-2*c*H p=_
    rw [eF hp,eH hp,heq p hp]
    ring

end CriticalCollapse.B0ChainARecovery.Prio3
