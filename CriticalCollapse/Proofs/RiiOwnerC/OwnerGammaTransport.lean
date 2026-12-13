module

public import CriticalCollapse.Proofs.RiiOwnerC.ClosedExtensionRegularity
public import CriticalCollapse.Proofs.Glim313.Main

@[expose] public section
namespace CriticalCollapse.RiiOwnerC.OwnerTransport
open Set Filter Topology Calc

/-- Continuous representatives that agree on Region II agree on its cone
as well. This identifies independently chosen owner extension witnesses. -/
theorem continuous_closed_eq {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ}
    (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) (hΛ : Λ < 0) {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hg : ContinuousOn g (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (he : EqOn f g (regionIIV n c Λ uIn)) :
    EqOn f g (regionIIV n c Λ uIn ∪ coneC0Minus uIn) := by
  intro p hp
  exact le_antisymm (RiiOwnerB.regionII_boundary_le hn hc hΛ hf hg (fun q hq => (he hq).le) p hp)
    (RiiOwnerB.regionII_boundary_le hn hc hΛ hg hf (fun q hq => (he hq).ge) p hp)

/-- The literal owner chart identification gives equality with each of the
three source pullbacks on the entire charted Region II, including its edges. -/
theorem closed_chart_field_eq {n : ℕ} (hn : 1 ≤ n) {c Λ uIn : ℝ}
    {Ω r φ O R Φ : ℝ × ℝ → ℝ}
    (hEq : ∀ p ∈ regionII c Λ uIn,
      R (p.1,coordV n p.2) = r p ∧ Φ (p.1,coordV n p.2) = φ p ∧
      O (p.1,coordV n p.2) = 2*(n:ℝ)*|coordV n p.2|^(2*(n:ℝ)-1)*Ω p) :
    EqOn O (fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω (Eiib299.chartW n p))
      (regionIIV n c Λ uIn) ∧
    EqOn R (fun p => r (Eiib299.chartW n p)) (regionIIV n c Λ uIn) ∧
    EqOn Φ (fun p => φ (Eiib299.chartW n p)) (regionIIV n c Λ uIn) := by
  have hinv (q : ℝ × ℝ) (hq : q ∈ regionII c Λ uIn) :
      Eiib299.chartW n (q.1,coordV n q.2) = q := by
    simp only [Eiib299.chartW,SmallB151.negPow_coordV hn hq.2.2.2.le,Prod.mk.eta]
  refine ⟨?_,?_,?_⟩
  all_goals
    rintro p ⟨q,hq,rfl⟩
    first
    | simpa only [hinv q hq] using (hEq q hq).2.2
    | simpa only [hinv q hq] using (hEq q hq).1
    | simpa only [hinv q hq] using (hEq q hq).2.1

/-- Agreement of the closed gamma with the original source gamma throughout
Region II; derivatives retain their distinct within domains. -/
theorem closed_gamma_matches {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ}
    (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) (hΛ : Λ < 0)
    {Ω r φ O R Φ : ℝ × ℝ → ℝ}
    (hClosed : IsDoubleNullSolution 3 Λ (regionIIV n c Λ uIn ∪ coneC0Minus uIn) O R Φ)
    (hEq : ∀ p ∈ regionII c Λ uIn,
      R (p.1,coordV n p.2) = r p ∧ Φ (p.1,coordV n p.2) = φ p ∧
      O (p.1,coordV n p.2) = 2*(n:ℝ)*|coordV n p.2|^(2*(n:ℝ)-1)*Ω p) :
    EqOn (fun p => O p/partialV (regionIIV n c Λ uIn ∪ coneC0Minus uIn) R p)
      (fun p => ((2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω (Eiib299.chartW n p)) /
        partialV (regionIIV n c Λ uIn) (fun q => r (Eiib299.chartW n q)) p)
      (regionIIV n c Λ uIn) := by
  obtain ⟨eO,eR,_⟩ := closed_chart_field_eq (by omega : 1 ≤ n) hEq
  intro p hp
  have eV := Model2.partialV_subset (subset_union_left : regionIIV n c Λ uIn ⊆
    regionIIV n c Λ uIn ∪ coneC0Minus uIn) (RiiOwnerB.regionIIV_calculus hn hc hΛ).1 hp
    (hClosed.2.2.2.1.differentiableOn (by norm_num) p (Or.inl hp))
  dsimp only
  rw [eO hp,← eV,partialV_congr eR hp]

/-- Identify the landed complete gamma-limit export with any positive
outgoing-radius closed representative of the SAME source solution. This is
a witness-transport helper for the frozen owner, with standing source A. -/
theorem owner_gamma_boundary (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω r φ →
      ∀ O R Φ : ℝ × ℝ → ℝ,
      let P := regionIIV n c Λ uIn ∪ coneC0Minus uIn
      IsDoubleNullSolution 3 Λ P O R Φ →
      (∀ p ∈ regionII c Λ uIn,
        R (p.1,coordV n p.2) = r p ∧ Φ (p.1,coordV n p.2) = φ p ∧
        O (p.1,coordV n p.2) = 2*(n:ℝ)*|coordV n p.2|^(2*(n:ℝ)-1)*Ω p) →
      (∀ p ∈ P, 0 < partialV P R p) →
      ∀ u ∈ Ico uIn 0,
        |O (u,0)/partialV P R (u,0)-4*(c^2+2)*|Λ|⁻¹*|u|^(-2:ℝ)| ≤
          C*(|4*(c^2+2)*|Λ|⁻¹*|u|^(-2:ℝ)| * |u|^(2-alphaC c)) := by
  obtain ⟨U,hU,C,hC,H⟩ := Glim313.c0MinusLimits n hn Λ hΛ A hA
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc uIn huIn Ω r φ D hSol hData hCurve O R Φ P hClosed hEq hVpos
  obtain ⟨_,γ0,e,hγ0,eγ0,he⟩ := H c hc uIn huIn Ω r φ hSol hData hCurve
  have hγ : ContinuousOn (fun p => O p/partialV P R p) P :=
    hClosed.2.2.1.continuousOn.div (contDiffOn_partialV hClosed.2.1 hClosed.2.2.2.1).continuousOn
      (fun p hp => (hVpos p hp).ne')
  have heq := continuous_closed_eq hn hc hΛ hγ hγ0
    (fun p hp => (closed_gamma_matches hn hc hΛ hClosed hEq hp).trans (eγ0 hp).symm)
  intro u hu
  have heq0 : O (u,0)/partialV P R (u,0) = γ0 (u,0) := heq (Or.inr ⟨hu.1,hu.2,rfl⟩)
  rw [heq0,(he u hu).2.1]
  have he0 := mul_le_mul_of_nonneg_left (he u hu).1
    (abs_nonneg (4*(c^2+2)*|Λ|⁻¹*|u|^(-2:ℝ)))
  rw [show (4*(c^2+2)*|Λ|⁻¹*|u|^(-2:ℝ))*(1+e u)-
      4*(c^2+2)*|Λ|⁻¹*|u|^(-2:ℝ) = (4*(c^2+2)*|Λ|⁻¹*|u|^(-2:ℝ))*e u by ring,abs_mul]
  simpa only [mul_left_comm,mul_assoc] using he0

end CriticalCollapse.RiiOwnerC.OwnerTransport
