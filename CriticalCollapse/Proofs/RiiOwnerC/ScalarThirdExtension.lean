module

public import CriticalCollapse.Proofs.RiiOwnerC.CanonicalSource
public import CriticalCollapse.Proofs.RiiOwnerB.MovingSourceIntegrals

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set MeasureTheory

/-- Continuous-coefficient assembly for graph node RII-D3PHI
(RII-MAIN-GAPS 7.4): the seven extended source jets construct the literal
second differentiated integrand on the frozen chart. The extended solution
need not be differentiable; all differentiations stay within Region II. -/
theorem scalarThird_integrand_continuous_extension {n : ℕ} (hn : 4 ≤ n)
    {c Λ uIn : ℝ} (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) (hΛ : Λ < 0)
    {Ω2 r φ R0 H0 H1 H2 P0 P1 P2 : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (regionIIV n c Λ uIn) Ω2 r φ)
    (hR : ContinuousOn R0 (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hH0 : ContinuousOn H0 (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hH1 : ContinuousOn H1 (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hH2 : ContinuousOn H2 (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hP0 : ContinuousOn P0 (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hP1 : ContinuousOn P1 (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hP2 : ContinuousOn P2 (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hpos : ∀ p ∈ regionIIV n c Λ uIn ∪ coneC0Minus uIn, 0 < R0 p)
    (eR : EqOn R0 r (regionIIV n c Λ uIn))
    (eH0 : EqOn H0 (partialV (regionIIV n c Λ uIn) r) (regionIIV n c Λ uIn))
    (eH1 : EqOn H1 (partialV (regionIIV n c Λ uIn)
      (partialV (regionIIV n c Λ uIn) r)) (regionIIV n c Λ uIn))
    (eH2 : EqOn H2 (partialV (regionIIV n c Λ uIn)
      (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) r))) (regionIIV n c Λ uIn))
    (eP0 : EqOn P0 (partialU (regionIIV n c Λ uIn) φ) (regionIIV n c Λ uIn))
    (eP1 : EqOn P1 (partialU (regionIIV n c Λ uIn)
      (partialV (regionIIV n c Λ uIn) φ)) (regionIIV n c Λ uIn))
    (eP2 : EqOn P2 (partialU (regionIIV n c Λ uIn)
      (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) φ))) (regionIIV n c Λ uIn)) :
    ∃ G : ℝ × ℝ → ℝ,
      ContinuousOn G (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn G (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn)
        (fun q => (1/(2*Real.sqrt (r q))) * partialV (regionIIV n c Λ uIn) r q *
          partialU (regionIIV n c Λ uIn) φ q))) (regionIIV n c Λ uIn) := by
  let G := fun p =>
    ((3/8:ℝ)*(R0 p)^(-5/2:ℝ)*(H0 p)^2 - (1/4:ℝ)*(R0 p)^(-3/2:ℝ)*H1 p)*H0 p*P0 p -
    (1/2:ℝ)*(R0 p)^(-3/2:ℝ)*H0 p*(H1 p*P0 p + H0 p*P1 p) +
    ((1/2:ℝ)*(R0 p)^(-1/2:ℝ))*(H2 p*P0 p + 2*H1 p*P1 p + H0 p*P2 p)
  have hp (a : ℝ) : ContinuousOn (fun p => (R0 p)^a) (regionIIV n c Λ uIn ∪ coneC0Minus uIn) :=
    hR.rpow_const (fun p hp => Or.inl (hpos p hp).ne')
  refine ⟨G, ?_, ?_⟩
  · exact ((((((hp (-5/2)).const_mul (3/8)).mul (hH0.pow 2)).sub
      (((hp (-3/2)).const_mul (1/4)).mul hH1)).mul hH0).mul hP0).sub
      (((((hp (-3/2)).const_mul (1/2)).mul hH0).mul ((hH1.mul hP0).add (hH0.mul hP1)))) |>.add
      (((hp (-1/2)).const_mul (1/2)).mul (((hH2.mul hP0).add ((hH1.const_mul 2).mul hP1)).add (hH0.mul hP2)))
  · intro p hp
    dsimp only [G]
    rw [eR hp, eH0 hp, eH1 hp, eH2 hp, eP0 hp, eP1 hp, eP2 hp]
    exact (riiD3Phi_integrand_source hn hc hΛ hsol
      (fun q hq => eR hq ▸ hpos q (Or.inl hq)) hp).symm

/-- Auxiliary dominated-continuity assembly for RII-D3PHI (RII-MAIN-GAPS
7.4): a bounded continuous extension of the literal integrand gives the joint
continuous extension of I3, using the landed moving-interval theorem. -/
theorem scalarThird_integral_continuous_extension {n : ℕ} (hn : 4 ≤ n)
    {c Λ uIn : ℝ} (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) (hΛ : Λ < 0)
    {g G : ℝ × ℝ → ℝ} {M : ℝ}
    (hG : ContinuousOn G (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (he : EqOn G g (regionIIV n c Λ uIn))
    (hbound : ∀ p ∈ regionIIV n c Λ uIn ∪ coneC0Minus uIn, ‖G p‖ ≤ M) :
    ∃ I : ℝ × ℝ → ℝ,
      ContinuousOn I (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn I (fun p => ∫ t in uCurve c Λ (-|p.2|^(2*n))..p.1, g (t,p.2)) (regionIIV n c Λ uIn) := by
  let I := fun p : ℝ × ℝ => -(∫ t in p.1..uCurve c Λ (-|p.2|^(2*n)), G (t,p.2))
  refine ⟨I, (RiiOwnerB.regionII_moving_integral_continuous hn hc hΛ hG hbound
    (integrableOn_const (s := Ioo uIn 0) (hs := measure_Ioo_lt_top.ne))).neg, ?_⟩
  intro p hp
  dsimp only [I]
  rw [← intervalIntegral.integral_symm]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_ge (RiiOwnerB.regionIIV_horizontal hn hc hΛ hp).1] at ht
  exact he ((RiiOwnerB.regionIIV_horizontal hn hc hΛ hp).2 t ht)

end CriticalCollapse.RiiOwnerC
