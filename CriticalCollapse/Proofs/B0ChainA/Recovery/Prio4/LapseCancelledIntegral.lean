module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio4.LapseSourceKernel
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio4.MatchingWidth
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedKernelIntegral
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedContinuity

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio4
open Set

/-- Actual cancelled-source integral at arXiv v1 L.1861--1813: the exact
horizontal integral has both admissible quantitative errors and a joint
continuous extension. All pointwise and continuity suppliers are proved
internally, with a common coefficient before signs, time and fields. -/
theorem lapseThird_cancelledIntegral (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω r φ →
      let P := regionIIV n c Λ uIn
      let O := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω (Eiib299.chartW n p)
      let Φ := fun p => φ (Eiib299.chartW n p)
      let g := partialU P ((partialV P)^[3] (fun q => Real.log (O q)+2*c*Φ q))
      let I := fun p : ℝ × ℝ => ∫ t in uCurve c Λ (-|p.2|^(2*n))..p.1, g (t,p.2)
      (∀ p ∈ P, |I p| ≤ C*(|p.1|^(3*c^2+3)+
        |p.2|^((n:ℝ)-2)*|uCurve c Λ (-|p.2|^(2*n))|^(-1/2:ℝ))) ∧
      ∃ F : ℝ × ℝ → ℝ, ContinuousOn F (P ∪ coneC0Minus uIn) ∧ EqOn F I P := by
  obtain ⟨UK,hUK,CK,hCK,HK⟩ := lapseThird_sourceKernel n hn Λ hΛ A hA
  obtain ⟨k,hk,Hk⟩ := matchingWidth_exact n hn Λ hΛ
  let C := CK*(17+8/k)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨min 1 UK,lt_min one_pos hUK,C,hC,?_⟩
  intro c hc uIn huIn Ω r φ D hSol hData hCurve P O Φ g I
  have huK : uIn ∈ Ico (-UK) 0 := ⟨by linarith [huIn.1,min_le_right (1:ℝ) UK],huIn.2⟩
  have huOne : uIn ∈ Ico (-1:ℝ) 0 := ⟨by linarith [huIn.1,min_le_left (1:ℝ) UK],huIn.2⟩
  obtain ⟨HB,G,hGc,hGe⟩ := HK c hc uIn huK Ω r φ hSol hData hCurve
  have hgeom := (Classical.choose_spec (RiiOwnerC.regionII_monomial_geometry n hn Λ hΛ)).2
  have hcurve (p : ℝ × ℝ) (hp : p ∈ P) := Hk c hc p.2
    ((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp).2.2.2
  constructor
  · intro p hp
    obtain ⟨hX,hX1,hY,hm,hmX,_⟩ := hgeom c hc uIn huOne p hp
    have hhor := RiiOwnerB.regionIIV_horizontal hn hc hΛ hp
    have ha : uCurve c Λ (-|p.2|^(2*n)) < 0 := SmallB151.uCurve_neg hΛ.ne
      (neg_neg_of_pos (pow_pos hY _)).ne
    have H := Prio3.combinedThird_integral_bound (n:ℝ) (by exact_mod_cast hn)
      hhor.1 ha hX1 hY hk hCK.le (hcurve p hp) (g:=fun t => g (t,p.2)) ?_
    · simpa only [← hc,C] using H
    · intro t ht
      have htneg : t < 0 := ht.2.trans_lt ha
      have H := HB (t,p.2) (hhor.2 t ht)
      dsimp only at H ⊢
      rw [hc] at H
      simpa only [abs_of_neg htneg] using H
  · exact Prio3.combinedThird_integral_extension hn hc hΛ huOne hk hCK.le hGc hGe HB
      (fun p hp => (hcurve p hp).le)

end CriticalCollapse.B0ChainARecovery.Prio4
