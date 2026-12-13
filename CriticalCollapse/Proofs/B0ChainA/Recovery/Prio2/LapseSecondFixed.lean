module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio2.C0Contracts
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio2.EarlierContracts
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio2.ActualChart
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio2.LapseSecondTrace
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio2.LapseSecondTraceExtension
public import CriticalCollapse.Proofs.RiiOwnerC.LapseMixedSource
public import CriticalCollapse.Proofs.RiiOwnerC.LapseSecondIntegralSource

@[expose] public section

namespace CriticalCollapse.B0ChainARecovery.Prio2

open Set DoubleNull

/-- Graph node P:main-proposition-region-ii#lapse-second-derivatives
(arXiv v1 L.1806--1764): all three bounds and both joint extensions at a
fixed canonical sign. All complete predecessor conclusions are proved and
instantiated on the same actual source fields. -/
theorem lapseSecond_fixedC (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) (c : ℝ) (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω2 (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      0 < C ∧
        (∀ p ∈ (regionIIV n c Λ uIn),
          let l := fun q => Real.log (O q)
          let uC := uCurve c Λ (-|p.2| ^ (2*n))
          |partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) l) p| ≤ C *
            (|p.1| ^ (c^2) + |p.2| ^ ((n:ℝ)-1) * |p.1| ^ (-3/2 : ℝ)) ∧
          |partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) l) (uC,p.2)| ≤ C *
            |p.2| ^ ((n:ℝ)-2) * |uC| ^ (-1/2 : ℝ) ∧
          |partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) l) p| ≤ C *
            (|p.1| ^ (2*c^2+2) + |p.2| ^ ((n:ℝ)-2) * |uC| ^ (-1/2 : ℝ))) ∧
        ∃ F G : ℝ × ℝ → ℝ,
          let l := fun q => Real.log (O q)
          ContinuousOn F ((regionIIV n c Λ uIn) ∪ coneC0Minus uIn) ∧ ContinuousOn G ((regionIIV n c Λ uIn) ∪ coneC0Minus uIn) ∧
          EqOn F (partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) l)) (regionIIV n c Λ uIn) ∧ EqOn G (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) l)) (regionIIV n c Λ uIn) := by

  obtain ⟨U0,hU0,C0,hC0,H0⟩ := c0Contracts_of_centerData n hn Λ hΛ A hA
  obtain ⟨Uv,hUv,Cv,hCv,Hv⟩ := lapseV_contract n hn Λ hΛ A hA
  obtain ⟨U1,hU1,C1,hC1,H1⟩ := scalarFirst_contract n hn Λ hΛ A hA
  obtain ⟨U2,hU2,C2,hC2,H2⟩ := scalarSecond_contract n hn Λ hΛ A hA
  obtain ⟨Ud,hUd,Cd,hCd,Hd⟩ := duPhi_contract n hn Λ hΛ A hA
  obtain ⟨Ug,hUg,Hg⟩ := actual_chart_smooth n hn Λ hΛ
  obtain ⟨Ut,hUt,T,hT,Ht⟩ := lapseSecond_trace_fixedC n hn Λ hΛ A hA c hc
  let K := Classical.choose (RiiOwnerC.regionII_monomial_geometry n hn Λ hΛ)
  have hK : 0 < K := (Classical.choose_spec (RiiOwnerC.regionII_monomial_geometry n hn Λ hΛ)).1
  let Bm := 1+|C0|+|1+Cd|+|C1|
  let CM := |Λ|/2*Bm+Bm^2
  let Bi := 1+|Λ/2|+|C0|+|Cv|+|1+Cd|+|C1|+|C2*(C0⁻¹)^(-1/2:ℝ)|
  let CI := 3*Bi^3*48*(1+K)^(2*(n:ℝ))
  let C := CM+T+CI
  have hCM : 0 < CM := by dsimp [CM,Bm]; positivity
  have hCI : 0 < CI := by dsimp [CI,Bi]; positivity
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,U0,Uv,U1,U2,Ud,Ug,Ut] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U,hU,C,by dsimp [C]; positivity,?_⟩
  intro uIn huIn Ω2 r φ D hSol hData hCurve R O Φ
  have hu0 : uIn ∈ Ico (-U0) 0 := ⟨by linarith [huIn.1,HU U0 (by simp)],huIn.2⟩
  have huv : uIn ∈ Ico (-Uv) 0 := ⟨by linarith [huIn.1,HU Uv (by simp)],huIn.2⟩
  have hu1 : uIn ∈ Ico (-U1) 0 := ⟨by linarith [huIn.1,HU U1 (by simp)],huIn.2⟩
  have hu2 : uIn ∈ Ico (-U2) 0 := ⟨by linarith [huIn.1,HU U2 (by simp)],huIn.2⟩
  have hud : uIn ∈ Ico (-Ud) 0 := ⟨by linarith [huIn.1,HU Ud (by simp)],huIn.2⟩
  have hug : uIn ∈ Ico (-Ug) 0 := ⟨by linarith [huIn.1,HU Ug (by simp)],huIn.2⟩
  have hut : uIn ∈ Ico (-Ut) 0 := ⟨by linarith [huIn.1,HU Ut (by simp)],huIn.2⟩
  have huOne : uIn ∈ Ico (-1:ℝ) 0 := ⟨by linarith [huIn.1,HU 1 (by simp)],huIn.2⟩
  have HC0 := H0 c hc uIn hu0 Ω2 r φ hSol hData hCurve
  have HV := Hv c hc uIn huv Ω2 r φ hSol hData hCurve
  have HF := H1 c hc uIn hu1 Ω2 r φ hSol hData hCurve
  have HS := H2 c hc uIn hu2 Ω2 r φ hSol hData hCurve
  have HD := Hd c hc uIn hud Ω2 r φ hSol hData hCurve
  have HG := Hg c hc uIn hug Ω2 r φ hSol hData
  have HT := Ht uIn hut Ω2 r φ hSol hData hCurve
  obtain ⟨_,hMixed,M,hMc,eM⟩ := RiiOwnerC.lapseSecond_mixed_of_sourceInputs
    n hn Λ hΛ C0 C1 Cd c hc uIn huOne O R Φ HG.1 HC0.1 HC0.2 HF HD
  obtain ⟨_,hIntegral,I,hIc,eI,hFormula⟩ := RiiOwnerC.lapseSecond_integral_of_sourceInputs
    n hn Λ hΛ C0 Cv C1 C2 Cd c hc uIn huOne O R Φ Ω2 HG.1 HG.2 HC0.1 HC0.2 HV HF HS HD
  let P := regionIIV n c Λ uIn
  have hsub : P ⊆ (fun p : ℝ × ℝ => (p.1,coordV n p.2)) ''
      (regionI c Λ uIn ∪ regionII c Λ uIn) := by
    rintro p ⟨q,hq,rfl⟩
    exact ⟨q,Or.inr hq,rfl⟩
  have hchart3 := Model2.isDoubleNullSolution_mono
    (RiiOwnerC.solution_all_orders HG.1 HG.2 3 (by omega)) hsub
    (RiiOwnerB.regionIIV_calculus hn hc hΛ).1
  obtain ⟨T0,hT0,eT0,_⟩ := lapseSecond_trace_extension hn hc hΛ huOne hT.le hchart3 HT
  have hCmC : CM ≤ C := by dsimp [C]; linarith
  have hTC : T ≤ C := by dsimp [C]; linarith
  have hCiC : T+CI ≤ C := by dsimp [C]; linarith
  refine ⟨by dsimp [C]; positivity,?_,M,(fun p => T0 p+I p),hMc,hT0.add hIc,eM,?_⟩
  · intro p hp
    refine ⟨(hMixed p hp).trans (mul_le_mul_of_nonneg_right hCmC (by positivity)),
      (HT p hp).trans ?_,?_⟩
    · simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hTC
        (show 0 ≤ |p.2|^((n:ℝ)-2)*|uCurve c Λ (-|p.2|^(2*n))|^(-1/2:ℝ) by positivity)
    · rw [hFormula p hp]
      have HI : |I p| ≤ CI*(|p.1|^(2*c^2+2)+
          |p.2|^((n:ℝ)-2)*|uCurve c Λ (-|p.2|^(2*n))|^(-1/2:ℝ)) := by
        rw [eI hp]
        exact hIntegral p hp
      have H := (abs_add_le _ _).trans (add_le_add (HT p hp) HI)
      apply H.trans
      have hnon : 0 ≤ |p.1|^(2*c^2+2) := by positivity
      have HH := mul_le_mul_of_nonneg_right hCiC
        (show 0 ≤ |p.1|^(2*c^2+2)+|p.2|^((n:ℝ)-2)*|uCurve c Λ (-|p.2|^(2*n))|^(-1/2:ℝ) by positivity)
      nlinarith only [HH,mul_nonneg hT.le hnon]
  · intro p hp
    dsimp only
    rw [eT0 hp]
    exact (hFormula p hp).symm

end CriticalCollapse.B0ChainARecovery.Prio2
