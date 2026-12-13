module

public import CriticalCollapse.Proofs.RrChainD.GWholeConeScalar
public import CriticalCollapse.Proofs.RrChainD.GWholeConeLowerLapse
public import CriticalCollapse.Proofs.RrChainD.GConeRadiusJets
public import CriticalCollapse.Proofs.RrChainD.JWholeConeLapse
public import CriticalCollapse.Proofs.RrChainA.SourceOutgoingWeights

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Elem GammaCe Rrx294 RrChainC

/-- STRIP2-CLOSE §§3.1–3.3 and STRIP2J-CLOSE §2.1. All raw background
jets needed by the G and J outgoing data transfers hold on the actual
closed cone with one coefficient. The chart width and Jacobian comparisons
are part of the output. The physical chart identities are imposed only
on the original background fields at negative V, where the chart is defined. -/
theorem strip2G_wholeConeBackground (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, U ≤ 1 ∧ ∃ epsB > 0, epsB ≤ 1/16 ∧
    ∃ B ≥ (1 : ℝ), ∃ K ≥ (1 : ℝ), ∃ C ≥ (1 : ℝ),
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → ∀ uIn ∈ Ico (-U) 0,
    ∀ eps ∈ Ioc (0 : ℝ) epsB, uIn ≤ uEps eps → ∀ V0 : ℝ, 0 ≤ V0 →
    ∀ (D : NonCollapsingInteriorData (uEps eps) eps Λ)
      (E : NonCollapsingExteriorData D (epsilonSeam c Λ eps) (epsilonVSeam n c Λ eps) V0),
    let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
    IsDoubleNullSolution 2 Λ S D.OmegaSq D.radius D.phi →
    HasCenterData S (phiCenterLog c) D.OmegaSq D.radius D.phi →
    HasCurveCData c Λ uIn (regionI c Λ uIn) A D.OmegaSq D.radius D.phi →
    (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
      E.radius (uEps eps,V) = D.radius (Eiib299.chartW n (uEps eps,V))) →
    (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
      E.phi (uEps eps,V) = D.phi (Eiib299.chartW n (uEps eps,V))) →
    (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
      E.OmegaSq (uEps eps,V) = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*
        D.OmegaSq (Eiib299.chartW n (uEps eps,V))) →
    let a := c^2
    let m := (n : ℝ)
    let T := |uEps eps|
    let vE := epsilonVSeam n c Λ eps
    let I := Icc vE V0
    let w := tildeV eps a T (fun x => E.OmegaSq (uEps eps,x)/partialV E.domain E.radius (uEps eps,x))
    let wE := w vE
    wE < 0 ∧ |wE| ≤ 1 ∧ |wE| ≤ K*T^((a+2)/(2*m)) ∧
    |wE|^(m/(a+2)) ≤ K*T^((1 : ℝ)/2) ∧
    ∀ V ∈ Icc vE 0,
      let W := |V|
      let R := fun x => E.radius (uEps eps,x)
      let F := fun x => E.phi (uEps eps,x)
      let L := fun x => Real.log (E.OmegaSq (uEps eps,x))
      let D0 := T^(a+2)+W^(2*m-1)
      |V| ≤ 1 ∧ |V| ≤ K*T^((a+2)/(2*m)) ∧ |V|^(m/(a+2)) ≤ K*T^((1 : ℝ)/2) ∧
      Real.exp (-coneLogJacobian E a V) ≤ B ∧ |V| ≤ B*|w V| ∧
      |R V| ≤ C*T ∧
      D0/C ≤ partialV E.domain E.radius (uEps eps,V) ∧
      partialV E.domain E.radius (uEps eps,V) ≤ C*D0 ∧
      |iteratedDerivWithin 2 R I V| ≤ C*(T^(2*a+3)+T^(a+2)*W^(m-1-m/(a+2))+W^(2*m-2)) ∧
      |iteratedDerivWithin 3 R I V| ≤ C*(T^(3*a+4)+T^(a+2)*W^(m-2-m/(a+2))+W^(2*m-3)) ∧
      |iteratedDerivWithin 1 F I V| ≤ C*(T^(a+1)+W^(m-1)*T^(-(1 : ℝ)/2)) ∧
      |iteratedDerivWithin 2 F I V| ≤ C*(T^(2*a+2)+W^(m-2)*T^(-(1 : ℝ)/2)) ∧
      |iteratedDerivWithin 3 F I V| ≤ C*(T^(3*a+3)+W^(m-3)*T^(-(1 : ℝ)/2)+W^(m-2-m/(a+2))*T^(a+1)) ∧
      |iteratedDerivWithin 1 L I V| ≤ C*(T^(a+1)+W^(m-1-m/(a+2))) ∧
      |iteratedDerivWithin 2 L I V| ≤ C*(T^(2*a+2)+W^(m-2-m/(a+2))) ∧
      |iteratedDerivWithin 3 L I V| ≤ C*(T^(3*a+3)+W^(m-2-m/(a+2))+W^(m-3)*T^(-(1 : ℝ)/2)) := by
  obtain ⟨UW,hUW,hUW1,eW,heW,heW1,B,hB,K,hK,HW⟩ := strip2G_actualWidth n hn Λ hΛ
  obtain ⟨UR,hUR,_,CR,hCR,HR⟩ := RrChainA.rr651_sourceOutgoingWeights n hn Λ hΛ
  obtain ⟨US,hUS,eS,heS,CS,hCS,HS⟩ := strip2G_wholeConeScalar n hn Λ hΛ A hA
  obtain ⟨UL,hUL,_,eL,heL,CL,hCL,HL⟩ := strip2G_wholeConeLowerLapse n hn Λ hΛ A hA
  obtain ⟨UJ,hUJ,_,eJ,heJ,CJ,hCJ,HJ⟩ := strip2J_wholeConeThirdLapse n hn Λ hΛ A hA
  obtain ⟨U,hU,hCuts⟩ := RiiOwnerA.common_positive_cutoff [UW,UR,US,UL,UJ] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)
  obtain ⟨epsB,hepsB,hEps⟩ := RiiOwnerA.common_positive_cutoff [eW,eS,eL,eJ] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption)
  let M := CR+CS+CL+CJ
  let MR := max M (2*(M^2+M^3))
  let M3 := 5*MR^2+72*MR^3*K^6
  let C := MR+M3
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hMR : M ≤ MR := le_max_left _ _
  have hMR0 : 0 ≤ MR := zero_le_one.trans (hM.trans hMR)
  have hM3 : 0 ≤ M3 := by dsimp [M3]; positivity
  have hMRC : MR ≤ C := le_add_of_nonneg_right hM3
  have hC : 1 ≤ C := hM.trans (hMR.trans hMRC)
  have hU1 : U ≤ 1 := (hCuts UW (by simp)).trans hUW1
  refine ⟨U,hU,hU1,epsB,hepsB,(hEps eW (by simp)).trans heW1,B,hB,K,hK,C,hC,?_⟩
  intro c hc uIn huIn eps heps hu V0 hV0 D E S hSol hData hCurve hRadius hScalar hLapse a m T vE I w wE
  have cut {Z : ℝ} (hz : Z ∈ [UW,UR,US,UL,UJ]) : uIn ∈ Ico (-Z) 0 :=
    ⟨by linarith only [huIn.1,hCuts Z hz],huIn.2⟩
  have ecut {e : ℝ} (he : e ∈ [eW,eS,eL,eJ]) : eps ∈ Ioc (0 : ℝ) e :=
    ⟨heps.1,heps.2.trans (hEps e he)⟩
  have Hwidth := HW c eps uIn V0 hc heps.1 (ecut (by simp)).2 (cut (by simp))
    hu hV0 D E hSol hData hRadius hLapse
  have Hr := HR c hc uIn (cut (by simp)) eps heps.1 hu V0 hV0 D E hSol hData hRadius hLapse
  have Hs := HS c hc uIn (cut (by simp)) eps (ecut (by simp)) hu V0 hV0 D E hSol hData hCurve hRadius hScalar
  have Hl := HL c hc uIn (cut (by simp)) eps (ecut (by simp)) hu V0 hV0 D E hSol hData hCurve hRadius hLapse
  have Hj := HJ c hc uIn (cut (by simp)) eps (ecut (by simp)) hu V0 hV0 D E hSol hData hCurve hRadius hLapse
  have hT1 : T ≤ 1 := by
    dsimp [T]
    rw [abs_of_neg D.ha]
    linarith only [huIn.1,hu,hU1]
  have ha : (3/4 : ℝ) ≤ a := (Phia285.canonicalParameter_bounds hn hc).1
  have hm : 4 ≤ m := by dsimp [m]; exact_mod_cast hn
  obtain ⟨hwneg,hw1,hwWidth,hwPower,hVWidth⟩ := Hwidth
  refine ⟨hwneg,hw1,hwWidth,hwPower,?_⟩
  intro V hV W R F L D0
  have hVI : V ∈ I := ⟨hV.1,hV.2.trans hV0⟩
  obtain ⟨hV1,hVw,hVp,hJac,hCoord⟩ := hVWidth V hV
  obtain ⟨f1,f2,f3,hSize⟩ := Hs V hV
  obtain ⟨l1,l2⟩ := Hl V hV
  obtain ⟨rlo,rhi⟩ := (Hr V hV).2
  have up {x b y d : ℝ} (hb : b ≤ d) (hy : 0 ≤ y) (hx : x ≤ b*y) : x ≤ d*y :=
    hx.trans (mul_le_mul_of_nonneg_right hb hy)
  have hCRM : CR ≤ M := by dsimp [M]; linarith
  have hCSM : CS ≤ M := by dsimp [M]; linarith
  have hCLM : CL ≤ M := by dsimp [M]; linarith
  have hCJM : CJ ≤ M := by dsimp [M]; linarith
  have hMC : M ≤ C := hMR.trans hMRC
  have hSizeM : |R V| ≤ M*T := by
    exact hSize.trans (le_mul_of_one_le_left (abs_nonneg _) hM)
  have rad := strip2G_coneRadiusJets E hVI hT1 hV1 ha hm hK hM hVp hSizeM
    (up hCRM (by positivity) rhi) (up hCSM (by positivity) f1) (up hCSM (by positivity) f2)
    (up hCLM (by positivity) l1) (up hCLM (by positivity) l2)
  have hLower : D0/C ≤ partialV E.domain E.radius (uEps eps,V) := by
    rw [div_eq_mul_inv,mul_comm]
    exact (mul_le_mul_of_nonneg_right (inv_anti₀ (zero_lt_one.trans_le hCR)
      (hCRM.trans hMC)) (show 0 ≤ D0 by positivity)).trans rlo
  exact ⟨hV1,hVw,hVp,hJac,hCoord,up hMC (abs_nonneg _) hSizeM,hLower,
    up (hCRM.trans hMC) (by positivity) rhi,
    up hMRC (by positivity) rad.1,up (le_add_of_nonneg_left (by positivity : 0 ≤ MR)) (by positivity) rad.2,
    up (hCSM.trans hMC) (by positivity) f1,up (hCSM.trans hMC) (by positivity) f2,
    up (hCSM.trans hMC) (by positivity) f3,up (hCLM.trans hMC) (by positivity) l1,
    up (hCLM.trans hMC) (by positivity) l2,up (hCJM.trans hMC) (by positivity) (Hj V hV)⟩

end CriticalCollapse.RrChainD
