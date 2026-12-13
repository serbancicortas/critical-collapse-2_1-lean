module

public import CriticalCollapse.Proofs.RrChainD.GWholeConeBackground
public import CriticalCollapse.Proofs.RrChainD.OutgoingJetWeights
public import CriticalCollapse.Proofs.RrChainD.JDataActual
public import CriticalCollapse.Proofs.RrChainC.DTOutgoingBounds

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Elem GammaCe Rrx294 RrChainB RrChainC

/-- STRIP2-CLOSE §§3.2–3.3 and STRIP2J-CLOSE §2.1. The actual
Definition 6.1 outgoing data in the renormalized chart obey all the
lower radius, scalar and lapse weights and the third-lapse weight
with its explicit terminal-scale loss. The estimates use the literal
pulled-back outgoing derivative on the closed cone. -/
theorem strip2GJ_actualConeJetBounds (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, U ≤ 1 ∧ ∃ epsB > 0, epsB ≤ 1/16 ∧
    ∃ K ≥ (1 : ℝ), ∃ C ≥ (1 : ℝ),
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
    let γ := fun x => E.OmegaSq (uEps eps,x)/partialV E.domain E.radius (uEps eps,x)
    let w := tildeV eps a T γ
    let wE := w vE
    let δ := hatDerivative (coneLogJacobian E a) I
    let RE := fun x => E.radiusEps (uEps eps,x)
    let FE := fun x => E.phiEps (uEps eps,x)
    let LE := fun x => Real.log (E.OmegaEpsSq (uEps eps,x)/(2*T^a/γ x)^(eps*(2-eps)))
    wE < 0 ∧ |wE| ≤ 1 ∧ |wE| ≤ K*T^((a+2)/(2*m)) ∧
    |wE|^(m/(a+2)) ≤ K*T^((1 : ℝ)/2) ∧
    ∀ V ∈ Icc vE 0,
      let W := |w V|
      |(δ^[1] RE) V| ≤ C*(T^(a+2)+W^(2*m-1)) ∧
      |(δ^[2] RE) V| ≤ C*(T^(2*a+3)+T^(a+2)*W^(m-1-m/(a+2))+W^(2*m-2)) ∧
      |(δ^[3] RE) V| ≤ C*(T^(3*a+4)+T^(a+2)*W^(m-2-m/(a+2))+W^(2*m-3)) ∧
      |(δ^[1] FE) V| ≤ C*(T^(a+1)+W^(m-1)*T^(-(1 : ℝ)/2)) ∧
      |(δ^[2] FE) V| ≤ C*(T^(2*a+2)+W^(m-2)*T^(-(1 : ℝ)/2)) ∧
      |(δ^[3] FE) V| ≤ C*(T^(3*a+3)+W^(m-3)*T^(-(1 : ℝ)/2)+W^(m-2-m/(a+2))*T^(a+1)) ∧
      |(δ^[1] LE) V| ≤ C*(T^(a+1)+W^(m-1-m/(a+2))) ∧
      |(δ^[2] LE) V| ≤ C*(T^(2*a+2)+W^(m-2-m/(a+2))) ∧
      |(δ^[3] LE) V| ≤ C*(T^(-(1/(4*m-2)))*
        (T^(3*a+3)+W^(m-2-m/(a+2))+W^(m-3)*T^(-(1 : ℝ)/2))) := by
  obtain ⟨U,hU,hU1,epsB,hepsB,hepsB1,B,hB,K,hK,C,hC,Hraw⟩ :=
    strip2G_wholeConeBackground n hn Λ hΛ A hA
  let q := (2*(n : ℝ)-1)/(2*(n : ℝ))
  let m0 := (n : ℝ)
  have hm0 : 4 ≤ m0 := by dsimp [m0]; exact_mod_cast hn
  have hq : (3/4 : ℝ) ≤ q := by
    change (3/4 : ℝ) ≤ (2*m0-1)/(2*m0)
    rw [le_div_iff₀ (by linarith only [hm0])]
    linarith only [hm0]
  obtain ⟨G,hG,HG⟩ := strip2Dt_actualOutgoingBounds (m := m0) hC hB hK hm0
  obtain ⟨UJ,hUJ,_,HJ⟩ := strip2J_actualThirdLapseBound (a := q) (m := m0) hC hB hK hq hm0
  let J := 240*B^3*C^9*B^(2*m0)
  let H := 1+G+J
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hH : 1 ≤ H := by dsimp [H]; linarith
  have hGH : G ≤ H := by dsimp [H]; linarith only [hJ]
  have hJH : J ≤ H := by dsimp [H]; linarith only [hG]
  refine ⟨min U UJ,lt_min hU hUJ,(min_le_left _ _).trans hU1,
    epsB,hepsB,hepsB1,K,hK,H,hH,?_⟩
  intro c hc uIn huIn eps heps hu V0 hV0 D E S hSol hData hCurve hRadius hScalar hLapse
    a m T vE I γ w wE δ RE FE LE
  have hTpos : 0 < T := abs_pos.mpr D.ha.ne
  have hTS : T ≤ min U UJ := by
    change |uEps eps| ≤ min U UJ
    rw [abs_of_neg D.ha]
    linarith only [huIn.1,hu]
  have heps1 : eps ≤ 1 := heps.2.trans (hepsB1.trans (by norm_num))
  have ha : (3/4 : ℝ) ≤ a := (Phia285.canonicalParameter_bounds hn hc).1
  have raw := Hraw c hc uIn ⟨by linarith [huIn.1,min_le_left U UJ],huIn.2⟩ eps heps hu
    V0 hV0 D E hSol hData hCurve hRadius hScalar hLapse
  obtain ⟨hwneg,hw1,hwWidth,hwPower,raw⟩ := raw
  refine ⟨hwneg,hw1,hwWidth,hwPower,?_⟩
  intro V hV W
  have hVI : V ∈ I := ⟨hV.1,hV.2.trans hV0⟩
  obtain ⟨hV1,hVw,hVp,hJac,hCoord,hSize,rlo,rhi,r2,r3,f1,f2,f3,l1,l2,l3⟩ := raw V hV
  have r1 : derivWithin (fun x => E.radius (uEps eps,x)) I V =
      partialV E.domain E.radius (uEps eps,V) :=
    (trace_hasDerivWithinAt E.cone (E.solution.2.2.2.1.differentiableOn
      (by norm_num) _ (E.cone V hVI))).derivWithin (uniqueDiffOn_Icc E.hVCV0 V hVI)
  have r1lo : _ / C ≤ derivWithin (fun x => E.radius (uEps eps,x)) I V := r1.symm ▸ rlo
  have r1hi : derivWithin (fun x => E.radius (uEps eps,x)) I V ≤ C*_ := r1.symm ▸ rhi
  have eq2 (f : ℝ → ℝ) : iteratedDerivWithin 2 f I V = derivWithin (derivWithin f I) I V := by
    rw [iteratedDerivWithin_eq_iterate]
    rfl
  have eq3 (f : ℝ → ℝ) : iteratedDerivWithin 3 f I V =
      derivWithin (derivWithin (derivWithin f I) I) I V := by
    rw [iteratedDerivWithin_eq_iterate]
    rfl
  have rawR2 := r2
  have rawF1 := f1
  have rawF2 := f2
  rw [eq2] at rawR2 rawF2 l2
  rw [eq3] at r3 f3 l3
  rw [iteratedDerivWithin_one] at rawF1 l1
  have g := HG E hVI (hTS.trans ((min_le_left _ _).trans hU1)) hV1
    ha heps.1.le heps1 hVp hJac hCoord
    ⟨hSize,r1lo,r1hi,rawR2,r3,rawF1,rawF2,f3,l1,l2⟩
  have hEq (f : ℝ → ℝ) (k : ℕ) :
      ((outgoingDerivative eps a T γ I)^[k] f) V = (δ^[k] f) V :=
    strip2G_outgoingDerivative_eq_hat (a := a) E f k hVI
  obtain ⟨gr1,gr2,gr3,gf1,gf2,gf3,gl1,gl2⟩ := g
  rw [hEq RE 1] at gr1
  rw [hEq RE 2] at gr2
  rw [hEq RE 3] at gr3
  rw [hEq FE 1] at gf1
  rw [hEq FE 2] at gf2
  rw [hEq FE 3] at gf3
  rw [hEq LE 1] at gl1
  rw [hEq LE 2] at gl2
  have up {x y : ℝ} (hx : x ≤ G*y) (hy : 0 ≤ y) : x ≤ H*y :=
    hx.trans (mul_le_mul_of_nonneg_right hGH hy)
  refine ⟨up gr1 (by positivity),up gr2 (by positivity),up gr3 (by positivity),
    up gf1 (by positivity),up gf2 (by positivity),up gf3 (by positivity),
    up gl1 (by positivity),up gl2 (by positivity),?_⟩
  have aq : a = q := hc
  rw [← aq] at HJ
  rw [strip2G_traceJets E.hVCV0 E.solution.2.1 E.solution.2.2.2.1 E.cone (by norm_num : 2 ≤ 4) V hVI] at r2
  rw [strip2G_traceJets E.hVCV0 E.solution.2.1 E.solution.2.2.2.2.1 E.cone (by norm_num : 1 ≤ 3) V hVI] at f1
  rw [strip2G_traceJets E.hVCV0 E.solution.2.1 E.solution.2.2.2.2.1 E.cone (by norm_num : 2 ≤ 3) V hVI] at f2
  have j := HJ E hVI (hTS.trans (min_le_right _ _)) hV1 heps.1.le heps1
    hVw hJac ⟨hSize,rlo,r2,f1,f2,l1,l2,l3⟩
  have hw := strip2J_thirdLapseDatum_weightTransfer hB hTpos.le (abs_nonneg V) (abs_nonneg (w V))
    ha hm0 hCoord
  have hJu : 0 ≤ 240*B^3*C^9 := by positivity
  let P := fun x : ℝ => T^(-(1/(4*m-2)))*
    (T^(3*a+3)+x^(m-2-m/(a+2))+x^(m-3)*T^(-(1 : ℝ)/2))
  calc
    |(δ^[3] LE) V| ≤ (240*B^3*C^9)*P |V| := by
      have j' : |δ (δ (δ LE)) V| ≤ (240*B^3*C^9)*T^(-(1/(4*m-2)))*
          (T^(3*a+3)+|V|^(m-2-m/(a+2))+|V|^(m-3)*T^(-(1 : ℝ)/2)) := j
      change |δ (δ (δ LE)) V| ≤ _
      exact j'.trans_eq (by dsimp only [P]; rw [mul_assoc])
    _ ≤ (240*B^3*C^9)*(B^(2*m)*P W) := mul_le_mul_of_nonneg_left hw hJu
    _ = J*(P W) := by dsimp only [J]; ring
    _ ≤ H*(P W) := mul_le_mul_of_nonneg_right hJH (by dsimp [P]; positivity)

end CriticalCollapse.RrChainD
