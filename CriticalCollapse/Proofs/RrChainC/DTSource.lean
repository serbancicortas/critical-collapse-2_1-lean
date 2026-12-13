module

public import CriticalCollapse.Proofs.RrChainD.GWholeConeBackground
public import CriticalCollapse.Proofs.RrChainC.DTOutgoingBounds
public import CriticalCollapse.Proofs.RrChainC.Coordinate

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set Elem GammaCe Rrx294

/-- Graph node STRIP2-DT (STRIP2-CLOSE §§3.1–3.3 and §4.4).
All ten data products and the second-lapse quotient are bounded on the
closed outgoing cone. The renormalized V coordinate has the exact lapse
cancellation and the radius, scalar and lapse jet estimates in its
own weights. The standing curve-data constant precedes the cutoffs. -/
theorem strip2Dt (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ epsB > 0, ∃ C > 0,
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
    let F := fun x => (2*T^a/γ x)^(eps*(2-eps))
    let w := tildeV eps a T γ
    let δ := outgoingDerivative eps a T γ I
    let R := fun x => E.radius (uEps eps,x)
    let P := fun x => E.phi (uEps eps,x)
    let L := fun x => Real.log (E.OmegaSq (uEps eps,x))
    let RE := fun x => E.radiusEps (uEps eps,x)
    let PE := fun x => E.phiEps (uEps eps,x)
    let LE := fun x => Real.log (E.OmegaEpsSq (uEps eps,x)/F x)
    let d0 := fun W : ℝ => T^(a+2)+W^(2*m-1)
    let r2 := fun W : ℝ => T^(2*a+3)+T^(a+2)*W^(m-1-m/(a+2))+W^(2*m-2)
    let r3 := fun W : ℝ => T^(3*a+4)+T^(a+2)*W^(m-2-m/(a+2))+W^(2*m-3)
    let p1 := fun W : ℝ => T^(a+1)+W^(m-1)*T^(-(1 : ℝ)/2)
    let p2 := fun W : ℝ => T^(2*a+2)+W^(m-2)*T^(-(1 : ℝ)/2)
    let p3 := fun W : ℝ => T^(3*a+3)+W^(m-3)*T^(-(1 : ℝ)/2)+W^(m-2-m/(a+2))*T^(a+1)
    let l1 := fun W : ℝ => T^(a+1)+W^(m-1-m/(a+2))
    let l2 := fun W : ℝ => T^(2*a+2)+W^(m-2-m/(a+2))
    ∀ V ∈ Icc vE 0,
      let W := |V|
      let Ww := |w V|
      let r := R V
      let rv := derivWithin R I V
      let rvv := derivWithin (derivWithin R I) I V
      let p := derivWithin P I V
      let pp := derivWithin (derivWithin P I) I V
      let ell := derivWithin L I V
      (E.OmegaEpsSq (uEps eps,V)/F V = T^(-a*eps*(2-eps))*E.OmegaSq (uEps eps,V)) ∧
      (δ LE V = (F V)⁻¹*ell) ∧
      |r*p^2| ≤ C*r2 W ∧ |r*p^3/rv| ≤ C*p2 W ∧
      |rv*p^2| ≤ C*r3 W ∧ |r*p*pp| ≤ C*r3 W ∧
      |r*p^2*rvv/rv| ≤ C*r3 W ∧ |r^2*p^4/rv| ≤ C*r3 W ∧
      |p^3| ≤ C*p3 W ∧ |r*p^2*pp/rv| ≤ C*p3 W ∧
      |r*p^3*rvv/rv^2| ≤ C*p3 W ∧ |r^2*p^5/rv^2| ≤ C*p3 W ∧
      |r*p^2*ell/rv| ≤ C*l2 W ∧
      |(δ^[1] RE) V| ≤ C*d0 Ww ∧ |(δ^[2] RE) V| ≤ C*r2 Ww ∧ |(δ^[3] RE) V| ≤ C*r3 Ww ∧
      |(δ^[1] PE) V| ≤ C*p1 Ww ∧ |(δ^[2] PE) V| ≤ C*p2 Ww ∧ |(δ^[3] PE) V| ≤ C*p3 Ww ∧
      |(δ^[1] LE) V| ≤ C*l1 Ww ∧ |(δ^[2] LE) V| ≤ C*l2 Ww := by
  obtain ⟨U,hU,hU1,epsB,hE,hE1,B,hB,K,hK,C0,hC0,H⟩ :=
    RrChainD.strip2G_wholeConeBackground n hn Λ hΛ A hA
  have hm : (4 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨M,hM,HM⟩ := strip2Dt_uniformPowerProducts hK
  obtain ⟨J,hJ,HJ⟩ := strip2Dt_actualOutgoingBounds hC0 hB hK hm
  let C := max (M*C0^9) J
  have hC : 0 < C := hJ.trans_le (le_max_right _ _)
  refine ⟨U,hU,epsB,hE,C,hC,?_⟩
  intro c hc uIn huIn eps heps hu V0 hV0 D E S hSol hCenter hCurve hR hP hL
    a m T vE I γ F w δ R P L RE PE LE d0 r2 r3 p1 p2 p3 l1 l2 V hV W Ww r rv rvv p pp ell
  have hT : 0 < T := abs_pos.mpr D.ha.ne
  have hT1 : T ≤ 1 := by
    change |uEps eps| ≤ 1
    rw [abs_of_neg D.ha]
    linarith only [huIn.1,hu,hU1]
  have ha : (3/4 : ℝ) ≤ a := (Phia285.canonicalParameter_bounds hn hc).1
  have hVI : V ∈ I := ⟨hV.1,hV.2.trans hV0⟩
  have hseam : vE ≤ 0 := (RrChainA.rrP_actualVSeamUnit D E heps.1).1.le
  obtain ⟨_,_,_,_,raw⟩ := H c hc uIn huIn eps heps hu V0 hV0 D E hSol hCenter hCurve hR hP hL
  obtain ⟨hW1,_,hwidth,hJac,hCoord,hSize,hrv0,hrv1,hr2,hr3,hp1,hp2,hp3,hl1,hl2,_⟩ := raw V hV
  have hrv : rv = partialV E.domain E.radius (uEps eps,V) :=
    (trace_hasDerivWithinAt E.cone (E.solution.2.2.2.1.differentiableOn
      (by norm_num) _ (E.cone V hVI))).derivWithin (uniqueDiffOn_Icc E.hVCV0 V hVI)
  have hrv0' : d0 W/C0 ≤ rv := hrv.symm ▸ hrv0
  have hrv1' : rv ≤ C0*d0 W := hrv.symm ▸ hrv1
  have eq2 (f : ℝ → ℝ) :
      iteratedDerivWithin 2 f I V = derivWithin (derivWithin f I) I V := by
    rw [iteratedDerivWithin_eq_iterate]
    rfl
  have eq3 (f : ℝ → ℝ) :
      iteratedDerivWithin 3 f I V = derivWithin (derivWithin (derivWithin f I) I) I V := by
    rw [iteratedDerivWithin_eq_iterate]
    rfl
  rw [eq2] at hr2 hp2 hl2
  rw [eq3] at hr3 hp3
  rw [iteratedDerivWithin_one] at hp1 hl1
  have prods := HM hT hT1 (abs_nonneg V) hW1 ha hm hwidth
  obtain ⟨q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11⟩ :=
    strip2Dt_boundedDataMonomials hC0 hT
      (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hT _) (by positivity))
      (by positivity) (by positivity) (by positivity) (by positivity)
      hSize hrv0' hrv1' hr2 hp1 hp2 hl1 prods
  obtain ⟨j1,j2,j3,j4,j5,j6,j7,j8⟩ := HJ E hVI hT1 hW1 ha heps.1.le
    (heps.2.trans (hE1.trans (by norm_num))) hwidth hJac hCoord
    ⟨hSize,hrv0',hrv1',hr2,hr3,hp1,hp2,hp3,hl1,hl2⟩
  have up {x Q : ℝ} {k : ℕ} (hx : x ≤ M*C0^k*Q) (hk : k ≤ 9) (hQ : 0 ≤ Q) :
      x ≤ C*Q :=
    hx.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC0 hk) hM.le).trans
        (le_max_left _ _)) hQ)
  have upJet {x Q : ℝ} (hx : x ≤ J*Q) (hQ : 0 ≤ Q) : x ≤ C*Q :=
    hx.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hQ)
  have hCancel := renormalizedCoordinate (a := a) E hseam hV0 hVI
  refine ⟨hCancel.2.2.1,hCancel.2.2.2.1,
    up q1 (by decide) (by positivity),up q2 (by decide) (by positivity),
    up q3 (by decide) (by positivity),up q4 (by decide) (by positivity),
    up q5 (by decide) (by positivity),up q6 (by decide) (by positivity),
    up q7 (by decide) (by positivity),up q8 (by decide) (by positivity),
    up q9 (by decide) (by positivity),up q10 (by decide) (by positivity),
    up q11 (by decide) (by positivity),
    upJet j1 (by positivity),upJet j2 (by positivity),upJet j3 (by positivity),
    upJet j4 (by positivity),upJet j5 (by positivity),upJet j6 (by positivity),
    upJet j7 (by positivity),upJet j8 (by positivity)⟩

end CriticalCollapse.RrChainC
