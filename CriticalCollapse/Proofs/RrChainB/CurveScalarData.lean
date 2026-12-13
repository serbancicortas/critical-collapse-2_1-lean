module

public import CriticalCollapse.Proofs.RrChainB.CurveScalarFirst
public import CriticalCollapse.Proofs.RrChainB.CurveGarfinkleTrace

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData Elem MiscBGB RrChainA

/-- Graph node RR-64-A (A1, A2 and the first A3 clause),
RR-64A-CLOSE §2.1. The explicit Garfinkle traces give the source
leading terms on the same clipped solution as the scalar error. -/
theorem rr64A_sourceCurveScalarData {n : ℕ} {L : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) :
    let d := (2*(n:ℝ)-1)/(2*(n:ℝ))
    let uA := ((2:ℝ)^(33/20:ℝ)*curveCoeffEps (Real.sqrt d) L 0)^(-4/7:ℝ)
    ∃ C > 0, ∃ U > 0, ∃ e > 0,
    ∀ c : ℝ, c^2 = d →
    ∀ uIn ∈ Ico (-(min U uA)) (0:ℝ),
    ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      let a := uEps eps
      let G := regionIEps uIn a c L eps
      let ce := cEps c eps
      ∃ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 L G Ω r φ ∧
        HasCenterData G (phiCenterLog ce) Ω r φ ∧
        (∀ v, (a,v) ∈ G →
          r (a,v) = bgSourceRadius hn hL uIn (a,v) ∧
          φ (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hL uIn (a,v))) ∧
        ∀ u ∈ Icc uIn a,
          let p := (u,vCurveEps c L eps u)
          let X := |u|
          let Y := |p.2|
          let s := Real.sqrt (Y/X)
          let x := ce^2
          let α := x*(x+1)
          p ∈ G ∧
          |φ p-(-ce*Real.log X-2*ce*Real.log ((1+s)/2))| ≤ C*X^(2-α+(x+1)/2) ∧
          |partialU G φ p-(ce/X)*(1-s)| ≤ C*X^(1-α+(x+1)/2) ∧
          |partialU G φ p-ce/X| ≤ C*X^(1-α) ∧
          |partialV G φ p-ce/(Y+Real.sqrt (X*Y))| ≤ C*X^(1-α) := by
  intro d uA
  obtain ⟨A,hA,U₀,hU₀,e₀,he₀,H⟩ := rr64A_sourceCurveScalarFirst hn hL
  obtain ⟨_,_,Kmax,hKmax,HK⟩ := Rrx294.rrP_uniformCurveCoefficient hn hL
  let U := min 1 U₀
  let e := min (1/16:ℝ) e₀
  let C := A+Kmax+Real.sqrt Kmax
  have hAC : A ≤ C := by dsimp only [C]; linarith only [hKmax,Real.sqrt_nonneg Kmax]
  refine ⟨C,hA.trans_le hAC,U,lt_min one_pos hU₀,e,lt_min (by norm_num) he₀,?_⟩
  intro c hc uIn hu eps he a G ce
  have hu' : uIn ∈ Ico (-(min U₀ uA)) 0 :=
    ⟨(neg_le_neg (min_le_min_right _ (min_le_right 1 U₀))).trans hu.1,hu.2⟩
  have he' : eps ∈ Ioo 0 (min e₀ (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      (he.2.trans_le (min_le_right _ _))⟩
  obtain ⟨Ω,r,φ,hS,hD,hTrace,HRows⟩ := H c hc uIn hu' eps he'
  refine ⟨Ω,r,φ,hS,hD,hTrace,?_⟩
  intro u huC p X Y s x α
  obtain ⟨hp,hValue,hU,hV⟩ := HRows u huC
  have hu0 : u < 0 := huC.2.trans_lt (uEps_neg he.1)
  have hX : 0 < X := abs_pos.mpr hu0.ne
  have hX1 : X ≤ 1 := by
    have hCut : min U uA ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    dsimp only [X]
    rw [abs_of_neg hu0]
    linarith only [huC.1,hu.1,hCut]
  have he16 : eps ≤ 1/16 := he.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have HPar := Rrx294.rrP_parameterShifts hc0 hc1 he.1.le he16
  have hx0 : 3/4 ≤ x := HPar.2.2.2.1.le
  have hx1 : x ≤ 1 := HPar.2.2.2.2.1.trans hc1.le
  have hx : 0 < x := by linarith only [hx0]
  let K := curveCoeffEps c L eps
  have hK : 0 < K := rrP_curveCoefficient_pos hL
  have hKmax' : K ≤ Kmax := (HK c eps hc he.1.le he16).2
  have hV0 : p.2 < 0 := vCurveEps_neg c L eps u hL (sq_pos_iff.mp hx) hu0
  have hYK : Y = K*X^(x+2) := by
    rw [show Y = -vCurveEps c L eps u from abs_of_neg hV0,
      rrP_curveFormula (sq_pos_iff.mp hx),neg_neg]
  have hCoords : p = (-X,-Y) := by
    dsimp only [p,X,Y]
    rw [abs_of_neg hu0,abs_of_neg hV0,neg_neg,neg_neg]
  have hRatio : α/(2*x) = (x+1)/2 := by
    apply (div_eq_iff (show 2*x ≠ 0 by positivity)).2
    dsimp only [α]
    ring
  change |φ p-GarfExact.phi ce p| ≤ A*X^(2-α+α/(2*x)) at hValue
  change |partialU G φ p-GarfExact.phiU ce p| ≤ A*X^(1-α+α/(2*x)) at hU
  rw [hRatio] at hValue hU
  obtain ⟨hG,hGU,hGU',hGV⟩ := rr64A_curveGarfinkleTrace hX hX1 hK hx0 hx1
  rw [← hYK,← hCoords] at hG hGU hGU' hGV
  change _ = -ce*Real.log X-2*ce*Real.log ((1+s)/2) at hG
  have hUT : X^(1-α+(x+1)/2) ≤ X^(1-α) :=
    Real.rpow_le_rpow_of_exponent_ge hX hX1 (by linarith only [hx])
  refine ⟨hp,?_,?_,?_,?_⟩
  · rw [← hG]
    exact hValue.trans (mul_le_mul_of_nonneg_right hAC (by positivity))
  · calc
      _ ≤ |partialU G φ p-GarfExact.phiU ce p|+|GarfExact.phiU ce p-(ce/X)*(1-s)| :=
        abs_sub_le _ _ _
      _ ≤ A*X^(1-α+(x+1)/2)+Kmax*X^(1-α+(x+1)/2) :=
        add_le_add hU (hGU.trans (mul_le_mul_of_nonneg_right hKmax' (by positivity)))
      _ ≤ _ := by rw [← add_mul]; gcongr; dsimp only [C]; linarith only [Real.sqrt_nonneg Kmax]
  · calc
      _ ≤ |partialU G φ p-GarfExact.phiU ce p|+|GarfExact.phiU ce p-ce/X| :=
        abs_sub_le _ _ _
      _ ≤ A*X^(1-α)+Real.sqrt Kmax*X^(1-α) := add_le_add
        (hU.trans (mul_le_mul_of_nonneg_left hUT hA.le))
        (hGU'.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hKmax') (by positivity)))
      _ ≤ _ := by rw [← add_mul]; gcongr; dsimp only [C]; linarith only [hKmax]
  · rw [← hGV]
    exact hV.trans (mul_le_mul_of_nonneg_right hAC (by positivity))

end CriticalCollapse.RrChainB
