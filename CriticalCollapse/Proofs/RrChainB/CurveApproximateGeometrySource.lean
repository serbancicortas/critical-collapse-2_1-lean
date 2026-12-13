module

public import CriticalCollapse.Proofs.RrChainB.CurveBasicData
public import CriticalCollapse.Proofs.RrChainB.CurveApproximateGeometry

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set NCData MiscBGB Elem

/-- Graph node RR-64-A (B1), RR-64A-CLOSE §2.2. The prescribed
Region I solution supplies both initial comparisons with the literal
approximate Region II fields at the real perturbed parameter. -/
theorem rr64A_sourceCurveApproximateGeometry {n : ℕ} {L : ℝ}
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
          let x := ce^2
          let α := alphaEps c eps
          let g := Ω p/partialV G r p
          p ∈ G ∧
          |g-gammaA ce L p| ≤ C*X^(2-2*α) ∧
          |g-gammaA ce L p| ≤ C*(X^(x+2-α)*Y^(-x)) ∧
          |partialV G r p-dvRA ce L p| ≤ C*X^(2-α) := by
  intro d uA
  obtain ⟨A,hA,U,hU,E,hE,H⟩ := rr64A_sourceCurveBasicData hn hL
  let C := (4/|L|)*A+2*A+1
  have hΛabs : 0 < |L| := abs_pos.mpr hL.ne
  have hC : 0 < C := by dsimp [C]; positivity
  let e := min E (1/16:ℝ)
  refine ⟨C,hC,U,hU,e,lt_min hE (by norm_num),?_⟩
  intro c hc uIn hu eps he a G ce
  have he' : eps ∈ Ioo 0 (min E (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min_right _ (min_le_left _ _))⟩
  obtain ⟨Ω,r,φ,hSol,hData,hTrace,HRows⟩ := H c hc uIn hu eps he'
  refine ⟨Ω,r,φ,hSol,hData,hTrace,?_⟩
  intro u huC p X Y x α g
  have he16 : eps ≤ 1/16 := he.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hPar := Rrx294.rrP_parameterShifts hc0 hc1 he.1.le he16
  have hxlo : 3/4 ≤ x := hPar.2.2.2.1.le
  have hx : 0 < x := by linarith only [hxlo]
  have hce : ce ≠ 0 := sq_pos_iff.mp hx
  have hu0 : u < 0 := huC.2.trans_lt (uEps_neg he.1)
  obtain ⟨hp,_,_,_,_,_,_,_,hrv,_,_,_,hg,_⟩ := HRows u huC
  obtain ⟨hG₁,hG₂,hR⟩ := rr64A_curveApproximateGeometry hL hce hu0 hg hrv
  have hG₁C : 4/|L| * A ≤ C := by dsimp only [C]; linarith only [hA]
  have hG₂C : (4:ℝ)^(1/2-2*x)*A ≤ C := by
    have hPow : (4:ℝ)^(1/2-2*x) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith only [hxlo])
    have hpA := mul_le_of_le_one_left hA.le hPow
    dsimp only [C]
    linarith only [hpA,hA,show 0 ≤ 4/|L| * A by positivity]
  have hRC : A+1/(2*(x+2)) ≤ C := by
    have hInv : 1/(2*(x+2)) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith only [hx])
    dsimp only [C]
    linarith only [hInv,hA,show 0 ≤ 4/|L| * A by positivity]
  exact ⟨hp,hG₁.trans (mul_le_mul_of_nonneg_right hG₁C (by positivity)),
    hG₂.trans (mul_le_mul_of_nonneg_right hG₂C (by positivity)),
    hR.trans (mul_le_mul_of_nonneg_right hRC (by positivity))⟩

end CriticalCollapse.RrChainB
