module

public import CriticalCollapse.Proofs.RrChainB.CurveCutoff
public import CriticalCollapse.Proofs.RrChainA.ClippedScalarFirstSource
public import CriticalCollapse.Proofs.RrChainA.PrescribedRegionIUniqueness

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData Elem GarfExact MiscBGB RrChainA

/-- Graph node RR-64-A (A1–A3), RR-64A-CLOSE §2.1.
The actual clipped development has the scalar value and both null
derivatives at the source error scales relative to the explicit
Garfinkle solution at the perturbed parameter. -/
theorem rr64A_sourceCurveScalarFirst {n : ℕ} {L : ℝ}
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
          let x := ce^2
          let α := alphaEps c eps
          p ∈ G ∧
          |φ p-GarfExact.phi ce p| ≤ C*|u|^(2-α+α/(2*x)) ∧
          |partialU G φ p-phiU ce p| ≤ C*|u|^(1-α+α/(2*x)) ∧
          |partialV G φ p-phiV ce p| ≤ C*|u|^(1-α) := by
  intro d uA
  obtain ⟨A,hA,US,hUS,eS,heS,_,HS⟩ := r63b4_scalarFirst_source hn hL
  obtain ⟨_,_,UR,hUR,eR,heR,_,HR⟩ := r63b3_source hn hL
  obtain ⟨Klo,hKlo,_,_,HK⟩ := Rrx294.rrP_uniformCurveCoefficient hn hL
  let U := min (1/2:ℝ) (min US UR)
  let eP := min (1/16:ℝ) (1/(16*(1+|Real.log |L|/Real.log 4|)))
  let e := min eP (min eS eR)
  let C := A*(max 1 Klo⁻¹+1)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,U,lt_min (by norm_num) (lt_min hUS hUR),
    e,lt_min (by dsimp [eP]; positivity) (lt_min heS heR),?_⟩
  intro c hc uIn hu eps he a G ce
  have hAbs : |uIn| ≤ min U uA := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have hAbsU := hAbs.trans (min_le_left _ _)
  have hIn1 : -1 < uIn := by
    have H := hAbsU.trans (min_le_left (1/2:ℝ) (min US UR))
    rw [abs_of_neg hu.2] at H
    linarith only [H]
  have hua : uIn < a := ((bn01_between_iff hu.2 hIn1 he.1).mpr
    (he.2.trans_le (min_le_right _ _))).1
  have ha0 : a < 0 := uEps_neg he.1
  have hTail := hAbsU.trans (min_le_right (1/2:ℝ) (min US UR))
  have heTail := he.2.trans_le ((min_le_left _ _).trans (min_le_right eP (min eS eR)))
  obtain ⟨O,R,P,hS,hCenter,hTrace,H⟩ := HS c hc uIn hu.2
    (hTail.trans (min_le_left _ _)) eps he.1 (heTail.trans_le (min_le_left _ _)) hua
  obtain ⟨Ω,r,φ,hR,hD,hT,J⟩ := HR c hc uIn hu.2
    (hTail.trans (min_le_right _ _)) eps he.1 (heTail.trans_le (min_le_right _ _)) hua
  have hCutU : uIn ∈ Ico (-(min 1 uA)) (0:ℝ) :=
    ⟨(neg_le_neg (min_le_min_right _ (show U ≤ 1 from
      (min_le_left (1/2:ℝ) (min US UR)).trans (by norm_num)))).trans hu.1,hu.2⟩
  have hCutE : eps ∈ Ioc 0 eP :=
    ⟨he.1,he.2.le.trans ((min_le_left _ _).trans (min_le_left eP (min eS eR)))⟩
  have hCurve (u : ℝ) (hu : u ∈ Icc uIn a) :=
    (rr64A_sourceCurveCutoff hn hL).2 c hc uIn hCutU eps hCutE u hu
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have he16 := hCutE.2.trans (min_le_left _ _)
  have hcRange := Rrx294.rrP_parameterShifts hc0 hc1 he.1.le he16
  have hxlo : 3/4 ≤ ce^2 := hcRange.2.2.2.1.le
  have hxhi : ce^2 ≤ 1 := hcRange.2.2.2.2.1.trans hc1.le
  have hxpos : 0 < ce^2 := by linarith only [hxlo]
  have hce := sq_pos_iff.mp hxpos
  have hEnd : a < vCurveEps c L eps a := by
    have H := (hCurve a ⟨hua.le,le_rfl⟩).2
    rw [abs_of_neg ha0,abs_of_neg (vCurveEps_neg c L eps a hL hce ha0)] at H
    linarith only [ha0,H]
  have hCone (v : ℝ) (hv : v ∈ Icc a (vCurveEps c L eps a)) : (a,v) ∈ G :=
    ⟨hua.le,le_rfl,hv.1,hv.2⟩
  have hEq := r63b4_prescribedRegionI_eq hL ha0 hua.le hEnd hS hR hCenter hD
    (fun v hv => (hTrace v (hCone v hv)).1.trans (hT v (hCone v hv)).1.symm)
    (fun v hv => (hTrace v (hCone v hv)).2.trans (hT v (hCone v hv)).2.symm)
    (fun v hv => lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4)
      (J (a,v) (hCone v hv)).2.2.2.1)
  have hReq : EqOn R r G := fun q hq => (hEq q hq).2.1
  have hPeq : EqOn P φ G := fun q hq => (hEq q hq).2.2
  have hSub : G ⊆ D0 := fun q hq =>
    ⟨hq.2.2.1,hq.2.2.2.trans_lt (vCurveEps_neg c L eps q.1 hL hce (hq.2.1.trans_lt ha0))⟩
  refine ⟨Ω,r,φ,hR,hD,hT,?_⟩
  intro u huC p x α
  have hp : p ∈ G := (hCurve u huC).1
  have hu0 : u < 0 := huC.2.trans_lt ha0
  let X := |u|
  let Y := |p.2|
  let K := curveCoeffEps c L eps
  let δ := (1-x)*(3+2*x)/2
  have hX : 0 < X := abs_pos.mpr hu0.ne
  have hX1 : X ≤ 1 := by dsimp only [X]; rw [abs_of_neg hu0]; linarith only [huC.1,hIn1]
  have hY : 0 < Y := abs_pos.mpr (hSub hp).2.ne
  have hK : 0 < K := rrP_curveCoefficient_pos hL
  have hYK : Y = K*X^(x+2) := by
    have hv : p.2 = vCurveEps c L eps u := rfl
    rw [show Y = -vCurveEps c L eps u from (abs_of_neg (hSub hp).2).trans (congrArg Neg.neg hv),
      rrP_curveFormula hce,neg_neg]
  have hδ : δ = 1-α+α/(2*x) := by
    change (1-x)*(3+2*x)/2 = 1-x*(x+1)+(x*(x+1))/(2*x)
    have hRatio : (x*(x+1))/(2*x) = (x+1)/2 := by
      apply (div_eq_iff (show 2*x ≠ 0 by positivity)).2
      ring
    rw [hRatio]
    ring
  have hrX : r p ≤ X := by
    have H := (J p hp).2.2.2.2.2.2.1
    have hgap : p.2-p.1 ≤ X := by
      dsimp only [X]
      rw [abs_of_neg hu0]
      change p.2-u ≤ -u
      linarith only [(hSub hp).2]
    linarith only [H,hgap,hX]
  obtain ⟨hφ,_,_,_,_,hU,hV,_,_⟩ := H p hp
  have hG := (garfExact_smooth ce).2.differentiableOn (by norm_num)
  have hP := hS.2.2.2.2.1.differentiableOn (by norm_num) p hp
  have hG' := hG p (hSub hp)
  have hDu := partialU_sub (hS.2.1 p hp) hP (hG'.mono hSub)
  have hDv := partialV_sub (hS.2.1 p hp) hP (hG'.mono hSub)
  rw [hDu,Model2.partialU_subset hSub hS.2.1 hp hG',
    (garfExact_first ce (hSub hp)).2.2.1,partialU_congr hPeq hp] at hU
  rw [hDv,Model2.partialV_subset hSub hS.2.1 hp hG',
    (garfExact_first ce (hSub hp)).2.2.2.1,partialV_congr hPeq hp] at hV
  have hAC : A ≤ C := by
    dsimp only [C]
    calc
      A = A*1 := (mul_one A).symm
      _ ≤ A*(max 1 Klo⁻¹+1) := mul_le_mul_of_nonneg_left (by linarith only [le_max_left (1:ℝ) Klo⁻¹]) hA.le
  have hKpow : K^(-x) ≤ max 1 Klo⁻¹ := by
    have hKK := (HK c eps hc he.1.le he16).1
    by_cases H : 1 ≤ K
    · exact (Real.rpow_le_one_of_one_le_of_nonpos H (neg_nonpos.mpr hxpos.le)).trans (le_max_left _ _)
    · have HH := Real.rpow_le_rpow_of_exponent_ge hK (le_of_not_ge H)
        (show (-1:ℝ) ≤ -x from neg_le_neg hxhi)
      rw [Real.rpow_neg_one] at HH
      exact HH.trans ((inv_anti₀ hKlo hKK).trans (le_max_right _ _))
  have hMono : X^δ ≤ X^(1-α) := by
    apply Real.rpow_le_rpow_of_exponent_ge hX hX1
    rw [hδ]
    have hα : 0 ≤ α := by dsimp only [α,alphaEps]; positivity
    linarith only [div_nonneg hα (show 0 ≤ 2*x by positivity)]
  have hWeight : X*(X/Y)^x = K^(-x)*X^(1-α) := by
    rw [Real.div_rpow hX.le hY.le,div_eq_mul_inv (X^x) (Y^x),← Real.rpow_neg hY.le,
      ← mul_assoc,show X*X^x = X^(x+1) by
        nth_rw 1 [← Real.rpow_one X]
        rw [← Real.rpow_add hX,add_comm]]
    rw [hYK]
    rw [rr64A_curveMonomial hX hK]
    have hExp : x+1+ -x*(x+2) = 1-α := by
      change x+1+ -x*(x+2) = 1-x*(x+1)
      ring
    rw [hExp]
  refine ⟨hp,?_,?_,?_⟩
  · change |P p-GarfExact.phi ce p| ≤ A*(R p*X^δ) at hφ
    rw [hPeq hp,hReq hp] at hφ
    have hXδ : X*X^δ = X^(2-α+α/(2*x)) := by
      nth_rw 1 [← Real.rpow_one X]
      rw [← Real.rpow_add hX,hδ]
      congr 1
      ring
    calc
      _ ≤ A*(r p*X^δ) := hφ
      _ ≤ A*(X*X^δ) := by gcongr
      _ ≤ _ := by rw [hXδ]; exact mul_le_mul_of_nonneg_right hAC (by positivity)
  · change |partialU G φ p-phiU ce p| ≤ C*X^(1-α+α/(2*x))
    rw [← hδ]
    exact hU.trans (mul_le_mul_of_nonneg_right hAC (by positivity))
  · calc
      _ ≤ A*(X*(X/Y)^x+X^δ) := hV
      _ ≤ A*(max 1 Klo⁻¹*X^(1-α)+X^(1-α)) := by
        rw [hWeight]
        gcongr
      _ = _ := by dsimp only [C,X]; ring

end CriticalCollapse.RrChainB
