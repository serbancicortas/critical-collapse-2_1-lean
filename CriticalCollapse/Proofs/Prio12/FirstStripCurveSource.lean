module

public import CriticalCollapse.Proofs.Prio12.FirstStripCurveGamma
public import CriticalCollapse.Proofs.Prio12.MixedRegionICoverage
public import CriticalCollapse.Proofs.RrChainA.ClippedFullSource
public import CriticalCollapse.Proofs.RiEps.EpsilonOrder

@[expose] public section

namespace CriticalCollapse.Prio12

open Set NCData Rrx294 RrChainA Elem RiEps Ri211 MiscBGB

/-- RR-64-A (A4)–(A6) radius and gamma clauses, RR-64A-CLOSE §2.1.
The prescribed R63B-3 solution supplies these matching-curve data,
with the coefficient and thresholds fixed before the cone and the
real-index perturbation. -/
theorem rr64A_sourceCurveRadiusGamma {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U₀ > 0, ∃ e > 0, ∃ C > 0, ∃ B > 0,
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn ∈ Ico (-U₀) 0, ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let t := uEps eps
      let S := regionIEps uIn t c Λ eps
      let ce := cEps c eps
      let x := ce^2
      let α := alphaEps c eps
      ∃ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 Λ S Ω r φ ∧ HasCenterData S (phiCenterLog ce) Ω r φ ∧
        (∀ v, (t,v) ∈ S →
          r (t,v) = bgSourceRadius hn hΛ uIn (t,v) ∧
          φ (t,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (t,v))) ∧
        t < vCurveEps c Λ eps t ∧
        (∀ v ∈ Icc t (vCurveEps c Λ eps t), 0 < partialV S r (t,v)) ∧
        ∀ u ∈ Icc uIn t,
          let p := (u,vCurveEps c Λ eps u)
          let W := |u|
          let Y := |p.2|
          let γ := Ω p / partialV S r p
          let γa := 4/|Λ| * W^(-α)
          p ∈ S ∧
          |r p-(W-Y)/2| ≤ C*W^3 ∧
          |partialU S r p+1/2| ≤ C*W^2 ∧ |partialV S r p-1/2| ≤ C*W^(2-α) ∧
          W/8 ≤ r p ∧ r p ≤ W ∧
          |Real.log γ-(Real.log 2-2*x*Real.log (4*Real.sqrt (Y/W)))| ≤ B*W^(2-α) ∧
          |γ/γa-1| ≤ (Real.exp B*B)*W^(2-α) ∧
          |γ-γa| ≤ (4/|Λ| * (Real.exp B*B))*W^(2-2*α) := by
  obtain ⟨C,hC,UC,hUC,eC,heC,_,HC⟩ := r63b3_source hn hΛ
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hΛ
  obtain ⟨_,_,K,hK,HK⟩ := rrP_uniformCurveCoefficient hn hΛ
  let U₀ := min UC (min UO (1/(2*(1+K))))
  let e := min eC (1/16)
  let B := C+4*Real.sqrt K
  have hUpos : 0 < U₀ := lt_min hUC (lt_min hUO.1 (by positivity))
  have hepos : 0 < e := lt_min heC (by norm_num)
  have hB : 0 < B := add_pos_of_pos_of_nonneg hC (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  refine ⟨U₀,hUpos,e,hepos,C,hC,B,hB,?_⟩
  intro c hc uIn huIn eps he t S ce x α
  have hInAbs : |uIn| ≤ U₀ := by rw [abs_of_neg huIn.2]; linarith only [huIn.1]
  have hInO : uIn ∈ Ico (-UO) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans huIn.1,huIn.2⟩
  have hE16 : eps ∈ Ioo (0:ℝ) (min (1/16) (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (le_min ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _))⟩
  have he16 : eps ≤ 1/16 := hE16.2.le.trans (min_le_left _ _)
  obtain ⟨hut,hCurve,_⟩ := HO c hc uIn hInO eps hE16
  obtain ⟨Ω,r,φ,hSol,hCentre,hTrace,hEst⟩ := HC c hc uIn huIn.2
    (hInAbs.trans (min_le_left _ _)) eps he.1
    (he.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))) hut
  refine ⟨Ω,r,φ,hSol,hCentre,hTrace,hCurve t ⟨hut.le,le_rfl⟩,?_,?_⟩
  · intro v hv
    have hP : (t,v) ∈ S := ⟨hut.le,le_rfl,hv.1,hv.2⟩
    have hLower := (hEst (t,v) hP).2.2.2.1
    linarith only [hLower]
  intro u hu p W Y γ γa
  have ht : t < 0 := uEps_neg he.1
  have hu0 := hu.2.trans_lt ht
  have hparam := Ria279.r63b3srcClipped_epsParameters8 hn hΛ hc he.1.le he16
  have hx := (Riabc272.riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hparam
  have hx0 : 3/4 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2.1.le
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hx0] : 0 < ce^2)
  have hv : p.2 < 0 := vCurveEps_neg c Λ eps u hΛ hce hu0
  have hp : p ∈ S := ⟨hu.1,hu.2,(hCurve u hu).le,le_rfl⟩
  have hW : 0 < W := abs_pos.mpr hu0.ne
  have hWU : W ≤ U₀ := by
    calc
      W ≤ |uIn| := by
        change |u| ≤ |uIn|
        rw [abs_of_neg hu0,abs_of_neg huIn.2]
        exact neg_le_neg hu.1
      _ ≤ U₀ := hInAbs
  have hW1 : W ≤ 1 := hWU.trans ((min_le_right _ _).trans
    ((min_le_left _ _).trans (hUO.2.trans (by norm_num))))
  have hK' := (HK c eps hc he.1.le he16).2
  have hKpos : 0 < curveCoeffEps c Λ eps := rrP_curveCoefficient_pos hΛ
  have hWpow : W^(x+1) ≤ W := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hW hW1
      (show 1 ≤ x+1 by linarith only [hx0])
  have hY : Y ≤ W/2 := by
    have hKW : K*W ≤ 1/2 := by
      have hw := hWU.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hmul := mul_le_mul_of_nonneg_left hw hK.le
      exact hmul.trans (by
        rw [mul_one_div,div_le_iff₀ (by positivity)]
        linarith only [hK])
    have hSmall := (mul_le_mul hK' hWpow (Real.rpow_nonneg hW.le _) hK.le).trans hKW
    have hBound := mul_le_mul_of_nonneg_right hSmall hW.le
    rw [mul_assoc,← Real.rpow_add_one hW.ne'] at hBound
    change |vCurveEps c Λ eps u| ≤ W/2
    rw [rrP_curveFormula hce,abs_neg,abs_of_pos (mul_pos hKpos (Real.rpow_pos_of_pos hW _))]
    rw [show x+2 = x+1+1 by ring]
    linarith only [hBound]
  have hGap : p.2-p.1 = W-Y := by
    simp only [W,Y,abs_of_neg hu0,abs_of_neg hv]
    change p.2-u = -u - -p.2
    ring
  have hGap0 : 0 ≤ p.2-p.1 := sub_nonneg.mpr (hCurve u hu).le
  have hGap1 : p.2-p.1 ≤ W := by
    rw [hGap]
    linarith only [abs_nonneg p.2]
  obtain ⟨_,_,_,hRV,_,hRlo,hRhi,_,_,_,_,_,_,_,hRVerr,hRu,hR,_,hLog,_,_,_,_⟩ :=
    hEst p hp
  have hGpos : 0 < γ := div_pos (hSol.2.2.2.2.2.1 p hp) (by linarith only [hRV])
  have hαeq : α = x*(x+1) := rfl
  have hα : α ≤ 2 := by
    rw [hαeq]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx1) (show 0 ≤ x+2 by linarith only [hx0])]
  have hLog' := rr64A_curveGammaLog (G := γ) hΛ hu0 hW1 hK' hx0 hx1 (by
    simpa only [p,γ,S,alphaEps] using hLog)
  have hErrors := rr64A_curveGammaInitial hΛ hce hu0 hW1 hGpos hB.le
    (by rwa [← hαeq]) hLog'
  have hRErr : |r p-(W-Y)/2| ≤ C*W^3 := by
    rw [← hGap]
    calc
      _ ≤ C*((p.2-p.1)^2*W) := hR.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)
      _ ≤ C*(W^2*W) := by gcongr
      _ = _ := by ring
  have hUErr : |partialU S r p+1/2| ≤ C*W^2 := by
    calc
      _ ≤ C*((p.2-p.1)*W) := hRu.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le)
      _ ≤ C*(W*W) := by gcongr
      _ = _ := by ring
  refine ⟨hp,hRErr,hUErr,hRVerr,?_,?_,?_,?_,?_⟩
  · rw [hGap] at hRlo
    linarith only [hY,hRlo]
  · linarith only [hRhi,hGap1,hGap0]
  · simpa only [p,W,Y,x,ce,α,alphaEps,B] using hLog'
  · simpa only [γa,W,α,alphaEps] using hErrors.1
  · simpa only [γa,W,α,alphaEps] using hErrors.2.1

/-- RR-64-A (A6), second clause in RR-64A-CLOSE §2.1. The exact
derivative of the perturbed curve converts the A3 bound for
θ²∂ᵥr into the initial weighted scalar source error, with no
integer-index assumption. -/
theorem rr64A_curveThetaTransport {c Λ eps u Q C : ℝ} (hΛ : Λ < 0)
    (hc : cEps c eps ≠ 0) (hu : u < 0) :
    let x := (cEps c eps)^2
    let α := alphaEps c eps
    let U := |u|
    let Y := |vCurveEps c Λ eps u|
    let j := derivWithin (vCurveEps c Λ eps) (Iio 0) u
    j = (x+2)*Y/U ∧ 0 < j ∧
    (|Q-x/Y| ≤ C*U^(2-α)/Y →
      |-(j*Q)+(x+α)/U| ≤ (x+2)*C*U^(1-α)) := by
  intro x α U Y j
  let K := curveCoeffEps c Λ eps
  have hU : 0 < U := abs_pos.mpr hu.ne
  have hx : 0 ≤ x := sq_nonneg _
  have hx2 : 0 < x+2 := by linarith only [hx]
  have hK : 0 < K := rrP_curveCoefficient_pos hΛ
  have hY : 0 < Y := abs_pos.mpr (vCurveEps_neg c Λ eps u hΛ hc hu).ne
  have hV : Y = K*U^(x+2) := by
    dsimp only [Y,U,K,x]
    rw [rrP_curveFormula hc,abs_neg,abs_of_pos (mul_pos hK (Real.rpow_pos_of_pos hU _))]
  have hCurve : vCurveEps c Λ eps = fun t => -K*|t|^(x+2) := by
    funext t
    simpa only [neg_mul,K,x] using (rrP_curveFormula (Λ := Λ) hc t)
  have hD := ((hasDerivAt_abs_neg hu).rpow_const (p := x+2) (Or.inl hU.ne')).const_mul (-K)
  have hj : j = (x+2)*Y/U := by
    dsimp only [j]
    rw [hCurve,hD.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iio _ _ hu),hV]
    change -K*(-1*(x+2)*U^(x+2-1)) = (x+2)*(K*U^(x+2))/U
    rw [Real.rpow_sub_one hU.ne']
    ring
  have hjpos : 0 < j := hj.symm ▸ div_pos (mul_pos hx2 hY) hU
  refine ⟨hj,hjpos,?_⟩
  intro hQ
  have hCenter : j*(x/Y) = (x+α)/U := by
    rw [hj]
    have hα : α = x*(x+1) := rfl
    rw [hα]
    field_simp [hY.ne',hU.ne']
    ring
  rw [← hCenter,show -(j*Q)+j*(x/Y) = -(j*(Q-x/Y)) by ring,
    abs_neg,abs_mul,abs_of_pos hjpos]
  have hPow : U^(2-α)/U = U^(1-α) := by
    rw [← Real.rpow_sub_one hU.ne']
    congr 1
    ring
  calc
    _ ≤ j*(C*U^(2-α)/Y) := mul_le_mul_of_nonneg_left hQ hjpos.le
    _ = (x+2)*C*(U^(2-α)/U) := by rw [hj]; field_simp [hY.ne']
    _ = _ := by rw [hPow]

/-- RR-64-A, matching radius and gamma below the outgoing cone.
The uniform R63B-3 curve rows transfer to any realisation of the
prescribed perturbed centre solution on this part of Region I. -/
theorem rr64A_curveRadiusGammaBelowCone {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U₀ > 0, ∃ e > 0, ∃ C > 0, ∃ B > 0,
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn ∈ Ico (-U₀) 0, ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let t := uEps eps
      let S := regionIEps uIn t c Λ eps
      let ce := cEps c eps
      let x := ce^2
      let α := alphaEps c eps
      ∀ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 Λ S Ω r φ → HasCenterData S (phiCenterLog ce) Ω r φ →
        ∀ u ∈ Icc uIn t, vCurveEps c Λ eps u ≤ t →
          let p := (u,vCurveEps c Λ eps u)
          let W := |u|
          let Y := |p.2|
          let γ := Ω p / partialV S r p
          let γa := 4/|Λ| * W^(-α)
          |r p-(W-Y)/2| ≤ C*W^3 ∧ |partialV S r p-1/2| ≤ C*W^(2-α) ∧
          W/8 ≤ r p ∧ r p ≤ W ∧
          |Real.log γ-(Real.log 2-2*x*Real.log (4*Real.sqrt (Y/W)))| ≤ B*W^(2-α) ∧
          |γ/γa-1| ≤ (Real.exp B*B)*W^(2-α) ∧
          |γ-γa| ≤ (4/|Λ| * (Real.exp B*B))*W^(2-2*α) := by
  obtain ⟨U,hU,e,he,C,hC,B,hB,H⟩ := rr64A_sourceCurveRadiusGamma hn hΛ
  refine ⟨U,hU,e,he,C,hC,B,hB,?_⟩
  intro c hc uIn huIn eps heps t S ce x α Ω r φ hSol hCentre u hu hBelow p W Y γ γa
  obtain ⟨Ω₀,r₀,φ₀,hSol₀,hCentre₀,_,_,_,hCurve₀⟩ := H c hc uIn huIn eps heps
  obtain ⟨hp,hR,_,hRV,hLo,hHi,hLog,hRel,hAbs⟩ := hCurve₀ u hu
  obtain ⟨hOeq,hReq,_,hVeq⟩ := rr64A_regionIBelowConeUniqueness hΛ (uEps_neg heps.1)
    hSol hSol₀ hCentre hCentre₀ p hp hBelow
  dsimp only [γ]
  rw [hOeq,hReq,hVeq]
  exact ⟨hR,hRV,hLo,hHi,hLog,hRel,hAbs⟩

/-- RR-64-A, the radius and gamma matching rows on the entire curve.
Two realizations of the same R63B-3 centre and cone data have the
same fields throughout Region I and thus the same within-domain
radius derivatives at the matching curve. -/
theorem rr64A_curveRadiusGammaOnPrescribedRegionI {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U₀ > 0, ∃ e > 0, ∃ C > 0, ∃ B > 0,
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn ∈ Ico (-U₀) 0, ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let t := uEps eps
      let S := regionIEps uIn t c Λ eps
      let ce := cEps c eps
      let x := ce^2
      let α := alphaEps c eps
      ∀ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 Λ S Ω r φ → HasCenterData S (phiCenterLog ce) Ω r φ →
        (∀ v, (t,v) ∈ S →
          r (t,v) = bgSourceRadius hn hΛ uIn (t,v) ∧
          φ (t,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (t,v))) →
        ∀ u ∈ Icc uIn t,
          let p := (u,vCurveEps c Λ eps u)
          let W := |u|
          let Y := |p.2|
          let γ := Ω p / partialV S r p
          let γa := 4/|Λ| * W^(-α)
          |r p-(W-Y)/2| ≤ C*W^3 ∧
          |partialU S r p+1/2| ≤ C*W^2 ∧ |partialV S r p-1/2| ≤ C*W^(2-α) ∧
          W/8 ≤ r p ∧ r p ≤ W ∧
          |Real.log γ-(Real.log 2-2*x*Real.log (4*Real.sqrt (Y/W)))| ≤ B*W^(2-α) ∧
          |γ/γa-1| ≤ (Real.exp B*B)*W^(2-α) ∧
          |γ-γa| ≤ (4/|Λ| * (Real.exp B*B))*W^(2-2*α) := by
  obtain ⟨U,hU,e,he,C,hC,B,hB,H⟩ := rr64A_sourceCurveRadiusGamma hn hΛ
  refine ⟨U,hU,e,he,C,hC,B,hB,?_⟩
  intro c hc uIn huIn eps heps t S ce x α Ω r φ hSol hCentre hTrace u hu p W Y γ γa
  obtain ⟨Ω₀,r₀,φ₀,hSol₀,hCentre₀,hTrace₀,hTop,hSlope,hCurve₀⟩ := H c hc uIn huIn eps heps
  have onCone (v : ℝ) (hv : v ∈ Icc t (vCurveEps c Λ eps t)) : (t,v) ∈ S :=
    ⟨hu.1.trans hu.2,le_rfl,hv.1,hv.2⟩
  have hEq := rr64A_regionIPrescribedUniqueness hΛ (uEps_neg heps.1) (hu.1.trans hu.2)
    hTop hSol hSol₀ hCentre hCentre₀
    (fun v hv => (hTrace v (onCone v hv)).1.trans (hTrace₀ v (onCone v hv)).1.symm)
    (fun v hv => (hTrace v (onCone v hv)).2.trans (hTrace₀ v (onCone v hv)).2.symm)
    hSlope
  obtain ⟨hp,hR,hRU,hRV,hLo,hHi,hLog,hRel,hAbs⟩ := hCurve₀ u hu
  have hrEq : EqOn r r₀ S := fun q hq => (hEq q hq).2.1
  dsimp only [γ]
  rw [(hEq p hp).1,hrEq hp,DoubleNull.partialU_congr hrEq hp,DoubleNull.partialV_congr hrEq hp]
  exact ⟨hR,hRU,hRV,hLo,hHi,hLog,hRel,hAbs⟩

end CriticalCollapse.Prio12
