module

public import CriticalCollapse.Proofs.Prio12.FirstStripStandingCurve
public import CriticalCollapse.Proofs.RrChainA.ClippedScalarFirstSource
public import CriticalCollapse.Proofs.RiEps.EpsilonOrder

@[expose] public section

namespace CriticalCollapse.Prio12

open Set B0 B0x287 Elem NCData RiEps RrChainA Rrx294 MiscBGB GarfExact DoubleNull

/-- RR-64-A (A2)–(A3), scalar derivative errors on the physical matching
curve. The estimates are transferred from the actual perturbed Region I
supplier to any solution realizing the prescribed standing B0 cone data. -/
theorem rr64A_curveScalarDerivativesOfStandingBackground {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, ∃ C > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let t := uEps eps
      let S := regionIEps uIn t (b0c n) Λ eps
      let ce := cEps (b0c n) eps
      let x := ce^2
      let α := alphaEps (b0c n) eps
      ∀ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 Λ S Ω r φ → HasCenterData S (phiCenterLog ce) Ω r φ →
        (∀ v, (t,v) ∈ S →
          r (t,v) = rb (toUV n (t,v)) ∧ φ (t,v) = (1-eps)*φb (toUV n (t,v))) →
        ∀ u ∈ Icc uIn t,
          let p := (u,vCurveEps (b0c n) Λ eps u)
          |partialU S φ p - phiU ce p| ≤ C*|u|^(1-α+(x+1)/2) ∧
          |partialV S φ p - phiV ce p| ≤ C*|u|^(1-α) := by
  obtain ⟨D,hD,UD,hUD,eD,heD,_,HD⟩ := r63b4_scalarFirst_source hn hΛ
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hΛ
  obtain ⟨K,hK,_,_,HK⟩ := rrP_uniformCurveCoefficient hn hΛ
  obtain ⟨UΓ,hUΓ,eΓ,heΓ,_,_,_,_,HΓ⟩ := rr64A_sourceCurveRadiusGamma hn hΛ
  let U := min UD (min UO (min UΓ (bgSourceCutoff hn hΛ)))
  let e := min eD (min (1/16) eΓ)
  let C := D*(max 1 K⁻¹+1)
  refine ⟨U,lt_min hUD (lt_min hUO.1 (lt_min hUΓ (bgSourceCutoff_pos hn hΛ))),
    e,lt_min heD (lt_min (by norm_num) heΓ),C,by dsimp [C]; positivity,?_⟩
  intro uIn hu V0 hV0 Ωb rb φb hSb hCb eps heps t S ce x α Ω r φ hS hC hTrace u hU p
  have huD : |uIn| ≤ UD := by rw [abs_of_neg hu.2]; exact (neg_le.mp hu.1).trans (min_le_left _ _)
  have huO : uIn ∈ Ico (-UO) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans hu.1,hu.2⟩
  have huTail : min UΓ (bgSourceCutoff hn hΛ) ≥ U :=
    (min_le_right _ _).trans (min_le_right _ _)
  have huBg : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0 :=
    ⟨(neg_le_neg (huTail.trans (min_le_right _ _))).trans hu.1,hu.2⟩
  have huΓ : uIn ∈ Ico (-UΓ) 0 :=
    ⟨(neg_le_neg (huTail.trans (min_le_left _ _))).trans hu.1,hu.2⟩
  have heD' : eps < eD := heps.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have heO : eps ∈ Ioo (0:ℝ) (min (1/16) (eps1 uIn)) :=
    ⟨heps.1,heps.2.trans_le (le_min
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (min_le_right _ _))⟩
  have heΓ' : eps ∈ Ioo (0:ℝ) (min eΓ (eps1 uIn)) :=
    ⟨heps.1,heps.2.trans_le (le_min
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (min_le_right _ _))⟩
  have hc := b0c_sq_eq n hn
  have hcb := b0Par_c_pos n hn
  obtain ⟨ht,hWidth,_⟩ := HO (b0c n) hc uIn huO eps heO
  have hp : p ∈ S := ⟨hU.1,hU.2,(hWidth u hU).le,le_rfl⟩
  have ht0 := uEps_neg heps.1
  have he16 := heO.2.le.trans (min_le_left _ _)
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc0 hc1 heps.1.le he16
  have hx0 : 3/4 ≤ x := hShift.2.2.2.1.le
  have hx1 : x ≤ 1 := hShift.2.2.2.2.1.trans hc1.le
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hx0])
  have hS0 : S ⊆ D0 := fun q hq =>
    ⟨hq.2.2.1,hq.2.2.2.trans_lt (vCurveEps_neg _ _ _ _ hΛ hce (hq.2.1.trans_lt ht0))⟩
  have hBg := rr64A_standingBackgroundNegative hn hΛ huBg hV0 hSb hCb
  obtain ⟨Ω₀,r₀,φ₀,hS₀,hC₀,hT₀,hE⟩ := HD (b0c n) hc uIn hu.2 huD eps heps.1 heD' ht
  obtain ⟨Ω₁,r₁,φ₁,hS₁,hC₁,hT₁,_,hSlope,_⟩ := HΓ (b0c n) hc uIn huΓ eps heΓ'
  have onCone (v : ℝ) (hv : v ∈ Icc t (vCurveEps (b0c n) Λ eps t)) :
      (t,v) ∈ S := ⟨ht.le,le_rfl,hv.1,hv.2⟩
  have hT (v : ℝ) (hv : (t,v) ∈ S) :
      r (t,v) = bgSourceRadius hn hΛ uIn (t,v) ∧
      φ (t,v) = (1-eps)*((b0c n/b0c n)*bgSourceScalar hn hΛ uIn (t,v)) := by
    obtain ⟨_,hr,hφ⟩ := hBg (t,v) ⟨hv.1,(hS0 hv).1,(hS0 hv).2⟩
    obtain ⟨hr',hφ'⟩ := hTrace v hv
    exact ⟨hr'.trans hr,by rw [hφ',hφ,div_self hcb.ne',one_mul]⟩
  have hEq := rr64A_regionIPrescribedUniqueness hΛ ht0 ht.le (hWidth t ⟨ht.le,le_rfl⟩)
    hS hS₁ hC hC₁ (fun v hv => (hT v (onCone v hv)).1.trans (hT₁ v (onCone v hv)).1.symm)
    (fun v hv => (hT v (onCone v hv)).2.trans (hT₁ v (onCone v hv)).2.symm) hSlope
  have hEq₀ := rr64A_regionIPrescribedUniqueness hΛ ht0 ht.le (hWidth t ⟨ht.le,le_rfl⟩)
    hS₀ hS₁ hC₀ hC₁ (fun v hv => (hT₀ v (onCone v hv)).1.trans (hT₁ v (onCone v hv)).1.symm)
    (fun v hv => (hT₀ v (onCone v hv)).2.trans (hT₁ v (onCone v hv)).2.symm) hSlope
  have hφ : EqOn φ φ₀ S := fun q hq => (hEq q hq).2.2.trans (hEq₀ q hq).2.2.symm
  rw [partialU_congr hφ hp,partialV_congr hφ hp]
  let δ := (1-x)*(3+2*x)/2
  let W := |u|
  let Y := |p.2|
  have hG := (garfExact_smooth ce).2.differentiableOn (by norm_num)
  have hφ₀ := hS₀.2.2.2.2.1.differentiableOn (by norm_num) p hp
  have hG' := hG p (hS0 hp)
  have hU' := Model2.partialU_subset hS0 hS₀.2.1 hp hG'
  have hV' := Model2.partialV_subset hS0 hS₀.2.1 hp hG'
  obtain ⟨_,_,_,_,_,hDu,hDv,hW1,_⟩ := hE p hp
  have hdU := partialU_sub (hS₀.2.1 p hp) hφ₀ (hG'.mono hS0)
  have hdV := partialV_sub (hS₀.2.1 p hp) hφ₀ (hG'.mono hS0)
  rw [hdU,hU',(garfExact_first ce (hS0 hp)).2.2.1] at hDu
  rw [hdV,hV',(garfExact_first ce (hS0 hp)).2.2.2.1] at hDv
  have hα : α = x*(x+1) := rfl
  have hExp : δ = 1-α+(x+1)/2 := by rw [hα]; dsimp [δ]; ring
  have hR : D ≤ C := by dsimp [C]; nlinarith [le_max_left (1:ℝ) K⁻¹]
  refine ⟨hDu.trans ?_,hDv.trans ?_⟩
  · rw [← hExp]
    exact mul_le_mul_of_nonneg_right hR (Real.rpow_nonneg (abs_nonneg _) _)
  have hW : 0 < W := abs_pos.mpr (hU.2.trans_lt ht0).ne
  let Kε := curveCoeffEps (b0c n) Λ eps
  have hKε : 0 < Kε := rrP_curveCoefficient_pos hΛ
  have hKK : K ≤ Kε := (HK (b0c n) eps hc heps.1.le he16).1
  have hKN : Kε⁻¹ ^ x ≤ max 1 K⁻¹ := by
    have hi : Kε⁻¹ ≤ K⁻¹ := inv_anti₀ hK hKK
    have hn : 0 ≤ Kε⁻¹ := inv_nonneg.mpr hKε.le
    rcases le_total Kε⁻¹ 1 with h | h
    · exact (Real.rpow_le_one hn h (by linarith only [hx0])).trans (le_max_left _ _)
    · exact ((Real.rpow_le_rpow_of_exponent_le h hx1).trans_eq (Real.rpow_one _)).trans
        (hi.trans (le_max_right _ _))
  have hY : Y = Kε*W^(x+2) := by
    change |vCurveEps (b0c n) Λ eps u| = _
    rw [rrP_curveFormula hce,abs_neg,abs_of_pos (mul_pos hKε (Real.rpow_pos_of_pos hW _))]
  have hratio : W/Y = Kε⁻¹ * W^(-(x+1)) := by
    rw [hY]
    calc
      _ = Kε⁻¹ * (W^(1:ℝ) / W^(x+2)) := by
        rw [Real.rpow_one]
        field_simp
      _ = _ := by rw [← Real.rpow_sub hW, show 1-(x+2) = -(x+1) by ring]
  have hPow : W*(W/Y)^x = (Kε⁻¹)^x*W^(1-α) := by
    rw [hratio, Real.mul_rpow (inv_nonneg.mpr hKε.le) (Real.rpow_nonneg hW.le _),
      ← Real.rpow_mul hW.le, mul_left_comm]
    have hz : W * W^(-(x+1)*x) = W^(1-α) := by
      calc
        _ = W^(1:ℝ)*W^(-(x+1)*x) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hW, hα]; congr 1; ring
    rw [hz]
  have hSmall : W^δ ≤ W^(1-α) :=
    Real.rpow_le_rpow_of_exponent_ge hW hW1 (by rw [hExp]; linarith only [hx0])
  change D*(W*(W/Y)^x+W^δ) ≤ C*W^(1-α)
  rw [hPow]
  calc
    _ ≤ D*(max 1 K⁻¹*W^(1-α)+W^(1-α)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right hKN (Real.rpow_nonneg hW.le _)) hSmall) hD.le
    _ = _ := by dsimp [C]; ring

end CriticalCollapse.Prio12
