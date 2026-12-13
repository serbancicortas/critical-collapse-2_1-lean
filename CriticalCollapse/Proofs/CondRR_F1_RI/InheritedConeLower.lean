module

public import CriticalCollapse.Proofs.CondRR_F1_RI.BackgroundPositivity
public import CriticalCollapse.Proofs.CondRR_F1_RI.InheritedConeBounds

@[expose] public section

namespace CriticalCollapse.Cond

open Set CentreExt DoubleNull Elem GammaCe NCData Ri211 Riabc272 RrChainA Rrx294

set_option autoImplicit false

/-- The small-cone lower weight extends across the fixed admissible range.
For cone times bounded away from zero, the radius-wave integral has a
uniform centre-gauge lower bound and the background curve bounds `|v|`
away from zero. -/
theorem rrF1RI_coneRadiusLowerOnInheritedRange {n : ℕ} {Λ η : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hη : η ∈ Ioc (0 : ℝ) 1) :
    let L1 := rrF1L1_source hn hΛ
    let params := rrP_source hn hΛ hη.1
    let cut := params.choose_spec.2.2.choose_spec.2.choose_spec.2.choose_spec.2
    let U := min params.choose L1.choose_spec.2.choose
    let e := min cut.choose L1.choose_spec.2.choose_spec.2.choose
    ∃ b > 0, ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn ∈ Ico (-U) 0, ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let a := uEps eps
      let z := epsilonSeam c Λ eps
      let G := regionIEps uIn a c Λ eps
      ∀ D : NonCollapsingSolutionData a z eps Λ,
        D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn → D.domainEps = G →
        HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
      ∀ v ∈ Icc a z, |v| ≤ |a|/4 →
        b*|Λ| *|a|^(c^2+2)*|v|^(-c^2-1) ≤
          partialV G (partialV G D.radiusEps) (a,v) := by
  intro L1 params cut U e
  obtain ⟨B,hB,δ,hδ,H⟩ := rrF1RI_smallConeRadiusLower hn hΛ
  obtain ⟨K,hK,_,_,HK⟩ := rrP_uniformCurveCoefficient hn hΛ
  let W := min 1 (K*δ^3)
  have hW : 0 < W := lt_min zero_lt_one (by positivity)
  let b := min B ((3/16)*W^2)
  have hb : 0 < b := lt_min hB (by positivity)
  refine ⟨b,hb,?_⟩
  obtain ⟨_,hU₁,_,_,_,_⟩ := rrF1RI_inheritedRange hn hΛ hη
  intro c hc uIn hu eps he a z G D hDB hDG hdB v hv hFourth
  have ha := uEps_neg he.1
  by_cases hδa : |a| ≤ δ
  · have h := H c uIn a z eps hc ha hδa D hDB hdB v hv hFourth
    rw [hDG] at h
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg Λ)) (by positivity)) (by positivity)).trans h
  · have hpD := D.cone v hv
    have hpB := hDB ▸ hpD
    have hKc : 0 < curveCoeffEps c Λ 0 := rrP_curveCoefficient_pos hΛ
    have hKbound : K ≤ curveCoeffEps c Λ 0 :=
      (HK c 0 hc (by norm_num) (by norm_num)).1
    have hTop : v ≤ -(curveCoeffEps c Λ 0*|a|^(c^2+2)) := hpB.2.2.2
    have haAbs := abs_pos.mpr ha.ne
    have hv₀ : v < 0 := hTop.trans_lt (neg_lt_zero.mpr (mul_pos hKc (Real.rpow_pos_of_pos haAbs _)))
    have hV := abs_pos.mpr hv₀.ne
    have ha₁ : |a| ≤ 1 := by
      rw [abs_of_neg ha]
      have h := hpB.1
      linarith only [h,(neg_le_neg hU₁).trans hu.1]
    have hav : a < v := by
      rw [abs_of_neg hv₀,abs_of_neg ha] at hFourth
      linarith only [ha,hFourth]
    let Q := centreTriangle a v
    have hQD : Q ⊆ D.domain := by
      rw [hDB]
      exact riaEs_region_triangle (sq_nonneg c) hKc hpB
    have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_centreTriangle hav
    have hsQ : IsDoubleNullSolution 3 Λ Q D.OmegaSq D.radius D.phi :=
      Model2.isDoubleNullSolution_mono D.solution hQD hQ
    have hdQ := LocRi191.hasCenterData_restrict (LocRi191.gtContU_solution_two D.solution) hdB hQD hQ
    have hPos := rrF1RI_backgroundRadiusSecondLower hav hv₀ hΛ
      (sq_pos_iff.mp ((by norm_num : (0:ℝ) < 7/8).trans_le (rrP_sourceParameterBounds hn hc).1)) hsQ hdQ
    have hPoint : (a,v) ∈ Q := ⟨le_rfl,hav.le,le_rfl⟩
    have hSame := Ren227.iterate_partialV_subset hQD hQ D.solution.2.1
      (D.solution.2.2.2.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)) (by decide : 2 ≤ 2) hPoint
    change partialV Q (partialV Q D.radius) (a,v) = _ at hSame
    have hSame' := (rrF1RI_coneRadiusJets D hv).2.1
    change partialV D.domainEps (partialV D.domainEps D.radiusEps) (a,v) = _ at hSame'
    rw [hDG] at hSame'
    have hV₁ : |v| ≤ 1 := (by
      rw [abs_of_neg hv₀,abs_of_neg ha]
      exact neg_le_neg hv.1 : |v| ≤ |a|).trans ha₁
    have hc₁ := (rrP_sourceParameterBounds hn hc).2.le
    have hWv : W ≤ |v| := by
      refine (min_le_right _ _).trans ?_
      calc
        K*δ^3 ≤ K*|a|^3 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hδ.le (le_of_not_ge hδa) _) hK.le
        _ ≤ curveCoeffEps c Λ 0*|a|^(c^2+2) := by
          refine mul_le_mul hKbound ?_ (by positivity) hKc.le
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge haAbs ha₁ (by
            norm_num
            linarith only [hc₁])
        _ ≤ |v| := by rw [abs_of_neg hv₀]; exact le_neg.mp hTop
    have hEx : |v|^(-c^2-1) ≤ (W^2)⁻¹ := by
      refine (Real.rpow_le_rpow_of_exponent_ge hV hV₁
        (show (-2:ℝ) ≤ -c^2-1 by linarith only [hc₁])).trans ?_
      rw [show (-2:ℝ) = -(2:ℝ) by norm_num,Real.rpow_neg hV.le,Real.rpow_two]
      exact (inv_le_inv₀ (sq_pos_of_pos hV) (sq_pos_of_pos hW)).2
        (pow_le_pow_left₀ hW.le hWv _)
    have hA : |a|^(c^2+2) ≤ |a| := by
      conv_rhs => rw [← Real.rpow_one |a|]
      exact Real.rpow_le_rpow_of_exponent_ge haAbs ha₁ (by nlinarith only [sq_nonneg c])
    have hGap : 3*|a|/4 ≤ v-a := by
      rw [abs_of_neg ha]
      rw [abs_of_neg ha,abs_of_neg hv₀] at hFourth
      linarith only [hFourth]
    calc
      _ ≤ ((3/16)*W^2)*|Λ| *|a| *(W^2)⁻¹ :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))
          hA (by positivity) (by positivity)) hEx (by positivity) (by positivity)
      _ = (|Λ|/4)*(3*|a|/4) := by field_simp [hW.ne']; ring
      _ ≤ (|Λ|/4)*(v-a) := mul_le_mul_of_nonneg_left hGap (by positivity)
      _ ≤ _ := hPos.trans_eq (hSame.trans hSame'.symm)

end CriticalCollapse.Cond
