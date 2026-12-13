module

public import CriticalCollapse.Proofs.Prio12.FirstStripJChart

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set MeasureTheory NCData Elem Prio12

/-- RR-64-B1 (RR-64-B §3.3, L.1601). The scalar-product density for
the physical J estimate is exactly the scalar-product density in the
real power chart. This uses the frozen within-domain jets at both edges
and the Jacobian from the literal inverse coordinate. -/
theorem firstStrip_pastScalarDensity {c Λ eps uIn : ℝ} (hΛ : Λ < 0) (heps : 0 < eps)
    (hc : cEps c eps ≠ 0) (ha : (cEps c eps)^2 < 1)
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} :
    let a := (cEps c eps)^2
    let b := 1-a
    let m := 1/(2*b)
    let t := uEps eps
    let S := {z : ℝ × ℝ | z ∈ regionIIEps uIn t c Λ eps ∧ z.2 ≤ vCurveEps c Λ eps t}
    let E := (fun z : ℝ × ℝ => (z.1,negativePowerChart b z.2)) '' D
    let w := fun z : ℝ × ℝ => (z.1,negativePowerChart b⁻¹ z.2)
    let P := φ ∘ w
    D ⊆ S → IsDoubleNullSolution 2 Λ D Ω r φ →
    ∀ z ∈ E, |partialU E P z*partialV E P z| =
      (2*m*|z.2|^(2*m-1))*|partialU D φ (w z)*partialV D φ (w z)| := by
  intro a b m t S E w P hDS hSol z hz
  have hb : 0 < b := sub_pos.mpr ha
  have hm : 0 < m := one_div_pos.mpr (by positivity)
  obtain ⟨y,hy,rfl⟩ := hz
  have hNeg (z : ℝ × ℝ) (hz : z ∈ D) : z.2 < 0 :=
    firstStrip_negativeOutgoing hΛ heps hc z (hDS hz)
  have hy0 := hNeg y hy
  have hV0 : negativePowerChart b y.2 < 0 :=
    neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hy0) _)
  have hwy : w (y.1,negativePowerChart b y.2) = y := by
    dsimp only [w]
    rw [negativePowerChart_inverse hb.ne' hy0]
  obtain ⟨hu,hv⟩ := negativePowerChart_partials hb hNeg hSol.2.1 hy
    (hSol.2.2.2.2.1.differentiableOn (by norm_num) y hy)
  change partialU E P (y.1,negativePowerChart b y.2) = _ at hu
  have hJ : (b*(-y.2)^(b-1))⁻¹ = 2*m*|y.2|^a := by
    have H := firstStripPower_reciprocalJacobian (v := y.2) ha
    change 2*m*|y.2|^a = ((1/(2*m))*|y.2|^(1/(2*m)-1))⁻¹ at H
    rw [firstStripPower_exponent ha,abs_of_neg hy0] at H
    simpa only [abs_of_neg hy0] using H.symm
  change partialV E P (y.1,negativePowerChart b y.2) =
    (b*(-y.2)^(b-1))⁻¹*partialV D φ y at hv
  rw [hJ] at hv
  have habs : |negativePowerChart b y.2| = |y.2|^b := by
    rw [abs_of_neg hV0,negativePowerChart,neg_neg,abs_of_neg hy0]
  have hIndex : b*(2*m-1) = a := by
    dsimp only [m]
    field_simp [hb.ne']
    dsimp only [b]
    ring
  have hPower : |negativePowerChart b y.2|^(2*m-1) = |y.2|^a := by
    rw [habs,← Real.rpow_mul (abs_nonneg _),hIndex]
  dsimp only
  rw [hu,hv,hwy,hPower,show ∀ x y k : ℝ, x*(k*y)=k*(x*y) by intros; ring,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*m*|y.2|^a)]

/-- RR-64-B1 (RR-64-B §3.3, L.1601). The physical curved bulk of the
scalar derivative product equals the area integral of the frozen power-chart
jets on the matching curved past, with no Jacobian loss in its estimate. -/
theorem firstStrip_pastScalarBulk {c Λ eps uIn : ℝ}
    (hΛ : Λ < 0) (heps : 0 < eps) (hc : cEps c eps ≠ 0) (ha : (cEps c eps)^2 < 1)
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} :
    let a := (cEps c eps)^2
    let b := 1-a
    let β := 2-a*(a+1)
    let K := (curveCoeffEps c Λ eps)^b
    let t := uEps eps
    let S := {z : ℝ × ℝ | z ∈ regionIIEps uIn t c Λ eps ∧ z.2 ≤ vCurveEps c Λ eps t}
    let E := (fun z : ℝ × ℝ => (z.1,negativePowerChart b z.2)) '' D
    let v := negativePowerChart b⁻¹
    let P := φ ∘ (fun z : ℝ × ℝ => (z.1,v z.2))
    let VC := fun u : ℝ => -(K*|u|^β)
    let uC := fun V : ℝ => -(|V|/K)^(1/β)
    D ⊆ S → IsDoubleNullSolution 2 Λ D Ω r φ →
    ∀ p ∈ E,
      let Q := {z : ℝ × ℝ | z.1 ∈ Icc p.1 (uC p.2) ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ p.2}
      Q ⊆ E →
      (∫ s in p.1..uC p.2, ∫ y in vCurveEps c Λ eps s..v p.2,
        |partialU D φ (s,y)*partialV D φ (s,y)|) =
      ∫ z in Q, |partialU E P z*partialV E P z| := by
  intro a b β K t S₀ E v P VC uC hDS hSol p hp Q hQE
  have hb : 0 < b := sub_pos.mpr ha
  have ht : t < 0 := uEps_neg heps
  have hβ : 0 < β := by
    rw [show β = (1-a)*(a+2) by dsimp [β]; ring]
    exact mul_pos hb (by dsimp [a]; positivity)
  have hK : 0 < K := by
    dsimp only [K,curveCoeffEps]
    exact Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)) _
  let S := {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ t ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ VC t}
  have hE : (fun z : ℝ × ℝ => (z.1,negativePowerChart b z.2)) '' S₀ = S :=
    firstStripPower_eq_realFirstStrip hΛ hc ha ht
  have hpS : p ∈ S := hE ▸ image_mono hDS hp
  obtain ⟨x,⟨hx,hCurve⟩,_⟩ := realFirstStrip_matchingPoint ht hK hβ hpS
  have hx0 := hx.2.trans_lt ht
  have hTop : uC p.2 = x := strip2B_realFirstStripMatchingTime hK hβ hx0 hCurve
  have hle : p.1 ≤ uC p.2 := hTop ▸ hx.1
  have hTopLe : uC p.2 ≤ t := hTop ▸ hx.2
  have hp₂ : p.2 < 0 := hpS.2.2.2.trans_lt
    (neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) β)))
  have hNeg (z : ℝ × ℝ) (hz : z ∈ D) : z.2 < 0 :=
    firstStrip_negativeOutgoing hΛ heps hc z (hDS hz)
  have hMap (s W : ℝ) (hW : (s,W) ∈ E) : (s,v W) ∈ D := by
    obtain ⟨z,hz,he⟩ := hW
    have hz0 := hNeg z hz
    have hs := congrArg Prod.fst he
    have hw := congrArg Prod.snd he
    dsimp only at hs hw
    rw [← hs,← hw]
    simpa only [v,negativePowerChart_inverse hb.ne' hz0,Prod.eta] using hz
  have hP := (negativePowerChart_solution_iff hb hNeg 2).2 hSol
  have hDiff := hP.2.1
  have hP2 : ContDiffOn ℝ 2 P E := hP.2.2.2.2.1
  have hUP := (DoubleNull.contDiffOn_partialU (n := 1) hP2 hDiff).continuousOn
  have hVP := (DoubleNull.contDiffOn_partialV (n := 1) hP2 hDiff).continuousOn
  have hUφ := (DoubleNull.contDiffOn_partialU (n := 1) hSol.2.2.2.2.1 hSol.2.1).continuousOn
  have hVφ := (DoubleNull.contDiffOn_partialV (n := 1) hSol.2.2.2.2.1 hSol.2.1).continuousOn
  let F := fun z : ℝ × ℝ => |partialU E P z*partialV E P z|
  have hF : ContinuousOn F Q := ((hUP.mul hVP).abs).mono hQE
  rw [← (strip2B_realFirstStripFubini ht hK hβ hpS hF).2.2.2.1]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hle] at hs
  have hs0 : s < 0 := hs.2.trans_lt (hTopLe.trans_lt ht)
  have hVCeq : negativePowerChart b (vCurveEps c Λ eps s) = VC s :=
    firstStripPower_matchingCurve hΛ hc s
  have hsChart : v (VC s) = vCurveEps c Λ eps s := by
    rw [← hVCeq]
    exact negativePowerChart_inverse hb.ne' (vCurveEps_neg c Λ eps s hΛ hc hs0)
  have hmono := (negativePowerChart_diffeomorphism (inv_pos.mpr hb) 1).strictMonoOn
  have hL0 : VC s < 0 :=
    neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hs0.ne) β))
  have hWle : VC s ≤ p.2 := by
    rw [← hCurve]
    have hsx : s ≤ x := hs.2.trans_eq hTop
    have hAbs : |x| ≤ |s| := by rw [abs_of_neg hx0,abs_of_neg hs0]; exact neg_le_neg hsx
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hAbs hβ.le) hK.le)
  have hmaps : MapsTo (fun y : ℝ => (s,y)) (Icc (v (VC s)) (v p.2)) D := by
    intro y hy
    have hy0 : y < 0 := hy.2.trans_lt
      (neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hp₂) _))
    let W := negativePowerChart b y
    have hW0 : W < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hy0) _)
    have hvW : v W = y := negativePowerChart_inverse hb.ne' hy0
    have hWM : W ∈ Icc (VC s) p.2 := by
      refine ⟨(hmono.le_iff_le hL0 hW0).mp ?_,(hmono.le_iff_le hW0 hp₂).mp ?_⟩
      · change v (VC s) ≤ v W
        rw [hvW]
        exact hy.1
      · change v W ≤ v p.2
        rw [hvW]
        exact hy.2
    exact hvW ▸ hMap s W (hQE ⟨hs,hWM.1,hWM.2⟩)
  have hInt := rr64b1_realJChartIntegral (f := fun y => |partialU D φ (s,y)*partialV D φ (s,y)|)
    (inv_pos.mpr hb) hWle hp₂
    (((hUφ.mul hVφ).abs).comp (continuous_const.prodMk continuous_id).continuousOn hmaps)
  change (∫ y in vCurveEps c Λ eps s..v p.2, |partialU D φ (s,y)*partialV D φ (s,y)|) =
    ∫ W in VC s..p.2, F (s,W)
  rw [← hsChart]
  change (∫ y in negativePowerChart b⁻¹ (VC s)..negativePowerChart b⁻¹ p.2, _) = _
  rw [hInt]
  apply intervalIntegral.integral_congr
  intro W hW
  rw [uIcc_of_le hWle] at hW
  have H := firstStrip_pastScalarDensity hΛ heps hc ha hDS hSol (s,W) (hQE ⟨hs,hW.1,hW.2⟩)
  have hbInv : b⁻¹ = 2*(1/(2*b)) := by field_simp [hb.ne']
  change _ = |partialU E P (s,W)*partialV E P (s,W)|
  change |partialU E P (s,W)*partialV E P (s,W)| =
    (2*(1/(2*b))*|W|^(2*(1/(2*b))-1))*|partialU D φ (s,v W)*partialV D φ (s,v W)| at H
  rw [H, ← hbInv]

end CriticalCollapse.EpsChainB
