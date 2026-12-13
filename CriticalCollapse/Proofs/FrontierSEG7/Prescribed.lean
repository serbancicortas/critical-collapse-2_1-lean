module

public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_2_proposition
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.Background
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.Charts
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.BondiJets
import CriticalCollapse.Proofs.RrChainD.StripSourceJets
import CriticalCollapse.Proofs.RrChainA.ApproximateStripSource
import CriticalCollapse.Proofs.RrChainC.Coordinate
import CriticalCollapse.Proofs.RrChainC.DispersionOnSuppliedDevelopment
import CriticalCollapse.Proofs.RrChainD.PrescribedFiniteEstimates
import CriticalCollapse.Proofs.RrChainD.PrescribedMixedBondi

@[expose] public section

namespace CriticalCollapse.FrontierSEG7

open Set B0 B0x287 BdFam Cond DoubleNull Elem Eps290 GammaCe Gcc258 Geom Gt36 LocRi191
  NCData Rrx294 RrChainA RrChainC RrChainD
open scoped ContDiff

set_option autoImplicit false

/-- Proposition 6.5, Step 4 (L.2697–2704). The lower-edge radius
estimate and the outgoing slope control the radius on the full closed strip. -/
private theorem stripRadiusBounds {uIn t W Λ a m H A C : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (ht : t < 0) (hW : W < 0) (hW1 : |W| ≤ 1) (ha : 0 ≤ a) (hm : 1 ≤ m)
    (hA : 0 ≤ A) (hH : 0 ≤ H) (hC : 4 ≤ C)
    (hCU : H*|uIn| ≤ 1/4) (hU : |uIn| ≤ 1)
    (hWidth : |W| ≤ A*|t|^((a+2)/m))
    (hCoef : 1 + H + H*(1+A^m) ≤ C)
    (hs : IsDoubleNullSolution 3 Λ (strip2 uIn t W) Ω r φ)
    (hSeam : ∀ u ∈ Icc uIn t, |r (u,W)-|u|/2| ≤ H*|u|^(a+2))
    (hSlope : ∀ p ∈ strip2 uIn t W,
      0 ≤ partialV (strip2 uIn t W) r p ∧ partialV (strip2 uIn t W) r p ≤
        H*(|p.1|^(a+2)+|p.2|^(m-1))) :
    ∀ p ∈ strip2 uIn t W, |p.1|/C ≤ r p ∧ r p ≤ C*|p.1| := by
  intro p hp
  let x := |p.1|
  have hx : 0 < x := abs_pos.mpr (hp.2.1.trans_lt ht).ne
  have hxU : x ≤ |uIn| := abs_le_abs_of_nonpos (hp.2.1.trans ht.le) hp.1
  have hx1 := hxU.trans hU
  have hxp : x^(a+2) ≤ x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith : 1 ≤ a+2)
  have hxr : x^(a+2) ≤ x*x := by
    simpa only [Real.rpow_two, pow_two] using
      Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith : 2 ≤ a+2)
  have hq := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hxU hH).trans hCU) hx.le
  have hR := abs_le.mp (hSeam p.1 ⟨hp.1,hp.2.1⟩)
  have hRlo : x/4 ≤ r (p.1,W) := by
    linarith only [hR.1,(mul_le_mul_of_nonneg_left hxr hH).trans (by simpa only [mul_assoc] using hq)]
  have hRhi : r (p.1,W) ≤ (1+H)*x := by
    linarith only [hR.2,mul_le_mul_of_nonneg_left hxp hH,hx.le]
  have hAbsT : |t| ≤ x := abs_le_abs_of_nonpos ht.le hp.2.1
  have hWidthPow : |W| ^m ≤ A^m*x := by
    calc
      _ ≤ (A*|t|^((a+2)/m))^m := Real.rpow_le_rpow (abs_nonneg _) hWidth (zero_le_one.trans hm)
      _ = A^m*|t|^(a+2) := by
        rw [Real.mul_rpow hA (by positivity), ← Real.rpow_mul (abs_nonneg _),
          div_mul_cancel₀ _ (zero_lt_one.trans_le hm).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow (abs_nonneg _) hAbsT (by positivity)).trans hxp) (by positivity)
  have hSeg (z : ℝ) (hz : z ∈ Icc W p.2) : (p.1,z) ∈ strip2 uIn t W :=
    ⟨hp.1,hp.2.1,hz.1,hz.2.trans hp.2.2.2⟩
  have hFTC := Energy2.integral_partialV_segment (u := p.1) (a := W) (b := p.2)
    hs.2.1 (hs.2.2.2.1.of_le (by norm_num)) (fun z hz => hSeg z (by
      rwa [uIcc_of_le hp.2.2.1] at hz))
  have hNonneg := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hp.2.2.1
    (fun z hz => (hSlope (p.1,z) (hSeg z hz)).1)
  rw [hFTC] at hNonneg
  refine ⟨(div_le_div_of_nonneg_left hx.le (by norm_num) hC).trans
      (hRlo.trans (sub_nonneg.mp hNonneg)),?_⟩
  have hzPow (z : ℝ) (hz : z ∈ Icc W p.2) :
      |z|^(m-1) ≤ |W| ^(m-1) := by
    exact Real.rpow_le_rpow (abs_nonneg _) (abs_le_abs_of_nonpos
      (hz.2.trans hp.2.2.2) hz.1) (by linarith)
  have hAbs : p.2-W ≤ |W| := by rw [abs_of_neg hW]; linarith only [hp.2.2.2]
  have hDelta : r p - r (p.1,W) ≤ |W| *(H*(x^(a+2)+|W| ^(m-1))) := by
    have hSlopeC : ContinuousOn (fun z => partialV (strip2 uIn t W) r (p.1,z)) (Icc W p.2) :=
      (DoubleNull.contDiffOn_partialV (n := 0) (hs.2.2.2.1.of_le (by norm_num))
        hs.2.1).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hSeg
    have hBound := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hp.2.2.1
      (hSlopeC.intervalIntegrable_of_Icc hp.2.2.1)
      (intervalIntegrable_const (c := H*(x^(a+2)+|W| ^(m-1))))
      (fun z hz => (hSlope (p.1,z) (hSeg z hz)).2.trans
        (mul_le_mul_of_nonneg_left (add_le_add (le_refl (x^(a+2))) (hzPow z hz)) hH))
    rw [hFTC, intervalIntegral.integral_const, smul_eq_mul] at hBound
    exact hBound.trans (mul_le_mul_of_nonneg_right hAbs (by positivity))
  have hMul : |W| * |W| ^(m-1) = |W| ^m := by
    calc
      _ = |W| ^ (1 : ℝ) * |W| ^ (m-1) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add (abs_pos.mpr hW.ne), show 1 + (m-1) = m by ring]
  have hAcc : r p-r (p.1,W) ≤ H*(1+A^m)*x := by
    calc
      _ ≤ |W| *(H*(x^(a+2)+|W| ^(m-1))) := hDelta
      _ = H*(|W| *x^(a+2)+|W| *|W| ^(m-1)) := by ring
      _ ≤ H*(x+A^m*x) := by
        rw [hMul]
        exact mul_le_mul_of_nonneg_left (add_le_add
          ((mul_le_of_le_one_left (by positivity) hW1).trans hxp) hWidthPow) hH
      _ = _ := by ring
  exact (show r p ≤ (1+H+H*(1+A^m))*x by nlinarith only [hAcc,hRhi]).trans
    (mul_le_mul_of_nonneg_right hCoef hx.le)

/-- Proposition 6.5, Steps 4 and 5 (L.2697–2730). Combine the pointwise,
compact-parameter, and Bondi rows of the same closed strip. -/
private theorem stripPointwiseBounds {uIn t W Λ a₀ m T ε C CG CJ CR CK : ℝ}
    {Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ} (hu : uIn < t) (hW : W < 0) (hT : 0 ≤ T) :
    let S := strip2 uIn t W
    let logΩ₂ := fun p => Real.log (Ω₂ p)
    IsDoubleNullSolution 3 Λ S Ω₂ r₂ φ₂ →
    (∀ p ∈ S, |p.1| / C ≤ r₂ p ∧ r₂ p ≤ C * |p.1|) →
    (∀ p ∈ S, 0 < partialV S r₂ p) →
    (∀ p ∈ S, 0 < r₂ p) →
    0 < CG → CG ≤ C → CJ ≤ C → CR ≤ C →
    (∀ p ∈ S,
        CG⁻¹*(|p.1|^(a₀+2)+|p.2|^(2*m-1)) ≤ partialV S r₂ p ∧
        partialV S r₂ p ≤ CG*(|p.1|^(a₀+2)+|p.2|^(2*m-1)) ∧
        CG⁻¹*(|p.1|^a₀/(|p.1|^(a₀+2)+|p.2|^(2*m-1))) ≤ (Ω₂ p / (partialV S r₂ p)) ∧
        (Ω₂ p / (partialV S r₂ p)) ≤ CG*(|p.1|^a₀/(|p.1|^(a₀+2)+|p.2|^(2*m-1))) ∧
        CG⁻¹*|p.1|^a₀ ≤ Ω₂ p ∧ Ω₂ p ≤ CG*|p.1|^a₀ ∧
        |partialV S φ₂ p| ≤ CG*(|p.1|^(a₀+1)+|p.2|^(m-1)*|p.1|^(-(1 : ℝ)/2)) ∧
        |partialV S logΩ₂ p| ≤ CG*(|p.1|^(a₀+1)+|p.2|^(m-1-m/(a₀+2))) ∧
        |partialV S (partialV S r₂) p| ≤ CG*(|p.1|^(2*a₀+3)+|p.1|^(a₀+2)*|p.2|^(m-1-m/(a₀+2))+|p.2|^(2*m-2)) ∧
        |partialV S (partialV S φ₂) p| ≤ CG*(|p.1|^(2*a₀+2)+|p.2|^(m-2)*|p.1|^(-(1 : ℝ)/2)) ∧
        |partialV S (partialV S logΩ₂) p| ≤ CG*(|p.1|^(2*a₀+2)+|p.2|^(m-2-m/(a₀+2))) ∧
        |partialV S (partialV S (partialV S r₂)) p| ≤ CG*(|p.1|^(3*a₀+4)+|p.1|^(a₀+2)*|p.2|^(m-2-m/(a₀+2))+|p.2|^(2*m-3)) ∧
        |partialV S (partialV S (partialV S φ₂)) p| ≤ CG*(|p.1|^(3*a₀+3)+|p.2|^(m-3)*|p.1|^(-(1 : ℝ)/2)+|p.2|^(m-2-m/(a₀+2))*|p.1|^(a₀+1)) ∧
        |partialU S φ₂ p| ≤ CG*|p.1|^(-1 : ℝ)) →
    (∀ p ∈ S,
        |partialV S (partialV S (partialV S logΩ₂)) p| ≤
          CJ*T^(-(1/(4*m-2)))*(|p.1|^(3*a₀+3)+|p.2|^(m-2-m/(a₀+2))+|p.2|^(m-3)*T^(-(1 : ℝ)/2)) ∧
        |partialV S (partialV S (partialV S (partialV S r₂))) p| ≤
          CJ*T^(-(1/(4*m-2)))*(|p.1|^(4*a₀+5)+|p.1|^(a₀+2)*|p.2|^(m-2-m/(a₀+2))+|p.2|^(m-3)+
            (|p.1|^(a₀+2)+|p.2|^(2*m-1))*|p.2|^(m-3)*T^(-(1 : ℝ)/2))) →
    (∀ p ∈ S, ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |sourceRadialJet S r₂ (bondiGamma S Ω₂ r₂) j p| ≤
          CR*(|p.1|^(-2-(j : ℝ))+|p.2|^(1 / 2 : ℝ)*|p.1|^(-(20 : ℝ))) ∧
        |sourceRadialJet S r₂ (bondiGammabar S r₂) j p| ≤
          CR*(|p.1|^(-(j : ℝ))+|p.2|^(1 / 2 : ℝ)*|p.1|^(-(20 : ℝ))) ∧
        |sourceRadialJet S r₂ (bondiGammabar S r₂) 0 p| ≤ CR ∧
        |sourceRadialJet S r₂ φ₂ j p| ≤
          CR*(|p.1|^(-(j : ℝ))+|p.2|^(1 / 2 : ℝ)*|p.1|^(-(20 : ℝ))) ∧
        |sourceRadialJet S r₂ (partialU S φ₂) j p| ≤
          CR*(|p.1|^(-1-(j : ℝ))+|p.2|^(1 / 2 : ℝ)*|p.1|^(-(20 : ℝ))) ∧
        |sourceRadialJet S r₂ (partialU S φ₂) 0 p| ≤ CR*|p.1|^(-(1 : ℝ))) →
    (∀ p ∈ S, ∀ e ∈ Ioc (0 : ℝ) ε,
      |partialV S (partialV S (partialV S logΩ₂)) p| +
      |partialV S (partialV S (partialV S (partialV S r₂))) p| ≤
        CK*(2 : ℝ)^(m/((2*m-1)*e)) ∧
      CK*(2 : ℝ)^(m/((2*m-1)*e)) ≤ CK*(2 : ℝ)^(4/(7*e))) →
    let γ₂ := Gt36.bondiGamma S Ω₂ r₂
    let g₂ := Gt36.bondiGammabar S r₂
    let n₂ := partialU S φ₂
    let dv := partialV S
    let dr := BdBondi.radial S r₂
    (∀ p ∈ S,
      let x := |p.1|
      let w := |p.2|
      let h := a₀ + 2
      let y := x^h + w^(2 * m - 1)
      let j₃ := |(dv^[3]) logΩ₂ p|
      let j₄ := |(dv^[4]) r₂ p|
      x / C ≤ r₂ p ∧ r₂ p ≤ C * x ∧
      y / C ≤ dv r₂ p ∧ dv r₂ p ≤ C * y ∧
      (x^a₀ / y) / C ≤ γ₂ p ∧ γ₂ p ≤ C * (x^a₀ / y) ∧
      x^a₀ / C ≤ Ω₂ p ∧ Ω₂ p ≤ C * x^a₀ ∧
      |dv φ₂ p| ≤ C * (x^(a₀ + 1) + w^(m - 1) * x^(-(1 / 2 : ℝ))) ∧
      |dv logΩ₂ p| ≤ C * (x^(a₀ + 1) + w^(m - 1 - m / h)) ∧
      |(dv^[2]) r₂ p| ≤ C * (x^(2 * a₀ + 3) + x^h * w^(m - 1 - m / h) + w^(2 * m - 2)) ∧
      |(dv^[2]) φ₂ p| ≤ C * (x^(2 * a₀ + 2) + w^(m - 2) * x^(-(1 / 2 : ℝ))) ∧
      |(dv^[2]) logΩ₂ p| ≤ C * (x^(2 * a₀ + 2) + w^(m - 2 - m / h)) ∧
      |(dv^[3]) r₂ p| ≤ C * (x^(3 * a₀ + 4) + x^h * w^(m - 2 - m / h) + w^(2 * m - 3)) ∧
      |(dv^[3]) φ₂ p| ≤ C *
        (x^(3 * a₀ + 3) + w^(m - 3) * x^(-(1 / 2 : ℝ)) + w^(m - 2 - m / h) * x^(a₀ + 1)) ∧
      j₃ ≤ C * T^(-1 / (4 * m - 2)) *
        (x^(3 * a₀ + 3) + w^(m - 2 - m / h) + w^(m - 3) * T^(-(1 / 2 : ℝ))) ∧
      j₄ ≤ C * T^(-1 / (4 * m - 2)) *
        (x^(4 * a₀ + 5) + x^h * w^(m - 2 - m / h) + w^(m - 3) + y * w^(m - 3) * T^(-(1 / 2 : ℝ))) ∧
      (∀ εa ∈ Ioc (0 : ℝ) ε,
        j₃ + j₄ ≤ CK * (2 : ℝ)^(m / ((2 * m - 1) * εa)) ∧
        CK * (2 : ℝ)^(m / ((2 * m - 1) * εa)) ≤ CK * (2 : ℝ)^(4 / (7 * εa))) ∧
      |g₂ p| ≤ C ∧ |n₂ p| ≤ C * x^(-1 : ℝ) ∧
      ∀ j ∈ Icc (1 : ℕ) 3,
        let rem := w^(1 / 2 : ℝ) * x^(-20 : ℝ)
        |(dr^[j]) γ₂ p| ≤ C * (x^(-2 - (j : ℝ)) + rem) ∧
        |(dr^[j]) g₂ p| ≤ C * (x^(-(j : ℝ)) + rem) ∧
        |(dr^[j]) φ₂ p| ≤ C * (x^(-(j : ℝ)) + rem) ∧
        |(dr^[j]) n₂ p| ≤ C * (x^(-1 - (j : ℝ)) + rem)) := by
  intro S logΩ₂ hUpperSol hRadius hPosSlope hPosRad hCG hCG'C hCJ'C hCR'C gRows jRows hBondi compactRows γ₂ g₂ n₂ dv dr p hp x w h y jet₃ jet₄
  have grow {x k y : ℝ} (h : x ≤ k*y) (hk : k ≤ C) (hy : 0 ≤ y) : x ≤ C*y :=
    h.trans (mul_le_mul_of_nonneg_right hk hy)
  have lower {x k y : ℝ} (hk₀ : 0 < k) (hk : k ≤ C) (hy : 0 ≤ y) (h : k⁻¹*y ≤ x) :
      y/C ≤ x := by
    rw [div_eq_mul_inv, mul_comm]
    exact (mul_le_mul_of_nonneg_right (inv_anti₀ hk₀ hk) hy).trans h
  have hHalf : -(1 : ℝ)/2 = -(1/2 : ℝ) := by ring
  obtain ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14⟩ :=
    gRows p hp
  obtain ⟨j3,j4⟩ := jRows p hp
  have compact := compactRows p hp
  have g0 := (hBondi p hp 1 le_rfl (by decide)).2.2.1
  have n0 := (hBondi p hp 1 le_rfl (by decide)).2.2.2.2.2
  simp only [hHalf] at g7 g10 g13 j3 j4
  dsimp only
  refine ⟨(hRadius p hp).1,(hRadius p hp).2,lower hCG hCG'C (by positivity) g1,
    grow g2 hCG'C (by positivity),lower hCG hCG'C (by positivity) g3,
    grow g4 hCG'C (by positivity),lower hCG hCG'C (by positivity) g5,
    grow g6 hCG'C (by positivity),grow g7 hCG'C (by positivity),grow g8 hCG'C (by positivity),
    grow g9 hCG'C (by positivity),grow g10 hCG'C (by positivity),grow g11 hCG'C (by positivity),
    grow g12 hCG'C (by positivity),grow g13 hCG'C (by positivity),?_,?_,compact,
    ?_,?_,?_⟩
  · dsimp only [jet₃,dv,x,w,h,Function.iterate_succ_apply',Function.iterate_zero,id_eq]
    change |partialV S (partialV S (partialV S logΩ₂)) p| ≤ _
    rw [neg_div,mul_assoc]
    exact grow (by simpa only [mul_assoc] using j3) hCJ'C (by positivity)
  · dsimp only [jet₄,dv,x,w,h,y,Function.iterate_succ_apply',Function.iterate_zero,id_eq]
    change |partialV S (partialV S (partialV S (partialV S r₂))) p| ≤ _
    rw [neg_div,mul_assoc]
    exact grow (by simpa only [mul_assoc] using j4) hCJ'C (by positivity)
  · rw [(strip2_bondiFamily_sourceJets hW hUpperSol hPosSlope p hp).2.1 0 (by decide)] at g0
    exact g0.trans hCR'C
  · have h := strip2_sourceRadialJet_iterate hW hUpperSol hPosSlope (by decide : 0 ≤ 2)
      (by decide) (Calc.contDiffOn_partialU (n := 2) hUpperSol.2.1 hUpperSol.2.2.2.2.1) hp
    rw [h] at n0
    exact grow n0 hCR'C (by positivity)
  · intro j hj
    have hj₁ : 1 ≤ j := hj.1
    have hj₃ : j ≤ 3 := hj.2
    obtain ⟨b1,b2,_,b3,b4,_⟩ := hBondi p hp j hj₁ hj₃
    have hIds := strip2_bondiFamily_sourceJets hW hUpperSol hPosSlope p hp
    rw [hIds.1 j hj.2] at b1
    rw [hIds.2.1 j hj.2] at b2
    rw [hIds.2.2.1 j hj.2] at b3
    have hnJet : sourceRadialJet S r₂ (partialU S φ₂) j p =
        (BdBondi.radial S r₂)^[j] (partialU S φ₂) p := by
      by_cases hj' : j ≤ 2
      · exact hIds.2.2.2 j hj'
      · have h : j = 3 := by omega
        subst j
        exact regionIIEpsilonPart2_radialNullThird hu hW hUpperSol hPosRad hPosSlope hp
    rw [hnJet] at b4
    exact ⟨grow b1 hCR'C (by positivity),grow b2 hCR'C (by positivity),
      grow b3 hCR'C (by positivity),grow b4 hCR'C (by positivity)⟩

/-- Graph node P:region-ii-epsilon-part-2-proposition (L.2639–2730).
The prescribed mixed development covers the two charts of the second strip
and supplies the dispersion bounds and closed-strip pointwise estimates. -/
theorem regionIIEpsilonPart2Proposition_prescribedEstimates :
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let α := alphaC c
    let a₀ := c^2
    let m := (n : ℝ)
    ∀ η ∈ Ioc (0 : ℝ) (min (1 / (4 * m)) ((2 - α) / 40)),
    ∀ Cbg > (0 : ℝ),
    ∃ U > 0, U ≤ 1 ∧
    ∃ ε₅ > 0, ε₅ ≤ 1 / (200 * m^2) ∧
    ∃ C ≥ (1 : ℝ), ∃ CJ > 0,
    ∀ uIn ∈ Ico (-U) 0,
    ∀ V₀ ∈ Ioc (0 : ℝ) 1,
    ∃ εIn > 0, εIn ≤ min ε₅ (eps1 uIn) ∧
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
    let DB := b0P n uIn V₀
    IsSection3to5Background n c Λ uIn V₀ Cbg
      (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) Ωb rb φb →
    IsDoubleNullSolution 3 Λ DB Ωb rb φb →
    ∀ ε ∈ Ioo 0 εIn,
    let t := uEps ε
    let v := epsilonSeam c Λ ε
    let Vε := epsilonVSeam n c Λ ε
    let L := b0VGamma n t
    let a := phiCenterLog (cEps c ε)
    ∃ K J O G : ℝ → ℝ, ∃ XL : ℝ → ℝ × ℝ × ℝ,
    let X := K V₀
    ∃ d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X) centerLine a
      (fun p => Real.exp (mixedDatum t a XL p).2.1)
      (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2),
    IsMaximalBackwardDevelopment d ∧
    (∀ V, HasDerivAt K (J V) V ∧ 0 < J V) ∧
    EqOn K (GammaCe.inverseOutgoingChart n) (Icc L (b0VC n Λ t)) ∧
    IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc L V₀)) (Icc L V₀) (Icc t X) ∧
    (∃ ηMixed > 0, MixedData 3 Λ uIn t X ηMixed a XL d.lapse d.radius d.scalar) ∧
    (∀ V ∈ Icc L V₀,
      d.radius (t,K V) = rb (t,V) ∧ d.lapse (t,K V)*J V = G V ∧
      d.scalar (t,K V) = (1-ε)*φb (t,V)) ∧
    (∀ V ∈ Ico L 0,
      G V = 2*(n:ℝ)*|V|^((2*n-1:ℕ):ℝ)*O (GammaCe.inverseOutgoingChart n V)) ∧
    ContDiffOn ℝ ∞ O (Ico t 0) ∧ (∀ x ∈ Ico t 0, 0 < O x) ∧ O t = 1 ∧
    (∀ x ∈ Ico t 0, HasDerivWithinAt (fun s => Real.log (O s))
      (interiorLapseCoefficient t ε (fun s => rb (t,b0Vchart n s))
        (fun s => φb (t,b0Vchart n s)) x) (Ico t 0) x) ∧
    ∃ D : NonCollapsingInteriorData t ε Λ,
    ∃ E : NonCollapsingExteriorData D v Vε V₀,
    D.domain = b0D uIn ∧ D.OmegaSq = paperLapse n Ωb ∧
    D.radius = rb ∘ toUV n ∧ D.phi = φb ∘ toUV n ∧
    E.domain = DB ∧ E.OmegaSq = Ωb ∧ E.radius = rb ∧ E.phi = φb ∧
    (∀ V ∈ Icc Vε V₀, E.OmegaEpsSq (t, V) = d.lapse (t, K V) * J V) ∧
    let B := strip2 uIn t Vε
    let map := fun p : ℝ × ℝ => (p.1, K p.2)
    let Ω := fun p : ℝ × ℝ => d.lapse (map p) * derivWithin K (Icc Vε 0) p.2
    let R := d.radius ∘ map
    let P := d.scalar ∘ map
    let T := |t|
    let γ := fun V => Gt36.bondiGamma DB Ωb rb (t, V)
    let χ := tildeV ε a₀ T γ
    let Wε := χ Vε
    let inv := Function.invFunOn χ (Icc Vε 0)
    let S₂ := strip2 uIn t Wε
    let changeCoord := fun p : ℝ × ℝ => (p.1, inv p.2)
    let Ω₂ := fun p : ℝ × ℝ => Ω (changeCoord p) * Real.exp (-coneLogJacobian E a₀ (inv p.2))
    let r₂ := R ∘ changeCoord
    let φ₂ := P ∘ changeCoord
    let logΩ₂ := fun p => Real.log (Ω₂ p)
    let γ₂ := Gt36.bondiGamma S₂ Ω₂ r₂
    let g₂ := Gt36.bondiGammabar S₂ r₂
    let n₂ := partialU S₂ φ₂
    let dv := partialV S₂
    let dr := BdBondi.radial S₂ r₂
    uIn < t ∧ t < v ∧ Vε < 0 ∧ Wε < 0 ∧ K Vε = v ∧
    B ⊆ DB ∩ closure (interior DB) ∧
    B ⊆ map ⁻¹' d.domain ∧
    IsDoubleNullSolution 3 Λ B Ω R P ∧
    IsDoubleNullSolution 3 Λ S₂ Ω₂ r₂ φ₂ ∧
    (∀ V ∈ Icc Vε 0,
      R (t, V) = E.radiusEps (t, V) ∧ Ω (t, V) = E.OmegaEpsSq (t, V) ∧
      P (t, V) = E.phiEps (t, V)) ∧
    IsIncrDiffeoOn 4 χ inv (Icc Vε 0) (Icc Wε 0) ∧
    (∀ V ∈ Icc Vε 0,
      let j := (2 * T^a₀ / γ V)^(ε * (2 - ε))
      HasDerivWithinAt χ j (Icc Vε 0) V ∧ j ∈ Icc C⁻¹ C) ∧
    (∀ w ∈ Icc Wε 0,
      Ω₂ (t, w) = T^(-ε * a₀ * (2 - ε)) * Ωb (t, inv w)) ∧
    (let b := (cEps c ε)^2
     let mB := (2 * m - 1) * (1 - ε)^2
     let gEnd := fun z => E.OmegaEpsSq (t, z) / partialV E.domainEps E.radiusEps (t, z)
     let rVEnd := fun z => partialV E.domain E.radius (t, z)
     let ψ := stripPsi t Vε P
     let f := partialU B ψ
     let g := partialV B ψ
     ∀ p ∈ B,
       let x := |p.1|
       let weight := x^(2 - α - η) * (|p.2|^mB + x^(b + 2))
       let γP := Gt36.bondiGamma B Ω R p
       ((∫ z in Vε..p.2, g (p.1, z)^2) +
        (∫ s in p.1..t, ∫ z in Vε..p.2, |s|⁻¹ * g (s, z)^2) ≤
         C * x^(2 + (4 * m - 1) / (8 * m^2) - 2 * η)) ∧
       (∫ s in p.1..t, |s|^a₀ * f (s, p.2)^2) ≤ C * x^((5 * m - 1) / (4 * m^2) - 2 * η) ∧
       |x^b / γP - stripInvGammaWeight Λ b t gEnd p| ≤ C * weight ∧
       |partialV B R p - stripDvRA Λ b t gEnd rVEnd p| ≤ C * weight) ∧
    ContDiffOn ℝ 3 φ₂ S₂ ∧ ContDiffOn ℝ 3 logΩ₂ S₂ ∧ ContDiffOn ℝ 4 r₂ S₂ ∧
    (∀ p ∈ S₂,
      let x := |p.1|
      let w := |p.2|
      let h := a₀ + 2
      let y := x^h + w^(2 * m - 1)
      let j₃ := |(dv^[3]) logΩ₂ p|
      let j₄ := |(dv^[4]) r₂ p|
      x / C ≤ r₂ p ∧ r₂ p ≤ C * x ∧
      y / C ≤ dv r₂ p ∧ dv r₂ p ≤ C * y ∧
      (x^a₀ / y) / C ≤ γ₂ p ∧ γ₂ p ≤ C * (x^a₀ / y) ∧
      x^a₀ / C ≤ Ω₂ p ∧ Ω₂ p ≤ C * x^a₀ ∧
      |dv φ₂ p| ≤ C * (x^(a₀ + 1) + w^(m - 1) * x^(-(1 / 2 : ℝ))) ∧
      |dv logΩ₂ p| ≤ C * (x^(a₀ + 1) + w^(m - 1 - m / h)) ∧
      |(dv^[2]) r₂ p| ≤ C * (x^(2 * a₀ + 3) + x^h * w^(m - 1 - m / h) + w^(2 * m - 2)) ∧
      |(dv^[2]) φ₂ p| ≤ C * (x^(2 * a₀ + 2) + w^(m - 2) * x^(-(1 / 2 : ℝ))) ∧
      |(dv^[2]) logΩ₂ p| ≤ C * (x^(2 * a₀ + 2) + w^(m - 2 - m / h)) ∧
      |(dv^[3]) r₂ p| ≤ C * (x^(3 * a₀ + 4) + x^h * w^(m - 2 - m / h) + w^(2 * m - 3)) ∧
      |(dv^[3]) φ₂ p| ≤ C *
        (x^(3 * a₀ + 3) + w^(m - 3) * x^(-(1 / 2 : ℝ)) + w^(m - 2 - m / h) * x^(a₀ + 1)) ∧
      j₃ ≤ C * T^(-1 / (4 * m - 2)) *
        (x^(3 * a₀ + 3) + w^(m - 2 - m / h) + w^(m - 3) * T^(-(1 / 2 : ℝ))) ∧
      j₄ ≤ C * T^(-1 / (4 * m - 2)) *
        (x^(4 * a₀ + 5) + x^h * w^(m - 2 - m / h) + w^(m - 3) + y * w^(m - 3) * T^(-(1 / 2 : ℝ))) ∧
      (∀ εa ∈ Ioc (0 : ℝ) ε,
        j₃ + j₄ ≤ CJ * (2 : ℝ)^(m / ((2 * m - 1) * εa)) ∧
        CJ * (2 : ℝ)^(m / ((2 * m - 1) * εa)) ≤ CJ * (2 : ℝ)^(4 / (7 * εa))) ∧
      |g₂ p| ≤ C ∧ |n₂ p| ≤ C * x^(-1 : ℝ) ∧
      ∀ j ∈ Icc (1 : ℕ) 3,
        let rem := w^(1 / 2 : ℝ) * x^(-20 : ℝ)
        |(dr^[j]) γ₂ p| ≤ C * (x^(-2 - (j : ℝ)) + rem) ∧
        |(dr^[j]) g₂ p| ≤ C * (x^(-(j : ℝ)) + rem) ∧
        |(dr^[j]) φ₂ p| ≤ C * (x^(-(j : ℝ)) + rem) ∧
        |(dr^[j]) n₂ p| ≤ C * (x^(-1 - (j : ℝ)) + rem)) := by
  intro n hn Λ hΛ c α a₀ m η hη Cbg hCbg
  let εcap : ℝ := 1 / (200 * (n : ℝ)^2)
  have hn₁ : 1 ≤ n := by omega
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hc := b0c_sq_eq n hn
  have hη₁ := hη.2.trans (min_le_left _ _)
  have hδ : 0 < 2 - alphaC c := by
    change 0 < 2 - c^2 * (c^2 + 1)
    have ha := (b0Par_c_sq_mem n hn).1.2
    nlinarith only [mul_pos (sub_pos.mpr ha) (show 0 < c^2 + 2 by positivity)]
  obtain ⟨UD,hUD,domain⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  obtain ⟨UB,hUB,background⟩ := regionIIEpsilonPart2_backgroundData n hn Λ hΛ Cbg hCbg
  obtain ⟨UM,hUM,_,mixed⟩ := strip2G_standingWholeConeMixed n hn Λ hΛ
  obtain ⟨US,hUS,eS,heS,_,seam⟩ := strip2G_sourceSeamBetween n hn hΛ
  obtain ⟨UP,hUP,_,eP,heP,heP16,CP,hCP,CN,hCN,physical⟩ :=
    strip2G_sourceBootstrap_onPrescribedMixed hn hΛ hη.1 hη₁ Cbg hCbg
  obtain ⟨UG,hUG,_,eG,heG,_,CG,hCG,CJ,hCJ,CK,hCK,jets⟩ :=
    strip2GJ_onPrescribedMixed hn hΛ hη.1 hη₁ Cbg hCbg
  obtain ⟨UR,hUR,_,eR,heR,_,CR,hCR,bondi⟩ :=
    rr655_onPrescribedMixed hn hΛ hη.1 hη₁ Cbg hCbg
  obtain ⟨UJ,hUJ,CJc,hCJc,jacobian⟩ := strip2G_actualJacobianComparisons n hn Λ hΛ
  obtain ⟨UW,hUW,_,eW,heW,_,_,_,A,hA,width⟩ := strip2G_actualWidth n hn Λ hΛ
  let H := max CN CG
  have hH : 0 < H := hCN.trans_le (le_max_left _ _)
  let C : ℝ := max 4 (max CP (max CJc (max CJ (max CR
    (max CG (1 + H + H * (1 + A ^ (2 * (n : ℝ)))))))))
  have hC : 1 ≤ C := (by norm_num : (1 : ℝ) ≤ 4).trans (le_max_left _ _)
  have hC0 : 0 < C := one_pos.trans_le hC
  have leC {k : ℝ} (hk : k ∈ [4, CP, CJc, CJ, CR, CG, 1 + H + H * (1 + A ^ (2 * (n : ℝ)))]) :
      k ≤ C := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [C, le_max_iff]
  obtain ⟨U,hU,hUs⟩ := RiiOwnerA.common_positive_cutoff
    [1/2, UD, UB, UM, US, UP, UG, UR, UJ, UW, (4*H)⁻¹] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals positivity)
  obtain ⟨ε₅,hε₅,hEs⟩ := RiiOwnerA.common_positive_cutoff [εcap, eS, eP, eG, eR, eW] (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals positivity)
  have hUhalf := hUs (1/2) (by simp)
  refine ⟨U,hU,hUhalf.trans (by norm_num), ε₅,hε₅,hEs εcap (by simp),C,hC,CK,hCK,?_⟩
  intro uIn hu
  have cut {Z : ℝ} (hZ : Z ∈ [1/2, UD, UB, UM, US, UP, UG, UR, UJ, UW, (4*H)⁻¹]) :
      uIn ∈ Ico (-Z) 0 := ⟨(neg_le_neg (hUs _ hZ)).trans hu.1,hu.2⟩
  have hAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; exact neg_le.mp hu.1
  have hu₁ : -1 < uIn := by linarith only [hu.1,hUhalf]
  have he1 : 0 < eps1 uIn := by
    unfold eps1
    apply one_div_pos.mpr (Real.logb_pos (by norm_num) ?_)
    rw [lt_div_iff₀ (abs_pos.mpr hu.2.ne), one_mul, abs_of_neg hu.2]
    linarith
  intro V₀ hV₀
  refine ⟨min ε₅ (eps1 uIn),lt_min hε₅ he1,le_rfl,?_⟩
  intro Ωb rb φb DB hBg hSol ε hε t v V L a
  have hε1 := hε.2.trans_le (min_le_right _ _)
  have ecut {z : ℝ} (hz : z ∈ [εcap, eS, eP, eG, eR, eW]) : ε ≤ z :=
    ((hε.2.trans_le (min_le_left _ _)).le).trans (hEs _ hz)
  have he16 := (ecut (z := eP) (by simp)).trans heP16
  have he_lt : ε < 1 := he16.trans_lt (by norm_num)
  obtain ⟨hut,ht⟩ := (bn01_between_iff hu.2 hu₁ hε.1).2 hε1
  have hDomain := domain c hc uIn (cut (by simp))
  obtain ⟨hJets,hCentre,hCurve,hExt⟩ :=
    background uIn (cut (by simp)) V₀ hV₀.1 Ωb rb φb hBg hSol
  have hBG := And.intro hSol (And.intro hJets hCentre)
  obtain ⟨K,J,O,G,XL,d,hMax,hCenter,_,_,_,_,_,hDer,hK,hChart,hMixed,hTrace,
      hNeg,hO,hOpos,hO0,hORay⟩ :=
    mixed uIn V₀ (hAbs.trans (hUs _ (by simp))) hu.2 hV₀.1 hV₀.2 Ωb rb φb hBG hExt ε ⟨hε.1,he16⟩ hε1
  obtain ⟨htv,hvb,hb,hLV,hVB⟩ :=
    seam uIn hu.2 (hAbs.trans (hUs _ (by simp))) ε hε.1 (ecut (by simp)) hut
  have hv := hvb.trans hb
  have hVneg : V < 0 := b0Vchart_neg hv
  obtain ⟨hKV,hJV⟩ :=
    strip2G_wholeCone_seamChart hn₁ (htv.trans hvb) htv.le hvb.le hb hK (fun z => (hDer z).1)
  have hSub : Icc V 0 ⊆ Icc L V₀ := Icc_subset_Icc hLV.le hV₀.1.le
  have hDeriv (z : ℝ) (hz : z ∈ Icc V 0) : derivWithin K (Icc V 0) z = J z :=
    (hDer z).1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hVneg z hz)
  have hK2 := (BnChainA.bnc01_compact_diffeomorphism hVneg
    (hChart.contDiffOn.mono hSub) (fun z hz => by rw [hDeriv z hz]; exact (hDer z).2)).1
  have hK0 : K 0 ≤ K V₀ := (hChart.mapsTo (hSub ⟨hVneg.le,le_rfl⟩)).2
  obtain ⟨D,E,hDom,hDO,hDR,hDF,hED,hEO,hER,hEF,hSourceTrace⟩ :=
    strip2G_prescribedConeCarriers hn hΛ hut htv hvb hb hV₀.1 hBG hExt hK hDer hChart rfl
      d hCenter (fun z hz => ⟨(hTrace z hz).1,(hTrace z hz).2.2⟩)
  obtain ⟨hPaperSol,hPaperCenter⟩ :=
    NonColl.nonCollapsingDataDefinition_smoothPaperBackground hn hΛ hu.2 hV₀.1 hBG
  have hPaper : IsDoubleNullSolution 2 Λ (b0D uIn) D.OmegaSq D.radius D.phi := by
    rw [hDO,hDR,hDF]
    exact hPaperSol 2 le_rfl
  have hCenterPaper : HasCenterData (b0D uIn) (phiCenterLog c) D.OmegaSq D.radius D.phi := by
    rw [hDO,hDR,hDF]
    exact hPaperCenter
  have hCurvePaper : HasCurveCData c Λ uIn (regionI c Λ uIn) Cbg D.OmegaSq D.radius D.phi := by
    rw [hDO,hDR,hDF]
    exact hCurve
  have invChart (z : ℝ) (hz : z < 0) : b0Vchart n (-|z|^(2*n)) = z := by
    have heq := b0Vchart_b0vOfV hn₁ hz
    rw [← GammaCe.inverseOutgoingChart_eq_b0vOfV] at heq
    simpa only [GammaCe.inverseOutgoingChart,abs_of_neg hz] using heq
  have hR (z : ℝ) (_ : z ∈ Icc V 0) (hz : z < 0) :
      E.radius (t,z) = D.radius (Eiib299.chartW n (t,z)) := by
    rw [hER,hDR]
    change rb (t,z) = rb (t,b0Vchart n (-|z|^(2*n)))
    rw [invChart z hz]
  have hP (z : ℝ) (_ : z ∈ Icc V 0) (hz : z < 0) :
      E.phi (t,z) = D.phi (Eiib299.chartW n (t,z)) := by
    rw [hEF,hDF]
    change φb (t,z) = φb (t,b0Vchart n (-|z|^(2*n)))
    rw [invChart z hz]
  have hLap (z : ℝ) (_ : z ∈ Icc V 0) (hz : z < 0) :
      E.OmegaSq (t,z) = (2*(n:ℝ)*|z|^(2*(n:ℝ)-1))*D.OmegaSq (Eiib299.chartW n (t,z)) := by
    rw [hEO,hDO]
    change Ωb (t,z) = (2*(n:ℝ)*|z|^(2*(n:ℝ)-1))*
      (Ωb (t,b0Vchart n (-|z|^(2*n)))/(2*(n:ℝ)*|b0Vchart n (-|z|^(2*n))|^(2*(n:ℝ)-1)))
    have hNZ : (2*(n:ℝ)*|z|^(2*(n:ℝ)-1)) ≠ 0 := by
      have hn0 : (0 : ℝ) < n := by linarith
      exact (mul_pos (mul_pos two_pos hn0) (Real.rpow_pos_of_pos (abs_pos.mpr hz.ne) _)).ne'
    rw [invChart z hz, mul_comm, div_mul_cancel₀ _ hNZ]
  obtain ⟨ηMixed,hηMixed,hData⟩ := hMixed
  have hNative := strip2G_wholeCone_negativeTrace hn₁ htv hvb hb hV₀.1.le hK hDer hNeg hTrace
  have hNativeTrace (z : ℝ) (hz : z ∈ Icc t v) :
      d.radius (t,z) = rb (t,b0Vchart n z) ∧ d.scalar (t,z) = (1-ε)*φb (t,b0Vchart n z) :=
    ⟨(hNative z hz).2.1,(hNative z hz).2.2.2⟩
  let B := strip2 uIn t V
  let map : ℝ × ℝ → ℝ × ℝ := fun p => (p.1,K p.2)
  let Ω : ℝ × ℝ → ℝ := fun p => d.lapse (map p) * derivWithin K (Icc V 0) p.2
  let R := d.radius ∘ map
  let P := d.scalar ∘ map
  have hSubE : Icc V 0 ⊆ Icc V V₀ := Icc_subset_Icc le_rfl hV₀.1.le
  have hRBg (z : ℝ) (hz : z ∈ Icc V 0) : R (t,z) = E.radius (t,z) := by
    rw [hER]
    exact (hTrace z (hSub hz)).1
  have hPBg (z : ℝ) (hz : z ∈ Icc V 0) : P (t,z) = (1-ε) * E.phi (t,z) := by
    rw [hEF]
    exact (hTrace z (hSub hz)).2.2
  have hΩTrace (z : ℝ) (hz : z ∈ Icc V 0) : Ω (t,z) = E.OmegaEpsSq (t,z) := by
    change d.lapse (t,K z) * derivWithin K (Icc V 0) z = _
    rw [hDeriv z hz]
    exact (hSourceTrace z (hSubE hz)).symm
  have hCorner := hΩTrace V ⟨le_rfl,hVneg.le⟩
  obtain ⟨hCover,hPhys,hSeamRows,hDisp⟩ :=
    physical uIn (cut (by simp)) ε hε.1 (ecut (by simp)) hε1 hut V₀ hV₀.1
      Ωb rb φb hBG D E hPaper hCenterPaper hCurvePaper hR hP hLap hData d hMax
      htv hKV hK0 hK2 hNativeTrace hRBg hPBg hCorner
  let γ : ℝ → ℝ := fun z => Gt36.bondiGamma DB Ωb rb (t,z)
  let χ := tildeV ε (c^2) |t| γ
  let W := χ V
  let inv := Function.invFunOn χ (Icc V 0)
  let S := strip2 uIn t W
  let changeCoord : ℝ × ℝ → ℝ × ℝ := fun p => (p.1,inv p.2)
  let Ω₂ : ℝ × ℝ → ℝ := fun p => Ω (changeCoord p) * Real.exp (-coneLogJacobian E (c^2) (inv p.2))
  let r₂ := R ∘ changeCoord
  let φ₂ := P ∘ changeCoord
  let logΩ₂ : ℝ × ℝ → ℝ := fun p => Real.log (Ω₂ p)
  have hGamma : (fun z => E.OmegaSq (t,z) / partialV E.domain E.radius (t,z)) = γ := by
    rw [hED,hEO,hER]
    rfl
  obtain ⟨hW,hχ,hWithin,hNorm⟩ :=
    regionIIEpsilonPart2_renormalizedTerminal (a := c^2) E hVneg hV₀.1.le hED hEO hER hΩTrace
  have hUpper := (strip2G_sourceChartSolution (a := c^2) E hut hVneg hV₀.1.le hPhys)
  dsimp only at hUpper
  simp only [hED,hEO,hER] at hUpper
  have hUpperSol : IsDoubleNullSolution 3 Λ S Ω₂ r₂ φ₂ := hUpper.1
  have hJac := jacobian c ε uIn V₀ hc hε.1 he_lt (cut (by simp)) hut.le hV₀.1.le
    D E hPaper hCenterPaper hR hLap
  dsimp only at hJac
  simp only [hED,hEO,hER] at hJac
  have hWidth := width c ε uIn V₀ hc hε.1 (ecut (by simp)) (cut (by simp))
    hut.le hV₀.1.le D E hPaper hCenterPaper hR hLap
  dsimp only at hWidth
  simp only [hED,hEO,hER] at hWidth
  have hJbounds (z : ℝ) (hz : z ∈ Icc V 0) :
      (2 * |t|^(c^2) / γ z)^(ε*(2-ε)) ∈ Icc C⁻¹ C := by
    let q := (2 * |t|^(c^2) / γ z)^(ε*(2-ε))
    have hz' := hSubE hz
    have hγpos : 0 < γ z := by
      rw [← hGamma]
      exact div_pos (E.solution.2.2.2.2.2.1 _ (E.cone z hz')) (E.dRadius_pos z hz')
    have hq : 0 < q :=
      Real.rpow_pos_of_pos (div_pos (mul_pos two_pos (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) _)) hγpos) _
    have hE : Real.exp (-coneLogJacobian E (c^2) z) = q⁻¹ := by
      simp only [Real.exp_neg,coneLogJacobian,hED,hEO,hER]
      exact congrArg Inv.inv (Real.exp_log hq)
    obtain ⟨hl,hh,_,_⟩ := hJac z hz
    change CJc⁻¹ ≤ Real.exp (-coneLogJacobian E (c^2) z) at hl
    change Real.exp (-coneLogJacobian E (c^2) z) ≤ CJc at hh
    rw [hE] at hl hh
    have hCJ'C : CJc ≤ C := leC (by simp)
    exact ⟨(inv_anti₀ (one_pos.trans_le hCJc) hCJ'C).trans ((inv_le_comm₀ hq (one_pos.trans_le hCJc)).mp hh),
      ((inv_le_inv₀ (one_pos.trans_le hCJc) hq).mp hl).trans hCJ'C⟩
  have hGJ := jets uIn (cut (by simp)) ε hε.1 (ecut (by simp)) hε1 V₀ hV₀.1
      Ωb rb φb hBG D E hPaper hCenterPaper hCurvePaper hR hP hLap hData d hMax
      htv hKV hK0 hK2 hNativeTrace hRBg hPBg hCorner
  dsimp only at hGJ
  simp only [hED,hEO,hER] at hGJ
  have hBondi := (bondi uIn (cut (by simp)) ε hε.1 (ecut (by simp)) hε1 V₀ hV₀.1
      Ωb rb φb hBG D E hPaper hCenterPaper hCurvePaper hR hP hLap hData d hMax
      htv hKV hK0 hK2 hNativeTrace hRBg hPBg hCorner).2
  dsimp only at hBondi
  simp only [hED,hEO,hER] at hBondi
  have grow {x k y : ℝ} (h : x ≤ k*y) (hk : k ≤ C) (hy : 0 ≤ y) : x ≤ C*y :=
    h.trans (mul_le_mul_of_nonneg_right hk hy)
  have lower {x k y : ℝ} (hk₀ : 0 < k) (hk : k ≤ C) (hy : 0 ≤ y) (h : k⁻¹*y ≤ x) :
      y/C ≤ x := by
    rw [div_eq_mul_inv, mul_comm]
    exact (mul_le_mul_of_nonneg_right (inv_anti₀ hk₀ hk) hy).trans h
  have hPosSlope (p : ℝ × ℝ) (hp : p ∈ S) : 0 < partialV S r₂ p :=
    (mul_pos (inv_pos.mpr (one_pos.trans_le hCG))
      (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (abs_pos.mpr (hp.2.1.trans_lt ht).ne) _)
        (by positivity))).trans_le (hGJ.2.1.2.2.2 p hp).1
  have hRadSeam (u : ℝ) (hu' : u ∈ Icc uIn t) :
      |r₂ (u,W)-|u|/2| ≤ H*|u|^(c^2+2) := by
    have hz : V ∈ Icc V 0 := ⟨le_rfl,hVneg.le⟩
    have hEq : inv W = V := hχ.leftInvOn hz
    change |R (u,inv W)-|u|/2| ≤ _
    rw [hEq]
    exact (hSeamRows u hu').2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hHU : H*|uIn| ≤ 1/4 := by
    have h := mul_le_mul_of_nonneg_left (hAbs.trans (hUs ((4*H)⁻¹) (by simp))) hH.le
    have hEq : H * (4*H)⁻¹ = 1/4 := by field_simp
    exact h.trans_eq hEq
  have hRadius := stripRadiusBounds ht hW hWidth.2.1 (sq_nonneg c)
    (show 1 ≤ 2*(n:ℝ) by linarith) (zero_le_one.trans hA) hH.le (leC (by simp)) hHU
    (hAbs.trans (hUhalf.trans (by norm_num))) hWidth.2.2.1 (leC (by simp))
    hUpperSol hRadSeam (fun p hp => ⟨(hPosSlope p hp).le,
      (hGJ.2.1.2.2.2 p hp).2.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩)
  have hPosRad (p : ℝ × ℝ) (hp : p ∈ S) : 0 < r₂ p :=
    (div_pos (abs_pos.mpr (hp.2.1.trans_lt ht).ne) hC0).trans_le (hRadius p hp).1
  have hBgStrip := regionIIEpsilonPart2_backgroundStrip hn₁ hut htv hv hV₀.1.le
  refine ⟨K,J,O,G,XL,d,hMax,hDer,hK,hChart,⟨ηMixed,hηMixed,hData⟩,hTrace,hNeg,hO,hOpos,hO0,hORay,
    D,E,hDom,hDO,hDR,hDF,hED,hEO,hER,hEF,hSourceTrace,hut,htv,hVneg,hW,hKV,hBgStrip,hCover,
    hPhys,hUpperSol,?_,hχ,?_,hNorm,?_,hUpper.2.1,hUpper.2.2.1,hUpper.2.2.2,?_⟩
  · intro z hz
    exact ⟨(hRBg z hz).trans (E.radius_data z (hSubE hz)).symm, hΩTrace z hz,
      (hPBg z hz).trans (E.scalar_data z (hSubE hz)).symm⟩
  · intro z hz
    exact ⟨hWithin z hz,hJbounds z hz⟩
  · intro b mB gEnd rVEnd ψ f g p hp
    dsimp only [b,mB,gEnd,rVEnd,α,alphaC,Gt36.bondiGamma]
    obtain ⟨_,_,_,hf,hg,hγ,hr⟩ := hDisp p hp
    have hCP'C : CP ≤ C := leC (by simp)
    exact ⟨grow hf hCP'C (by positivity),grow hg hCP'C (by positivity),
      grow (by simpa only [mul_assoc] using hγ) hCP'C (by positivity),
      grow (by simpa only [mul_assoc] using hr) hCP'C (by positivity)⟩
  · exact stripPointwiseBounds (a₀ := c^2) (m := (n:ℝ)) (T := |t|)
      hut hW (abs_nonneg t) hUpperSol hRadius hPosSlope hPosRad (one_pos.trans_le hCG)
      (leC (by simp)) (leC (by simp)) (leC (by simp))
      hGJ.2.1.2.2.2 hGJ.2.2.1 hBondi
      (fun p hp e he => hGJ.2.2.2 e ε he.1 he.2 (ecut (by simp)) hε1 ⟨he.2,le_rfl⟩ p hp)

end CriticalCollapse.FrontierSEG7
