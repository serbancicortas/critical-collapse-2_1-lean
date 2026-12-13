module

public import CriticalCollapse.Proofs.Rii283.CurveCalculus
public import CriticalCollapse.Proofs.Rii283.BoundaryControl
public import CriticalCollapse.Proofs.GarfExact.Exact

@[expose] public section
namespace CriticalCollapse.RrChainC

open Set Riid288

/-- RR-64-B1, RR64B-CLOSE §3.1. The two physical scalar error rows
give a uniform tangential derivative bound on the closed matching
trace, with the derivative taken within that same interval. -/
theorem rr64b1_clippedTangentBound {d Λ uIn t C : ℝ}
    {D : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ}
    (hd : d ≠ 0) (hd₁ : d^2 ≤ 1) (hΛ : Λ < 0) (hIn : uIn < t) (ht : t < 0)
    (hC : 0 ≤ C) (hIn₁ : -1 ≤ uIn) (hφ : DifferentiableOn ℝ φ D)
    (hRows : ∀ u ∈ Icc uIn t,
      let z := (u,vCurve d Λ u)
      z ∈ D ∧ u ≤ z.2 ∧
      |partialU D φ z-GarfExact.phiU d z| ≤ C*|u|^(1-alphaC d+(d^2+1)/2) ∧
      |partialV D φ z-GarfExact.phiV d z| ≤ C*|u|^(1-alphaC d)) :
    ∀ u ∈ Icc uIn t,
      |derivWithin (fun s => φ (s,vCurve d Λ s)) (Icc uIn t) u| ≤
        4*(1+C)*|u|⁻¹ := by
  intro u hu
  let z := (u,vCurve d Λ u)
  let k := curveK d Λ*(d^2+2)*|u|^(d^2+1)
  obtain ⟨_,hOrder,hEU,hEV⟩ := hRows u hu
  have hu₀ := hu.2.trans_lt ht
  have hv₀ : z.2 < 0 := by
    change vCurve d Λ u < 0
    rw [vCurve_eq (sq_pos_of_ne_zero hd)]
    exact neg_neg_of_pos (mul_pos (curveK_pos d hΛ)
      (Real.rpow_pos_of_pos (abs_pos.mpr hu₀.ne) _))
  have hU := abs_pos.mpr hu₀.ne
  have hV := abs_pos.mpr hv₀.ne
  have hU₁ : |u| ≤ 1 := by rw [abs_of_neg hu₀]; linarith only [hIn₁,hu.1]
  have hVU : |z.2| ≤ |u| := by
    rw [abs_of_neg hv₀,abs_of_neg hu₀]
    exact neg_le_neg hOrder
  have hα : alphaC d ≤ 2 := by
    dsimp [alphaC]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd₁) (sq_nonneg d),hd₁]
  have hE (e : ℝ) (he : -1 ≤ e) : C*|u|^e ≤ C*|u|⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hU hU₁ he) hC
  have hdabs : |d| ≤ 1 := (sq_le_sq₀ (abs_nonneg d) zero_le_one).mp
    (by simpa only [sq_abs,one_pow] using hd₁)
  let a := GarfExact.a z
  let b := GarfExact.b z
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha₂ : a^2 = |u| := by
    rw [abs_of_neg hu₀]
    exact Real.sq_sqrt (neg_nonneg.mpr hu₀.le)
  have hb₂ : b^2 = |z.2| := by
    rw [abs_of_neg hv₀]
    exact Real.sq_sqrt (neg_nonneg.mpr hv₀.le)
  have hdenU : |u| ≤ a*(a+b) := by nlinarith only [ha₂,mul_nonneg ha hb]
  have hdenV : |z.2| ≤ b*(a+b) := by nlinarith only [hb₂,mul_nonneg ha hb]
  have hGu : |GarfExact.phiU d z| ≤ |u|⁻¹ := by
    change |d/(a*(a+b))| ≤ _
    rw [abs_div,abs_of_pos (hU.trans_le hdenU),← one_div |u|]
    exact (div_le_div_of_nonneg_right hdabs (hU.trans_le hdenU).le).trans
      (one_div_le_one_div_of_le hU hdenU)
  have hGv : |GarfExact.phiV d z| ≤ |z.2|⁻¹ := by
    change |d/(b*(a+b))| ≤ _
    rw [abs_div,abs_of_pos (hV.trans_le hdenV),← one_div |z.2|]
    exact (div_le_div_of_nonneg_right hdabs (hV.trans_le hdenV).le).trans
      (one_div_le_one_div_of_le hV hdenV)
  have hPu := abs_add_le (partialU D φ z-GarfExact.phiU d z) (GarfExact.phiU d z)
  have hPv := abs_add_le (partialV D φ z-GarfExact.phiV d z) (GarfExact.phiV d z)
  simp only [sub_add_cancel] at hPu hPv
  have hUerr := hEU.trans (hE _ (by linarith only [hα,sq_nonneg d]))
  have hVerr := hEV.trans (hE _ (by linarith only [hα]))
  have hUbound : |partialU D φ z| ≤ (1+C)*|u|⁻¹ := by linarith only [hPu,hUerr,hGu]
  have hVbound : |partialV D φ z| ≤ (1+C)*|z.2|⁻¹ := by
    have hInv : |u|⁻¹ ≤ |z.2|⁻¹ := inv_anti₀ hV hVU
    have hMul := mul_le_mul_of_nonneg_left hInv hC
    linarith only [hPv,hVerr,hGv,hMul]
  have hk : 0 ≤ k := by dsimp [k]; positivity [curveK_pos d hΛ]
  have hkV : k*|z.2|⁻¹ = (d^2+2)*|u|⁻¹ := by
    apply (mul_right_cancel₀ hU.ne')
    calc
      (k*|z.2|⁻¹)*|u| = (k*|u|)*|z.2|⁻¹ := by ring
      _ = _ := by
        rw [Rii283.vCurve_speed_normalized hd hΛ hu₀]
        change ((d^2+2)*|z.2|)*|z.2|⁻¹ = ((d^2+2)*|u|⁻¹)*|u|
        field_simp [hU.ne',hV.ne']
  have hDer := Rii283.hasDerivWithinAt_curve_trace hφ (fun x hx => (hRows x hx).1) hu
    (Rii283.vCurve_hasDerivAt (Λ := Λ) hd hu₀).hasDerivWithinAt
  rw [hDer.derivWithin (uniqueDiffOn_Icc hIn u hu)]
  calc
    _ ≤ |partialU D φ z| + |k*partialV D φ z| := abs_add_le _ _
    _ ≤ (1+C)*|u|⁻¹ + k*((1+C)*|z.2|⁻¹) := by
      rw [abs_mul,abs_of_nonneg hk]
      exact add_le_add hUbound (mul_le_mul_of_nonneg_left hVbound hk)
    _ = (1+C)*|u|⁻¹ + (1+C)*(k*|z.2|⁻¹) := by ring
    _ = (1+C)*|u|⁻¹ + (1+C)*((d^2+2)*|u|⁻¹) := by rw [hkV]
    _ ≤ _ := by
      have hM := mul_le_mul_of_nonneg_right (show d^2+2 ≤ 3 by linarith)
        (inv_nonneg.mpr hU.le)
      nlinarith only [mul_le_mul_of_nonneg_left hM (show 0 ≤ 1+C by positivity)]

end CriticalCollapse.RrChainC
