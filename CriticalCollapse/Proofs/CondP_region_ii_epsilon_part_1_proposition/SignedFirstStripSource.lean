module

/- Signed incoming comparison for Proposition 6.4. Proof adapted from
   NonColl/SignedFirstStripSource.lean for the fixed interface. -/

public import CriticalCollapse.Proofs.O2Chain.ChartConversion
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Proofs.RrChainA.RegionGeometry
public import CriticalCollapse.Proofs.RiEps.EpsilonOrder
public import CriticalCollapse.Proofs.Elem.B0Par

@[expose] public section

namespace CriticalCollapse.Cond.FirstStripMargin

open Set NCData Elem O2Chain RrChainC RrChainA Rrx294

set_option autoImplicit false

/-- Lower M4 (L.2585). The two power indices obey the one-sided Jacobian
ratio needed in the signed paper-chart forcing bound. -/
theorem firstStrip_signedForcing_sourceIndices {n : ℕ} (hn : 4 ≤ n)
    {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    let c := b0c n
    let m := firstStripIndex c ε
    (cEps c ε)^2 ≤ c^2 ∧ 0 < m ∧
      2*(n : ℝ)*(1-c^2) = 1 ∧ (n : ℝ)/m ≤ 1+4*(n : ℝ)*ε := by
  intro c m
  have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hq := (b0Par_c_sq_mem n hn).1.2
  change c^2 < 1 at hq
  have hε₂ : 0 ≤ ε*(2-ε) := mul_nonneg hε (by linarith only [hε₁])
  have he : c^2-(cEps c ε)^2 = ε*(2-ε)*c^2 := by unfold cEps; ring
  have hqe : (cEps c ε)^2 ≤ c^2 := sub_nonneg.mp
    (he.symm ▸ mul_nonneg hε₂ (sq_nonneg c))
  have hScale : 2*(n : ℝ)*(1-c^2) = 1 := by
    change 2*(n : ℝ)*(1-(b0c n)^2) = 1
    rw [b0c_sq_eq n hn]
    field_simp
    <;> ring
  have hDenom : 0 < 2*(1-(cEps c ε)^2) := mul_pos (by norm_num)
    (sub_pos.mpr (hqe.trans_lt hq))
  refine ⟨hqe, one_div_pos.mpr hDenom, hScale, ?_⟩
  have hRatio : (n : ℝ)/m = 1 + 2*(n : ℝ)*(ε*(2-ε)*c^2) := by
    change (n : ℝ)/(1/(2*(1-(cEps c ε)^2))) = _
    rw [div_div_eq_mul_div,div_one]
    have h := congrArg (fun z : ℝ => 2*(n : ℝ)*z) he
    nlinarith only [hScale,h]
  rw [hRatio]
  have h₁ : ε*(2-ε)*c^2 ≤ ε*(2-ε) := mul_le_of_le_one_right hε₂ hq.le
  have h₂ : ε*(2-ε) ≤ 2*ε := by nlinarith only [sq_nonneg ε]
  linarith only [mul_le_mul_of_nonneg_left (h₁.trans h₂) (show 0 ≤ 2*(n : ℝ) by positivity)]

/-- Lower M4 (L.2385–2394). The paper width from the matching curve to
the terminal label is bounded by the absolute matching label. The latter
is at most a uniform constant times the square of the incoming scale. -/
theorem firstStrip_signedForcing_sourceWidth {n : ℕ} (hn : 4 ≤ n)
    {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U ∈ Ioc (0 : ℝ) (1/2), ∃ K > 0,
    ∀ a ∈ Ico (-U) (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) (min (1/16) (eps1 a)),
    let c := b0c n
    let t := uEps ε
    let m := vCurveEps c Λ ε
    let s := epsilonSeam c Λ ε
    a < t ∧ t < s ∧ s < 0 ∧ |a| ≤ 1 ∧
      ∀ u ∈ Icc a t, m u ∈ Icc u s ∧ |m u| ≤ K*|u|^2 := by
  obtain ⟨U,hU,hOrder⟩ := RiEps.epsilonRegion_uniform_order hn hΛ
  obtain ⟨Klo,hKlo,K,hK,hCoef⟩ := RiEps.epsilonCurveCoefficient_bounds hn hΛ
  refine ⟨U,hU,K,hK,?_⟩
  intro a ha ε hε c t m s
  have hε₁ := hε.2.le.trans (min_le_left _ _)
  have hc : cEps c ε ≠ 0 := mul_ne_zero (by linarith only [hε₁]) (b0Par_c_pos n hn).ne'
  have hεsmall := hOrder c (b0c_sq_eq n hn) a ha ε hε
  have hat := hεsmall.1
  have ht := uEps_neg hε.1
  have hts : t < s := hεsmall.2.1 t ⟨hat.le,le_rfl⟩
  have hs : s < 0 := vCurveEps_neg c Λ ε t hΛ hc ht
  have ha₁ : |a| ≤ 1 := by
    rw [abs_of_neg ha.2]
    linarith only [ha.1,hU.2]
  have hKε := hCoef c ε (b0c_sq_eq n hn) hε.1.le hε₁
  refine ⟨hat,hts,hs,ha₁,?_⟩
  intro u hu
  have huNeg := hu.2.trans_lt ht
  have huOne : |u| ≤ 1 := by
    rw [abs_of_neg huNeg]
    rw [abs_of_neg ha.2] at ha₁
    linarith only [ha₁,hu.1]
  have htu : |t| ≤ |u| := by
    rw [abs_of_neg ht,abs_of_neg huNeg]
    exact neg_le_neg hu.2
  have hExp : 0 ≤ (cEps c ε)^2+2 := by positivity
  have hm : m u = -(curveCoeffEps c Λ ε*|u|^((cEps c ε)^2+2)) := rrP_curveFormula hc u
  have hsEq : s = -(curveCoeffEps c Λ ε*|t|^((cEps c ε)^2+2)) := rrP_curveFormula hc t
  have hPos : 0 ≤ curveCoeffEps c Λ ε := hKlo.le.trans hKε.1
  refine ⟨⟨(hεsmall.2.1 u hu).le,?_⟩,?_⟩
  · rw [hm,hsEq]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) htu hExp) hPos)
  · rw [hm,abs_neg,abs_of_nonneg (mul_nonneg hPos (Real.rpow_nonneg (abs_nonneg _) _))]
    have hp := Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr huNeg.ne) huOne
      (show (2 : ℝ) ≤ (cEps c ε)^2+2 by linarith only [sq_nonneg (cEps c ε)])
    rw [Real.rpow_two] at hp
    exact mul_le_mul hKε.2 hp (Real.rpow_nonneg (abs_nonneg _) _) hK.le

/-- Lower M4 (II-F-CLOSE §3). The exact paired mixed-radius identity
controls the difference of the two power-chart lapse times radius
products. Each product uses its own outgoing derivative multiplier. -/
theorem firstStrip_signedForcing_of_mixedRadius
    {Λ n ne q qe ε x θ B M E : ℝ}
    {p : ℝ × ℝ} {D De : Set (ℝ × ℝ)} {O Oe r re : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hn : 0 < n) (hne : 0 < ne) (hv : p.2 < 0) (hx : 0 < x)
    (hR : 0 < r p) (hO : 0 < O p)
    (hvR : 0 < partialV D r p) (hvRe : 0 < partialV De re p)
    (hB : 0 ≤ B) (hRupper : r p ≤ x) :
    let γ := Model2.renormLapse D O r p
    let γe := Model2.renormLapse De Oe re p
    let d := chartVPartial n q D r p
    let de := chartVPartial ne qe De re p
    γ*d ≤ B*x^q →
    M = Λ/2*γ*r p*d*(γe/γ*(1+(re p-r p)/r p)*Real.exp (Real.log de-Real.log d)-1) →
    |M| ≤ E*ε*x^(q+1-θ) →
    2*n*|p.2|^q*(O p*r p) ≤ B*x^(q+1) ∧
    |2*ne*|p.2|^qe*(Oe p*re p)-2*n*|p.2|^q*(O p*r p)| ≤ (2*E/|Λ|)*ε*x^(q+1-θ) := by
  intro γ γe d de hSize hMixed hBound
  have hγ : 0 < γ := div_pos hO hvR
  have hPower (m z : ℝ) (hm : 0 < m) : 0 < 2*m*|p.2|^z :=
    mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _)
  have hd : 0 < d := mul_pos (hPower n q hn) hvR
  have hde : 0 < de := mul_pos (hPower ne qe hne) hvRe
  have hBg : γ*d = 2*n*|p.2|^q*O p := by
    change O p / partialV D r p * (2*n*|p.2|^q*partialV D r p) = _
    field_simp
  have hPert : γe*de = 2*ne*|p.2|^qe*Oe p := by
    change Oe p / partialV De re p * (2*ne*|p.2|^qe*partialV De re p) = _
    field_simp
  constructor
  · have hprod := mul_le_mul hSize hRupper hR.le (mul_nonneg hB (Real.rpow_nonneg hx.le _))
    rw [hBg] at hprod
    calc
      _ = (2*n*|p.2|^q*O p)*r p := by ring
      _ ≤ (B*x^q)*x := hprod
      _ = _ := by rw [Real.rpow_add hx, Real.rpow_one]; ring
  · have hAlg : γ*r p*d*(γe/γ*(1+(re p-r p)/r p)*Real.exp (Real.log de-Real.log d)-1) =
        (γe*de)*re p-(γ*d)*r p := by
      rw [Real.exp_sub, Real.exp_log hde, Real.exp_log hd]
      field_simp
      ring
    have hMixed' : M = Λ/2 * ((γe*de)*re p-(γ*d)*r p) := by
      rw [← hAlg,hMixed]
      ring
    rw [hPert,hBg] at hMixed'
    have hEq : 2*ne*|p.2|^qe*(Oe p*re p)-2*n*|p.2|^q*(O p*r p) = M/(Λ/2) := by
      apply (eq_div_iff (div_ne_zero hΛ.ne (by norm_num))).mpr
      linear_combination -hMixed'
    rw [hEq, abs_div]
    have hPos : 0 < |Λ/2| := abs_pos.mpr (div_ne_zero hΛ.ne (by norm_num))
    calc
      _ ≤ E*ε*x^(q+1-θ)/|Λ/2| := div_le_div_of_nonneg_right hBound hPos.le
      _ = _ := by
        rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
        field_simp

end CriticalCollapse.Cond.FirstStripMargin
