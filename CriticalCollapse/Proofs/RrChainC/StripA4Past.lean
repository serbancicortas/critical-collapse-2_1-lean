module

public import CriticalCollapse.Proofs.RrChainC.StripRadiusImprovement
public import CriticalCollapse.Proofs.Rrx294.ApproximateWithin
public import CriticalCollapse.Model.IsDoubleNullSolution

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory Rrx294 DoubleNull

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.8): the A4 transport on
a single closed incoming segment in the solution domain. This also
applies at a collapsed segment and uses the ambient outgoing partial. -/
theorem strip2B_A4PastTransport {D : Set (ℝ × ℝ)} {Λ b u uEnd V : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} {gEnd rVEnd : ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ D Ω r φ) (hΛ : Λ ≤ 0) (hb : 0 ≤ b)
    (hu : u ≤ uEnd) (huEnd : uEnd < 0)
    (hmap : ∀ s ∈ Icc u uEnd, (s,V) ∈ D)
    (hpos : ∀ s ∈ Icc u uEnd, 0 < partialV D r (s,V))
    (hG : 0 < gEnd V) (hR : 0 < rVEnd V)
    (hdata : partialV D r (uEnd,V) = rVEnd V) :
    Real.log (partialV D r (u,V) / stripDvRA Λ b uEnd gEnd rVEnd (u,V)) =
      (|Λ|/2)*∫ s in u..uEnd,
        (Ω (s,V)/partialV D r (s,V))*r (s,V) - stripGammaA Λ b uEnd gEnd (s,V)*|s|/2 := by
  have hrv : ContDiffOn ℝ 1 (partialV D r) D :=
    contDiffOn_partialV (hsol.2.2.2.1.of_le (by norm_num)) hsol.2.1
  let F := fun s => Real.log (partialV D r (s,V)) -
    Real.log (stripDvRA Λ b uEnd gEnd rVEnd (s,V))
  let G := fun s => (Ω (s,V)/partialV D r (s,V))*r (s,V) -
    stripGammaA Λ b uEnd gEnd (s,V)*|s|/2
  have hchart : MapsTo (fun s : ℝ => (s,V)) (Icc u uEnd) D := hmap
  have hode : ∀ s ∈ Icc u uEnd,
      HasDerivWithinAt F (Λ/2*G s) (Icc u uEnd) s := by
    intro s hs
    have hline : HasDerivWithinAt (fun t : ℝ => (t,V)) (1,0) (Icc u uEnd) s :=
      (hasDerivWithinAt_id s _).prodMk (hasDerivWithinAt_const s _ V)
    have htrace := ((hrv (s,V) (hmap s hs)).differentiableWithinAt (by norm_num))
      |>.hasFDerivWithinAt
      |>.comp_hasDerivWithinAt s hline hchart
    change HasDerivWithinAt (fun t => partialV D r (t,V))
      (partialU D (partialV D r) (s,V)) (Icc u uEnd) s at htrace
    have hactual := htrace.log (hpos s hs).ne'
    have happrox := (approximateSolutionStrip_dvRODE (Λ := Λ) hb hs.2 huEnd hG hR).mono
      (show Icc u uEnd ⊆ Iio (0 : ℝ) from fun _ ht => ht.2.trans_lt huEnd)
    have hwave := (hsol.2.2.2.2.2.2 (s,V) (hmap s hs)).2.1
    have hder : partialU D (partialV D r) (s,V) = Λ/2*Ω (s,V)*r (s,V) := by linarith
    convert hactual.sub happrox using 1
    rw [hder,abs_of_nonpos hΛ]
    dsimp [G]
    ring
  have hga : ContinuousOn (fun s => stripGammaA Λ b uEnd gEnd (s,V)) (Icc u uEnd) :=
    fun _ hs => (approximateSolutionStrip_gammaODE (Λ := Λ) hb hs.2 huEnd hG)
      |>.continuousWithinAt.mono (fun _ ht => ht.2.trans_lt huEnd)
  have hΩ := hsol.2.2.1.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn hchart
  have hr := hsol.2.2.2.1.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn hchart
  have hrvC := hrv.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn hchart
  have hGc : ContinuousOn G (Icc u uEnd) :=
    (((hΩ.div hrvC (fun s hs => (hpos s hs).ne')).mul hr).sub
      ((hga.mul continuous_abs.continuousOn).div_const 2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu
    (fun s hs => (hode s hs).continuousWithinAt)
    (fun s hs => (hode s ⟨hs.1.le,hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    ((hGc.const_mul (Λ/2)).intervalIntegrable_of_Icc hu)
  have hzero : F uEnd = 0 := by
    dsimp [F]
    rw [hdata,(approximateSolutionStrip_geometricData (Λ := Λ) (a := b)
      (rVEnd := rVEnd) huEnd hG).2,sub_self]
  have hVA : 0 < stripDvRA Λ b uEnd gEnd rVEnd (u,V) := by
    have hw := (approximateSolutionStrip_gamma_pos (Λ := Λ) hb hu huEnd hG).1
    exact mul_pos hR (div_pos hw
      (div_pos (Real.rpow_pos_of_pos (abs_pos.mpr huEnd.ne) _) hG))
  rw [Real.log_div (hpos u ⟨le_rfl,hu⟩).ne' hVA.ne',abs_of_nonpos hΛ]
  rw [hzero,zero_sub,intervalIntegral.integral_const_mul] at hftc
  change F u = -Λ/2*(∫ s in u..uEnd, G s)
  linarith only [hftc]

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.8, 2.10): choose the
permitted A3 remainder from an A4 tolerance before both cone scales.
The A4 estimate uses that same improved A3 bound along every incoming
integration interval, through both closed edges of a backward-past set. -/
theorem strip2B_A4PastImprovement {Λ a rho z C C0 delta : ℝ}
    (hΛ : Λ ≤ 0) (ha : 0 ≤ a) (hz : 0 < z) (hzrho : z ≤ rho) (hza : z ≤ a+1)
    (hC : 0 ≤ C) (hC0 : 0 ≤ C0) (hdelta : 0 < delta) :
    ∃ R > 0, ∀ {D : Set (ℝ × ℝ)} {b u uEnd V : ℝ}
      {Ω r φ : ℝ × ℝ → ℝ} {gEnd rVEnd : ℝ → ℝ},
      IsDoubleNullSolution 2 Λ D Ω r φ → 0 ≤ b → -1 ≤ u → u ≤ uEnd → uEnd < 0 →
      (∀ s ∈ Icc u uEnd, (s,V) ∈ D) →
      (∀ s ∈ Icc u uEnd, 0 < partialV D r (s,V)) →
      0 < gEnd V → 0 < rVEnd V → partialV D r (uEnd,V) = rVEnd V →
      (∀ s ∈ Icc u uEnd,
        let gamma := Ω (s,V)/partialV D r (s,V)
        let ga := stripGammaA Λ b uEnd gEnd (s,V)
        |Real.log (gamma/ga)| ≤ 1/2 ∧
        ga ≤ C*|s|^(-2 : ℝ) ∧ |r (s,V)-|s|/2| ≤ C*|s|^(a+2) ∧
        |Real.log (gamma/ga)| ≤ C0*|s|^rho+R*|s|^z) →
      |Real.log (partialV D r (u,V) / stripDvRA Λ b uEnd gEnd rVEnd (u,V))| ≤
        ((|Λ|/2)*(2*C^2/(a+1)+C*C0/rho)+delta)*|u|^z := by
  let J := (|Λ|/2)*(C/z)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  let R := delta/(J+1)
  have hR : 0 < R := by dsimp [R]; positivity
  have hJR : J*R ≤ delta := calc
    _ ≤ (J+1)*R := mul_le_mul_of_nonneg_right (by linarith) hR.le
    _ = delta := by dsimp [R]; field_simp
  refine ⟨R,hR,?_⟩
  intro D b u uEnd V Ω r φ gEnd rVEnd hsol hb hu1 hu hEnd hmap hpos hGp hRp hdata hsrc
  have hu0 := hu.trans_lt hEnd
  have hU : 0 < |u| := abs_pos.mpr hu0.ne
  have hU1 : |u| ≤ 1 := by rw [abs_of_neg hu0]; linarith
  have hrho := hz.trans_le hzrho
  have hchart : MapsTo (fun s : ℝ => (s,V)) (Icc u uEnd) D := hmap
  have hrv : ContDiffOn ℝ 1 (partialV D r) D :=
    contDiffOn_partialV (hsol.2.2.2.1.of_le (by norm_num)) hsol.2.1
  have hΩ := hsol.2.2.1.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn hchart
  have hr := hsol.2.2.2.1.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn hchart
  have hrvC := hrv.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn hchart
  have hgamma := hΩ.div hrvC (fun s hs => (hpos s hs).ne')
  have hga : ContinuousOn (fun s => stripGammaA Λ b uEnd gEnd (s,V)) (Icc u uEnd) :=
    fun _ hs => (approximateSolutionStrip_gammaODE (Λ := Λ) hb hs.2 hEnd hGp)
      |>.continuousWithinAt.mono (fun _ ht => ht.2.trans_lt hEnd)
  have hsrc' (s : ℝ) (hs : s ∈ Icc u uEnd) :
      0 < Ω (s,V)/partialV D r (s,V) ∧ 0 < stripGammaA Λ b uEnd gEnd (s,V) ∧
      |Real.log ((Ω (s,V)/partialV D r (s,V))/stripGammaA Λ b uEnd gEnd (s,V))| ≤ 1/2 ∧
      stripGammaA Λ b uEnd gEnd (s,V) ≤ C*|s|^(-2 : ℝ) ∧
      |r (s,V)-|s|/2| ≤ C*|s|^(a+2) ∧
      |Real.log ((Ω (s,V)/partialV D r (s,V))/stripGammaA Λ b uEnd gEnd (s,V))| ≤
        C0*|s|^rho+R*|s|^z :=
    ⟨div_pos (hsol.2.2.2.2.2.1 _ (hmap s hs)) (hpos s hs),
      (approximateSolutionStrip_gamma_pos (Λ := Λ) hb hs.2 hEnd hGp).2, hsrc s hs⟩
  have hI := strip2B_improvedA4Integral (T := -uEnd) (U := -u)
    (neg_pos.mpr hEnd) (neg_le_neg hu) ha hrho hz hC hC0 hR.le
    (by simpa only [neg_neg] using hr)
    (by simpa only [neg_neg] using hgamma)
    (by simpa only [neg_neg] using hga)
    (by simpa only [neg_neg,Pi.div_apply,Function.comp_apply,id_eq] using hsrc')
  simp only [neg_neg,Pi.div_apply,Function.comp_apply,id_eq] at hI
  conv at hI => rhs; rw [← abs_of_neg hu0]
  rw [strip2B_A4PastTransport hsol hΛ hb hu hEnd hmap hpos hGp hRp hdata,
    abs_mul, abs_of_nonneg (show 0 ≤ |Λ|/2 by positivity)]
  have hnorm := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hu
    (f := fun s => (Ω (s,V)/partialV D r (s,V))*r (s,V)-
      stripGammaA Λ b uEnd gEnd (s,V)*|s|/2)
  have h1 := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hU hU1 hza) (show 0 ≤ 2*C^2/(a+1) by positivity)
  have h2 := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hU hU1 hzrho) (show 0 ≤ C*C0/rho by positivity)
  refine (mul_le_mul_of_nonneg_left (hnorm.trans hI) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) le_rfl)
    (show 0 ≤ |Λ|/2 by positivity)).trans ?_
  calc
    _ = ((|Λ|/2)*(2*C^2/(a+1)+C*C0/rho)+J*R)*|u|^z := by dsimp [J]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add le_rfl hJR) (Real.rpow_nonneg hU.le z)

end CriticalCollapse.RrChainC
