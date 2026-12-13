module

public import CriticalCollapse.Proofs.RrChainE.RayIntegration
public import CriticalCollapse.Proofs.RrChainD.Transport

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set MeasureTheory DoubleNull

/-- RR-F1-FA, scalar clause ( R2): the
fixed-sign source of the weighted outgoing scalar transport has the
lower weight |u|^(s+1/2). Orienting the scalar by its incoming sign
allows the same inequality for either sign of the similarity parameter. -/
theorem rrF1FA_scalarIntegrandLower {U s r rV phiU sign R B D : ℝ}
    (hU : 0 < U) (hr : 0 < r) (hR : 0 < R) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hRadius : r ≤ R*U) (hRadial : B*U^(s+2) ≤ rV)
    (hIncoming : D/U ≤ sign*phiU) :
    (B*D/(2*Real.sqrt R))*U^(s+1/2) ≤ rV*(sign*phiU)/(2*Real.sqrt r) := by
  have hsR := Real.sqrt_pos.mpr hR
  have hsU := Real.sqrt_pos.mpr hU
  have hsr := Real.sqrt_pos.mpr hr
  have hD' : 0 ≤ D/U := div_nonneg hD hU.le
  have hV' : 0 ≤ B*U^(s+2) := mul_nonneg hB (Real.rpow_nonneg hU.le _)
  have hsRadius : Real.sqrt r ≤ Real.sqrt R*Real.sqrt U := by
    rw [← Real.sqrt_mul hR.le]
    exact Real.sqrt_le_sqrt hRadius
  have hnum := mul_le_mul hRadial hIncoming hD' (hV'.trans hRadial)
  calc
    (B*D/(2*Real.sqrt R))*U^(s+1/2) =
        (B*U^(s+2)*(D/U))/(2*(Real.sqrt R*Real.sqrt U)) := by
      rw [Real.sqrt_eq_rpow R, Real.sqrt_eq_rpow U,
        show s+2 = (s+1/2)+(1+(1/2 : ℝ)) by ring,
        Real.rpow_add hU (s+1/2) (1+1/2), Real.rpow_add hU 1 (1/2), Real.rpow_one]
      have hp : U^(1/2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hU _).ne'
      field_simp
    _ ≤ (B*U^(s+2)*(D/U))/(2*Real.sqrt r) :=
      div_le_div_of_nonneg_left (mul_nonneg hV' hD') (by positivity)
        (mul_le_mul_of_nonneg_left hsRadius (by norm_num))
    _ ≤ _ := div_le_div_of_nonneg_right hnum (by positivity)

/-- RR-F1-FA, scalar clause ( R2): integrate the
signed scalar flux from the matching point and subtract its boundary
value. If the corner scale and boundary value each use at most their
displayed fractions of the bulk weight, the absolute weighted outgoing
scalar jet has the required positive lower bound. -/
theorem rrF1FA_scalarFluxLower {a b rho beta sign : ℝ} {F g : ℝ → ℝ}
    (hab : a ≤ b) (hb : b < 0) (hρ : 0 < rho) (hβ : 0 ≤ beta) (hsign : |sign| = 1)
    (hF : ∀ x ∈ Icc a b, HasDerivWithinAt (fun t => sign*F t) (-g x) (Icc a b) x)
    (hg : ContinuousOn g (Icc a b))
    (hbulk : ∀ x ∈ Icc a b, beta*|x|^(rho-1) ≤ g x)
    (hcorner : |b|^rho ≤ |a|^rho/2)
    (hdatum : |F b| ≤ beta/(4*rho)*|a|^rho) :
    beta/(4*rho)*|a|^rho ≤ |F a| := by
  have hC : ContinuousOn (fun t => sign*F t) (Icc a b) :=
    fun x hx => (hF x hx).continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hC
    (fun x hx => (hF x ⟨hx.1.le,hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    (hg.neg.intervalIntegrable_of_Icc hab)
  simp only [intervalIntegral.integral_neg] at hFTC
  have hWeight : ContinuousOn (fun x : ℝ => |x|^(rho-1)) (Icc a b) :=
    continuous_abs.continuousOn.rpow_const
      (fun x hx => Or.inl (abs_pos.mpr (hx.2.trans_lt hb).ne).ne')
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hab
    ((hWeight.const_mul beta).intervalIntegrable_of_Icc hab) (hg.intervalIntegrable_of_Icc hab) hbulk
  rw [intervalIntegral.integral_const_mul,rm61omega_integralPower hab hb hρ] at hmono
  have hGap : |a|^rho/2 ≤ |a|^rho-|b|^rho := by linarith only [hcorner]
  have hIntLower : beta/(2*rho)*|a|^rho ≤ ∫ x in a..b, g x := calc
    _ = beta*(|a|^rho/2/rho) := by ring
    _ ≤ beta*((|a|^rho-|b|^rho)/rho) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hGap hρ.le) hβ
    _ ≤ _ := hmono
  have hbAbs : -(beta/(4*rho)*|a|^rho) ≤ sign*F b := by
    have h := neg_abs_le (sign*F b)
    rw [abs_mul,hsign,one_mul] at h
    linarith only [h,hdatum]
  have haAbs : sign*F a ≤ |F a| := by
    have h := le_abs_self (sign*F a)
    rwa [abs_mul,hsign,one_mul] at h
  have hscale : beta/(2*rho)*|a|^rho = 2*(beta/(4*rho)*|a|^rho) := by ring
  rw [hscale] at hIntLower
  linarith only [hIntLower,hFTC,hbAbs,haAbs]

/-- RR-F1-FA, scalar clause ( R2): on a fixed
outgoing slice of a closed source solution, the wave equation gives
the signed derivative used by the lower-bound argument. The first-order
bounds and the matching-curve datum are the only quantitative inputs.
The outgoing derivative remains the frozen derivative on the full domain. -/
theorem rrF1FA_sourceScalarFluxLower {Λ a b v s R B C sign : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hab : a ≤ b) (hb : b < 0) (hs : 0 ≤ s)
    (hR : 0 < R) (hB : 0 ≤ B) (hC : 0 ≤ C) (hsign : |sign| = 1)
    (hLine : ∀ x ∈ Icc a b, (x,v) ∈ D)
    (hRows : ∀ x ∈ Icc a b, 0 < r (x,v) ∧ r (x,v) ≤ R*|x| ∧
      B*|x|^(s+2) ≤ partialV D r (x,v) ∧ C/|x| ≤ sign*partialU D φ (x,v))
    (hCorner : |b|^(s+3/2) ≤ |a|^(s+3/2)/2)
    (hDatum : |Real.sqrt (r (b,v))*partialV D φ (b,v)| ≤
      (B*C/(2*Real.sqrt R))/(4*(s+3/2))*|a|^(s+3/2)) :
    (B*C/(2*Real.sqrt R))/(4*(s+3/2))*|a|^(s+3/2) ≤
      |Real.sqrt (r (a,v))*partialV D φ (a,v)| := by
  let F := fun p => Real.sqrt (r p)*partialV D φ p
  let Q := fun x => F (x,v)
  let g := fun x => partialV D r (x,v)*(sign*partialU D φ (x,v))/(2*Real.sqrt (r (x,v)))
  have hφ : ContDiffOn ℝ 2 φ D := hsol.2.2.2.2.1.of_le (by norm_num)
  have hr : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hRadial := (contDiffOn_partialV (n := 1) hr hsol.2.1).continuousOn
  have hIncoming := (contDiffOn_partialU (n := 1) hφ hsol.2.1).continuousOn
  have hline : Continuous (fun x : ℝ => (x,v)) := continuous_id.prodMk continuous_const
  have hRoot : ContinuousOn (fun x : ℝ => Real.sqrt (r (x,v))) (Icc a b) :=
    (hr.continuousOn.comp hline.continuousOn hLine).sqrt
  have hg : ContinuousOn g (Icc a b) :=
    ((hRadial.comp hline.continuousOn hLine).mul
      ((hIncoming.comp hline.continuousOn hLine).const_mul sign)).div
      (hRoot.const_mul 2) (fun x hx => by
        have hp := Real.sqrt_pos.mpr (hRows x hx).1
        positivity)
  have hdQ (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivWithinAt (fun t => sign*Q t) (-g x) (Icc a b) x := by
    have hp := hLine x hx
    have hdF : DifferentiableWithinAt ℝ F D (x,v) :=
      ((hr.differentiableOn (by norm_num) _ hp).sqrt (hRows x hx).1.ne').mul
        (differentiableWithinAt_partialV hφ hsol.2.1 hp)
    have hdLine : HasDerivWithinAt (fun t : ℝ => (t,v)) (1,0) (Icc a b) x :=
      (hasDerivWithinAt_id x (Icc a b)).prodMk (hasDerivWithinAt_const x (Icc a b) v)
    have hTrace : HasDerivWithinAt Q (partialU D F (x,v)) (Icc a b) x := by
      simpa only [Q,partialU,Function.comp_def] using
        hdF.hasFDerivWithinAt.comp_hasDerivWithinAt x hdLine hLine
    have hW := RrChainD.strip2G_scalarSqrtTransport hsol hp (hRows x hx).1
    change partialU D F (x,v) = _ at hW
    rw [hW] at hTrace
    convert hTrace.const_mul sign using 1
    dsimp only [g]
    ring
  refine rrF1FA_scalarFluxLower (F := Q) hab hb (by positivity) (by positivity) hsign
    hdQ hg ?_ hCorner hDatum
  intro x hx
  have hx0 : 0 < |x| := abs_pos.mpr (hx.2.trans_lt hb).ne
  obtain ⟨hr0,hrUp,hRv,hφu⟩ := hRows x hx
  rw [show s+3/2-1 = s+1/2 by ring]
  exact rrF1FA_scalarIntegrandLower hx0 hr0 hR hB hC hrUp hRv hφu

end CriticalCollapse.RrChainE
