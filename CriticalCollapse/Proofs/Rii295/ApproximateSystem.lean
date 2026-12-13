module

public import Mathlib
public import CriticalCollapse.Proofs.Rii295.SourceCarriers
public import CriticalCollapse.Section3.AlphaC
public import CriticalCollapse.Section3.ZC
public import CriticalCollapse.Section4.VCurve
public import CriticalCollapse.Section4.UCurve
public import CriticalCollapse.Section4.CurveC
public import CriticalCollapse.Section4.RegionII
public import CriticalCollapse.Section4.GammaA
public import CriticalCollapse.Section4.HasCurveCData
public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Proofs.Ident.DvLogGamma
public import CriticalCollapse.Proofs.Ident.DuTheta
public import CriticalCollapse.Proofs.Rii153.RiiGa
public import CriticalCollapse.Proofs.RiiGa164.RiiGa
public import CriticalCollapse.Proofs.Mixed204.ExpFactor
public import CriticalCollapse.Proofs.Riid288.Main

@[expose] public section

/-!
# Approximate system for `ℛ^II`

Graph node `P:main-proposition-region-ii#approximate-system-definition`
(`source/amendments/main-2026-12-04.tex`, L.1336–1357).

The public quantities in `SourceCarriers` use the source subtypes. Private
ambient formula representatives below support the frozen within-domain
calculus. The public characterization restricts all field values to their
source carriers and supplies the landed `XiOde.RegionApproximateSystem`
consumer adapter, for arbitrary real c with 0 < c² < 1.
-/

namespace CriticalCollapse.Rii295

open Set MeasureTheory
open scoped ContDiff

/-- Approximate renormalized lapse on the matching curve `𝒞`,
`γ_{𝒞,a}(u) := 4 |Λ|⁻¹ |u|^{-α}` (arXiv v1 L.1397, `gamma approx on C`). -/
private noncomputable def gammaCaFormula (c Λ u : ℝ) : ℝ :=
  4 * |Λ|⁻¹ * |u| ^ (-alphaC c)

/-- Approximate initial value `(θ² ∂_v r)_a(u, v_𝒞(u)) := (c² + α) / (|u| v_𝒞'(u))` on `𝒞`
(arXiv v1 L.1398, `theta approx on C`), using the within-`Iio 0` derivative of `vCurve c Λ`. -/
private noncomputable def theta2DvRaOnCFormula (c Λ u : ℝ) : ℝ :=
  (c ^ 2 + alphaC c) / (|u| * derivWithin (vCurve c Λ) (Iio 0) u)

/-- Approximate area radius `r_a(u, v) := -u/2` in `ℛ^II` (arXiv v1 L.1404, `r approx in RII`). -/
private noncomputable def rAFormula (p : ℝ × ℝ) : ℝ :=
  -p.1 / 2

/-- Approximate incoming radial derivative `(∂_u r)_a(u, v) := -1/2` in `ℛ^II`
(arXiv v1 L.1404, `r approx in RII`). -/
private noncomputable def duRAFormula (_ : ℝ × ℝ) : ℝ :=
  -(1 / 2)

/-- Normalized approximate lapse `ξ_a(u, v) := γ_a(u, v) / γ_{𝒞,a}(u)` for an arbitrary
approximate lapse `γ_a` (arXiv v1 L.1409, `definition of xi`). -/
private noncomputable def xiAOfFormula (c Λ : ℝ) (γa : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  γa p / gammaCaFormula c Λ p.1

/-- Explicit normalized approximate lapse `ξ_a := γ_a / γ_{𝒞,a}` built from the frozen
`CriticalCollapse.gammaA` (arXiv v1 L.1409 and L.1373–1375). -/
private noncomputable def xiAFormula (c Λ : ℝ) (p : ℝ × ℝ) : ℝ :=
  xiAOfFormula c Λ (CriticalCollapse.gammaA c Λ) p

/-- Explicit approximate `(θ² ∂_v r)_a := ∂_v log ξ_a` on `ℛ^II`
(arXiv v1 L.1414 `dv log xi` and L.1378). -/
private noncomputable def theta2DvRAFormula (c Λ uIn : ℝ) (p : ℝ × ℝ) : ℝ :=
  partialV (regionII c Λ uIn) (fun q => Real.log (xiAFormula c Λ q)) p

/-- On `u < 0` with `c ≠ 0`, `vCurve c Λ u` agrees with `XiOde.paperCurve Λ c u`. -/
lemma vCurve_eq_paperCurve {c Λ u : ℝ} (hc : c ≠ 0) (hu : u < 0) :
    vCurve c Λ u = XiOde.paperCurve Λ c u := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hexp : 1 + alphaC c / c ^ 2 = c ^ 2 + 2 := by
    unfold alphaC
    field_simp [hc2.ne']
    ring
  unfold vCurve XiOde.paperCurve XiOde.sourceCurve zC
  rw [hexp, abs_of_neg hu]
  ring

/-- For `c ≠ 0`, `regionII c Λ uIn` equals `XiOde.regionII uIn (XiOde.paperCurve Λ c)`. -/
lemma regionII_eq_xiOde {c Λ uIn : ℝ} (hc : c ≠ 0) :
    regionII c Λ uIn = XiOde.regionII uIn (XiOde.paperCurve Λ c) := by
  ext ⟨u, v⟩
  simp only [regionII, XiOde.regionII, mem_ofPred_eq, mem_Ico]
  constructor
  · rintro ⟨huIn, hu0, hvlo, hv0⟩
    refine ⟨⟨huIn, hu0⟩, ?_, hv0⟩
    change vCurve c Λ u ≤ v at hvlo
    rwa [← vCurve_eq_paperCurve hc hu0]
  · rintro ⟨⟨huIn, hu0⟩, hvlo, hv0⟩
    refine ⟨huIn, hu0, ?_, hv0⟩
    change vCurve c Λ u ≤ v
    rwa [vCurve_eq_paperCurve hc hu0]

/-- `gammaCaFormula c Λ u` agrees with `RiiX2.curveGamma |Λ| (RiiX2.regionAlpha (c ^ 2)) u`. -/
private lemma gammaCa_eq_curveGamma (c Λ u : ℝ) :
    gammaCaFormula c Λ u = RiiX2.curveGamma |Λ| (RiiX2.regionAlpha (c ^ 2)) u := by
  unfold gammaCaFormula RiiX2.curveGamma RiiX2.regionAlpha alphaC
  rfl

/-- On `v < 0` with `c ≠ 0` and `Λ ≠ 0`, `xiAFormula c Λ (u, v)` agrees with `Rii153.xiA |Λ| (c ^ 2) (u, v)`. -/
private lemma xiA_eq_rii153 {c Λ u v : ℝ} (hc : c ≠ 0) (hΛ : Λ ≠ 0) (hv : v < 0) :
    xiAFormula c Λ (u, v) = Rii153.xiA |Λ| (c ^ 2) (u, v) := by
  unfold xiAFormula xiAOfFormula Rii153.xiA
  rw [Mixed204.gammaA_eq_rii hΛ (sq_pos_of_ne_zero hc) hv, gammaCa_eq_curveGamma]

/-- On `regionII c Λ uIn`, `theta2DvRAFormula c Λ uIn` agrees with `Rii153.thetaA uIn Λ c`. -/
private lemma theta2DvRA_eq_rii153 {c Λ uIn : ℝ} (hc : c ≠ 0) (hΛ : Λ < 0)
    {p : ℝ × ℝ} (hp : p ∈ regionII c Λ uIn) :
    theta2DvRAFormula c Λ uIn p = Rii153.thetaA uIn Λ c p := by
  have heR : regionII c Λ uIn = XiOde.regionII uIn (XiOde.paperCurve Λ c) := regionII_eq_xiOde hc
  have heq : EqOn (fun q => Real.log (xiAFormula c Λ q))
      (fun q => Real.log (Rii153.xiA |Λ| (c ^ 2) q)) (regionII c Λ uIn) := by
    intro q hq
    change Real.log (xiAFormula c Λ (q.1, q.2)) = Real.log (Rii153.xiA |Λ| (c ^ 2) (q.1, q.2))
    rw [xiA_eq_rii153 hc hΛ.ne hq.2.2.2]
  unfold theta2DvRAFormula Rii153.thetaA
  rw [← heR]
  exact DoubleNull.partialV_congr heq hp

/-- Leading-order matching on `𝒞` for `γ` (arXiv v1 L.1370 and L.1338, L.1341):
with `z = -2 - 1/(2c²)`, `exp(log 2 - 2c² log(4 √(v_𝒞(u)/u))) = γ_{𝒞,a}(u)`. -/
private lemma gammaCa_eq_exp_curveC_leading {c Λ u : ℝ} (hc : c ≠ 0) (hΛ : Λ ≠ 0) (hu : u < 0) :
    Real.exp (Real.log 2 - 2 * c ^ 2 * Real.log (4 * Real.sqrt (vCurve c Λ u / u))) =
      gammaCaFormula c Λ u := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hL : 0 < |Λ| := abs_pos.mpr hΛ
  have huabs : 0 < |u| := abs_pos.mpr hu.ne
  have hvneg : vCurve c Λ u < 0 := by
    unfold vCurve
    exact neg_neg_of_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos hL _)) (Real.rpow_pos_of_pos huabs _))
  have hratio : vCurve c Λ u / u =
      (4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) * |u| ^ (alphaC c / c ^ 2) := by
    have hK : vCurve c Λ u = -((4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) * |u| ^ (1 + alphaC c / c ^ 2)) := rfl
    have hexp : |u| ^ (1 + alphaC c / c ^ 2) = |u| * |u| ^ (alphaC c / c ^ 2) := by
      rw [add_comm, Real.rpow_add_one huabs.ne']
      ring
    have huneg : u⁻¹ = (-|u|)⁻¹ := by rw [abs_of_neg hu]; ring
    rw [hK, hexp, div_eq_mul_inv, huneg]
    field_simp [huabs.ne']
  have hposR : 0 < vCurve c Λ u / u := div_pos_of_neg_of_neg hvneg hu
  have harg : 0 < 4 * Real.sqrt (vCurve c Λ u / u) := by positivity
  rw [Real.exp_sub, Real.exp_log (by norm_num),
    show 2 * c ^ 2 * Real.log (4 * Real.sqrt (vCurve c Λ u / u)) =
      Real.log ((4 * Real.sqrt (vCurve c Λ u / u)) ^ (2 * c ^ 2)) from
      (Real.log_rpow harg _).symm,
    Real.exp_log (Real.rpow_pos_of_pos harg _)]
  have hsqrt : Real.sqrt (vCurve c Λ u / u) = (vCurve c Λ u / u) ^ (1 / 2 : ℝ) :=
    Real.sqrt_eq_rpow _
  rw [hsqrt, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hposR.le _),
    ← Real.rpow_mul hposR.le,
    show (1 / 2 : ℝ) * (2 * c ^ 2) = c ^ 2 by ring,
    hratio,
    Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hL.le _))
      (Real.rpow_nonneg huabs.le _),
    Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hL.le _),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
    ← Real.rpow_mul hL.le,
    ← Real.rpow_mul huabs.le,
    show zC c * c ^ 2 = -2 * c ^ 2 - 1 / 2 by unfold zC; field_simp [hc2.ne'],
    show 1 / c ^ 2 * c ^ 2 = 1 by field_simp [hc2.ne'],
    show alphaC c / c ^ 2 * c ^ 2 = alphaC c by field_simp [hc2.ne'],
    Real.rpow_one]
  have h4 : (4 : ℝ) ^ (2 * c ^ 2) * (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) = (4 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
    congr 1; ring
  have h4half : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hcalc : (4 : ℝ) ^ (2 * c ^ 2) * ((4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) * |Λ| * |u| ^ alphaC c) =
      (1 / 2) * |Λ| * |u| ^ alphaC c := by
    calc
      (4 : ℝ) ^ (2 * c ^ 2) * ((4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) * |Λ| * |u| ^ alphaC c)
          = ((4 : ℝ) ^ (2 * c ^ 2) * (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2)) * |Λ| * |u| ^ alphaC c := by ring
      _ = (1 / 2) * |Λ| * |u| ^ alphaC c := by rw [h4, h4half]
  rw [hcalc]
  unfold gammaCaFormula
  rw [Real.rpow_neg huabs.le]
  field_simp [hL.ne', (Real.rpow_pos_of_pos huabs (alphaC c)).ne']
  ring

/-- Leading-order matching on `𝒞` for `θ² ∂_v r` (arXiv v1 L.1368 and L.1339):
`(θ² ∂_v r)_a(u, v_𝒞(u)) = c² / |v_𝒞(u)|`. -/
private lemma theta2DvRaOnC_eq_curveC_leading {c Λ u : ℝ} (hc : c ≠ 0) (hΛ : Λ ≠ 0) (hu : u < 0) :
    theta2DvRaOnCFormula c Λ u = c ^ 2 / |vCurve c Λ u| := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hL : 0 < |Λ| := abs_pos.mpr hΛ
  have hK : 0 < RiiX2.curveK |Λ| (c ^ 2) := RiiX2.curveK_pos hL
  have hderiv : derivWithin (vCurve c Λ) (Iio 0) u =
      RiiX2.curveK |Λ| (c ^ 2) * (c ^ 2 + 2) * (-u) ^ (c ^ 2 + 1) := by
    have hEq : EqOn (vCurve c Λ) (XiOde.paperCurve Λ c) (Iio 0) :=
      fun t ht => vCurve_eq_paperCurve hc ht
    rw [derivWithin_congr hEq (vCurve_eq_paperCurve hc hu)]
    rw [derivWithin_of_isOpen isOpen_Iio hu]
    have hd := (XiOde.sourceCurve_hasDerivAt (RiiX2.curveK |Λ| (c ^ 2)) c hu).deriv
    change deriv (XiOde.paperCurve Λ c) u = _
    have hp : XiOde.paperCurve Λ c = XiOde.sourceCurve (RiiX2.curveK |Λ| (c ^ 2)) c := by
      unfold XiOde.paperCurve RiiX2.curveK; rfl
    rw [hp, hd, show c ^ 2 + 2 - 1 = c ^ 2 + 1 by ring]
  have hv : |vCurve c Λ u| = RiiX2.curveK |Λ| (c ^ 2) * (-u) ^ (c ^ 2 + 2) := by
    rw [vCurve_eq_paperCurve hc hu]
    unfold XiOde.paperCurve XiOde.sourceCurve RiiX2.curveK
    rw [show -((4 : ℝ) ^ (-2 - 1 / (2 * c ^ 2)) * |Λ| ^ (1 / c ^ 2)) * (-u) ^ (c ^ 2 + 2) =
        -((4 : ℝ) ^ (-2 - 1 / (2 * c ^ 2)) * |Λ| ^ (1 / c ^ 2) * (-u) ^ (c ^ 2 + 2)) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_nonneg hL.le _)) (Real.rpow_nonneg (neg_pos.mpr hu).le _))]
  have hca : c ^ 2 + alphaC c = c ^ 2 * (c ^ 2 + 2) := by unfold alphaC; ring
  have huabs : |u| = -u := abs_of_neg hu
  have hupos : 0 < -u := neg_pos.mpr hu
  have hpow : (-u) * (-u) ^ (c ^ 2 + 1) = (-u) ^ (c ^ 2 + 2) := by
    calc
      (-u) * (-u) ^ (c ^ 2 + 1) = (-u) ^ (c ^ 2 + 1) * (-u) := by ring
      _ = (-u) ^ ((c ^ 2 + 1) + 1) := (Real.rpow_add_one hupos.ne' (c ^ 2 + 1)).symm
      _ = (-u) ^ (c ^ 2 + 2) := by ring_nf
  have hden : |u| * derivWithin (vCurve c Λ) (Iio 0) u = (c ^ 2 + 2) * |vCurve c Λ u| := by
    rw [hderiv, huabs, hv]
    calc
      (-u) * (RiiX2.curveK |Λ| (c ^ 2) * (c ^ 2 + 2) * (-u) ^ (c ^ 2 + 1))
          = (c ^ 2 + 2) * (RiiX2.curveK |Λ| (c ^ 2) * ((-u) * (-u) ^ (c ^ 2 + 1))) := by ring
      _ = (c ^ 2 + 2) * (RiiX2.curveK |Λ| (c ^ 2) * (-u) ^ (c ^ 2 + 2)) := by rw [hpow]
  have hne1 : (c ^ 2 + 2 : ℝ) ≠ 0 := by positivity
  have hne2 : |vCurve c Λ u| ≠ 0 := by
    rw [hv]; exact (mul_pos hK (Real.rpow_pos_of_pos hupos _)).ne'
  unfold theta2DvRaOnCFormula
  rw [hca, hden]
  field_simp [hne1, hne2]

/-- Motivation for the approximate system from `Ident.pDvLogGamma` and
`Ident.pDuThetaEquations` (arXiv v1 L.1383–1394, L.1354–1356): for any double-null solution
with `r > 0`, `∂_v r ≠ 0`, `u < 0`, `Λ ≠ 0`:
1. `∂_v log(γ / γ_{𝒞,a}) = θ² ∂_v r`, since `γ_{𝒞,a}` depends only on `u`;
2. `∂_u(θ² ∂_v r) = -(Λ/2) r γ (θ² ∂_v r) - θ r⁻¹/² ∂_u φ ∂_v r`. -/
private theorem approximateSystem_motivation_impl {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ D)
    (hrp : 0 < r p) (hrv : partialV D r p ≠ 0) (hu : p.1 < 0) (hΛ : Λ ≠ 0) (c : ℝ) :
    partialV D (fun q => Real.log (Model2.renormLapse D Ω2 r q / gammaCaFormula c Λ q.1)) p =
      (Model2.renormDvPhi D r φ p) ^ 2 * partialV D r p ∧
    partialU D (fun q => (Model2.renormDvPhi D r φ q) ^ 2 * partialV D r q) p =
      -(Λ / 2) * r p * Model2.renormLapse D Ω2 r p *
          (Model2.renormDvPhi D r φ p) ^ 2 * partialV D r p -
        Model2.renormDvPhi D r φ p * (Real.sqrt (r p))⁻¹ * partialU D φ p * partialV D r p := by
  have hD := hsol.2.1
  have hΩ : ContDiffOn ℝ 1 Ω2 D := hsol.2.2.1.of_le (by have hk := hsol.1; norm_cast at hk ⊢; omega)
  have hr : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by have hk := hsol.1; norm_cast at hk ⊢; omega)
  have hΩpos := hsol.2.2.2.2.2.1 p hp
  have hΩdiff : DifferentiableWithinAt ℝ Ω2 D p := (hΩ.differentiableOn (by norm_num)) p hp
  have hrdiff : DifferentiableWithinAt ℝ (partialV D r) D p :=
    DoubleNull.differentiableWithinAt_partialV hr hD hp
  have hγdiff : DifferentiableWithinAt ℝ (Model2.renormLapse D Ω2 r) D p := by
    have hinv : DifferentiableWithinAt ℝ (fun q => (partialV D r q)⁻¹) D p := hrdiff.inv hrv
    have hmul : DifferentiableWithinAt ℝ (fun q => Ω2 q * (partialV D r q)⁻¹) D p := hΩdiff.mul hinv
    change DifferentiableWithinAt ℝ (fun q => Ω2 q / partialV D r q) D p
    simpa only [div_eq_mul_inv] using hmul
  have hγne : Model2.renormLapse D Ω2 r p ≠ 0 :=
    div_ne_zero hΩpos.ne' hrv
  have hΓpos : 0 < gammaCaFormula c Λ p.1 := by
    unfold gammaCaFormula
    exact mul_pos (div_pos (by norm_num) (abs_pos.mpr hΛ))
      (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _)
  have hΓdiff : DifferentiableAt ℝ (fun x : ℝ => (gammaCaFormula c Λ x)⁻¹) p.1 := by
    have h1 : DifferentiableAt ℝ (fun x : ℝ => gammaCaFormula c Λ x) p.1 := by
      unfold gammaCaFormula
      exact ((differentiableAt_abs hu.ne).rpow_const (Or.inl (abs_ne_zero.mpr hu.ne))).const_mul _
    exact h1.inv hΓpos.ne'
  have hΓv : partialV D (fun q => (gammaCaFormula c Λ q.1)⁻¹) p = 0 :=
    Rii153.partialV_fstWeight (hD p hp) hΓdiff
  have hΓd : DifferentiableWithinAt ℝ (fun q => (gammaCaFormula c Λ q.1)⁻¹) D p :=
    (hΓdiff.comp p hasFDerivAt_fst.differentiableAt).differentiableWithinAt
  have hquotDiff : DifferentiableWithinAt ℝ
      (fun q => Model2.renormLapse D Ω2 r q * (gammaCaFormula c Λ q.1)⁻¹) D p :=
    hγdiff.mul hΓd
  have hlogQuot : partialV D (fun q => Real.log (Model2.renormLapse D Ω2 r q / gammaCaFormula c Λ q.1)) p =
      partialV D (fun q => Model2.renormLapse D Ω2 r q * (gammaCaFormula c Λ q.1)⁻¹) p /
        (Model2.renormLapse D Ω2 r p * (gammaCaFormula c Λ p.1)⁻¹) := by
    have hc := (Real.hasDerivAt_log (mul_ne_zero hγne (inv_ne_zero hΓpos.ne'))).comp_hasFDerivWithinAt p
      hquotDiff.hasFDerivWithinAt
    have hv := hc.fderivWithin (hD p hp)
    have hv' := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) hv
    simpa [partialV, div_eq_mul_inv, mul_comm, Function.comp_def] using hv'
  have hlogGamma : partialV D (fun q => Real.log (Model2.renormLapse D Ω2 r q)) p =
      partialV D (Model2.renormLapse D Ω2 r) p / Model2.renormLapse D Ω2 r p := by
    have hc := (Real.hasDerivAt_log hγne).comp_hasFDerivWithinAt p hγdiff.hasFDerivWithinAt
    have hv := hc.fderivWithin (hD p hp)
    have hv' := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) hv
    simpa [partialV, div_eq_mul_inv, mul_comm, Function.comp_def] using hv'
  have hdvLogEq : partialV D (fun q => Real.log (Model2.renormLapse D Ω2 r q / gammaCaFormula c Λ q.1)) p =
      partialV D (fun q => Real.log (Model2.renormLapse D Ω2 r q)) p := by
    rw [hlogQuot, hlogGamma]
    have hmul := DoubleNull.partialV_mul (hD p hp) hγdiff hΓd
    change partialV D (fun q => Model2.renormLapse D Ω2 r q * (gammaCaFormula c Λ q.1)⁻¹) p = _ at hmul
    rw [hΓv, mul_zero, add_zero] at hmul
    rw [hmul]
    field_simp [hγne, hΓpos.ne']
  have hdv := (Ident.pDvLogGamma hsol hp hrv hrp.le)
  have hdu := (Ident.pDuThetaEquations hsol hp hrp hrv).2
  refine ⟨?_, hdu⟩
  rw [hdvLogEq, hdv.1, hdv.2]

/-- Graph node `P:main-proposition-region-ii#approximate-system-definition`
(arXiv v1 L.1395–1416): for `Λ < 0`, real `c` with `0 < c² < 1`, and any `u_in : ℝ`,
the approximate quantities on `ℛ^II = regionII c Λ u_in`:
1. `ℛ^II` has unique derivatives, `γ_a`, `ξ_a` are `C^∞` and positive on `ℛ^II`, and
   `(θ² ∂_v r)_a` is `C¹` on `ℛ^II`;
2. on the matching curve `𝒞` (`u ∈ [u_in, 0)`), `γ_a = γ_{𝒞,a}`, `ξ_a = 1`,
   `(θ² ∂_v r)_a = (θ² ∂_v r)_a(u, v_𝒞(u))`, `(θ² ∂_v r)_a(u, v_𝒞(u)) = c² / |v_𝒞(u)|`, and
   `exp(log 2 - 2c² log(4 √(v_𝒞(u)/u))) = γ_{𝒞,a}(u)`;
3. everywhere on `ℛ^II`, `r_a`, `(∂_u r)_a`, `ξ_a` satisfy their defining formulas and the
   closed approximate system `(dv log xi)` and `(du theta2 approx)` (L.1355–1356);
4. any `(xi, T, TU)` solving the weak approximate system on `ℛ^II` equals `(xiAFormula, theta2DvRAFormula)` on `ℛ^II`. -/
private theorem approximateSystemDefinition_arbitraryC_impl (Λ : ℝ) (hΛ : Λ < 0)
    (c : ℝ) (hc2 : 0 < c ^ 2) (hc1 : c ^ 2 < 1) (uIn : ℝ) :
    let R := regionII c Λ uIn
    UniqueDiffOn ℝ R ∧
    ContDiffOn ℝ ∞ (CriticalCollapse.gammaA c Λ) R ∧ (∀ p ∈ R, 0 < CriticalCollapse.gammaA c Λ p) ∧
    ContDiffOn ℝ ∞ (xiAFormula c Λ) R ∧ (∀ p ∈ R, 0 < xiAFormula c Λ p) ∧
    ContDiffOn ℝ 1 (theta2DvRAFormula c Λ uIn) R ∧
    (∀ u ∈ Ico uIn 0,
      CriticalCollapse.gammaA c Λ (u, vCurve c Λ u) = gammaCaFormula c Λ u ∧
      xiAFormula c Λ (u, vCurve c Λ u) = 1 ∧
      theta2DvRAFormula c Λ uIn (u, vCurve c Λ u) = theta2DvRaOnCFormula c Λ u ∧
      theta2DvRaOnCFormula c Λ u = c ^ 2 / |vCurve c Λ u| ∧
      Real.exp (Real.log 2 - 2 * c ^ 2 * Real.log (4 * Real.sqrt (vCurve c Λ u / u))) =
        gammaCaFormula c Λ u) ∧
    (∀ p ∈ R,
      rAFormula p = -p.1 / 2 ∧
      duRAFormula p = -(1 / 2) ∧
      xiAFormula c Λ p = CriticalCollapse.gammaA c Λ p / gammaCaFormula c Λ p.1 ∧
      partialV R (fun q => Real.log (xiAFormula c Λ q)) p = theta2DvRAFormula c Λ uIn p ∧
      partialU R (theta2DvRAFormula c Λ uIn) p =
        -(Λ / 2) * rAFormula p * CriticalCollapse.gammaA c Λ p * theta2DvRAFormula c Λ uIn p ∧
      -(Λ / 2) * rAFormula p * CriticalCollapse.gammaA c Λ p * theta2DvRAFormula c Λ uIn p =
        Λ / 4 * p.1 * gammaCaFormula c Λ p.1 * partialV R (xiAFormula c Λ) p) ∧
    (∀ S : Rii153.WeakApproximateSystem uIn Λ c, ∀ p ∈ R,
      S.xi p = xiAFormula c Λ p ∧ S.T p = theta2DvRAFormula c Λ uIn p) := by
  have hcne : c ≠ 0 := by intro h; simp [h] at hc2
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  let R := regionII c Λ uIn
  have heR : R = XiOde.regionII uIn (XiOde.paperCurve Λ c) := regionII_eq_xiOde hcne
  have hsub : XiOde.regionII uIn (XiOde.paperCurve Λ c) ⊆
      {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0 ∧ p.1 ≤ RiiX2.curveU |Λ| (c ^ 2) p.2} := by
    intro p hp
    exact ⟨hp.1.2, hp.2.2, (Rii153.paperCurve_le_iff hΛ hp.1.2 hp.2.2).1 hp.2.1⟩
  have hgamSm := (Rii153.riiGa_smooth hL hc2 hc1).mono hsub
  have hfac_pos : ∀ p ∈ XiOde.regionII uIn (XiOde.paperCurve Λ c),
      True ∧ 0 < Rii153.gammaA |Λ| (c ^ 2) p := by
    intro p hp
    exact ⟨trivial, Rii153.riiGa_pos hL hc2 hp.2.2 (hsub hp).2.2⟩
  have hxiSm := (Rii153.xiA_regular (a := uIn) hΛ hc2 hc1).1
  have hthC1 := Rii153.thetaA_regular (a := uIn) hΛ hc2 hc1
  have hC_vals : ∀ u ∈ Ico uIn 0,
      Rii153.xiA |Λ| (c ^ 2) (u, XiOde.paperCurve Λ c u) = 1 ∧
      Rii153.thetaA uIn Λ c (u, XiOde.paperCurve Λ c u) =
        (c ^ 2 + RiiX2.regionAlpha (c ^ 2)) /
          (|u| * derivWithin (XiOde.paperCurve Λ c) (Iio 0) u) := by
    intro u hu
    exact ⟨Rii153.xiA_onPaperCurve hΛ hc2 hu.2,
      Rii153.thetaA_onCurve hΛ hc2 hc1 hu⟩
  have hsys : ∀ p ∈ XiOde.regionII uIn (XiOde.paperCurve Λ c),
      partialV (XiOde.regionII uIn (XiOde.paperCurve Λ c))
        (fun p => Real.log (Rii153.xiA |Λ| (c ^ 2) p)) p = Rii153.thetaA uIn Λ c p ∧
      partialU (XiOde.regionII uIn (XiOde.paperCurve Λ c)) (Rii153.thetaA uIn Λ c) p =
        -(Λ / 2) * (-p.1 / 2) * Rii153.gammaA |Λ| (c ^ 2) p * Rii153.thetaA uIn Λ c p ∧
      partialU (XiOde.regionII uIn (XiOde.paperCurve Λ c)) (Rii153.thetaA uIn Λ c) p =
        Λ / 4 * p.1 * RiiX2.curveGamma |Λ| (RiiX2.regionAlpha (c ^ 2)) p.1 *
          partialV (XiOde.regionII uIn (XiOde.paperCurve Λ c)) (Rii153.xiA |Λ| (c ^ 2)) p ∧
      True := by
    intro p hp
    obtain ⟨h1, h2⟩ := Rii153.thetaA_transport_forms hΛ hc2 hc1 p hp
    exact ⟨rfl, h1, h2, trivial⟩
  have huniq : ∀ S : Rii153.WeakApproximateSystem uIn Λ c,
      ∀ p ∈ XiOde.regionII uIn (XiOde.paperCurve Λ c),
        S.xi p * RiiX2.curveGamma |Λ| (RiiX2.regionAlpha (c ^ 2)) p.1 =
          Rii153.gammaA |Λ| (c ^ 2) p ∧ S.T p = Rii153.thetaA uIn Λ c p := by
    intro S p hp
    exact ⟨Rii153.riiGa_weakUniqueness hΛ hc2 hc1 S p hp,
      Rii153.riiGa_weakThetaUniqueness hΛ hc2 hc1 S p hp⟩
  have hCalc := Rii153.sourceRegionII_calculus uIn Λ c hΛ
  have hD : UniqueDiffOn ℝ R := by rw [heR]; exact hCalc.1
  have hgamEq : EqOn (CriticalCollapse.gammaA c Λ) (Rii153.gammaA |Λ| (c ^ 2)) R := by
    intro p hp; exact Mixed204.gammaA_eq_rii hΛ.ne hc2 hp.2.2.2
  have hxiEq : EqOn (xiAFormula c Λ) (Rii153.xiA |Λ| (c ^ 2)) R := by
    intro p hp; exact xiA_eq_rii153 hcne hΛ.ne hp.2.2.2
  have hthEq : EqOn (theta2DvRAFormula c Λ uIn) (Rii153.thetaA uIn Λ c) R := by
    intro p hp; exact theta2DvRA_eq_rii153 hcne hΛ hp
  have hgamSm' : ContDiffOn ℝ ∞ (CriticalCollapse.gammaA c Λ) R := by
    rw [heR] at *; exact hgamSm.congr (fun p hp => hgamEq (heR ▸ hp))
  have hxiSm' : ContDiffOn ℝ ∞ (xiAFormula c Λ) R := by
    rw [heR] at *; exact hxiSm.congr (fun p hp => hxiEq (heR ▸ hp))
  have hthC1' : ContDiffOn ℝ 1 (theta2DvRAFormula c Λ uIn) R := by
    rw [heR] at *; exact hthC1.congr (fun p hp => hthEq (heR ▸ hp))
  have hgamPos : ∀ p ∈ R, 0 < CriticalCollapse.gammaA c Λ p := by
    intro p hp
    rw [hgamEq hp]
    exact (hfac_pos p (heR ▸ hp)).2
  have hxiPos : ∀ p ∈ R, 0 < xiAFormula c Λ p := by
    intro p hp
    rw [hxiEq hp]
    exact (Rii153.xiA_regular hΛ hc2 hc1).2 p (heR ▸ hp)
  refine ⟨hD, hgamSm', hgamPos, hxiSm', hxiPos, hthC1', ?_, ?_, ?_⟩
  · intro u hu
    have hvc : vCurve c Λ u = XiOde.paperCurve Λ c u := vCurve_eq_paperCurve hcne hu.2
    obtain ⟨hxiC, hthC⟩ := hC_vals u hu
    have hxi1 : xiAFormula c Λ (u, vCurve c Λ u) = 1 := by
      have hvneg : vCurve c Λ u < 0 := by
        rw [hvc]
        exact XiOde.sourceCurve_neg (RiiX2.curveK_pos hL) hu.2
      rw [xiA_eq_rii153 hcne hΛ.ne hvneg, hvc]
      exact hxiC
    have hgamC : CriticalCollapse.gammaA c Λ (u, vCurve c Λ u) = gammaCaFormula c Λ u := by
      have h1 : xiAFormula c Λ (u, vCurve c Λ u) = CriticalCollapse.gammaA c Λ (u, vCurve c Λ u) / gammaCaFormula c Λ u := rfl
      rw [h1] at hxi1
      have hΓne : gammaCaFormula c Λ u ≠ 0 := by
        unfold gammaCaFormula
        exact (mul_pos (div_pos (by norm_num) hL)
          (Real.rpow_pos_of_pos (abs_pos.mpr hu.2.ne) _)).ne'
      exact (div_eq_one_iff_eq hΓne).1 hxi1
    have hthC' : theta2DvRAFormula c Λ uIn (u, vCurve c Λ u) = theta2DvRaOnCFormula c Λ u := by
      have hmem : (u, vCurve c Λ u) ∈ R := ⟨hu.1, hu.2, le_rfl, by
        rw [hvc]; exact XiOde.sourceCurve_neg (RiiX2.curveK_pos hL) hu.2⟩
      rw [theta2DvRA_eq_rii153 hcne hΛ hmem, hvc, hthC]
      have hde : derivWithin (vCurve c Λ) (Iio 0) u =
          derivWithin (XiOde.paperCurve Λ c) (Iio 0) u :=
        derivWithin_congr (fun t ht => vCurve_eq_paperCurve hcne ht) hvc
      unfold theta2DvRaOnCFormula
      rw [hde, alphaC, RiiX2.regionAlpha]
    exact ⟨hgamC, hxi1, hthC', theta2DvRaOnC_eq_curveC_leading hcne hΛ.ne hu.2,
      gammaCa_eq_exp_curveC_leading hcne hΛ.ne hu.2⟩
  · intro p hp
    obtain ⟨h1, h2, h3, _⟩ := hsys p (heR ▸ hp)
    have hdvLog : partialV R (fun q => Real.log (xiAFormula c Λ q)) p = theta2DvRAFormula c Λ uIn p := rfl
    have hduTh1 : partialU R (theta2DvRAFormula c Λ uIn) p =
        -(Λ / 2) * rAFormula p * CriticalCollapse.gammaA c Λ p * theta2DvRAFormula c Λ uIn p := by
      rw [DoubleNull.partialU_congr hthEq hp, heR, h2, ← hthEq hp, hgamEq hp]
      rfl
    have hduTh2 : -(Λ / 2) * rAFormula p * CriticalCollapse.gammaA c Λ p * theta2DvRAFormula c Λ uIn p =
        Λ / 4 * p.1 * gammaCaFormula c Λ p.1 * partialV R (xiAFormula c Λ) p := by
      rw [← hduTh1, DoubleNull.partialU_congr hthEq hp, heR, h3, ← heR,
        gammaCa_eq_curveGamma, DoubleNull.partialV_congr hxiEq hp, heR]
    exact ⟨rfl, rfl, rfl, hdvLog, hduTh1, hduTh2⟩
  · intro S p hp
    obtain ⟨hSxi, hST⟩ := huniq S p (heR ▸ hp)
    have hΓpos : 0 < RiiX2.curveGamma |Λ| (RiiX2.regionAlpha (c ^ 2)) p.1 := by
      unfold RiiX2.curveGamma
      exact mul_pos (div_pos (by norm_num) hL)
        (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)
    refine ⟨?_, ?_⟩
    · rw [xiA_eq_rii153 hcne hΛ.ne hp.2.2.2]
      unfold Rii153.xiA
      rw [← hSxi, mul_div_cancel_right₀ _ hΓpos.ne']
    · rw [theta2DvRA_eq_rii153 hcne hΛ hp]
      exact hST

/-- Coupling `P:main-proposition-region-ii#approximate-system-definition` with landed
`P:main-proposition-region-ii#data-on-curve-C` (`Riid288.mainPropositionRegionII_dataOnCurveC`):
for `|u_in|` small in terms of `n, Λ`, the Region I solution `(Ω², r, φ)` satisfies
`log γ = log γ_{𝒞,a} + O(|u|^{2-α})` and `θ² ∂_v r = (θ² ∂_v r)_a + O(|u|^{2-α} |v_𝒞(u)|⁻¹)`
on `𝒞` (arXiv v1 L.1368, L.1311, L.1336–1341). -/
private theorem approximateSystemDefinition_curveCData_impl (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (c : ℝ) (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) :
    ∃ U > 0, ∃ A > 0, ∀ uIn ∈ Ico (-U) 0,
      ∃ Ω2 r φ : ℝ × ℝ → ℝ,
        (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (regionI c Λ uIn) Ω2 r φ) ∧
        HasCenterData (regionI c Λ uIn) (phiCenterLog c) Ω2 r φ ∧
        HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ ∧
        ∀ p ∈ curveC c Λ uIn,
          let RI := regionI c Λ uIn
          let γ := Model2.renormLapse RI Ω2 r p
          let θ := Model2.renormDvPhi RI r φ p
          |Real.log γ - Real.log (gammaCaFormula c Λ p.1)| ≤ A * |p.1| ^ (2 - alphaC c) ∧
          |θ ^ 2 * partialV RI r p - theta2DvRaOnCFormula c Λ p.1| ≤
            A * (|p.1| ^ (2 - alphaC c) * |p.2| ^ (-1 : ℝ)) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hc1 : 3 / 4 ≤ c ^ 2 := by
    rw [hcn, le_div_iff₀ (by positivity)]
    linarith
  have hc2 : c ^ 2 < 1 := by rw [hcn]; exact (div_lt_one (by linarith)).2 (by linarith)
  have hc0 : 0 < c ^ 2 := by linarith
  have hcne : c ≠ 0 := by intro h; simp [h] at hc0
  obtain ⟨U, hU, A, hA, hC⟩ := Riid288.mainPropositionRegionII_dataOnCurveC Λ hΛ c hc1 hc2
  refine ⟨U, hU, A, hA, fun uIn huIn => ?_⟩
  obtain ⟨Ω2, r, φ, hsol, hctr, hdata⟩ := hC uIn huIn
  refine ⟨Ω2, r, φ, hsol, hctr, hdata, fun p hp => ?_⟩
  obtain ⟨_, _, _, hth, _, _, _, hgam⟩ := hdata p hp
  have hp2 : p.2 = vCurve c Λ p.1 := (Riid288.mem_curveC_iff_vCurve.mp hp).2
  have hu0 : p.1 < 0 := hp.2.1
  have hlog : Real.log (gammaCaFormula c Λ p.1) =
      Real.log 2 - 2 * c ^ 2 * Real.log (4 * Real.sqrt (p.2 / p.1)) := by
    rw [hp2, ← gammaCa_eq_exp_curveC_leading hcne hΛ.ne hu0, Real.log_exp]
  have hthEq : theta2DvRaOnCFormula c Λ p.1 = c ^ 2 / |p.2| := by
    rw [hp2]
    exact theta2DvRaOnC_eq_curveC_leading hcne hΛ.ne hu0
  refine ⟨?_, ?_⟩
  · change |Real.log (Ω2 p / partialV (regionI c Λ uIn) r p) - Real.log (gammaCaFormula c Λ p.1)| ≤ _
    rw [hlog]
    exact hgam
  · change |(Real.sqrt (r p) * partialV (regionI c Λ uIn) φ p /
        partialV (regionI c Λ uIn) r p) ^ 2 * partialV (regionI c Λ uIn) r p -
        theta2DvRaOnCFormula c Λ p.1| ≤ _
    rw [hthEq]
    exact hth

/-- Graph node P:main-proposition-region-ii#approximate-system-definition
(arXiv v1 L.1395–1416), consumer adapter for #approx-xi-ode (L.1360–1369):
the constructed source solution inhabits the landed C¹ system carrier. Real
parameters, rather than an integer canonical relation, suffice. -/
noncomputable def approximateSystemRegionSystem (Λ : ℝ) (hΛ : Λ < 0)
    (c : ℝ) (hc2 : 0 < c ^ 2) (hc1 : c ^ 2 < 1) (uIn : ℝ) :
    XiOde.RegionApproximateSystem uIn Λ (c ^ 2) (alphaC c) (XiOde.paperCurve Λ c) where
  xi := Rii153.xiA |Λ| (c ^ 2)
  q := Rii153.thetaA uIn Λ c
  xi_regular := (Rii153.xiA_regular hΛ hc2 hc1).1.of_le (by simp)
  q_regular := Rii153.thetaA_regular hΛ hc2 hc1
  xi_positive := (Rii153.xiA_regular hΛ hc2 hc1).2
  v_equation := by intro p hp; rfl
  u_equation := by
    intro p hp
    simpa only [RiiX2.curveGamma, RiiX2.regionAlpha, alphaC, div_eq_mul_inv] using
      Rii153.thetaA_transport hΛ hc2 hc1 p hp
  xi_C := by intro u hu; exact Rii153.xiA_onPaperCurve hΛ hc2 hu.2
  q_C := by
    intro u hu
    simpa only [RiiX2.regionAlpha, alphaC] using Rii153.thetaA_onCurve hΛ hc2 hc1 hu

/-- Graph node P:main-proposition-region-ii#approximate-system-definition
(arXiv v1 L.1395–1416): the consumer system represents exactly the restricted
public fields, with no extension chosen as part of their definition. -/
theorem approximateSystemRegionSystem_fields (Λ : ℝ) (hΛ : Λ < 0)
    (c : ℝ) (hc2 : 0 < c ^ 2) (hc1 : c ^ 2 < 1) (uIn : ℝ)
    (p : RegionPoint c Λ uIn) :
    (approximateSystemRegionSystem Λ hΛ c hc2 hc1 uIn).xi p.val = xiA c Λ uIn p ∧
    (approximateSystemRegionSystem Λ hΛ c hc2 hc1 uIn).q p.val = theta2DvRA c Λ uIn p := by
  have hcne : c ≠ 0 := by intro h; simp [h] at hc2
  exact ⟨(xiA_eq_rii153 hcne hΛ.ne p.property.2.2.2).symm,
    (theta2DvRA_eq_rii153 hcne hΛ p.property).symm⟩

/-- Graph node P:main-proposition-region-ii#approx-xi-ode (arXiv v1 L.1426):
the adapter is actually consumed by the landed ODE theorem for every real c
with 0 < c² < 1, including the noninteger epsilon family. -/
theorem approximateSystemRegionSystem_ode (Λ : ℝ) (hΛ : Λ < 0)
    (c : ℝ) (hc2 : 0 < c ^ 2) (hc1 : c ^ 2 < 1) (uIn : ℝ)
    (p : RegionPoint c Λ uIn) :
    partialU (regionII c Λ uIn)
      (approximateSystemRegionSystem Λ hΛ c hc2 hc1 uIn).xi p.val =
      |p.val.1|⁻¹ * xiA c Λ uIn p *
        ((xiA c Λ uIn p - 1) * |p.val.1| ^ (2 - alphaC c) - c ^ 2 - alphaC c) := by
  have hcne : c ≠ 0 := by intro h; simp [h] at hc2
  have heR := regionII_eq_xiOde (Λ := Λ) (uIn := uIn) hcne
  have h := XiOde.approxXiOde hΛ
    (approximateSystemRegionSystem Λ hΛ c hc2 hc1 uIn) p.val (heR ▸ p.property)
  rw [← heR] at h
  simpa only [(approximateSystemRegionSystem_fields Λ hΛ c hc2 hc1 uIn p).1] using h

/-- Graph node P:main-proposition-region-ii#approximate-system-definition
(arXiv v1 L.1404–1415): the displayed algebraic definitions on exactly the source
carrier. In particular xiAOf accepts no lapse on a larger, arbitrary domain. -/
theorem approximateSystemDefinition_onSource (c Λ uIn : ℝ)
    (p : RegionPoint c Λ uIn) :
    rA c Λ uIn p = -p.val.1 / 2 ∧ duRA c Λ uIn p = -(1 / 2) ∧
    xiA c Λ uIn p = gammaA c Λ uIn p /
      gammaCa c Λ uIn ⟨p.val.1, p.property.1, p.property.2.1⟩ ∧
    theta2DvRA c Λ uIn p = partialV (regionII c Λ uIn)
      (fun q => Real.log (CriticalCollapse.gammaA c Λ q /
        (4 * |Λ|⁻¹ * |q.1| ^ (-alphaC c)))) p.val := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Graph node P:main-proposition-region-ii#approximate-system-definition
(arXiv v1 L.1395–1416): full characterization of the restricted public fields for
arbitrary real c with 0 < c² < 1. The ambient representatives occur only as
arguments to the frozen within-domain calculus. No integer n is assumed. -/
theorem approximateSystemDefinition_arbitraryC (Λ : ℝ) (hΛ : Λ < 0)
    (c : ℝ) (hc2 : 0 < c ^ 2) (hc1 : c ^ 2 < 1) (uIn : ℝ) :
    let R := regionII c Λ uIn
    let S := approximateSystemRegionSystem Λ hΛ c hc2 hc1 uIn
    UniqueDiffOn ℝ R ∧
    ContDiffOn ℝ ∞ (CriticalCollapse.gammaA c Λ) R ∧
    (∀ p : RegionPoint c Λ uIn, 0 < gammaA c Λ uIn p) ∧
    ContDiffOn ℝ ∞ S.xi R ∧
    (∀ p : RegionPoint c Λ uIn, 0 < xiA c Λ uIn p) ∧
    ContDiffOn ℝ 1 S.q R ∧
    (∀ u : CurvePoint uIn,
      gammaA c Λ uIn (curvePoint c Λ uIn hΛ u) = gammaCa c Λ uIn u ∧
      xiA c Λ uIn (curvePoint c Λ uIn hΛ u) = 1 ∧
      theta2DvRA c Λ uIn (curvePoint c Λ uIn hΛ u) = theta2DvRaOnC c Λ uIn u ∧
      theta2DvRaOnC c Λ uIn u = c ^ 2 / |vCurve c Λ u.val| ∧
      Real.exp (Real.log 2 - 2 * c ^ 2 *
        Real.log (4 * Real.sqrt (vCurve c Λ u.val / u.val))) = gammaCa c Λ uIn u) ∧
    (∀ p : RegionPoint c Λ uIn,
      rA c Λ uIn p = -p.val.1 / 2 ∧ duRA c Λ uIn p = -(1 / 2) ∧
      xiA c Λ uIn p = gammaA c Λ uIn p /
        gammaCa c Λ uIn ⟨p.val.1, p.property.1, p.property.2.1⟩ ∧
      partialV R (fun q => Real.log (S.xi q)) p.val = theta2DvRA c Λ uIn p ∧
      partialU R S.q p.val =
        -(Λ / 2) * rA c Λ uIn p * gammaA c Λ uIn p * theta2DvRA c Λ uIn p ∧
      -(Λ / 2) * rA c Λ uIn p * gammaA c Λ uIn p * theta2DvRA c Λ uIn p =
        Λ / 4 * p.val.1 * gammaCa c Λ uIn ⟨p.val.1, p.property.1, p.property.2.1⟩ *
          partialV R S.xi p.val) ∧
    (∀ W : Rii153.WeakApproximateSystem uIn Λ c, ∀ p : RegionPoint c Λ uIn,
      W.xi p.val = xiA c Λ uIn p ∧ W.T p.val = theta2DvRA c Λ uIn p) := by
  obtain ⟨hD, hγ, hγpos, hξ, hξpos, hT, hC, hsys, huniq⟩ :=
    approximateSystemDefinition_arbitraryC_impl Λ hΛ c hc2 hc1 uIn
  have hcne : c ≠ 0 := by intro h; simp [h] at hc2
  have heR := regionII_eq_xiOde (Λ := Λ) (uIn := uIn) hcne
  let S := approximateSystemRegionSystem Λ hΛ c hc2 hc1 uIn
  have hxeq : EqOn (xiAFormula c Λ) S.xi (regionII c Λ uIn) := by
    intro p hp
    exact xiA_eq_rii153 hcne hΛ.ne hp.2.2.2
  have hTeq : EqOn (theta2DvRAFormula c Λ uIn) S.q (regionII c Λ uIn) := by
    intro p hp
    exact theta2DvRA_eq_rii153 hcne hΛ hp
  have hxsm : ContDiffOn ℝ ∞ S.xi (regionII c Λ uIn) := hξ.congr (fun p hp => (hxeq hp).symm)
  have hTsm : ContDiffOn ℝ 1 S.q (regionII c Λ uIn) := hT.congr (fun p hp => (hTeq hp).symm)
  refine ⟨hD, hγ, fun p => hγpos p.val p.property, hxsm,
    fun p => hξpos p.val p.property, hTsm, ?_, ?_, ?_⟩
  · intro u
    exact hC u.val u.property
  · intro p
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsys p.val p.property
    have hlog : EqOn (fun q => Real.log (xiAFormula c Λ q))
        (fun q => Real.log (S.xi q)) (regionII c Λ uIn) :=
      fun q hq => congrArg Real.log (hxeq hq)
    refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
    · exact (DoubleNull.partialV_congr hlog p.property).symm.trans h4
    · exact (DoubleNull.partialU_congr hTeq p.property).symm.trans h5
    · change _ = Λ / 4 * p.val.1 * gammaCaFormula c Λ p.val.1 *
        partialV (regionII c Λ uIn) S.xi p.val
      rw [← DoubleNull.partialV_congr hxeq p.property]
      exact h6
  · intro W p
    exact huniq W p.val p.property

/-- Graph node P:main-proposition-region-ii#approximate-system-definition
(arXiv v1 L.1395–1416): source-carrier characterization at the canonical parameter. -/
theorem approximateSystemDefinition (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (c : ℝ) (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (uIn : ℝ) :
    let hc2 : 0 < c ^ 2 := by
      have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
      rw [hcn]; exact div_pos (by linarith) (by linarith)
    let hc1 : c ^ 2 < 1 := by
      have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
      rw [hcn]; exact (div_lt_one (by linarith)).2 (by linarith)
    let R := regionII c Λ uIn
    let S := approximateSystemRegionSystem Λ hΛ c hc2 hc1 uIn
    UniqueDiffOn ℝ R ∧
    ContDiffOn ℝ ∞ (CriticalCollapse.gammaA c Λ) R ∧
    (∀ p : RegionPoint c Λ uIn, 0 < gammaA c Λ uIn p) ∧
    ContDiffOn ℝ ∞ S.xi R ∧
    (∀ p : RegionPoint c Λ uIn, 0 < xiA c Λ uIn p) ∧
    ContDiffOn ℝ 1 S.q R ∧
    (∀ u : CurvePoint uIn,
      gammaA c Λ uIn (curvePoint c Λ uIn hΛ u) = gammaCa c Λ uIn u ∧
      xiA c Λ uIn (curvePoint c Λ uIn hΛ u) = 1 ∧
      theta2DvRA c Λ uIn (curvePoint c Λ uIn hΛ u) = theta2DvRaOnC c Λ uIn u ∧
      theta2DvRaOnC c Λ uIn u = c ^ 2 / |vCurve c Λ u.val| ∧
      Real.exp (Real.log 2 - 2 * c ^ 2 *
        Real.log (4 * Real.sqrt (vCurve c Λ u.val / u.val))) = gammaCa c Λ uIn u) ∧
    (∀ p : RegionPoint c Λ uIn,
      rA c Λ uIn p = -p.val.1 / 2 ∧ duRA c Λ uIn p = -(1 / 2) ∧
      xiA c Λ uIn p = gammaA c Λ uIn p /
        gammaCa c Λ uIn ⟨p.val.1, p.property.1, p.property.2.1⟩ ∧
      partialV R (fun q => Real.log (S.xi q)) p.val = theta2DvRA c Λ uIn p ∧
      partialU R S.q p.val =
        -(Λ / 2) * rA c Λ uIn p * gammaA c Λ uIn p * theta2DvRA c Λ uIn p ∧
      -(Λ / 2) * rA c Λ uIn p * gammaA c Λ uIn p * theta2DvRA c Λ uIn p =
        Λ / 4 * p.val.1 * gammaCa c Λ uIn ⟨p.val.1, p.property.1, p.property.2.1⟩ *
          partialV R S.xi p.val) ∧
    (∀ W : Rii153.WeakApproximateSystem uIn Λ c, ∀ p : RegionPoint c Λ uIn,
      W.xi p.val = xiA c Λ uIn p ∧ W.T p.val = theta2DvRA c Λ uIn p) := by
  dsimp only
  exact approximateSystemDefinition_arbitraryC Λ hΛ c _ _ uIn

/-- Graph node P:main-proposition-region-ii#approximate-system-definition
(arXiv v1 L.1383–1394): the original-system identities motivating the truncation.
The normalization is written as its literal formula for the ambient calculus. -/
theorem approximateSystem_motivation {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ D)
    (hrp : 0 < r p) (hrv : partialV D r p ≠ 0) (hu : p.1 < 0) (hΛ : Λ ≠ 0) (c : ℝ) :
    partialV D (fun q => Real.log (Model2.renormLapse D Ω2 r q /
      (4 * |Λ|⁻¹ * |q.1| ^ (-alphaC c)))) p =
      (Model2.renormDvPhi D r φ p) ^ 2 * partialV D r p ∧
    partialU D (fun q => (Model2.renormDvPhi D r φ q) ^ 2 * partialV D r q) p =
      -(Λ / 2) * r p * Model2.renormLapse D Ω2 r p *
          (Model2.renormDvPhi D r φ p) ^ 2 * partialV D r p -
        Model2.renormDvPhi D r φ p * (Real.sqrt (r p))⁻¹ * partialU D φ p * partialV D r p := by
  exact approximateSystem_motivation_impl hsol hp hrp hrv hu hΛ c

/-- Graph node P:main-proposition-region-ii#approximate-system-definition
(arXiv v1 L.1368–1400): Region I data compared to the restricted curve data.
Constants are chosen before uIn and the solution, as in the predecessor. -/
theorem approximateSystemDefinition_curveCData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (c : ℝ) (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) :
    ∃ U > 0, ∃ A > 0, ∀ uIn ∈ Ico (-U) 0,
      ∃ Ω2 r φ : ℝ × ℝ → ℝ,
        (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (regionI c Λ uIn) Ω2 r φ) ∧
        HasCenterData (regionI c Λ uIn) (phiCenterLog c) Ω2 r φ ∧
        HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ ∧
        ∀ p, ∀ hp : p ∈ curveC c Λ uIn,
          let RI := regionI c Λ uIn
          let γ := Model2.renormLapse RI Ω2 r p
          let θ := Model2.renormDvPhi RI r φ p
          |Real.log γ - Real.log (gammaCa c Λ uIn ⟨p.1, hp.1, hp.2.1⟩)| ≤
            A * |p.1| ^ (2 - alphaC c) ∧
          |θ ^ 2 * partialV RI r p - theta2DvRaOnC c Λ uIn ⟨p.1, hp.1, hp.2.1⟩| ≤
            A * (|p.1| ^ (2 - alphaC c) * |p.2| ^ (-1 : ℝ)) := by
  obtain ⟨U, hU, A, hA, hdata⟩ := approximateSystemDefinition_curveCData_impl n hn Λ hΛ c hcn
  refine ⟨U, hU, A, hA, fun uIn huIn => ?_⟩
  obtain ⟨Ω2, r, φ, hsol, hctr, hC, hbounds⟩ := hdata uIn huIn
  exact ⟨Ω2, r, φ, hsol, hctr, hC, hbounds⟩

end CriticalCollapse.Rii295

