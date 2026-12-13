module

public import CriticalCollapse.Proofs.SideS3.WeightedTriangle

/-! # Exact changes of coordinates for C3X-DS
Source: L.235–239. The affine input map includes
translations and dilations about a fixed centre as special cases.
-/

@[expose] public section
namespace CriticalCollapse.DsS3
open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.SideS CriticalCollapse.SideS2
  CriticalCollapse.SideS3 CriticalCollapse.LegendreK

/--: pullback by `(σ,τ) ↦ (λσ,c+λτ)`.
Taking `λ=1` gives translation; taking `c=(1-λ)t` fixes the centre `(0,t)`. -/
def affineInput (l c : ℝ) (G : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  G (l*q.1,c+l*q.2)

/-- Graph node C3X-DS (L.239): the Riemann argument has degree zero. -/
lemma sideZ_dilate {l : ℝ} (hl : 0 < l) (ρ σ s : ℝ) :
    sideZ (l*ρ) (l*σ) (l*s) = sideZ ρ σ s := by
  unfold sideZ
  rw [show (l*ρ)^2+(l*σ)^2-(l*s)^2 = l^2*(ρ^2+σ^2-s^2) by ring,
    show 2*(l*ρ)*(l*σ) = l^2*(2*ρ*σ) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hl.ne')]

/-- Graph node C3X-DS (L.239): the kernel prefactor has degree minus one. -/
lemma sM_dilate {l ρ σ : ℝ} (hl : 0 < l) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) :
    sM (l*σ) (l*ρ) = l⁻¹*sM σ ρ := by
  unfold sM
  rw [show (l*ρ)*(l*σ) = l^2*(ρ*σ) by ring,
    Real.mul_rpow (sq_nonneg l) (mul_nonneg hρ hσ),
    ← Real.rpow_natCast_mul hl.le]
  norm_num [Real.rpow_neg_one]

/-- Graph node C3X-DS (L.239): the boundary kernel has degree minus one. -/
lemma sideKappa_dilate {l ρ σ : ℝ} (hl : 0 < l) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) :
    sideKappa (l*ρ) (l*σ) = l⁻¹*sideKappa ρ σ := by
  change (1/2)*sM (l*σ) (l*ρ) = l⁻¹*((1/2)*sM σ ρ)
  rw [sM_dilate hl hρ hσ]
  ring

/-- Graph node C3X-DS (L.239): the radial derivative of the Riemann argument
has degree minus one. -/
lemma sZr_dilate {l : ℝ} (hl : 0 < l) (ρ σ s : ℝ) :
    sZr (l*σ) (l*ρ) (l*s) = l⁻¹*sZr σ ρ s := by
  by_cases hρ : ρ = 0
  · simp [sZr,hρ]
  by_cases hσ : σ = 0
  · simp [sZr,hσ]
  unfold sZr
  field_simp

/-- Graph node C3X-DS (L.239): the temporal kernel derivative has degree minus two. -/
lemma gS_dilate {l ρ σ : ℝ} (hl : 0 < l) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (s : ℝ) :
    gS (l*σ) (l*ρ,l*s) = l⁻¹^2*gS σ (ρ,s) := by
  have he : sZs (l*σ) (l*ρ) (l*s) = l⁻¹*sZs σ ρ s := by
    by_cases hr : ρ = 0
    · simp [sZs,hr]
    by_cases hs : σ = 0
    · simp [sZs,hs]
    unfold sZs
    field_simp
  simp only [gS,sM_dilate hl hρ hσ,sideZ_dilate hl,he]
  ring

/-- Graph node C3X-DS (L.239): the extended radial kernel derivative has
degree minus two, including the diagonal. -/
lemma sideK1R_dilate {l ρ σ : ℝ} (hl : 0 < l) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (s : ℝ) :
    sideK1R (l*ρ) (l*σ) (l*s) = l⁻¹^2*sideK1R ρ σ s := by
  simp only [sideK1R,sideK1,sideKappa_dilate hl hρ hσ,sideZ_dilate hl,sZr_dilate hl]
  by_cases hr : ρ = 0
  · simp [hr,sZr,sideKappa]
  field_simp

/-- Graph node C3X-DS (L.239): substitution in an interval whose endpoints
scale by a positive factor. No regularity of the integrand is needed. -/
lemma integral_scaled {l : ℝ} (_hl : 0 < l) (ρ σ : ℝ) (F : ℝ → ℝ) :
    (∫ s in -(l*ρ-l*σ)..(l*ρ-l*σ), F s) =
      l*(∫ s in -(ρ-σ)..(ρ-σ), F (l*s)) := by
  simpa only [smul_eq_mul,mul_neg,mul_sub] using
    (intervalIntegral.smul_integral_comp_mul_left F l (a := -(ρ-σ)) (b := ρ-σ)).symm

/-- Graph node C3X-DS (L.239): substitution for a kernel derivative of degree
minus two gives a first-order factor `λ⁻¹` in the inner integral. -/
lemma kernel_affine_integral {l : ℝ} (hl : 0 < l) (ρ σ t c : ℝ)
    (k k' : ℝ → ℝ) (hk : ∀ s, k' (l*s) = l⁻¹^2*k s) (G : ℝ × ℝ → ℝ) :
    (∫ s in -(l*ρ-l*σ)..(l*ρ-l*σ), k' s*G (l*σ,c+l*t-s)) =
      l⁻¹*(∫ s in -(ρ-σ)..(ρ-σ), k s*affineInput l c G (σ,t-s)) := by
  rw [integral_scaled hl]
  have he : (fun s => k' (l*s)*G (l*σ,c+l*t-l*s)) =
      (fun s => l⁻¹^2*(k s*affineInput l c G (σ,t-s))) := by
    funext s
    rw [hk]
    simp only [affineInput]
    rw [show c+l*(t-s) = c+l*t-l*s by ring]
    ring
  rw [he,intervalIntegral.integral_const_mul]
  field_simp

/-- Graph node C3X-DS (L.235–239): exact affine covariance of the inner
temporal derivative formula, with the input map fixed throughout. -/
theorem sideWT_affine {l ρ σ : ℝ} (hl : 0 < l) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (G : ℝ × ℝ → ℝ) (t c : ℝ) :
    sideWT G (l*ρ) (l*σ) (c+l*t) = l⁻¹*sideWT (affineInput l c G) ρ σ t := by
  have hi := kernel_affine_integral hl ρ σ t c
    (fun s => gS σ (ρ,s)) (fun s => gS (l*σ) (l*ρ,s))
    (gS_dilate hl hρ hσ) G
  unfold sideWT
  rw [sideKappa_dilate hl hρ hσ,hi]
  simp only [affineInput]
  rw [show c+l*(t+(ρ-σ)) = c+l*t+(l*ρ-l*σ) by ring,
    show c+l*(t-(ρ-σ)) = c+l*t-(l*ρ-l*σ) by ring]
  ring

/-- Graph node C3X-DS (L.235–239): exact affine covariance of the inner
radial derivative formula, with the input map fixed throughout. -/
theorem sideWR1_affine {l ρ σ : ℝ} (hl : 0 < l) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (G : ℝ × ℝ → ℝ) (t c : ℝ) :
    sideWR1 G (l*ρ) (l*σ) (c+l*t) = l⁻¹*sideWR1 (affineInput l c G) ρ σ t := by
  have hi := kernel_affine_integral hl ρ σ t c
    (fun s => sideK1R ρ σ s) (fun s => sideK1R (l*ρ) (l*σ) s)
    (sideK1R_dilate hl hρ hσ) G
  unfold sideWR1
  rw [sideKappa_dilate hl hρ hσ,hi]
  simp only [affineInput]
  rw [show c+l*(t+(ρ-σ)) = c+l*t+(l*ρ-l*σ) by ring,
    show c+l*(t-(ρ-σ)) = c+l*t-(l*ρ-l*σ) by ring]
  ring

/-- Graph node C3X-DS (L.235–239): exact affine covariance of the first
temporal derivative of S. This is a change of variables, requiring no data derivatives. -/
theorem sideST_affine {l ρ : ℝ} (hl : 0 < l) (hρ : 0 ≤ ρ)
    (G : ℝ × ℝ → ℝ) (t c : ℝ) :
    sideST G (l*ρ,c+l*t) = l*sideST (affineInput l c G) (ρ,t) := by
  unfold sideST
  have hs := intervalIntegral.smul_integral_comp_mul_left
    (fun σ => σ*sideWT G (l*ρ) σ (c+l*t)) l (a := 0) (b := ρ)
  simp only [smul_eq_mul,mul_zero] at hs
  rw [← hs]
  congr 1
  apply intervalIntegral.integral_congr
  intro σ hσ
  rw [uIcc_of_le hρ] at hσ
  dsimp only
  rw [sideWT_affine hl hρ hσ.1]
  field_simp

/-- Graph node C3X-DS (L.235–239): exact affine covariance of the first
radial derivative of S. The centre used in the input map is frozen. -/
theorem sideSR_affine {l ρ : ℝ} (hl : 0 < l) (hρ : 0 ≤ ρ)
    (G : ℝ × ℝ → ℝ) (t c : ℝ) :
    sideSR G (l*ρ,c+l*t) = l*sideSR (affineInput l c G) (ρ,t) := by
  unfold sideSR
  have hs := intervalIntegral.smul_integral_comp_mul_left
    (fun σ => σ*sideWR1 G (l*ρ) σ (c+l*t)) l (a := 0) (b := ρ)
  simp only [smul_eq_mul,mul_zero] at hs
  rw [← hs]
  congr 1
  apply intervalIntegral.integral_congr
  intro σ hσ
  rw [uIcc_of_le hρ] at hσ
  dsimp only
  rw [sideWR1_affine hl hρ hσ.1]
  field_simp

end CriticalCollapse.DsS3
