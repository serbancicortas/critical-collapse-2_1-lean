module

public import CriticalCollapse.Proofs.B03265.CornerBootstrap
public import CriticalCollapse.Proofs.B03265.CornerOrderOneActual

@[expose] public section
namespace CriticalCollapse.B03265
open Set AxcK3Verified

/-- Graph node BNC09-03, order-one geometric input: the normalised corner slopes and a Hessian bootstrap
place the actual radius in Lemma K's class at `θ₀=0.027`. The
smallness condition is the source choice of corner width. -/
noncomputable def bnc0903_radiusClass {η N : ℝ} {r : ℝ × ℝ → ℝ}
    (hη : 0 < η) (hN : 0 ≤ N) (hsmall : 4*N*η ≤ 27/1000)
    (hr : ContDiffOn ℝ 1 r (cornerRectangle η η))
    (hr0 : r (0,0)=0)
    (hU0 : partialU (cornerRectangle η η) r (0,0) = (1/2:ℝ))
    (hV0 : partialV (cornerRectangle η η) r (0,0) = (1/2:ℝ))
    (hA : DifferentiableOn ℝ (partialV (cornerRectangle η η) r)
      (cornerRectangle η η))
    (hB : DifferentiableOn ℝ (partialU (cornerRectangle η η) r)
      (cornerRectangle η η))
    (hAU : ∀ p ∈ cornerRectangle η η,
      |partialU (cornerRectangle η η) (partialV (cornerRectangle η η) r) p| ≤ N)
    (hAV : ∀ p ∈ cornerRectangle η η,
      |partialV (cornerRectangle η η) (partialV (cornerRectangle η η) r) p| ≤ N)
    (hBU : ∀ p ∈ cornerRectangle η η,
      |partialU (cornerRectangle η η) (partialU (cornerRectangle η η) r) p| ≤ N)
    (hBV : ∀ p ∈ cornerRectangle η η,
      |partialV (cornerRectangle η η) (partialU (cornerRectangle η η) r) p| ≤ N) :
    Radius η (1/2) (1/2) (27/1000) where
  r := r
  eta_pos := hη
  a_pos := by norm_num
  b_pos := by norm_num
  kappa_nonneg := by norm_num
  kappa_le_half := by norm_num
  regular := hr
  corner := hr0
  bound_A := by
    have hv := bnc0903_corner_variation hη hη hN hA hAU hAV
    intro p hp
    have h := hv p hp
    have hp' : p ∈ cornerRectangle η η := hp
    have hsum : p.1+p.2 ≤ 2*η := by linarith [hp'.1.2,hp'.2.2]
    have hsmall' : N*(p.1+p.2) ≤ (27/1000:ℝ)/2 := by
      nlinarith [mul_nonneg hN (sub_nonneg.mpr hsum)]
    change (1-27/1000)*(1/2:ℝ) ≤
      partialV (cornerRectangle η η) r p ∧
      partialV (cornerRectangle η η) r p ≤ (1+27/1000)*(1/2:ℝ)
    rw [hV0] at h
    rcases abs_le.mp (h.trans hsmall') with ⟨hl,hu⟩
    constructor <;> nlinarith
  bound_B := by
    have hv := bnc0903_corner_variation hη hη hN hB hBU hBV
    intro p hp
    have h := hv p hp
    have hp' : p ∈ cornerRectangle η η := hp
    have hsum : p.1+p.2 ≤ 2*η := by linarith [hp'.1.2,hp'.2.2]
    have hsmall' : N*(p.1+p.2) ≤ (27/1000:ℝ)/2 := by
      nlinarith [mul_nonneg hN (sub_nonneg.mpr hsum)]
    change (1-27/1000)*(1/2:ℝ) ≤
      partialU (cornerRectangle η η) r p ∧
      partialU (cornerRectangle η η) r p ≤ (1+27/1000)*(1/2:ℝ)
    rw [hU0] at h
    rcases abs_le.mp (h.trans hsmall') with ⟨hl,hu⟩
    constructor <;> nlinarith

/-- Graph node BNC09-03, geometry step: a radius in the source Lemma K class at `θ₀=0.027` has
the claimed slope window and radial lower bound everywhere on the
closed corner quadrant. -/
theorem bnc0903_radiusClass_geometry {η : ℝ}
    (R : Radius η (1/2) (1/2) (27/1000)) :
    ∀ p ∈ quadrant η,
      (1/4:ℝ) ≤ radiusA η R.r p ∧ radiusA η R.r p ≤ 1 ∧
      (1/4:ℝ) ≤ radiusB η R.r p ∧ radiusB η R.r p ≤ 1 ∧
      (p.1+p.2)/4 ≤ R.r p := by
  intro p hp
  obtain ⟨ha0,ha1⟩ := R.bound_A p hp
  obtain ⟨hb0,hb1⟩ := R.bound_B p hp
  have hrad := (R.linear_bounds hp.1 hp.2).1
  refine ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith,?_⟩
  nlinarith [hp.1.1,hp.2.1]

/-- Graph node BNC09-03, uniform geometric cutoff: a single width selected from `K₁` enforces the
`θ₀=0.027` slope condition throughout the bootstrap `N≤4K₁`. -/
theorem bnc0903_orderOne_uniformCutoff {K N η : ℝ}
    (hK : 0 ≤ K) (_hN : 0 ≤ N) (hNK : N ≤ 4*K)
    (hη : 0 ≤ η) (hηsmall : η ≤ (27/1000:ℝ)/(16*K+1)) :
    4*N*η ≤ 27/1000 := by
  have hd : 0 < 16*K+1 := by positivity
  have hh := (le_div_iff₀ hd).mp hηsmall
  nlinarith [mul_nonneg (sub_nonneg.mpr hNK) hη]

end CriticalCollapse.B03265
