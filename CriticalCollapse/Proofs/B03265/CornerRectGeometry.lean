module

public import CriticalCollapse.Proofs.B03265.CornerRectChart
public import CriticalCollapse.Proofs.B03265.CornerWeightedScalar

@[expose] public section
namespace CriticalCollapse.B03265
open Set AxcK3Verified AxcGeo2

/-- The source corner rectangle in null coordinates,: x=c-u, y=v-c, with independently prescribed side lengths. -/
def cornerNullRectangle (c x y : ℝ) : Set (ℝ × ℝ) :=
  Icc (c-x) c ×ˢ Icc c (c+y)

/-- Graph node BNC09-03, actual rectangle chart:
the unit square maps into the exact source rectangle. -/
theorem bnc0903_rectChart_maps {c x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    MapsTo (rectangularCornerChart c x y) (quadrant 1) (cornerNullRectangle c x y) := by
  intro z hz
  have hx0 := mul_nonneg hx.le hz.1.1
  have hx1 := mul_le_mul_of_nonneg_left hz.1.2 hx.le
  have hy0 := mul_nonneg hy.le hz.2.1
  have hy1 := mul_le_mul_of_nonneg_left hz.2.2 hy.le
  change (c-x ≤ c-x*z.1 ∧ c-x*z.1 ≤ c) ∧ (c ≤ c+y*z.2 ∧ c+y*z.2 ≤ c+y)
  constructor <;> constructor <;> nlinarith

/-- Graph node BNC09-03, rectangle geometry:
a first derivative bound gives variation from the bottom-right corner,
with the exact x+y length and no aspect-ratio dependence. -/
theorem bnc0903_null_corner_variation {u0 u1 v0 v1 N : ℝ}
    (hu : u0 < u1) (hv : v0 < v1) {f : ℝ × ℝ → ℝ} (_hN : 0 ≤ N)
    (hf : DifferentiableOn ℝ f (Icc u0 u1 ×ˢ Icc v0 v1))
    (hU : ∀ p ∈ Icc u0 u1 ×ˢ Icc v0 v1, |partialU (Icc u0 u1 ×ˢ Icc v0 v1) f p| ≤ N)
    (hV : ∀ p ∈ Icc u0 u1 ×ˢ Icc v0 v1, |partialV (Icc u0 u1 ×ˢ Icc v0 v1) f p| ≤ N) :
    ∀ p ∈ Icc u0 u1 ×ˢ Icc v0 v1,
      |f p-f (u1,v0)| ≤ N*((u1-p.1)+(p.2-v0)) := by
  intro p hp
  have h0 : v0 ∈ Icc v0 v1 := ⟨le_rfl,hv.le⟩
  have h1 : u1 ∈ Icc u0 u1 := ⟨hu.le,le_rfl⟩
  have hdU : ∀ t ∈ Icc u0 u1, HasDerivWithinAt (fun t => f (t,v0))
      (partialU (Icc u0 u1 ×ˢ Icc v0 v1) f (t,v0)) (Icc u0 u1) t :=
    fun t ht => Calc.hasDerivWithinAt_slice_partialU (p := (t,v0)) h0 (hf _ ⟨ht,h0⟩)
  have hdV : ∀ t ∈ Icc v0 v1, HasDerivWithinAt (fun t => f (p.1,t))
      (partialV (Icc u0 u1 ×ˢ Icc v0 v1) f (p.1,t)) (Icc v0 v1) t :=
    fun t ht => Calc.hasDerivWithinAt_slice_partialV (p := (p.1,t)) hp.1 (hf _ ⟨hp.1,ht⟩)
  have hH := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdU
    (fun t ht => by simpa only [Real.norm_eq_abs] using hU (t,v0) ⟨ht,h0⟩)
    (convex_Icc u0 u1) hp.1 h1
  have hV' := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdV
    (fun t ht => by simpa only [Real.norm_eq_abs] using hV (p.1,t) ⟨hp.1,ht⟩)
    (convex_Icc v0 v1) h0 hp.2
  simp only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hp.1.2),
    abs_of_nonneg (sub_nonneg.mpr hp.2.1)] at hH hV'
  rw [abs_sub_comm] at hH
  have ht := abs_sub_le (f p) (f (p.1,v0)) (f (u1,v0))
  nlinarith

/-- Graph node BNC09-03, rectangular Lemma K geometry: actual slope control on a rectangle supplies the weighted
radius carrier on its unit-square chart, without changing the rectangle. -/
noncomputable def bnc0903_rect_radiusClass {c x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) {r : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 1 r (cornerNullRectangle c x y)) (hr0 : r (c,c)=0)
    (hU : ∀ p ∈ cornerNullRectangle c x y,
      (973/2000:ℝ) ≤ -partialU (cornerNullRectangle c x y) r p ∧
      -partialU (cornerNullRectangle c x y) r p ≤ (1027/2000:ℝ))
    (hV : ∀ p ∈ cornerNullRectangle c x y,
      (973/2000:ℝ) ≤ partialV (cornerNullRectangle c x y) r p ∧
      partialV (cornerNullRectangle c x y) r p ≤ (1027/2000:ℝ)) :
    Radius 1 (y/2) (x/2) (27/1000) where
  r := r ∘ rectangularCornerChart c x y
  eta_pos := by norm_num
  a_pos := by positivity
  b_pos := by positivity
  kappa_nonneg := by norm_num
  kappa_le_half := by norm_num
  regular := hr.comp (bnc0903_rectChart_contDiff c x y 1).contDiffOn
    (bnc0903_rectChart_maps (c := c) hx hy)
  corner := by simpa only [Function.comp_apply,rectangularCornerChart,mul_zero,sub_zero,add_zero] using hr0
  bound_A := by
    intro z hz
    have hm := bnc0903_rectChart_maps (c := c) hx hy
    have hd := (bnc0903_rectChart_partials hm hz (hr.differentiableOn (by norm_num) _ (hm hz))).2
    change (1-27/1000)*(y/2) ≤ partialV (quadrant 1) (r ∘ rectangularCornerChart c x y) z ∧
      partialV (quadrant 1) (r ∘ rectangularCornerChart c x y) z ≤ (1+27/1000)*(y/2)
    rw [hd]
    obtain ⟨hl,hu⟩ := hV _ (hm hz)
    constructor <;> nlinarith [mul_nonneg hy.le (sub_nonneg.mpr hl),mul_nonneg hy.le (sub_nonneg.mpr hu)]
  bound_B := by
    intro z hz
    have hm := bnc0903_rectChart_maps (c := c) hx hy
    have hd := (bnc0903_rectChart_partials hm hz (hr.differentiableOn (by norm_num) _ (hm hz))).1
    change (1-27/1000)*(x/2) ≤ partialU (quadrant 1) (r ∘ rectangularCornerChart c x y) z ∧
      partialU (quadrant 1) (r ∘ rectangularCornerChart c x y) z ≤ (1+27/1000)*(x/2)
    rw [hd]
    obtain ⟨hl,hu⟩ := hU _ (hm hz)
    constructor <;> nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hl),mul_nonneg hx.le (sub_nonneg.mpr hu)]

/-- Graph node BNC09-03, actual rectangle geometry from the bootstrap
: normalized corner slopes and the radius Hessian
bound supply the corrected Lemma K carrier for every aspect ratio. -/
theorem bnc0903_rectangular_geometry_of_hessian {Λ c x y N : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hN : 0 ≤ N) (hsmall : N*(x+y) ≤ 27/2000)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hX : IsDoubleNullSolution 2 Λ (cornerNullRectangle c x y) Ω2 r φ)
    (hr0 : r (c,c)=0)
    (hU0 : partialU (cornerNullRectangle c x y) r (c,c)=-(1/2:ℝ))
    (hV0 : partialV (cornerNullRectangle c x y) r (c,c)=(1/2:ℝ))
    (hHess : ∀ p ∈ cornerNullRectangle c x y,
      |partialU (cornerNullRectangle c x y) (partialU (cornerNullRectangle c x y) r) p| ≤ N ∧
      |partialU (cornerNullRectangle c x y) (partialV (cornerNullRectangle c x y) r) p| ≤ N ∧
      |partialV (cornerNullRectangle c x y) (partialU (cornerNullRectangle c x y) r) p| ≤ N ∧
      |partialV (cornerNullRectangle c x y) (partialV (cornerNullRectangle c x y) r) p| ≤ N) :
    ∃ R : Radius 1 (y/2) (x/2) (27/1000),
      R.r=r ∘ rectangularCornerChart c x y ∧
      ∀ p ∈ cornerNullRectangle c x y,
        (1/4:ℝ) ≤ -partialU (cornerNullRectangle c x y) r p ∧
        -partialU (cornerNullRectangle c x y) r p ≤ 1 ∧
        (1/4:ℝ) ≤ partialV (cornerNullRectangle c x y) r p ∧
        partialV (cornerNullRectangle c x y) r p ≤ 1 := by
  let D := cornerNullRectangle c x y
  have hr2 : ContDiffOn ℝ 2 r D := hX.2.2.2.1.of_le (by norm_num)
  have huReg := DoubleNull.contDiffOn_partialU (n := 1) hr2 hX.2.1
  have hvReg := DoubleNull.contDiffOn_partialV (n := 1) hr2 hX.2.1
  have hu := bnc0903_null_corner_variation (by linarith : c-x<c) (by linarith : c<c+y)
    hN (huReg.differentiableOn (by norm_num))
    (fun p hp => (hHess p hp).1) (fun p hp => (hHess p hp).2.2.1)
  have hv := bnc0903_null_corner_variation (by linarith : c-x<c) (by linarith : c<c+y)
    hN (hvReg.differentiableOn (by norm_num))
    (fun p hp => (hHess p hp).2.1) (fun p hp => (hHess p hp).2.2.2)
  have hslopes : ∀ p ∈ D,
      ((973/2000:ℝ) ≤ -partialU D r p ∧ -partialU D r p ≤ (1027/2000:ℝ)) ∧
      ((973/2000:ℝ) ≤ partialV D r p ∧ partialV D r p ≤ (1027/2000:ℝ)) := by
    intro p hp
    have hlen : (c-p.1)+(p.2-c) ≤ x+y := by linarith [hp.1.1,hp.2.2]
    have hbound : N*((c-p.1)+(p.2-c)) ≤ (27/2000:ℝ) :=
      (mul_le_mul_of_nonneg_left hlen hN).trans hsmall
    have h1 := hu p hp
    have h2 := hv p hp
    rw [hU0] at h1
    rw [hV0] at h2
    obtain ⟨h1l,h1u⟩ := abs_le.mp (h1.trans hbound)
    obtain ⟨h2l,h2u⟩ := abs_le.mp (h2.trans hbound)
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  refine ⟨bnc0903_rect_radiusClass hx hy (hr2.of_le (by norm_num)) hr0
    (fun p hp => (hslopes p hp).1) (fun p hp => (hslopes p hp).2),rfl,?_⟩
  intro p hp
  obtain ⟨⟨hUl,hUu⟩,⟨hVl,hVu⟩⟩ := hslopes p hp
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end CriticalCollapse.B03265
