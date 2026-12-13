module

public import CriticalCollapse.Proofs.B03265.CornerGeometry

@[expose] public section
namespace CriticalCollapse.B03265
open Set

/-- Graph node BNC09-03, geometry under the bootstrap
(203): a bound on the two first partials of a
function controls its variation from the corner by B(x+y). -/
theorem bnc0903_corner_variation {x y B : ℝ} {g : ℝ × ℝ → ℝ}
    (hx : 0 < x) (hy : 0 < y) (_hB : 0 ≤ B)
    (hg : DifferentiableOn ℝ g (cornerRectangle x y))
    (hU : ∀ p ∈ cornerRectangle x y, |partialU (cornerRectangle x y) g p| ≤ B)
    (hV : ∀ p ∈ cornerRectangle x y, |partialV (cornerRectangle x y) g p| ≤ B) :
    ∀ p ∈ cornerRectangle x y, |g p-g (0,0)| ≤ B*(p.1+p.2) := by
  intro p hp
  have hzero : (0:ℝ) ∈ Icc 0 y := ⟨le_rfl,hy.le⟩
  have hzeroX : (0:ℝ) ∈ Icc 0 x := ⟨le_rfl,hx.le⟩
  have hdH : ∀ s ∈ Icc 0 x,
      HasDerivWithinAt (fun z => g (z,0))
        (partialU (cornerRectangle x y) g (s,0)) (Icc 0 x) s :=
    fun s hs => bnc0903_horizontal_deriv hzero (hg (s,0) ⟨hs,hzero⟩)
  have hdV : ∀ t ∈ Icc 0 y,
      HasDerivWithinAt (fun z => g (p.1,z))
        (partialV (cornerRectangle x y) g (p.1,t)) (Icc 0 y) t :=
    fun t ht => bnc0903_vertical_deriv hp.1 (hg (p.1,t) ⟨hp.1,ht⟩)
  have hH := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdH
    (fun s hs => by simpa only [Real.norm_eq_abs] using hU (s,0) ⟨hs,hzero⟩)
    (convex_Icc (0:ℝ) x) hzeroX hp.1
  have hV' := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdV
    (fun t ht => by simpa only [Real.norm_eq_abs] using hV (p.1,t) ⟨hp.1,ht⟩)
    (convex_Icc (0:ℝ) y) hzero hp.2
  simp only [Real.norm_eq_abs,sub_zero,abs_of_nonneg hp.1.1,abs_of_nonneg hp.2.1] at hH hV'
  have htri := abs_sub_le (g p) (g (p.1,0)) (g (0,0))
  nlinarith

/-- Graph node BNC09-03, geometry under the bootstrap
(200,203): once the Hessian bound times the
rectangle width is at most 1/4, normalized corner slopes stay in
[1/4,1], and the radius is at least (x+y)/4. -/
theorem bnc0903_geometry_of_hessian {x y B : ℝ} {r : ℝ × ℝ → ℝ}
    (hx : 0 < x) (hy : 0 < y) (hB : 0 ≤ B) (hsmall : B*(x+y) ≤ 1/4)
    (hr : DifferentiableOn ℝ r (cornerRectangle x y)) (hr0 : r (0,0)=0)
    (hUreg : DifferentiableOn ℝ (partialU (cornerRectangle x y) r) (cornerRectangle x y))
    (hVreg : DifferentiableOn ℝ (partialV (cornerRectangle x y) r) (cornerRectangle x y))
    (hU0 : partialU (cornerRectangle x y) r (0,0)=1/2)
    (hV0 : partialV (cornerRectangle x y) r (0,0)=1/2)
    (hUU : ∀ p ∈ cornerRectangle x y,
      |partialU (cornerRectangle x y) (partialU (cornerRectangle x y) r) p| ≤ B)
    (hUV : ∀ p ∈ cornerRectangle x y,
      |partialV (cornerRectangle x y) (partialU (cornerRectangle x y) r) p| ≤ B)
    (hVU : ∀ p ∈ cornerRectangle x y,
      |partialU (cornerRectangle x y) (partialV (cornerRectangle x y) r) p| ≤ B)
    (hVV : ∀ p ∈ cornerRectangle x y,
      |partialV (cornerRectangle x y) (partialV (cornerRectangle x y) r) p| ≤ B) :
    (∀ p ∈ cornerRectangle x y,
      (1/4:ℝ) ≤ partialU (cornerRectangle x y) r p ∧ partialU (cornerRectangle x y) r p ≤ 1 ∧
      (1/4:ℝ) ≤ partialV (cornerRectangle x y) r p ∧ partialV (cornerRectangle x y) r p ≤ 1) ∧
    (∀ p ∈ cornerRectangle x y, (p.1+p.2)/4 ≤ r p) := by
  have hU := bnc0903_corner_variation hx hy hB hUreg hUU hUV
  have hV := bnc0903_corner_variation hx hy hB hVreg hVU hVV
  have hbounds : ∀ p ∈ cornerRectangle x y,
      (1/4:ℝ) ≤ partialU (cornerRectangle x y) r p ∧ partialU (cornerRectangle x y) r p ≤ 1 ∧
      (1/4:ℝ) ≤ partialV (cornerRectangle x y) r p ∧ partialV (cornerRectangle x y) r p ≤ 1 := by
    intro p hp
    have hbp : B*(p.1+p.2) ≤ 1/4 :=
      (mul_le_mul_of_nonneg_left (add_le_add hp.1.2 hp.2.2) hB).trans hsmall
    have hu := hU p hp
    have hv := hV p hp
    rw [hU0] at hu
    rw [hV0] at hv
    have hu' := abs_le.mp (hu.trans hbp)
    have hv' := abs_le.mp (hv.trans hbp)
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  refine ⟨hbounds,?_⟩
  intro p hp
  have h := bnc0903_radius_lower hx hy hr hr0
    (fun p hp => (hbounds p hp).1) (fun p hp => (hbounds p hp).2.2.1) p hp
  linarith

end CriticalCollapse.B03265
