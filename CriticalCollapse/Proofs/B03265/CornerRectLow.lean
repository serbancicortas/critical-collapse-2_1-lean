module

public import CriticalCollapse.Proofs.B03265.CornerRectScalar
public import CriticalCollapse.Proofs.B03265.CornerRectRadius
public import CriticalCollapse.Proofs.B03265.CornerGeometry

@[expose] public section
namespace CriticalCollapse.B03265
open Set

/-- Graph node BNC09-03, zeroth-order transport:
a coordinate gradient bound controls the field from its corner value
on every closed source rectangle. -/
theorem bnc0903_rectangle_value_bound {c x y B F H : ℝ}
    (hx : 0 < x) (hy : 0 < y) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (cornerNullRectangle c x y))
    (hF : 0 ≤ F) (hsize : x+y ≤ H) (hcorner : |f (c,c)| ≤ B)
    (hgrad : ∀ p ∈ cornerNullRectangle c x y,
      |partialU (cornerNullRectangle c x y) f p| ≤ F ∧
      |partialV (cornerNullRectangle c x y) f p| ≤ F) :
    ∀ p ∈ cornerNullRectangle c x y, |f p| ≤ B+F*H := by
  have hv := bnc0903_null_corner_variation (by linarith : c-x<c) (by linarith : c<c+y)
    hF (hf.differentiableOn (by norm_num)) (fun p hp => (hgrad p hp).1)
    (fun p hp => (hgrad p hp).2)
  intro p hp
  have hlen : (c-p.1)+(p.2-c) ≤ H := by linarith [hp.1.1,hp.2.2]
  have hvar := (hv p hp).trans (mul_le_mul_of_nonneg_left hlen hF)
  have ht := abs_sub_le (f p) (f (c,c)) 0
  simp only [sub_zero] at ht
  linarith

/-- Graph node BNC09-03, lapse bounds from the continuity bootstrap
: a small gradient-times-width gives
|log Ω²|≤B+1 and the required reciprocal exponential bounds on Ω². -/
theorem bnc0903_rectangle_lapse_bootstrap {Λ c x y B N : ℝ}
    (hx : 0 < x) (hy : 0 < y) {Ω2 r φ : ℝ × ℝ → ℝ}
    (hX : IsDoubleNullSolution 2 Λ (cornerNullRectangle c x y) Ω2 r φ)
    (hN : 0 ≤ N) (hsmall : N*(x+y) ≤ 1)
    (hcorner : |Real.log (Ω2 (c,c))| ≤ B)
    (hgrad : ∀ p ∈ cornerNullRectangle c x y,
      |partialU (cornerNullRectangle c x y) (fun q => Real.log (Ω2 q)) p| ≤ N ∧
      |partialV (cornerNullRectangle c x y) (fun q => Real.log (Ω2 q)) p| ≤ N) :
    ∀ p ∈ cornerNullRectangle c x y,
      |Real.log (Ω2 p)| ≤ B+1 ∧ (Real.exp (B+1))⁻¹ ≤ Ω2 p ∧ Ω2 p ≤ Real.exp (B+1) := by
  have hω : ContDiffOn ℝ 1 (fun q => Real.log (Ω2 q)) (cornerNullRectangle c x y) :=
    (hX.2.2.1.log (fun p hp => (hX.2.2.2.2.2.1 p hp).ne')).of_le (by norm_num)
  have hh := bnc0903_rectangle_value_bound hx hy hω hN (H := x+y) le_rfl hcorner hgrad
  intro p hp
  have hw : |Real.log (Ω2 p)| ≤ B+1 := by linarith [hh p hp]
  obtain ⟨hl,hu⟩ := bnc0903_lapse_bounds hw le_rfl
  rw [Real.exp_log (hX.2.2.2.2.2.1 p hp)] at hl hu
  exact ⟨hw,hl,hu⟩

end CriticalCollapse.B03265
