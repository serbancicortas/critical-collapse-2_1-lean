module

public import CriticalCollapse.Proofs.Upg277.MetricHolderBounds
public import CriticalCollapse.Proofs.CentreExt.RhoTCoordinates

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt ZClass

/-- Graph node C3-UPG(iv), actual scheduled triangle metric caps
: on a closed triangle inside [0,a]^2, both
the rho cap and Euclidean diameter are bounded by 2a+1, using only
the fixed original triangle size. -/
theorem c3Upg_triangle_metric_bounds {u b a : ℝ} (hu : 0 ≤ u) (hba : b ≤ a) (ha : 0 ≤ a) :
    (∀ q ∈ rhoTDomain (centreTriangle u b), 0 ≤ q.1 ∧ q.1 ≤ 2*a+1) ∧
    (∀ x ∈ rhoTDomain (centreTriangle u b), ∀ y ∈ rhoTDomain (centreTriangle u b),
      zDist x y ≤ 2*a+1) := by
  have bounds (q : ℝ × ℝ) (hq : q ∈ rhoTDomain (centreTriangle u b)) :
      0 ≤ q.1 ∧ q.1 ≤ a/2 ∧ 0 ≤ q.2 ∧ q.2 ≤ a := by
    change u ≤ q.2-q.1 ∧ q.2-q.1 ≤ q.2+q.1 ∧ q.2+q.1 ≤ b at hq
    exact ⟨by linarith only [hq.2.1],by linarith only [hq.1,hq.2.2,hu,hba],
      by linarith only [hq.1,hq.2.1,hu],by linarith only [hq.2.1,hq.2.2,hba]⟩
  refine ⟨fun q hq => ⟨(bounds q hq).1,by have hh := (bounds q hq).2.1; linarith only [hh,ha]⟩,?_⟩
  intro x hx y hy
  have hxb := bounds x hx
  have hyb := bounds y hy
  have hr : |x.1-y.1| ≤ a := abs_le.mpr
    ⟨by linarith only [hxb.1,hxb.2.1,hyb.1,hyb.2.1,ha],by linarith only [hxb.1,hxb.2.1,hyb.1,hyb.2.1,ha]⟩
  have ht : |x.2-y.2| ≤ a := abs_le.mpr
    ⟨by linarith only [hxb.2.2.1,hxb.2.2.2,hyb.2.2.1,hyb.2.2.2],by linarith only [hxb.2.2.1,hxb.2.2.2,hyb.2.2.1,hyb.2.2.2]⟩
  have hr2 := (sq_le_sq₀ (abs_nonneg _) ha).mpr hr
  have ht2 := (sq_le_sq₀ (abs_nonneg _) ha).mpr ht
  dsimp [zDist]
  exact Real.sqrt_le_iff.mpr ⟨by linarith only [ha],by nlinarith only [hr2,ht2,sq_abs (x.1-y.1),sq_abs (x.2-y.2),sq_nonneg a,ha]⟩

end CriticalCollapse.Upg277
