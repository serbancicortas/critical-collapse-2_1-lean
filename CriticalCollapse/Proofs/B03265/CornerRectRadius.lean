module

public import CriticalCollapse.Proofs.B03265.CornerRectGeometry

@[expose] public section
namespace CriticalCollapse.B03265
open Set AxcK3Verified

/-- Graph node BNC09-03, inverse rectangle chart:
every source-rectangle point has a unit-quadrant preimage. -/
theorem bnc0903_rectChart_inverse {c x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {p : ℝ × ℝ} (hp : p ∈ cornerNullRectangle c x y) :
    let z : ℝ × ℝ := ((c-p.1)/x,(p.2-c)/y)
    z ∈ quadrant 1 ∧ rectangularCornerChart c x y z=p := by
  dsimp only
  constructor
  · refine ⟨⟨div_nonneg (by linarith [hp.1.2]) hx.le,?_⟩,
      ⟨div_nonneg (by linarith [hp.2.1]) hy.le,?_⟩⟩
    · apply (div_le_iff₀ hx).2
      linarith [hp.1.1]
    · apply (div_le_iff₀ hy).2
      linarith [hp.2.2]
  · apply Prod.ext <;> dsimp [rectangularCornerChart] <;> field_simp [hx.ne',hy.ne'] <;> ring

/-- Graph node BNC09-03, actual rectangular radius bounds: the corrected radius carrier gives the precise
slope and radial comparisons and the ordered edge radii for every aspect ratio. -/
theorem bnc0903_rectangle_radius_bounds {c x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 1 r (cornerNullRectangle c x y))
    (R : Radius 1 (y/2) (x/2) (27/1000))
    (hR : R.r=r ∘ rectangularCornerChart c x y) :
    ∀ p ∈ cornerNullRectangle c x y,
      ((973/2000:ℝ) ≤ -partialU (cornerNullRectangle c x y) r p ∧
        -partialU (cornerNullRectangle c x y) r p ≤ (1027/2000:ℝ)) ∧
      ((973/2000:ℝ) ≤ partialV (cornerNullRectangle c x y) r p ∧
        partialV (cornerNullRectangle c x y) r p ≤ (1027/2000:ℝ)) ∧
      ((973/2000:ℝ)*(p.2-p.1) ≤ r p ∧ r p ≤ (1027/2000:ℝ)*(p.2-p.1)) ∧
      (0 ≤ r (p.1,c) ∧ r (p.1,c) ≤ r p) ∧
      (0 ≤ r (c,p.2) ∧ r (c,p.2) ≤ r p) := by
  intro p hp
  let z : ℝ × ℝ := ((c-p.1)/x,(p.2-c)/y)
  obtain ⟨hz,he⟩ := bnc0903_rectChart_inverse hx hy hp
  have hxz : x*z.1=c-p.1 := by dsimp [z]; field_simp
  have hyz : y*z.2=p.2-c := by dsimp [z]; field_simp
  have hmap := bnc0903_rectChart_maps (c := c) hx hy
  have hd := bnc0903_rectChart_partials hmap hz (hr.differentiableOn (by norm_num) _ (hmap hz))
  have hA := R.bound_A z hz
  have hB := R.bound_B z hz
  rw [hR] at hA hB
  dsimp only [radiusA] at hA
  dsimp only [radiusB] at hB
  rw [hd.2,he] at hA
  rw [hd.1,he] at hB
  have hrad := R.linear_bounds hz.1 hz.2
  have hi : (x/2)*z.1+(y/2)*z.2=(p.2-p.1)/2 := by nlinarith [hxz,hyz]
  rw [hi,hR,Function.comp_apply,he] at hrad
  have heH : rectangularCornerChart c x y (z.1,0)=(p.1,c) := by
    apply Prod.ext <;> dsimp [rectangularCornerChart] <;> nlinarith [hxz]
  have heV : rectangularCornerChart c x y (0,z.2)=(c,p.2) := by
    apply Prod.ext <;> dsimp [rectangularCornerChart] <;> nlinarith [hyz]
  have hedge := R.edge_le hz.1 hz.2
  have h0 : (0:ℝ) ∈ Icc 0 1 := by norm_num
  have heH0 := R.nonneg (z := (z.1,0)) ⟨hz.1,h0⟩
  have heV0 := R.nonneg (z := (0,z.2)) ⟨h0,hz.2⟩
  rw [hR,Function.comp_apply,Function.comp_apply,Function.comp_apply,he,heH,heV] at hedge
  rw [hR,Function.comp_apply,heH] at heH0
  rw [hR,Function.comp_apply,heV] at heV0
  refine ⟨⟨by nlinarith [hB.1],by nlinarith [hB.2]⟩,
    ⟨by nlinarith [hA.1],by nlinarith [hA.2]⟩,
    ⟨by nlinarith [hrad.1],by nlinarith [hrad.2]⟩,
    ⟨heH0,hedge.2⟩,⟨heV0,hedge.1⟩⟩

/-- Graph node BNC09-03, geometric root clauses on rectangles
: the actual radius has the required quarter lower
bound and is positive off the corner. -/
theorem bnc0903_rectangle_radius_positive {c x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 1 r (cornerNullRectangle c x y))
    (R : Radius 1 (y/2) (x/2) (27/1000))
    (hR : R.r=r ∘ rectangularCornerChart c x y) :
    ∀ p ∈ cornerNullRectangle c x y, (p.2-p.1)/4 ≤ r p ∧ (p ≠ (c,c) → 0 < r p) := by
  intro p hp
  have hh := (bnc0903_rectangle_radius_bounds hx hy hr R hR p hp).2.2.1.1
  have hgap : 0 ≤ p.2-p.1 := by linarith [hp.1.2,hp.2.1]
  refine ⟨by nlinarith,?_⟩
  intro hne
  have hpos : 0 < p.2-p.1 := by
    by_contra hn
    have he : p.1=c ∧ p.2=c := by constructor <;> linarith [hp.1.2,hp.2.1]
    exact hne (Prod.ext he.1 he.2)
  nlinarith

end CriticalCollapse.B03265
