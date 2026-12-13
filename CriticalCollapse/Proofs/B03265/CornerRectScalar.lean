module

public import CriticalCollapse.Proofs.B03265.CornerRectGeometry

@[expose] public section
namespace CriticalCollapse.B03265
open Set AxcK3Verified AxcGeo2

/-- Graph node BNC09-03, actual order-one bound on rectangles
(graph NOTE): both actual scalar derivatives
are bounded uniformly in the aspect ratio, using the corrected 0.684
loop and exact anisotropic slope weights. -/
theorem bnc0903_actual_rectangle_first_bounds {Λ c x y B : ℝ}
    (hΛ : Λ < 0) (hx : 0 < x) (hy : 0 < y) {Ω2 r φ : ℝ × ℝ → ℝ}
    (hX : IsDoubleNullSolution 2 Λ (cornerNullRectangle c x y) Ω2 r φ)
    (hr0 : r (c,c)=0)
    (hU0 : partialU (cornerNullRectangle c x y) r (c,c)=-(1/2:ℝ))
    (hV0 : partialV (cornerNullRectangle c x y) r (c,c)=(1/2:ℝ))
    (R : Radius 1 (y/2) (x/2) (27/1000))
    (hR : R.r=r ∘ rectangularCornerChart c x y) (hB : 0 ≤ B)
    (hpedge : ∀ u ∈ Icc (c-x) c, |partialU (cornerNullRectangle c x y) φ (u,c)| ≤ B)
    (hqedge : ∀ v ∈ Icc c (c+y), |partialV (cornerNullRectangle c x y) φ (c,v)| ≤ B) :
    ∀ p ∈ cornerNullRectangle c x y,
      |partialU (cornerNullRectangle c x y) φ p| ≤ 7*B ∧
      |partialV (cornerNullRectangle c x y) φ p| ≤ 9*B := by
  have hmap := bnc0903_rectChart_maps (c := c) hx hy
  have hpull (z : ℝ × ℝ) (hz : z ∈ quadrant 1) :=
    bnc0903_rectChart_partials hmap hz
      (hX.2.2.2.2.1.differentiableOn (by norm_num) _ (hmap hz))
  have hrpos : ∀ z ∈ quadrant 1, z ≠ (0,0) → 0 < r (rectangularCornerChart c x y z) := by
    intro z hz hne
    change 0 < (r ∘ rectangularCornerChart c x y) z
    rw [← hR]
    exact R.pos hz hne
  obtain ⟨Y,hrY,hωY,hφY⟩ := bnc0903_rectangular_c1Class hΛ hx hy hX hmap hr0
    (by rw [hV0]; norm_num) (by rw [hU0]; norm_num) hrpos
  have hIF := (gtAxcIfForm Y).1
  have hrows := bnc0903_transport_operator_rows hIF
  have hrYR : Y.r=R.r := hrY.trans hR.symm
  rw [hrYR,hφY] at hrows
  have hpfield := hIF.p_field
  rw [hφY] at hpfield
  have hqcont := Y.continuous_q
  rw [hφY] at hqcont
  have hPedge : ∀ s ∈ Icc (0:ℝ) 1,
      |scalarP 1 (φ ∘ rectangularCornerChart c x y) (s,0)| ≤ (x/2)*(2*B) := by
    intro s hs
    have hz : (s,0) ∈ quadrant 1 := ⟨hs,by norm_num⟩
    dsimp only [scalarP]
    rw [(hpull _ hz).1]
    simp only [neg_mul,neg_neg,abs_mul,abs_of_pos hx]
    have hh := mul_le_mul_of_nonneg_left (hpedge (c-x*s) (hmap hz).1) hx.le
    simpa only [rectangularCornerChart,mul_zero,add_zero] using (show
      x*|partialU (cornerNullRectangle c x y) φ (c-x*s,c)| ≤ (x/2)*(2*B) by nlinarith [hh])
  have hQedge : ∀ t ∈ Icc (0:ℝ) 1,
      |scalarQ 1 (φ ∘ rectangularCornerChart c x y) (0,t)| ≤ (y/2)*(2*B) := by
    intro t ht
    have hz : (0,t) ∈ quadrant 1 := ⟨by norm_num,ht⟩
    dsimp only [scalarQ]
    rw [(hpull _ hz).2,abs_mul,abs_of_pos hy]
    have hh := mul_le_mul_of_nonneg_left (hqedge (c+y*t) (hmap hz).2) hy.le
    simpa only [rectangularCornerChart,mul_zero,sub_zero] using (show
      y*|partialV (cornerNullRectangle c x y) φ (c,c+y*t)| ≤ (y/2)*(2*B) by nlinarith [hh])
  have hb := (bnc0903_weighted_scalar_bound R hpfield hqcont (by positivity : 0 ≤ 2*B)
    hPedge hQedge hrows).2
  intro p hp
  let z : ℝ × ℝ := ((c-p.1)/x,(p.2-c)/y)
  have hz : z ∈ quadrant 1 := by
    refine ⟨⟨div_nonneg (by linarith [hp.1.2]) hx.le,?_⟩,
      ⟨div_nonneg (by linarith [hp.2.1]) hy.le,?_⟩⟩
    · apply (div_le_iff₀ hx).2
      linarith [hp.1.1]
    · apply (div_le_iff₀ hy).2
      linarith [hp.2.2]
  have he : rectangularCornerChart c x y z=p := by
    apply Prod.ext <;> dsimp [rectangularCornerChart,z] <;> field_simp [hx.ne',hy.ne'] <;> ring
  have h := hb z hz
  dsimp only [scalarP,scalarQ] at h
  rw [(hpull z hz).1,(hpull z hz).2,he] at h
  simp only [neg_mul,neg_neg,abs_mul,abs_of_pos hx,abs_of_pos hy] at h
  constructor <;> nlinarith [h.1,h.2]

end CriticalCollapse.B03265
