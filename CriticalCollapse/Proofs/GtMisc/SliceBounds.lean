module

public import CriticalCollapse.Proofs.GtMisc.Rectangle

@[expose] public section
namespace CriticalCollapse.GtMisc
open Set DoubleNull

/-- Graph node GT-22#first-order-bounds:
a uniformly bounded source has a characteristic integral bounded by length times sup. -/
theorem gt22_integral_abs_le {a b C : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hb : ∀ t ∈ Icc a b, |f t| ≤ C) : |∫ t in a..b, f t| ≤ (b-a)*C := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := C) (f := f)
    (fun t ht => by
      rw [uIoc_of_le hab] at ht
      simpa only [Real.norm_eq_abs] using hb t ⟨ht.1.le,ht.2⟩)
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab),mul_comm C] using hi

/-- Graph node GT-22#first-order-bounds:
a mixed derivative bound controls the incoming first derivative by its bottom
trace. Partial commutation holds within the actual development. -/
theorem gt22_partialU_bound {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ B : ℝ} {φd : ℝ → ℝ}
    {D S : Set (ℝ × ℝ)} {Ω2 r φ f : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ)
    (H : RectanglePast D S u₁ u₂ v₁ v₂) (hf : ContDiffOn ℝ 2 f D)
    (hB : 0 ≤ B) (hb : ∀ q ∈ S, |partialU D (partialV D f) q| ≤ B)
    {p : ℝ × ℝ} (hp : p ∈ S) :
    |partialU D f p| ≤ |partialU D f (p.1,v₁)|+(v₂-v₁)*B := by
  have hs := hdev.2.2.2.2.2.1
  have hu : ContDiffOn ℝ 1 (partialU D f) D := contDiffOn_partialU hf hs.2.1
  have hpR := (H.subset hp).1
  have hseg := gt22_segmentV H hp
  have hftc := Energy2.integral_partialV_segment (a := v₁) (b := p.2) (u := p.1) hs.2.1 hu
    (by intro t ht; rw [uIcc_of_le hpR.2.1] at ht; exact (H.subset (hseg t ht)).2)
  have hb' : ∀ t ∈ Icc v₁ p.2, |partialV D (partialU D f) (p.1,t)| ≤ B := by
    intro t ht
    have hq := hseg t ht
    rw [← partialU_partialV_comm hf hs.2.1 (H.subset hq).2
      (mem_closure_interior_of_isDevelopment hdev (H.subset hq).2)]
    exact hb _ hq
  have hi := gt22_integral_abs_le hpR.2.1 hb'
  rw [hftc] at hi
  have he : |partialU D f p| ≤ |partialU D f (p.1,v₁)|+
      |partialU D f p-partialU D f (p.1,v₁)| := by
    simpa only [add_sub_cancel] using abs_add_le (partialU D f (p.1,v₁))
      (partialU D f p-partialU D f (p.1,v₁))
  have hlen : (p.2-v₁)*B ≤ (v₂-v₁)*B :=
    mul_le_mul_of_nonneg_right (sub_le_sub_right hpR.2.2 v₁) hB
  linarith

/-- Graph node GT-22#first-order-bounds:
a mixed derivative bound controls the outgoing first derivative by its left trace. -/
theorem gt22_partialV_bound {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ B : ℝ} {φd : ℝ → ℝ}
    {D S : Set (ℝ × ℝ)} {Ω2 r φ f : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ)
    (H : RectanglePast D S u₁ u₂ v₁ v₂) (hf : ContDiffOn ℝ 2 f D)
    (hB : 0 ≤ B) (hb : ∀ q ∈ S, |partialU D (partialV D f) q| ≤ B)
    {p : ℝ × ℝ} (hp : p ∈ S) :
    |partialV D f p| ≤ |partialV D f (u₁,p.2)|+(u₂-u₁)*B := by
  have hs := hdev.2.2.2.2.2.1
  have hv : ContDiffOn ℝ 1 (partialV D f) D := contDiffOn_partialV hf hs.2.1
  have hpR := (H.subset hp).1
  have hseg := gt22_segmentU H hp
  have hftc := Energy2.integral_partialU_segment (a := u₁) (b := p.1) (V := p.2) hs.2.1 hv
    (by intro t ht; rw [uIcc_of_le hpR.1.1] at ht; exact (H.subset (hseg t ht)).2)
  have hi := gt22_integral_abs_le hpR.1.1 (fun t ht => hb _ (hseg t ht))
  rw [hftc] at hi
  have he : |partialV D f p| ≤ |partialV D f (u₁,p.2)|+
      |partialV D f p-partialV D f (u₁,p.2)| := by
    simpa only [add_sub_cancel] using abs_add_le (partialV D f (u₁,p.2))
      (partialV D f p-partialV D f (u₁,p.2))
  have hlen : (p.1-u₁)*B ≤ (u₂-u₁)*B :=
    mul_le_mul_of_nonneg_right (sub_le_sub_right hpR.1.2 u₁) hB
  linarith

/-- Graph node GT-22#first-order-bounds:
a first derivative bound controls a field by its left trace. -/
theorem gt22_value_bound {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ B : ℝ} {φd : ℝ → ℝ}
    {D S : Set (ℝ × ℝ)} {Ω2 r φ f : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ)
    (H : RectanglePast D S u₁ u₂ v₁ v₂) (hf : ContDiffOn ℝ 1 f D)
    (hB : 0 ≤ B) (hb : ∀ q ∈ S, |partialU D f q| ≤ B)
    {p : ℝ × ℝ} (hp : p ∈ S) : |f p| ≤ |f (u₁,p.2)|+(u₂-u₁)*B := by
  have hs := hdev.2.2.2.2.2.1
  have hpR := (H.subset hp).1
  have hseg := gt22_segmentU H hp
  have hftc := Energy2.integral_partialU_segment (a := u₁) (b := p.1) (V := p.2) hs.2.1 hf
    (by intro t ht; rw [uIcc_of_le hpR.1.1] at ht; exact (H.subset (hseg t ht)).2)
  have hi := gt22_integral_abs_le hpR.1.1 (fun t ht => hb _ (hseg t ht))
  rw [hftc] at hi
  have he : |f p| ≤ |f (u₁,p.2)|+|f p-f (u₁,p.2)| := by
    simpa only [add_sub_cancel] using abs_add_le (f (u₁,p.2)) (f p-f (u₁,p.2))
  have hlen : (p.1-u₁)*B ≤ (u₂-u₁)*B :=
    mul_le_mul_of_nonneg_right (sub_le_sub_right hpR.1.2 u₁) hB
  linarith

end CriticalCollapse.GtMisc
