module

public import CriticalCollapse.Proofs.GtMisc.GeometryBounds

@[expose] public section
namespace CriticalCollapse.GtMisc
open Set DoubleNull MeasureTheory

/-- Graph node GT-22#first-order-bounds:
a source dominated by K times a continuous nonnegative weight has the matching
characteristic integral bound; no continuity of a running supremum is assumed. -/
theorem gt22_integral_weighted {a b K : ℝ} {f w : ℝ → ℝ} (hab : a ≤ b)
    (hw : ContinuousOn w (Icc a b))
    (hb : ∀ t ∈ Icc a b, |f t| ≤ K*w t) :
    |∫ t in a..b, f t| ≤ K*∫ t in a..b, w t := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := f) (g := fun t => K*w t) hab
    (Filter.Eventually.of_forall (fun t ht => by
      simpa only [Real.norm_eq_abs] using hb t ⟨ht.1.le,ht.2⟩))
    ((continuousOn_const.mul hw).intervalIntegrable_of_Icc hab)
  simpa only [Real.norm_eq_abs,intervalIntegral.integral_const_mul] using hi

/-- Graph node GT-22#first-order-bounds:
the scalar wave equation and geometric first-jet bound give exactly the
bounded transport coefficients C/(2r₀), using within-development derivatives. -/
theorem gt22_scalarMixed_bound {k : ℕ} {Λ rIn r₀ C : ℝ} {φd : ℝ → ℝ}
    {D S : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) (hsub : S ⊆ D)
    (hr₀ : 0 < r₀) (_hC : 0 ≤ C) (hr : ∀ p ∈ S, r₀ ≤ r p)
    (hdu : ∀ p ∈ S, |partialU D r p| ≤ C)
    (hdv : ∀ p ∈ S, |partialV D r p| ≤ C) :
    ∀ p ∈ S, |partialU D (partialV D φ) p| ≤
      (C/(2*r₀))*(|partialU D φ p| + |partialV D φ p|) := by
  intro p hp
  have hsol := hdev.2.2.2.2.2.1
  have he := (hsol.2.2.2.2.2.2 p (hsub hp)).1
  have hrp : 0 < r p := hr₀.trans_le (hr p hp)
  have hnum : (2*r p) * |partialU D (partialV D φ) p| ≤
      C*(|partialU D φ p| + |partialV D φ p|) := by
    calc _ = |2*r p*partialU D (partialV D φ) p| := by
          rw [abs_mul,abs_mul,abs_of_pos hrp]; norm_num
      _ = |-(partialU D r p*partialV D φ p)-partialV D r p*partialU D φ p| := congrArg abs he
      _ ≤ |partialU D r p| * |partialV D φ p| + |partialV D r p| * |partialU D φ p| := by
          simpa only [abs_mul,abs_neg] using abs_sub (-(partialU D r p*partialV D φ p))
            (partialV D r p*partialU D φ p)
      _ ≤ C * |partialV D φ p| + C * |partialU D φ p| :=
        add_le_add (mul_le_mul_of_nonneg_right (hdu p hp) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (hdv p hp) (abs_nonneg _))
      _ = _ := by ring
  have hnum₀ : (2*r₀) * |partialU D (partialV D φ) p| ≤
      C*(|partialU D φ p| + |partialV D φ p|) :=
    (mul_le_mul_of_nonneg_right (by linarith [hr p hp]) (abs_nonneg _)).trans hnum
  have hh := (le_div_iff₀ (show 0 < 2*r₀ by positivity)).2
    (show |partialU D (partialV D φ) p| * (2*r₀) ≤
      C*(|partialU D φ p| + |partialV D φ p|) by nlinarith only [hnum₀])
  convert hh using 1
  ring

/-- Graph node GT-22#first-order-bounds:
two-dimensional characteristic Gronwall gives the first scalar derivatives
on any past subset. The comparison uses w= |P| + |Q| itself, which is continuous. -/
theorem gt22_scalarGradient_of_mixedBound {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ A K : ℝ}
    {φd : ℝ → ℝ} {D S : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ)
    (H : RectanglePast D S u₁ u₂ v₁ v₂) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hPU : ∀ q ∈ dataEdges u₁ u₂ v₁ v₂, |partialU D φ q| ≤ A)
    (hPV : ∀ q ∈ dataEdges u₁ u₂ v₁ v₂, |partialV D φ q| ≤ A)
    (hF : ∀ q ∈ S, |partialU D (partialV D φ) q| ≤
      K*(|partialU D φ q| + |partialV D φ q|)) :
    ∀ p ∈ S, |partialU D φ p| + |partialV D φ p| ≤
      4*A*Real.exp (4*K*((u₂-u₁)+(v₂-v₁))) := by
  have hs := hdev.2.2.2.2.2.1
  have hφ2 : ContDiffOn ℝ 2 φ D := hs.2.2.2.2.1.of_le (by exact_mod_cast hs.1)
  have hφU : ContDiffOn ℝ 1 (partialU D φ) D := contDiffOn_partialU hφ2 hs.2.1
  have hφV : ContDiffOn ℝ 1 (partialV D φ) D := contDiffOn_partialV hφ2 hs.2.1
  let w := fun q => |partialU D φ q| + |partialV D φ q|
  have hw : ContinuousOn w D := hφU.continuousOn.abs.add hφV.continuousOn.abs
  have hP : ∀ q ∈ S, |partialU D φ q| ≤ A+K*∫ t in v₁..q.2, w (q.1,t) := by
    intro q hq
    have hqR := (H.subset hq).1
    have hseg := gt22_segmentV H hq
    have hsegD : ∀ t ∈ Icc v₁ q.2, (q.1,t) ∈ D := fun t ht => (H.subset (hseg t ht)).2
    have hftc := Energy2.integral_partialV_segment (a := v₁) (b := q.2) (u := q.1) hs.2.1 hφU
      (by simpa only [uIcc_of_le hqR.2.1] using hsegD)
    have hfc : ContinuousOn (fun t => w (q.1,t)) (Icc v₁ q.2) :=
      hw.comp (continuous_const.prodMk continuous_id).continuousOn hsegD
    have hi := gt22_integral_weighted hqR.2.1 hfc (f := fun t => partialV D (partialU D φ) (q.1,t))
      (fun t ht => by
        have hq' := hseg t ht
        rw [← partialU_partialV_comm hφ2 hs.2.1 (H.subset hq').2
          (mem_closure_interior_of_isDevelopment hdev (H.subset hq').2)]
        exact hF _ hq')
    rw [hftc] at hi
    have he : |partialU D φ q| ≤ |partialU D φ (q.1,v₁)| + 
        |partialU D φ q-partialU D φ (q.1,v₁)| := by
      simpa only [add_sub_cancel] using abs_add_le (partialU D φ (q.1,v₁))
        (partialU D φ q-partialU D φ (q.1,v₁))
    exact he.trans (add_le_add (hPU _ (Or.inr ⟨hqR.1,rfl⟩)) hi)
  have hQ : ∀ q ∈ S, |partialV D φ q| ≤ A+K*∫ t in u₁..q.1, w (t,q.2) := by
    intro q hq
    have hqR := (H.subset hq).1
    have hseg := gt22_segmentU H hq
    have hsegD : ∀ t ∈ Icc u₁ q.1, (t,q.2) ∈ D := fun t ht => (H.subset (hseg t ht)).2
    have hftc := Energy2.integral_partialU_segment (a := u₁) (b := q.1) (V := q.2) hs.2.1 hφV
      (by simpa only [uIcc_of_le hqR.1.1] using hsegD)
    have hfc : ContinuousOn (fun t => w (t,q.2)) (Icc u₁ q.1) :=
      hw.comp (continuous_id.prodMk continuous_const).continuousOn hsegD
    have hi := gt22_integral_weighted hqR.1.1 hfc (fun t ht => hF _ (hseg t ht))
    rw [hftc] at hi
    have he : |partialV D φ q| ≤ |partialV D φ (u₁,q.2)| + 
        |partialV D φ q-partialV D φ (u₁,q.2)| := by
      simpa only [add_sub_cancel] using abs_add_le (partialV D φ (u₁,q.2))
        (partialV D φ q-partialV D φ (u₁,q.2))
    exact he.trans (add_le_add (hPV _ (Or.inl ⟨rfl,hqR.2⟩)) hi)
  intro p hp
  have hpR := (H.subset hp).1
  let Q := Icc u₁ p.1 ×ˢ Icc v₁ p.2
  have hQS : Q ⊆ S := by
    intro q hq
    exact H.past p hp q ⟨⟨hq.1.1,hq.1.2.trans hpR.1.2⟩,⟨hq.2.1,hq.2.2.trans hpR.2.2⟩⟩ hq.1.2 hq.2.2
  have hbd : ∀ q ∈ Q, w q ≤ 2*A+K*(∫ t in v₁..q.2, w (q.1,t))+K*∫ t in u₁..q.1, w (t,q.2) := by
    intro q hq
    have hp' := hP q (hQS hq)
    have hq' := hQ q (hQS hq)
    dsimp only [w] at hp' hq' ⊢
    linarith
  have hh := Ext.gronwall2D_rect_Icc (show 0 ≤ 2*A by positivity) hK
    (hw.mono (fun q hq => (H.subset (hQS hq)).2))
    (fun q _ => show 0 ≤ w q by dsimp [w]; positivity) hbd p
    (show p ∈ Q from ⟨⟨hpR.1.1,le_rfl⟩,hpR.2.1,le_rfl⟩)
  have hexp : Real.exp (4*K*(p.1-u₁+(p.2-v₁))) ≤ Real.exp (4*K*((u₂-u₁)+(v₂-v₁))) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hpR.1.2,hpR.2.2]) (by positivity))
  calc w p ≤ 2*(2*A)*Real.exp (4*K*(p.1-u₁+(p.2-v₁))) := hh
    _ ≤ 2*(2*A)*Real.exp (4*K*((u₂-u₁)+(v₂-v₁))) := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by ring

/-- Graph node GT-22#first-order-bounds:
the first scalar derivatives are bounded on S under exactly the node's
positive radius lower bound. Geometric and data-edge estimates are all derived. -/
theorem gt22_scalarGradientBounds {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ r₀ : ℝ}
    {φd : ℝ → ℝ} {D S : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    (H : RectanglePast D S u₁ u₂ v₁ v₂) (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂)
    (hr₀ : 0 < r₀) (hr : ∀ p ∈ S, r₀ ≤ r p) :
    ∃ C > 0, ∀ p ∈ S, |partialU D φ p|+|partialV D φ p| ≤ C := by
  obtain ⟨G,hG,hgeom⟩ := gt22_geometryBounds hdev hΛ H hu hv
  have hs := hdev.2.2.2.2.2.1
  have hφ2 : ContDiffOn ℝ 2 φ D := hs.2.2.2.2.1.of_le (by exact_mod_cast hs.1)
  obtain ⟨A₁,hA₁,hb₁⟩ := gt22_edgeBound H (contDiffOn_partialU (n := 1) hφ2 hs.2.1).continuousOn
  obtain ⟨A₂,hA₂,hb₂⟩ := gt22_edgeBound H (contDiffOn_partialV (n := 1) hφ2 hs.2.1).continuousOn
  let A := A₁+A₂
  have hA : 0 < A := by dsimp [A]; positivity
  let K := G/(2*r₀)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hF := gt22_scalarMixed_bound hdev (fun p hp => (H.subset hp).2) hr₀ hG.le hr
    (fun p hp => (hgeom p hp).2.1) (fun p hp => (hgeom p hp).2.2.1)
  refine ⟨4*A*Real.exp (4*K*((u₂-u₁)+(v₂-v₁))),by positivity,?_⟩
  exact gt22_scalarGradient_of_mixedBound hdev H hA.le hK
    (fun q hq => (hb₁ q hq).trans (by dsimp [A]; linarith))
    (fun q hq => (hb₂ q hq).trans (by dsimp [A]; linarith)) hF

end CriticalCollapse.GtMisc
