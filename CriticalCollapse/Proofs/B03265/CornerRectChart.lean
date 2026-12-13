module

public import CriticalCollapse.Proofs.B03265.CornerTransportPDE

@[expose] public section
namespace CriticalCollapse.B03265
open Set AxcK3Verified DoubleNull AxcGeo2

/-- The anisotropic corner chart from the unit quadrant to the source
rectangle of widths x,y,. -/
def rectangularCornerChart (c x y : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (c-x*z.1,c+y*z.2)

/-- Graph node BNC09-03, rectangle chart calculus:
the anisotropic chart is classically smooth. -/
theorem bnc0903_rectChart_contDiff (c x y : ℝ) (n : ℕ) :
    ContDiff ℝ n (rectangularCornerChart c x y) := by
  unfold rectangularCornerChart
  fun_prop

/-- Graph node BNC09-03, rectangle chart calculus:
the chart derivative records each side length separately. -/
theorem bnc0903_rectChart_hasFDeriv (c x y : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (rectangularCornerChart c x y)
      ((-(x • ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        (y • ContinuousLinearMap.snd ℝ ℝ ℝ)) z := by
  exact (((hasFDerivAt_fst (p := z)).const_mul x).const_sub c).prodMk
    (((hasFDerivAt_snd (p := z)).const_mul y).const_add c)

/-- Graph node BNC09-03, rectangular within-domain chain rule
: first scalar and radius jets retain their x,y weights. -/
theorem bnc0903_rectChart_partials {c x y : ℝ} {D : Set (ℝ × ℝ)}
    (hmap : MapsTo (rectangularCornerChart c x y) (quadrant 1) D)
    {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hz : z ∈ quadrant 1)
    (hf : DifferentiableWithinAt ℝ f D (rectangularCornerChart c x y z)) :
    partialU (quadrant 1) (f ∘ rectangularCornerChart c x y) z =
      -x*partialU D f (rectangularCornerChart c x y z) ∧
    partialV (quadrant 1) (f ∘ rectangularCornerChart c x y) z =
      y*partialV D f (rectangularCornerChart c x y z) := by
  have hd := hf.hasFDerivWithinAt.comp z
    (bnc0903_rectChart_hasFDeriv c x y z).hasFDerivWithinAt hmap
  have he := hd.fderivWithin (Bnc181.uniqueDiffOn_quadrant (by norm_num : (0:ℝ)<1) z hz)
  constructor
  · unfold partialU
    rw [he,ContinuousLinearMap.comp_apply]
    have hv : ((-(x • ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        (y • ContinuousLinearMap.snd ℝ ℝ ℝ)) (1,0) = (-x) • ((1:ℝ),(0:ℝ)) := by simp
    rw [hv,map_smul]
    rfl
  · unfold partialV
    rw [he,ContinuousLinearMap.comp_apply]
    have hv : ((-(x • ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        (y • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0,1) = y • ((0:ℝ),(1:ℝ)) := by simp
    rw [hv,map_smul]
    rfl

/-- Graph node BNC09-03, rectangular mixed-jet chain rule: the actual mixed derivative carries the product xy. -/
theorem bnc0903_rectChart_mixed {c x y : ℝ} {D : Set (ℝ × ℝ)}
    (hD : UniqueDiffOn ℝ D)
    (hmap : MapsTo (rectangularCornerChart c x y) (quadrant 1) D)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D)
    {z : ℝ × ℝ} (hz : z ∈ quadrant 1) :
    HasDerivWithinAt (fun t => partialV (quadrant 1)
      (f ∘ rectangularCornerChart c x y) (t,z.2))
      (-x*y*partialU D (partialV D f) (rectangularCornerChart c x y z))
      (Icc 0 1) z.1 := by
  have hg : ContDiffOn ℝ 1 (partialV D f) D := contDiffOn_partialV hf hD
  have hdg := hg.differentiableOn (by norm_num) _ (hmap hz)
  let γ : ℝ → ℝ × ℝ := fun t => (c-x*t,c+y*z.2)
  have hdγ : HasDerivAt γ ((-x:ℝ),(0:ℝ)) z.1 := by
    simpa only [mul_one] using (((hasDerivAt_id' z.1).const_mul x).const_sub c).prodMk
      (hasDerivAt_const z.1 (c+y*z.2))
  have hγmap : MapsTo γ (Icc 0 1) D := fun t ht => hmap (show (t,z.2) ∈ quadrant 1 from ⟨ht,hz.2⟩)
  have hcomp := hdg.hasFDerivWithinAt.comp_hasDerivWithinAt z.1 hdγ.hasDerivWithinAt hγmap
  have hv : fderivWithin ℝ (partialV D f) D (rectangularCornerChart c x y z) (-x,0) =
      -x*partialU D (partialV D f) (rectangularCornerChart c x y z) := by
    rw [show ((-x:ℝ),(0:ℝ))=(-x) • ((1:ℝ),(0:ℝ)) by simp,map_smul]
    rfl
  rw [hv] at hcomp
  have hm := hcomp.const_mul y
  have he : y*(-x*partialU D (partialV D f) (rectangularCornerChart c x y z)) =
      -x*y*partialU D (partialV D f) (rectangularCornerChart c x y z) := by ring
  rw [he] at hm
  apply hm.congr_of_mem _ hz.1
  intro t ht
  have htq : (t,z.2) ∈ quadrant 1 := ⟨ht,hz.2⟩
  exact (bnc0903_rectChart_partials hmap htq
    (hf.differentiableOn (by norm_num) _ (hmap htq))).2

/-- Graph node BNC09-03, actual rectangular C¹ transport carrier
: pull back a frozen
solution from its actual rectangle, retaining both side lengths.
The effective cosmological coefficient is Λxy. -/
theorem bnc0903_rectangular_c1Class {Λ c x y : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hΛ : Λ < 0) (hx : 0 < x) (hy : 0 < y)
    (hX : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hmap : MapsTo (rectangularCornerChart c x y) (quadrant 1) D)
    (hr0 : r (c,c)=0) (hA : 0 < partialV D r (c,c)) (hB : partialU D r (c,c)<0)
    (hrpos : ∀ z ∈ quadrant 1, z ≠ (0,0) → 0 < r (rectangularCornerChart c x y z)) :
    ∃ X : C1Class 1 (Λ*x*y), X.r=r ∘ rectangularCornerChart c x y ∧
      X.ω=(fun p => Real.log (Ω2 p)) ∘ rectangularCornerChart c x y ∧
      X.φ=φ ∘ rectangularCornerChart c x y := by
  obtain ⟨_,hD,hΩ,hr,hφ,hΩpos,heq⟩ := hX
  have hr2 : ContDiffOn ℝ 2 r D := hr.of_le (by norm_num)
  have hω2 : ContDiffOn ℝ 2 (fun p => Real.log (Ω2 p)) D :=
    hΩ.log (fun p hp => (hΩpos p hp).ne')
  have hreg {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D) :
      ContDiffOn ℝ 1 (f ∘ rectangularCornerChart c x y) (quadrant 1) :=
    (hf.of_le (by norm_num)).comp (bnc0903_rectChart_contDiff c x y 1).contDiffOn hmap
  have hparts {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D) (z : ℝ × ℝ) (hz : z ∈ quadrant 1) :=
    bnc0903_rectChart_partials hmap hz (hf.differentiableOn (by norm_num) _ (hmap hz))
  have h0 : (0,0) ∈ quadrant 1 := by norm_num [quadrant]
  have hΛxy : Λ*x*y < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hΛ hx) hy
  have habs : |Λ*x*y| = -Λ*x*y := by rw [abs_of_neg hΛxy]; ring
  refine ⟨C1Class.mk (r ∘ rectangularCornerChart c x y)
    ((fun p => Real.log (Ω2 p)) ∘ rectangularCornerChart c x y)
    (φ ∘ rectangularCornerChart c x y) (by norm_num) hΛxy
    (hreg hr2) (hreg hω2) (hreg hφ) ?_ ?_ ?_ hrpos ?_ ?_ ?_,rfl,rfl,rfl⟩
  · simpa [Function.comp_def,rectangularCornerChart] using hr0
  · dsimp only [radiusA]
    rw [(hparts hr2 _ h0).2]
    simpa only [rectangularCornerChart,mul_zero,sub_zero,add_zero] using mul_pos hy hA
  · dsimp only [radiusB]
    rw [(hparts hr2 _ h0).1]
    have hh : 0 < -x*partialU D r (c,c) := mul_pos_of_neg_of_neg (neg_neg_of_pos hx) hB
    simpa only [rectangularCornerChart,mul_zero,sub_zero,add_zero] using hh
  · intro z hz
    refine (bnc0903_rectChart_mixed hD hmap hr2 hz).congr_deriv ?_
    have he := (heq _ (hmap hz)).2.1
    simp only [radiusSource,Function.comp_apply,Real.exp_log (hΩpos _ (hmap hz)),habs]
    nlinarith
  · refine Or.inl (fun z hz => ?_)
    refine (bnc0903_rectChart_mixed hD hmap hω2 hz.1).congr_deriv ?_
    have he := (heq _ (hmap hz.1)).2.2.1
    simp only [omegaSource,scalarP,scalarQ,Function.comp_apply,
      Real.exp_log (hΩpos _ (hmap hz.1)),habs]
    rw [(hparts hφ _ hz.1).1,(hparts hφ _ hz.1).2]
    nlinarith
  · refine Or.inl (fun z hz => ?_)
    refine (bnc0903_rectChart_mixed hD hmap hφ hz.1).congr_deriv ?_
    have he := (heq _ (hmap hz.1)).1
    have hrz := hrpos z hz.1 hz.2
    simp only [scalarSource,scalarP,scalarQ,radiusA,radiusB,Function.comp_apply]
    rw [(hparts hr2 _ hz.1).1,(hparts hr2 _ hz.1).2,
      (hparts hφ _ hz.1).1,(hparts hφ _ hz.1).2]
    field_simp
    nlinarith

end CriticalCollapse.B03265
