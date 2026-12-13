module

public import CriticalCollapse.Proofs.Bnc255.Root

@[expose] public section
namespace CriticalCollapse.Gcc258
open Set Loc4 Loc4b GtCt14 SmallSet2.Unique Bnc238 Bnc255

/-- Graph node BNC09-01S(c): the free arcsine
average's third coordinate derivatives cost at most the datum C³ norm. -/
theorem bnc0901S_centreA_pd3 {t₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀+δ))) {p : ℝ × ℝ} (hp : p ∈ deltaJ t₀ δ)
    (a b c : Bool) :
    |pd (deltaJ t₀ δ) a (pd (deltaJ t₀ δ) b (pd (deltaJ t₀ δ) c (centreA F))) p| ≤
      fC3Norm t₀ δ F := by
  have he : Flat.flatWordDerivative (deltaJ t₀ δ) [c,b,a] (centreA F) =
      pd (deltaJ t₀ δ) a (pd (deltaJ t₀ δ) b (pd (deltaJ t₀ δ) c (centreA F))) := by
    cases a <;> cases b <;> cases c <;> rfl
  rw [← he]
  change |Flat.flatWordDerivative (Flat.flatTriangle t₀ δ) [c,b,a]
    (fun q => Flat.flatA F q.2 q.1) p| ≤ fC3Norm t₀ δ F
  rw [Flat.flACm3_word_formula hδ hF [c,b,a] (by simp) p hp]
  exact Flat.flACm3_weighted_average_bound
    (fun x hx => abs_iteratedDerivWithin_le_fC3Norm hδ hF (by simp) hx) _ p hp

/-- Graph node BNC09-01S(c): third derivatives of
the scalar correction are differences of the original and free derivatives. -/
theorem bnc0901S_pd3_sub {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D) (hg : ContDiffOn ℝ 3 g D)
    (a b c : Bool) :
    EqOn (pd D a (pd D b (pd D c (fun p => f p-g p))))
      (fun p => pd D a (pd D b (pd D c f)) p-pd D a (pd D b (pd D c g)) p) D := by
  intro p hp
  rw [pd_congr a (pd2_sub hu b c (hf.of_le (by norm_num)) (hg.of_le (by norm_num))) hp]
  exact pd_sub hu a
    ((contDiffOn_pd hu b (contDiffOn_pd hu c hf)).differentiableOn one_ne_zero)
    ((contDiffOn_pd hu b (contDiffOn_pd hu c hg)).differentiableOn one_ne_zero) hp

/-- Graph node BNC09-01S(b,c): commute one
time derivative through one arbitrary coordinate derivative. -/
theorem bnc0901S_time_pd {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    (hcl : D ⊆ closure (interior D)) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D)
    (a : Bool) : EqOn (partialV D (pd D a f)) (pd D a (partialV D f)) D := by
  cases a
  · exact fun _ _ => rfl
  · exact fun _ hp => Calc.partialV_partialU_comm hu hcl hf hp

/-- Graph node BNC09-01S(c): second derivatives
distribute over the sum in the differentiated radius equation. -/
theorem bnc0901S_pd2_add {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g D)
    (a b : Bool) : EqOn (pd D a (pd D b (fun p => f p+g p)))
      (fun p => pd D a (pd D b f) p+pd D a (pd D b g) p) D := by
  intro p hp
  rw [pd_congr a (pd_add hu (hf.differentiableOn two_ne_zero) (hg.differentiableOn two_ne_zero) b) hp]
  exact pd_add hu ((contDiffOn_pd hu b hf).differentiableOn one_ne_zero)
    ((contDiffOn_pd hu b hg).differentiableOn one_ne_zero) a hp

/-- Graph node BNC09-01S(b,c): all third
derivatives containing a time derivative equal the chosen time-last order. -/
theorem bnc0901S_time_pd2 {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    (hcl : D ⊆ closure (interior D)) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D)
    (a b : Bool) :
    EqOn (partialV D (pd D a (pd D b f))) (pd D a (pd D b (partialV D f))) D := by
  intro p hp
  rw [bnc0901S_time_pd hu hcl (contDiffOn_pd hu b hf) a hp]
  exact pd_congr a (bnc0901S_time_pd hu hcl (hf.of_le (by norm_num)) b) hp

/-- Graph node BNC09-01S(b,c): the radius's
fourth derivatives containing time equal the chosen time-last order. -/
theorem bnc0901S_time_pd3 {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    (hcl : D ⊆ closure (interior D)) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 4 f D)
    (a b c : Bool) :
    EqOn (partialV D (pd D a (pd D b (pd D c f))))
      (pd D a (pd D b (pd D c (partialV D f)))) D := by
  intro p hp
  rw [bnc0901S_time_pd hu hcl (contDiffOn_pd hu b (contDiffOn_pd hu c hf)) a hp]
  exact pd_congr a (bnc0901S_time_pd2 hu hcl (hf.of_le (by norm_num)) b c) hp

/-- Graph node BNC09-01S(b): a bounded
within-triangle time derivative gives the horizontal Lipschitz bound,
including all one-sided endpoints and a degenerate apex slice. -/
theorem bnc0901S_horizontal {t₀ δ ρ t s K : ℝ} (_hδ : 0 < δ)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (deltaJ t₀ δ))
    (ht : (ρ,t) ∈ deltaJ t₀ δ) (hs : (ρ,s) ∈ deltaJ t₀ δ)
    (hK : ∀ p ∈ deltaJ t₀ δ, |partialV (deltaJ t₀ δ) f p| ≤ K) :
    |f (ρ,s)-f (ρ,t)| ≤ K*|s-t| := by
  have hm : MapsTo (fun x : ℝ => (ρ,x)) (uIcc t s) (deltaJ t₀ δ) := by
    intro x hx
    have hi := uIcc_subset_Icc ht.2.2 hs.2.2 hx
    exact ⟨ht.1,ht.2.1,hi⟩
  have hd : ∀ x ∈ uIcc t s, HasDerivWithinAt (fun x => f (ρ,x))
      (partialV (deltaJ t₀ δ) f (ρ,x)) (uIcc t s) x := by
    intro x hx
    exact (hf.differentiableOn one_ne_zero _ (hm hx)).hasFDerivWithinAt.comp_hasDerivWithinAt x
      (((hasDerivAt_const x ρ).prodMk (hasDerivAt_id x)).hasDerivWithinAt) hm
  have H := (convex_uIcc t s).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun x hx => by simpa only [Real.norm_eq_abs] using hK _ (hm hx)) left_mem_uIcc right_mem_uIcc
  simpa only [Real.norm_eq_abs] using H

/-- Graph node BNC09-01S(a): subtracting the flat
radius rho leaves every third derivative unchanged. -/
theorem bnc0901S_radiusCorrection {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D) (a b c : Bool) :
    EqOn (pd D a (pd D b (pd D c (fun p => f p-p.1))))
      (pd D a (pd D b (pd D c f))) D := by
  have he1 : EqOn (pd D c (fun p : ℝ × ℝ => p.1)) (fun _ => if c then (1:ℝ) else 0) D := by
    cases c
    · exact fun p hp => partialV_fst hu hp
    · exact fun p hp => partialU_fst hu hp
  have he2 : EqOn (pd D b (pd D c (fun p : ℝ × ℝ => p.1))) (fun _ => (0:ℝ)) D := by
    intro p hp
    rw [pd_congr b he1 hp]
    cases b <;> simp [pd,partialU,partialV]
  intro p hp
  have he3 : pd D a (pd D b (pd D c Prod.fst)) p = 0 := by
    change pd D a (pd D b (pd D c (fun p : ℝ × ℝ => p.1))) p = 0
    rw [pd_congr a he2 hp]
    cases a <;> simp [pd,partialU,partialV]
  rw [bnc0901S_pd3_sub hu hf contDiffOn_fst a b c hp]
  change pd D a (pd D b (pd D c f)) p-pd D a (pd D b (pd D c Prod.fst)) p = _
  rw [he3,sub_zero]

end CriticalCollapse.Gcc258
