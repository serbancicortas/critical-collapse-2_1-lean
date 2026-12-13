module

public import CriticalCollapse.Proofs.BnChainD.FixedStripPhysical
public import CriticalCollapse.Proofs.BnChainD.FiniteJets
public import CriticalCollapse.Proofs.BnChainD.TranslatedConvergence
public import CriticalCollapse.Proofs.BnChainD.PositiveJetComposition
public import CriticalCollapse.Proofs.BnChainD.RadiusConstraintConvergence
public import CriticalCollapse.Proofs.BnChainD.PolygonExhaustion
public import CriticalCollapse.Proofs.GtMisc.Translation

@[expose] public section
namespace CriticalCollapse.FrontierW80
open Set Filter Topology BnChainC BnChainD Bnc181 CentreExt GGGou2 GtCt14 DoubleNull

/-- Graph node BNC09-06. The translated left window
has unique derivatives, including at the corner and its closed edges. -/
theorem leftWindow_uniqueDiff {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) :
    UniqueDiffOn ℝ {p : ℝ × ℝ | p.2 ≤ 0 ∧ 0 ≤ p.1+p.2 ∧ p.1+p.2 ≤ δ ∧ p.1 ≤ d} := by
  let S : Set (ℝ × ℝ) := {p | p.2 ≤ 0 ∧ 0 ≤ p.1+p.2 ∧ p.1+p.2 ≤ δ ∧ p.1 ≤ d}
  have hS : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨hx1,hx2,hx3,hx4⟩
    rcases hy with ⟨hy1,hy2,hy3,hy4⟩
    change a*x.2+b*y.2 ≤ 0 ∧ 0 ≤ a*x.1+b*y.1+(a*x.2+b*y.2) ∧
      a*x.1+b*y.1+(a*x.2+b*y.2) ≤ δ ∧ a*x.1+b*y.1 ≤ d
    refine ⟨?_,?_,?_,?_⟩
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hx1,mul_nonpos_of_nonneg_of_nonpos hb hy1]
    · nlinarith [mul_nonneg ha hx2,mul_nonneg hb hy2]
    · nlinarith [mul_le_mul_of_nonneg_left hx3 ha,mul_le_mul_of_nonneg_left hy3 hb,congrArg (δ*·) hab]
    · nlinarith [mul_le_mul_of_nonneg_left hx4 ha,mul_le_mul_of_nonneg_left hy4 hb,congrArg (d*·) hab]
  let t := min d δ / 4
  have ht : 0 < t := div_pos (lt_min hd hδ) (by norm_num)
  have htd : 4*t ≤ d := by dsimp [t]; linarith [min_le_left d δ]
  have htδ : 4*t ≤ δ := by dsimp [t]; linarith [min_le_right d δ]
  apply uniqueDiffOn_convex hS
  refine ⟨(2*t,-t),mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨t/4,by positivity,?_⟩)⟩
  intro x hx
  have hdist : max |x.1-2*t| |x.2-(-t)| < t/4 := by
    simpa only [Metric.mem_ball,Prod.dist_eq,Real.dist_eq] using hx
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hdist
  exact ⟨by linarith [(abs_lt.mp h2).2],
    by linarith [(abs_lt.mp h1).1,(abs_lt.mp h2).1],
    by linarith [(abs_lt.mp h1).2,(abs_lt.mp h2).2],
    by linarith [(abs_lt.mp h1).2]⟩

/-- Graph node BNC09-06. The fixed left substrip
is compact and has unique derivatives at every point. -/
theorem fixedLeft_geometry {a c d δ : ℝ}
    (hd : 0 < d) (ha : a < c-d/2) (hδ : 0 < δ) :
    let L := leftStrip a c δ ∩ {p | p.1 ≤ c-d/2}
    IsCompact L ∧ UniqueDiffOn ℝ L := by
  intro L
  have hΔ : IsLinearMap ℝ (fun p : ℝ × ℝ => p.2-p.1) :=
    ((LinearMap.snd ℝ ℝ ℝ) - (LinearMap.fst ℝ ℝ ℝ)).isLinear
  have h₁ : IsLinearMap ℝ (Prod.fst : ℝ × ℝ → ℝ) :=
    (LinearMap.fst ℝ ℝ ℝ).isLinear
  refine ⟨?_, uniqueDiffOn_convex
    (((convex_centreTriangle a c).inter (convex_halfSpace_le hΔ δ)).inter
      (convex_halfSpace_le h₁ (c-d/2))) ?_⟩
  · refine ((LocPos.isCompact_centreTriangle a c).inter_right ?_).inter_right ?_
    · exact isClosed_le (continuous_snd.sub continuous_fst) continuous_const
    · exact isClosed_le continuous_fst continuous_const
  · let t := min (c-d/2-a) δ / 4
    have ht : 0 < t := div_pos (lt_min (by linarith) hδ) (by norm_num)
    have hta : 4*t ≤ c-d/2-a := by dsimp [t]; linarith [min_le_left (c-d/2-a) δ]
    have htδ : 4*t ≤ δ := by dsimp [t]; linarith [min_le_right (c-d/2-a) δ]
    refine ⟨(a+t,a+2*t),mem_interior_iff_mem_nhds.mpr
      (Metric.mem_nhds_iff.mpr ⟨t/4,by positivity,?_⟩)⟩
    intro p hp
    have hdist : max |p.1-(a+t)| |p.2-(a+2*t)| < t/4 := by
      simpa only [Metric.mem_ball,Prod.dist_eq,Real.dist_eq] using hp
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hdist
    obtain ⟨h₁l,h₁r⟩ := abs_lt.mp h₁
    obtain ⟨h₂l,h₂r⟩ := abs_lt.mp h₂
    change ((a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ c) ∧ p.2-p.1 ≤ δ) ∧ p.1 ≤ c-d/2
    exact ⟨⟨⟨by linarith,by linarith,by linarith⟩,by linarith⟩,by linarith⟩

/-- Graph node BNC09-06. Uniform Lipschitz bounds
on moving domains extend convergence from a dense set to arbitrarily
close pairs of points in the two closed domains. -/
theorem closedJet_pairs {E F : Type*} [MetricSpace E] [PseudoMetricSpace F]
    {D A : Set E} {Dk : ℕ → Set E} {g : E → F} {gk : ℕ → E → F}
    (hD : IsCompact D) (hA : A ⊆ D) (hDense : D ⊆ closure A)
    {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ x ∈ D, ∀ y ∈ D, dist (g x) (g y) ≤ C*dist x y)
    (hLk : ∀ k x, x ∈ Dk k → ∀ y ∈ Dk k, dist (gk k x) (gk k y) ≤ C*dist x y)
    (hmem : ∀ x ∈ A, ∀ᶠ k in atTop, x ∈ Dk k)
    (hlim : ∀ x ∈ A, Tendsto (fun k => gk k x) atTop (𝓝 (g x))) :
    ∀ ρ > 0, ∃ δ > 0, ∀ᶠ k in atTop, ∀ x ∈ D, ∀ y ∈ Dk k,
      dist x y < δ → dist (g x) (gk k y) < ρ := by
  intro ρ hρ
  let δ := ρ/(8*(C+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsmall : 3*C*δ ≤ ρ/2 := by
    dsimp [δ]
    have hn : 0 < 8*(C+1) := by positivity
    rw [← mul_div_assoc,div_le_iff₀ hn]
    nlinarith
  have hCover : D ⊆ ⋃ x : A, Metric.ball (x:E) δ := by
    intro x hx
    obtain ⟨q,hq,hxq⟩ := Metric.mem_closure_iff.mp (hDense hx) δ hδ
    exact mem_iUnion.mpr ⟨⟨q,hq⟩,by simpa [Metric.mem_ball,dist_comm] using hxq⟩
  obtain ⟨t,ht⟩ := hD.elim_finite_subcover (fun x : A => Metric.ball (x:E) δ)
    (fun _ => Metric.isOpen_ball) hCover
  have hevent : ∀ᶠ k in atTop, ∀ q ∈ t, (q:E) ∈ Dk k ∧
      dist (g (q:E)) (gk k q) < ρ/2 := by
    apply t.eventually_all.mpr
    intro q _
    exact (hmem q q.2).and
      ((Metric.tendsto_nhds.mp (hlim q q.2) (ρ/2) (half_pos hρ)).mono
        fun _ h => by simpa [dist_comm] using h)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hevent] with k hk x hx y hy hxy
  obtain ⟨q,hqt,hxq⟩ := mem_iUnion₂.mp (ht hx)
  have hxq' : dist x (q:E) < δ := hxq
  have hqy : dist (q:E) y ≤ 2*δ := by
    linarith [dist_triangle (q:E) x y,dist_comm (q:E) x]
  calc
    _ ≤ dist (g x) (g q) + (dist (g q) (gk k q) + dist (gk k q) (gk k y)) :=
      (dist_triangle (g x) (g q) (gk k y)).trans
        (add_le_add_right (dist_triangle (g q) (gk k q) (gk k y)) (dist (g x) (g q)))
    _ < C*δ + (ρ/2 + C*(2*δ)) :=
      add_lt_add_of_le_of_lt ((hL x hx q (hA q.2)).trans
        (mul_le_mul_of_nonneg_left hxq'.le hC))
        (add_lt_add_of_lt_of_le (hk q hqt).2 ((hLk k q (hk q hqt).1 y hy).trans
          (mul_le_mul_of_nonneg_left hqy hC)))
    _ ≤ ρ := by linarith [hsmall]

/-- Graph node BNC09-06. Eventual regularity
and positivity on the fixed strip allow the logarithmic lapse to be
compared on that strip when the moving domain crosses it. -/
theorem eventuallyLogJets {D : Set (ℝ × ℝ)} (hc : IsCompact D)
    (hu : UniqueDiffOn ℝ D) {k : ℕ}
    {Ωn : ℕ → ℝ × ℝ → ℝ} {Ω : ℝ × ℝ → ℝ}
    (hΩ : ContDiffOn ℝ k Ω D) (hpos : ∀ p ∈ D, 0 < Ω p)
    (hΩn : ∀ᶠ n in atTop, ContDiffOn ℝ k (Ωn n) D ∧ ∀ p ∈ D, 0 < Ωn n p)
    (hlim : UniformJetLimit k D Ωn Ω) :
    UniformJetLimit k D (fun n p => Real.log (Ωn n p)) (fun p => Real.log (Ω p)) := by
  classical
  let good n := ContDiffOn ℝ k (Ωn n) D ∧ ∀ p ∈ D, 0 < Ωn n p
  let f n := if good n then Ωn n else Ω
  have hEq : ∀ᶠ n in atTop, f n = Ωn n :=
    hΩn.mono (fun _ hn => ite_eq_left hn)
  have hf (n : ℕ) : ContDiffOn ℝ k (f n) D ∧ ∀ p ∈ D, 0 < f n p := by
    by_cases h : good n
    · rw [show f n = Ωn n from ite_eq_left h]
      exact h
    · rw [show f n = Ω from ite_eq_right h]
      exact ⟨hΩ,hpos⟩
  have same {F G : ℕ → ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ}
      (h : UniformJetLimit k D F g) (he : ∀ᶠ n in atTop, F n = G n) :
      UniformJetLimit k D G g := by
    apply bnc0906_uniformJetLimit_iff_words.mpr
    intro w hw
    exact (bnc0906_uniformJetLimit_iff_words.mp h w hw).congr
      (he.mono fun n hn p _ => by rw [hn])
  exact same (bnc0907_log_lapse_jet_limit hc hu (fun n => (hf n).1) hΩ
    (fun n => (hf n).2) hpos (same hlim (hEq.mono fun _ h => h.symm)))
    (hEq.mono fun _ h => by rw [h])

/-- Graph node BNC09-06. A simultaneous positive
translation in both null coordinates preserves the field equations. -/
theorem shiftedSolution {k : ℕ} {Λ s d η : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution k Λ (bnc04Domain (s-d) s (s+η)) Ω r φ) :
    IsDoubleNullSolution k Λ (bnc04Domain (-d) 0 η)
      (Ω ∘ GtMisc.shiftPoint s) (r ∘ GtMisc.shiftPoint s) (φ ∘ GtMisc.shiftPoint s) := by
  have him : bnc04Domain (s-d) s (s+η) =
      (GtMisc.shiftPoint s) '' bnc04Domain (-d) 0 η := by
    ext p
    constructor
    · intro hp
      have hp' : s-d ≤ p.1 ∧ p.1 ≤ s ∧ p.1 ≤ p.2 ∧ p.2 ≤ s+η := hp
      refine ⟨(p.1-s,p.2-s),⟨by linarith [hp'.1],by linarith [hp'.2.1],
        by linarith [hp'.2.2.1],by linarith [hp'.2.2.2]⟩,?_⟩
      ext <;> dsimp [GtMisc.shiftPoint] <;> ring
    · rintro ⟨q,hq,rfl⟩
      have hq' : -d ≤ q.1 ∧ q.1 ≤ 0 ∧ q.1 ≤ q.2 ∧ q.2 ≤ η := hq
      exact ⟨by dsimp [GtMisc.shiftPoint]; linarith [hq'.1],
        by dsimp [GtMisc.shiftPoint]; linarith [hq'.2.1],
        by dsimp [GtMisc.shiftPoint]; linarith [hq'.2.2.1],
        by dsimp [GtMisc.shiftPoint]; linarith [hq'.2.2.2]⟩
  let R : IsNullReparam (k+1) (fun x => s+x) (fun x => x-s)
      (fun x => s+x) (fun x => x-s) univ univ univ univ
      (bnc04Domain (-d) 0 η) (bnc04Domain (s-d) s (s+η)) :=
    ⟨GtMisc.gt19_translation_diffeo _ s,GtMisc.gt19_translation_diffeo _ s,
      fun _ _ => ⟨mem_univ _,mem_univ _⟩,him⟩
  have hder (x : ℝ) : derivWithin (fun x => s+x) univ x = 1 := by simp
  exact (isDoubleNullSolution_reparam_iff R (fun _ _ => rfl) (fun _ _ => rfl)
    (fun p _ => by rw [hder,hder]; simp [GtMisc.shiftPoint])).mp h

/-- Graph node BNC09-06. A simultaneous positive
translation preserves all ordered within-domain coordinate derivatives. -/
theorem shiftedWords {S D : Set (ℝ × ℝ)} {s : ℝ}
    (hS : UniqueDiffOn ℝ S) (hD : UniqueDiffOn ℝ D)
    (hm : MapsTo (GtMisc.shiftPoint s) S D) (w : List Bool)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ w.length f D) :
    EqOn (wordPartial S w (f ∘ GtMisc.shiftPoint s))
      (fun p => wordPartial D w f (GtMisc.shiftPoint s p)) S := by
  induction w with
  | nil => intro p _; rfl
  | cons b w ih =>
    have cf : ContDiffOn ℝ w.length f D := hf.of_le (by
      norm_cast; simp only [List.length_cons]; omega)
    have cw : ContDiffOn ℝ 1 (wordPartial D w f) D :=
      Gt10Ck.contDiffOn_wordPartial hD w 1 (by
        simpa only [List.length_cons,Nat.add_comm 1] using hf)
    have ht (p : ℝ × ℝ) :
        HasFDerivAt (GtMisc.shiftPoint s) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p := by
      change HasFDerivAt (fun q : ℝ × ℝ => (s+q.1,s+q.2)) _ p
      have hf := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_add s
      have hg := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_add s
      convert hf.prodMk hg using 1
      ext <;> rfl
    intro p hp
    have hd : fderivWithin ℝ (wordPartial D w f ∘ GtMisc.shiftPoint s) S p =
      fderivWithin ℝ (wordPartial D w f) D (GtMisc.shiftPoint s p) := by
      rw [(((cw.differentiableOn one_ne_zero _ (hm hp)).hasFDerivWithinAt).comp p
        (ht p).hasFDerivWithinAt hm).fderivWithin (hS p hp)]
      simp
    cases b
    · change partialV S (wordPartial S w (f ∘ GtMisc.shiftPoint s)) p = _
      rw [Calc.partialV_congr (ih cf) hp]
      exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) hd
    · change partialU S (wordPartial S w (f ∘ GtMisc.shiftPoint s)) p = _
      rw [Calc.partialU_congr (ih cf) hp]
      exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1,0)) hd

/-- Graph node BNC09-06. Every derivative word
through order two is a coordinate of the finite two-jet. -/
theorem secondWord_coordinate (w : List Bool) (hw : w.length ≤ 2) :
    ∃ i : Fin 7, ∀ D f p, wordPartial D w f p = bnc05Jet D f p i := by
  rcases w with _ | ⟨b,w⟩
  · exact ⟨0,fun _ _ _ => rfl⟩
  rcases w with _ | ⟨b',w⟩
  · cases b
    · exact ⟨2,fun _ _ _ => rfl⟩
    · exact ⟨1,fun _ _ _ => rfl⟩
  rcases w with _ | ⟨b'',w⟩
  · cases b <;> cases b'
    · exact ⟨6,fun _ _ _ => rfl⟩
    · exact ⟨4,fun _ _ _ => rfl⟩
    · exact ⟨5,fun _ _ _ => rfl⟩
    · exact ⟨3,fun _ _ _ => rfl⟩
  · simp at hw

end CriticalCollapse.FrontierW80
