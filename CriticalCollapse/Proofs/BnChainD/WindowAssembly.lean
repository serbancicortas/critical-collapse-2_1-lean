module

public import CriticalCollapse.Proofs.BnChainD.LeftStripStability
public import CriticalCollapse.Proofs.BnChainD.TranslatedConvergence
public import CriticalCollapse.Proofs.BnChainA.JetAlgebra
public import CriticalCollapse.Proofs.Bnc04d.ClosedJets

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology Elem Loc4 GtCt14 Gcc258 Bnc238 Bnc04b GGGou2

private theorem leftWindow_uniqueDiff {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) :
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

/-- Graph node BNC09-06. The fixed null
quadrant and the reflected quadrant give the same uniform jet limit
after reflecting the first coordinate. -/
theorem bnc0906_reflect_quadrant_limit {η : ℝ} (hη : 0 < η) {j : ℕ}
    {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hfn : ∀ k, ContDiffOn ℝ j (fn k) (bncQuadrant 0 η))
    (hf : ContDiffOn ℝ j f (bncQuadrant 0 η))
    (hq : UniformJetLimit j (bncQuadrant 0 η) fn f) :
    UniformJetLimit j (Icc 0 η ×ˢ Icc 0 η)
      (fun k => fn k ∘ bnc0906Translate 0) (f ∘ bnc0906Translate 0) := by
  have hD := (Bnc04d.bnc0904_closed_calculus 0 hη).1
  have hQ := (uniqueDiffOn_Icc hη).prod (uniqueDiffOn_Icc hη)
  have hm : MapsTo (bnc0906Translate 0) (Icc 0 η ×ˢ Icc 0 η) (bncQuadrant 0 η) := by
    rintro ⟨x,y⟩ ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩
    change (0-η ≤ 0-x ∧ 0-x ≤ 0) ∧ (0 ≤ 0+y ∧ 0+y ≤ 0+η)
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  apply (bnc0906_translated_jet_limit_iff hQ hD (fun _ => hD) hm (fun _ => hm) hfn hf).2
  intro w hw
  exact (((bnc0906_uniformJetLimit_iff_words.mp hq) w hw).comp
    (bnc0906Translate 0)).mono hm

/-- Graph node BNC09-06. Given the quadrant
limit from the second-jet upgrade, the actual retained BN-05 fields
converge on the entire translated window. The left limit is produced
by the paired-triangle estimate. Within-window jets include the seam,
and exponentiation recovers the physical lapse from its logarithm. -/
theorem bnc0906_translated_window_of_quadrant_of_inputs
    {q Λ a εa εb ε₂ εStar κ₁ ε₀ d δL η : ℝ} {P : ℝ → Prop} {εn : ℕ → ℝ}
    {X : ℝ → ℝ} {Dmax Dv cone initialXi initialV : ℝ → Set (ℝ × ℝ)}
    {Ω r φ Ωv rv φv Ωd rd φd : ℝ → ℝ × ℝ → ℝ}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (ha : |a| < 1)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 a) ε₂ εStar P))
    (hε₀ : ε₀ ∈ Icc εa εb) (hmem : ∀ k, εn k ∈ Icc εa εb)
    (hl : Tendsto εn atTop (𝓝 ε₀))
    (hδL : 0 < δL) (hη : 0 < η)
    (hw : δL ≤ bncLeftWidth q Λ a εa εb)
    (hηwidth : η ≤ uEps εb-a)
    (hd : 0 < d ∧ d < uEps εb-a)
    (hX : ∀ ε ∈ Icc εa εb, uEps ε+η ≤ X ε)
    (hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εStar,
      Bnc181.bnc04Domain a (uEps ε) (X ε) ⊆ Dmax ε ∧
      IsDoubleNullSolution 3 Λ (Bnc181.bnc04Domain a (uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ (Dv ε) (Ωv ε) (rv ε) (φv ε) ∧
      (∀ p ∈ cone ε, Ω ε p=Ωd ε p ∧ r ε p=rd ε p ∧ φ ε p=φd ε p) ∧
      (∀ p ∈ Bnc181.bnc04Domain a (uEps ε) (X ε) ∩ centerLine,
        r ε p=0 ∧ Ω ε p=1 ∧
        partialV (Bnc181.bnc04Domain a (uEps ε) (X ε)) (r ε) p=1/2 ∧
        hawkingMass Λ (Bnc181.bnc04Domain a (uEps ε) (X ε)) (Ω ε) (r ε) p=0 ∧
        φ ε p=(1-ε)*(-q*Real.log (-p.1))) ∧
      (∀ p ∈ Bnc181.bnc04Domain a (uEps ε) (X ε),
        0 < partialV (Bnc181.bnc04Domain a (uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ Bnc181.bnc04Domain a (uEps ε) (X ε), p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (Bnc181.bnc04Domain a (uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV (Dv ε) (rv ε) p))
    (hquadrant :
      let Q := bncQuadrant 0 η
      let shift := fun ε (p : ℝ × ℝ) => (p.1+uEps ε,p.2+uEps ε)
      UniformJetLimit 3 Q (fun k => r (εn k) ∘ shift (εn k)) (r ε₀ ∘ shift ε₀) ∧
      UniformJetLimit 2 Q
        (fun k p => Real.log (Ω (εn k) (shift (εn k) p)))
        (fun p => Real.log (Ω ε₀ (shift ε₀ p))) ∧
      UniformJetLimit 2 Q (fun k => φ (εn k) ∘ shift (εn k)) (φ ε₀ ∘ shift ε₀)) :
    let W := {p : ℝ × ℝ | p.2 ≤ 0 ∧ 0 ≤ p.1+p.2 ∧ p.1+p.2 ≤ min δL η ∧ p.1 ≤ d} ∪ (Icc 0 η ×ˢ Icc 0 η)
    let τ := fun ε => bnc0906Translate (uEps ε)
    UniformJetLimit 3 W (fun k => r (εn k) ∘ τ (εn k)) (r ε₀ ∘ τ ε₀) ∧
    UniformJetLimit 2 W (fun k => Ω (εn k) ∘ τ (εn k)) (Ω ε₀ ∘ τ ε₀) ∧
    UniformJetLimit 2 W (fun k => φ (εn k) ∘ τ (εn k)) (φ ε₀ ∘ τ ε₀) := by
  intro W τ
  let δ := min δL η
  let S := {p : ℝ × ℝ | p.2 ≤ 0 ∧ 0 ≤ p.1+p.2 ∧ p.1+p.2 ≤ δ ∧ p.1 ≤ d}
  let Q := Icc 0 η ×ˢ Icc 0 η
  let D := fun ε => Bnc181.bnc04Domain a (uEps ε) (X ε)
  let shift := fun ε (p : ℝ × ℝ) => (p.1+uEps ε,p.2+uEps ε)
  let ω := fun ε p => Real.log (Ω ε p)
  have hδ : 0 < δ := lt_min hδL hη
  have hS := leftWindow_uniqueDiff hd.1 hδ
  have hQ := (uniqueDiffOn_Icc hη).prod (uniqueDiffOn_Icc hη)
  have hW : UniqueDiffOn ℝ W := by
    intro p hp
    exact hp.elim (fun hp => (hS p hp).mono subset_union_left)
      (fun hp => (hQ p hp).mono subset_union_right)
  have hScompact : IsCompact S := by
    apply (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (0 : ℝ) d ×ˢ Icc (-d) 0)).of_isClosed_subset
    · exact (isClosed_le continuous_snd continuous_const).inter
        ((isClosed_le continuous_const (continuous_fst.add continuous_snd)).inter
          ((isClosed_le (continuous_fst.add continuous_snd) continuous_const).inter
            (isClosed_le continuous_fst continuous_const)))
    · rintro ⟨x,y⟩ ⟨hy,hxy,_,hx⟩
      exact ⟨⟨by linarith,hx⟩,⟨by linarith,hy⟩⟩
  have hWcompact : IsCompact W := hScompact.union (isCompact_Icc.prod isCompact_Icc)
  have hmap (ε : ℝ) (he : ε ∈ Icc εa εb) : MapsTo (τ ε) W (D ε) := by
    have hm := bn01_strictAntiOn.antitoneOn (hJ he).1
      ((hJ he).1.trans_le he.2) he.2
    rintro ⟨x,y⟩ (⟨hy,hxy,_,hx⟩ | ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩)
    · change a ≤ uEps ε-x ∧ uEps ε-x ≤ uEps ε ∧
        uEps ε-x ≤ uEps ε+y ∧ uEps ε+y ≤ X ε
      exact ⟨by linarith [hd.2],by linarith,by linarith,by linarith [hX ε he]⟩
    · change a ≤ uEps ε-x ∧ uEps ε-x ≤ uEps ε ∧
        uEps ε-x ≤ uEps ε+y ∧ uEps ε+y ≤ X ε
      exact ⟨by linarith,by linarith,by linarith,by linarith [hX ε he]⟩
  have hX₀ : ∀ ε ∈ Icc εa εb, uEps ε ≤ X ε :=
    fun ε he => (le_add_of_nonneg_right hη.le).trans (hX ε he)
  have hSol (ε : ℝ) (he : ε ∈ Icc εa εb) :
      IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε) := by
    obtain ⟨_,_,H⟩ := hBn05
    have hcut : bncFamilyCutoff (eps1 a) ε₂ εStar P ≤ εStar :=
      (min_le_left _ _).trans (min_le_right _ _)
    exact (H ε ⟨(hJ he).1,(hJ he).2.trans_le hcut⟩).2.1
  have hshift (ε : ℝ) (he : ε ∈ Icc εa εb) :
      MapsTo (shift ε) (bncQuadrant 0 η) (D ε) := by
    rintro ⟨u,v⟩ ⟨⟨hu,hu'⟩,⟨hv,hv'⟩⟩
    have hm := bn01_strictAntiOn.antitoneOn (hJ he).1
      ((hJ he).1.trans_le he.2) he.2
    change a ≤ u+uEps ε ∧ u+uEps ε ≤ uEps ε ∧
      u+uEps ε ≤ v+uEps ε ∧ v+uEps ε ≤ X ε
    exact ⟨by linarith,by linarith,by linarith,by linarith [hX ε he]⟩
  have hτ {j : ℕ} {F : ℝ → ℝ × ℝ → ℝ}
      (hF : ∀ ε ∈ Icc εa εb, ContDiffOn ℝ j (F ε) (D ε))
      (ε : ℝ) (he : ε ∈ Icc εa εb) : ContDiffOn ℝ j (F ε ∘ τ ε) W :=
    (hF ε he).comp (by
      change ContDiffOn ℝ _ (fun p : ℝ × ℝ => (uEps ε-p.1,uEps ε+p.2)) W
      fun_prop) (hmap ε he)
  have join {j : ℕ} {F : ℝ → ℝ × ℝ → ℝ}
      (hF : ∀ ε ∈ Icc εa εb, ContDiffOn ℝ j (F ε) (D ε))
      (hleft : UniformJetLimit j S (fun k => F (εn k) ∘ τ (εn k)) (F ε₀ ∘ τ ε₀))
      (hright : UniformJetLimit j (bncQuadrant 0 η)
        (fun k => F (εn k) ∘ shift (εn k)) (F ε₀ ∘ shift ε₀)) :
      UniformJetLimit j W (fun k => F (εn k) ∘ τ (εn k)) (F ε₀ ∘ τ ε₀) := by
    have cd (ε : ℝ) (he : ε ∈ Icc εa εb) :
        ContDiffOn ℝ j (F ε ∘ shift ε) (bncQuadrant 0 η) :=
      (hF ε he).comp (by dsimp [shift]; fun_prop) (hshift ε he)
    have hcomp (ε : ℝ) : (F ε ∘ shift ε) ∘ bnc0906Translate 0 = F ε ∘ τ ε := by
      funext p
      simp [shift,τ,bnc0906Translate,Function.comp_def,sub_eq_neg_add,add_comm]
    have href := bnc0906_reflect_quadrant_limit hη (fun k => cd _ (hmem k)) (cd _ hε₀) hright
    have hr : UniformJetLimit j Q (fun k => F (εn k) ∘ τ (εn k)) (F ε₀ ∘ τ ε₀) := by
      change UniformJetLimit j Q (fun k => (F (εn k) ∘ shift (εn k)) ∘ bnc0906Translate 0)
        ((F ε₀ ∘ shift ε₀) ∘ bnc0906Translate 0) at href
      simpa only [hcomp] using href
    exact bnc0906_uniformJetLimit_union hS hQ (fun k => hτ hF _ (hmem k))
      (hτ hF _ hε₀) hleft hr
  obtain ⟨_,_,_,hr,hlog,hφ⟩ := bnc0906_actual_translated_left_strip_of_bn05
    hq hΛ ha hJ hε₀ hmem hl hδ ((min_le_left _ _).trans hw) hd hX₀ hBn05
  have hω (ε : ℝ) (he : ε ∈ Icc εa εb) : ContDiffOn ℝ 2 (ω ε) (D ε) :=
    ((hSol ε he).2.2.1.of_le (by norm_num)).log
      (fun p hp => ((hSol ε he).2.2.2.2.2.1 p hp).ne')
  have ll := join hω (bnc0906_uniformJetLimit_iff_words.mpr hlog) hquadrant.2.1
  have lΩ := BnChainA.bnc09RpLoc_jet_exp hWcompact hW
    (fun k => hτ hω _ (hmem k)) (hτ hω _ hε₀) ll
  have eqΩ (ε : ℝ) (he : ε ∈ Icc εa εb) :
      EqOn (fun p => Real.exp ((ω ε ∘ τ ε) p)) (Ω ε ∘ τ ε) W :=
    fun p hp => Real.exp_log ((hSol ε he).2.2.2.2.2.1 _ (hmap ε he hp))
  exact ⟨join (fun ε he => (hSol ε he).2.2.2.1.of_le (by norm_num))
      (bnc0906_uniformJetLimit_iff_words.mpr hr) hquadrant.1,
    BnChainA.bnc09RpLoc_jet_congr lΩ (fun k => eqΩ _ (hmem k)) (eqΩ _ hε₀),
    join (fun ε he => (hSol ε he).2.2.2.2.1.of_le (by norm_num))
      (bnc0906_uniformJetLimit_iff_words.mpr hφ) hquadrant.2.2⟩

end CriticalCollapse.BnChainD
