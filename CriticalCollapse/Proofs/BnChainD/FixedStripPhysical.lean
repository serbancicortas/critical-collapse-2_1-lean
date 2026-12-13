module

public import CriticalCollapse.Proofs.BnChainD.JetDomainTransfer
public import CriticalCollapse.Proofs.BnChainC.NearCentre
public import CriticalCollapse.Proofs.BnChainA.JetAlgebra
public import CriticalCollapse.Proofs.LocPos.Positivity

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology BnChainC Bnc181 GGGou2 GtCt14 CentreExt

private theorem fixedLeft_geometry {a c d δ : ℝ}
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

private theorem uniformJetLimit_eventually_eq {D : Set (ℝ × ℝ)} {k : ℕ}
    {fn gn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hl : UniformJetLimit k D fn f) (he : ∀ᶠ n in atTop, fn n = gn n) :
    UniformJetLimit k D gn f := by
  induction k generalizing fn gn f with
  | zero =>
    change TendstoUniformlyOn gn f atTop D
    exact (show TendstoUniformlyOn fn f atTop D from hl).congr
      (he.mono fun _ hn p _ => congrFun hn p)
  | succ k ih =>
    exact ⟨hl.1.congr (he.mono fun _ hn p _ => congrFun hn p),
      ih hl.2.1 (he.mono fun _ hn => congrArg (partialU D) hn),
      ih hl.2.2 (he.mono fun _ hn => congrArg (partialV D) hn)⟩

/-- Graph node BNC09-06. Unshifted ambient
jet convergence on the far-left strip gives intrinsic C² convergence
of the physical lapse, radius and scalar on that same closed strip.
The argument permits only eventual containment in the moving polygons. -/
theorem bnc0906_fixed_strip_physical_c2
    {Λ a c d δ X : ℝ} {cn Xn : ℕ → ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} {Ωn rn φn : ℕ → ℝ × ℝ → ℝ}
    (hd : 0 < d) (ha : a < c-d/2) (hδ : 0 < δ) (hX : c < X)
    (hc : Tendsto cn atTop (𝓝 c)) (hXn : Tendsto Xn atTop (𝓝 X))
    (href : IsDoubleNullSolution 3 Λ (bnc04Domain a c X) Ω r φ)
    (hsol : ∀ n, IsDoubleNullSolution 3 Λ (bnc04Domain a (cn n) (Xn n)) (Ωn n) (rn n) (φn n)) :
    let L := leftStrip a c δ ∩ {p | p.1 ≤ c-d/2}
    let D := bnc04Domain a c X
    let Dn := fun n => bnc04Domain a (cn n) (Xn n)
    (∀ w : List Bool, w.length ≤ 2 → TendstoUniformlyOn
      (fun n => wordPartial (Dn n) w (fun p => Real.log (Ωn n p)))
      (wordPartial D w (fun p => Real.log (Ω p))) atTop L) →
    (∀ w : List Bool, w.length ≤ 2 → TendstoUniformlyOn
      (fun n => wordPartial (Dn n) w (rn n)) (wordPartial D w r) atTop L) →
    (∀ w : List Bool, w.length ≤ 2 → TendstoUniformlyOn
      (fun n => wordPartial (Dn n) w (φn n)) (wordPartial D w φ) atTop L) →
    UniformJetLimit 2 L Ωn Ω ∧ UniformJetLimit 2 L rn r ∧ UniformJetLimit 2 L φn φ := by
  intro L D Dn hω hr hφ
  obtain ⟨hLc,hLu⟩ := fixedLeft_geometry hd ha hδ
  have hLD : L ⊆ D :=
    fun p hp => ⟨hp.1.1.1, hp.1.1.2.1.trans hp.1.1.2.2, hp.1.1.2.1, hp.1.1.2.2.trans hX.le⟩
  have hLn : ∀ᶠ n in atTop, L ⊆ Dn n := by
    filter_upwards [hc.eventually (lt_mem_nhds (show c-d/2 < c by linarith)),
      hXn.eventually (lt_mem_nhds hX)] with n hcn htop p hp
    exact ⟨hp.1.1.1, hp.2.trans hcn.le, hp.1.1.2.1, hp.1.1.2.2.trans htop.le⟩
  have transfer {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
      (hn : ∀ n, ContDiffOn ℝ 2 (fn n) (Dn n)) (hf : ContDiffOn ℝ 2 f D)
      (hl : ∀ w : List Bool, w.length ≤ 2 → TendstoUniformlyOn
        (fun n => wordPartial (Dn n) w (fn n)) (wordPartial D w f) atTop L) :
      UniformJetLimit 2 L fn f := by
    apply bnc0906_uniformJetLimit_iff_words.mpr
    intro w hw
    have hkw : (w.length : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hw
    refine ((hl w hw).congr (hLn.mono fun n hsub p hp => ?_)).congr_right (fun p hp => ?_)
    · exact (GtCore148.gt22_words_subset hsub hLu (hsol n).2.1 w ((hn n).of_le hkw) hp).symm
    · exact (GtCore148.gt22_words_subset hLD hLu href.2.1 w (hf.of_le hkw) hp).symm
  have hreg (n : ℕ) : ContDiffOn ℝ 2 (fun p => Real.log (Ωn n p)) (Dn n) :=
    ((hsol n).2.2.1.of_le (by norm_num)).log
      (fun p hp => ((hsol n).2.2.2.2.2.1 p hp).ne')
  have hrefreg : ContDiffOn ℝ 2 (fun p => Real.log (Ω p)) D :=
    (href.2.2.1.of_le (by norm_num)).log (fun p hp => (href.2.2.2.2.2.1 p hp).ne')
  have hωL := transfer hreg hrefreg hω
  classical
  let regular := fun n => L ⊆ Dn n
  let adjusted := fun n p => if regular n then Ωn n p else Ω p
  have hsame : ∀ᶠ n in atTop, adjusted n = Ωn n :=
    hLn.mono fun n hn => funext fun p => ite_eq_left (show regular n from hn)
  have hadj (n : ℕ) : ContDiffOn ℝ 2 (fun p => Real.log (adjusted n p)) L := by
    by_cases hn : regular n
    · simpa only [adjusted,ite_eq_left hn] using (hreg n).mono hn
    · simpa only [adjusted,ite_eq_right hn] using hrefreg.mono hLD
  have hadjpos (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ L) : 0 < adjusted n p := by
    by_cases hn : regular n
    · simpa only [adjusted,ite_eq_left hn] using (hsol n).2.2.2.2.2.1 p (hn hp)
    · simpa only [adjusted,ite_eq_right hn] using href.2.2.2.2.2.1 p (hLD hp)
  have hlog := uniformJetLimit_eventually_eq hωL
    (hsame.mono fun _ hn => congrArg (fun F p => Real.log (F p)) hn.symm)
  have hexp := BnChainA.bnc09RpLoc_jet_exp hLc hLu hadj (hrefreg.mono hLD) hlog
  have hPhysical := BnChainA.bnc09RpLoc_jet_congr hexp
    (fun n p hp => Real.exp_log (hadjpos n p hp))
    (fun p hp => Real.exp_log (href.2.2.2.2.2.1 p (hLD hp)))
  exact ⟨uniformJetLimit_eventually_eq hPhysical hsame,
    transfer (fun n => (hsol n).2.2.2.1.of_le (by norm_num))
      (href.2.2.2.1.of_le (by norm_num)) hr,
    transfer (fun n => (hsol n).2.2.2.2.1.of_le (by norm_num))
      (href.2.2.2.2.1.of_le (by norm_num)) hφ⟩

end CriticalCollapse.BnChainD
