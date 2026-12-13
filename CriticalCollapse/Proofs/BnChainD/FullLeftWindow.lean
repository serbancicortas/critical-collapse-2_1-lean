module

public import CriticalCollapse.Proofs.BnChainD.WindowAssembly
public import CriticalCollapse.Proofs.BnChainD.ClampedActual
public import CriticalCollapse.Proofs.BnChainD.QuadrantSeamLimit
public import CriticalCollapse.Proofs.BnChainD.FixedStripPhysical
public import CriticalCollapse.Proofs.Cext206.MixedGeometry
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology Elem Loc4 GtCt14 Gcc258 Bnc238 Bnc04b Bnc181 BnChainC GGGou2

/-- Graph node BNC09-06, window assembly.
When the left width fits inside the quadrant, convergence on the quadrant
handles the short segment crossing the moving seam. The fixed left strip
keeps its entire prescribed width for every permitted clearance.
The translated window may use a smaller quadrant, including the width
used to start the BNC09-07 transports. -/
theorem bnc0906_full_left_window_of_quadrant_of_inputs
    {q Λ a εa εb ε₂ εStar κ₁ ε₀ d δL η : ℝ} {P : ℝ → Prop} {εn : ℕ → ℝ}
    {X : ℝ → ℝ} {Dmax Dv cone initialXi initialV : ℝ → Set (ℝ × ℝ)}
    {Ω r φ Ωv rv φv Ωd rd φd : ℝ → ℝ × ℝ → ℝ}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (ha : |a| < 1)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 a) ε₂ εStar P))
    (hε₀ : ε₀ ∈ Icc εa εb) (hmem : ∀ k, εn k ∈ Icc εa εb)
    (hl : Tendsto εn atTop (𝓝 ε₀))
    (hδL : 0 < δL) (hη : 0 < η) (hfit : δL ≤ η)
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
    ∀ θ ∈ Ioc 0 η,
    let W := {p : ℝ × ℝ | p.2 ≤ 0 ∧ 0 ≤ p.1+p.2 ∧ p.1+p.2 ≤ min δL θ ∧ p.1 ≤ d} ∪ (Icc 0 θ ×ˢ Icc 0 θ)
    let τ := fun ε => bnc0906Translate (uEps ε)
    let L := leftStrip a (uEps ε₀) δL ∩ {p | p.1 ≤ uEps ε₀-d/2}
    UniformJetLimit 3 W (fun k => r (εn k) ∘ τ (εn k)) (r ε₀ ∘ τ ε₀) ∧
    UniformJetLimit 2 W (fun k => Ω (εn k) ∘ τ (εn k)) (Ω ε₀ ∘ τ ε₀) ∧
    UniformJetLimit 2 W (fun k => φ (εn k) ∘ τ (εn k)) (φ ε₀ ∘ τ ε₀) ∧
    UniformJetLimit 2 L (fun k => Ω (εn k)) (Ω ε₀) ∧
    UniformJetLimit 2 L (fun k => r (εn k)) (r ε₀) ∧
    UniformJetLimit 2 L (fun k => φ (εn k)) (φ ε₀) := by
  intro θ hθ W τ L
  have hX₀ (ε : ℝ) (he : ε ∈ Icc εa εb) : uEps ε ≤ X ε :=
    (le_add_of_nonneg_right hη.le).trans (hX ε he)
  have hεa : 0 < εa := (hJ ⟨le_rfl, hε₀.1.trans hε₀.2⟩).1
  have hanti := bn01_strictAntiOn.antitoneOn
    (hεa.trans_le hε₀.1) (hεa.trans_le (hε₀.1.trans hε₀.2)) hε₀.2
  have hleft : a < uEps ε₀-d/2 := by linarith [hd.1, hd.2, hanti]
  have hwithin := tendsto_nhdsWithin_iff.mpr ⟨hl, Eventually.of_forall hmem⟩
  have hu := ((bn01_continuousOn.mono
    (fun _ h => hεa.trans_le h.1 : Icc εa εb ⊆ Ioi 0)) ε₀ hε₀).tendsto.comp hwithin
  have hsol (ε : ℝ) (he : ε ∈ Icc εa εb) :
      IsDoubleNullSolution 3 Λ (bnc04Domain a (uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) := by
    obtain ⟨_, _, hfamily⟩ := hBn05
    have hcut : bncFamilyCutoff (eps1 a) ε₂ εStar P ≤ εStar :=
      (min_le_left _ _).trans (min_le_right _ _)
    exact (hfamily ε ⟨(hJ he).1, (hJ he).2.trans_le hcut⟩).2.1
  have hclamped := bnc0906_actual_clamped_left_substrip_of_bn05
    hq hΛ ha hJ hε₀ hmem hl hδL hw hd.1 hX₀ hBn05
  let D := fun ε => bnc04Domain a (uEps ε) (X ε)
  let K := fun ε => bnc04Domain a (uEps ε) (uEps ε+η)
  have hcut (ε : ℝ) (he : ε ∈ Icc εa εb) : K ε ⊆ D ε :=
    fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans (hX ε he)⟩
  have hunique (ε : ℝ) (he : ε ∈ Icc εa εb) : UniqueDiffOn ℝ (K ε) := by
    have hanti := bn01_strictAntiOn.antitoneOn
      (hεa.trans_le he.1) (hεa.trans_le (he.1.trans he.2)) he.2
    exact Cext206.bn17_uniqueDiff (by linarith [hd.2]) (lt_add_of_pos_right _ hη)
  have hsolK (ε : ℝ) (he : ε ∈ Icc εa εb) :
      IsDoubleNullSolution 3 Λ (K ε) (Ω ε) (r ε) (φ ε) :=
    Model2.isDoubleNullSolution_mono (hsol ε he) (hcut ε he) (hunique ε he)
  let Q := Icc (0 : ℝ) η ×ˢ Icc (0 : ℝ) η
  let shift := fun ε (p : ℝ × ℝ) => (p.1+uEps ε,p.2+uEps ε)
  have hshift (ε : ℝ) (he : ε ∈ Icc εa εb) :
      MapsTo (shift ε) (bncQuadrant 0 η) (D ε) := by
    rintro ⟨x,y⟩ ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩
    have hu := bn01_strictAntiOn.antitoneOn (hεa.trans_le he.1)
      (hεa.trans_le (he.1.trans he.2)) he.2
    change a ≤ x+uEps ε ∧ x+uEps ε ≤ uEps ε ∧ x+uEps ε ≤ y+uEps ε ∧ y+uEps ε ≤ X ε
    exact ⟨by linarith,by linarith,by linarith,by linarith [hX ε he]⟩
  have hsmall : bncQuadrant 0 θ ⊆ bncQuadrant 0 η := by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1,hθ.2], hp.1.2⟩,⟨hp.2.1,by linarith [hp.2.2,hθ.2]⟩⟩
  have restrict {j : ℕ} {f : ℝ → ℝ × ℝ → ℝ}
      (hreg : ∀ ε ∈ Icc εa εb, ContDiffOn ℝ j (f ε) (D ε)) :
      UniformJetLimit j (bncQuadrant 0 η)
          (fun k => f (εn k) ∘ shift (εn k)) (f ε₀ ∘ shift ε₀) →
        UniformJetLimit j (bncQuadrant 0 θ)
          (fun k => f (εn k) ∘ shift (εn k)) (f ε₀ ∘ shift ε₀) := by
    have hcd (ε : ℝ) (he : ε ∈ Icc εa εb) :
        ContDiffOn ℝ j (f ε ∘ shift ε) (bncQuadrant 0 η) :=
      (hreg ε he).comp (by dsimp [shift]; fun_prop) (hshift ε he)
    exact bnc0906_uniformJetLimit_restrict hsmall (Bnc04d.bnc0904_closed_calculus 0 hθ.1).1
      (Bnc04d.bnc0904_closed_calculus 0 hη).1 (fun k => hcd _ (hmem k)) (hcd _ hε₀)
  have hlogreg (ε : ℝ) (he : ε ∈ Icc εa εb) :
      ContDiffOn ℝ 2 (fun p => Real.log (Ω ε p)) (D ε) :=
    ((hsol ε he).2.2.1.of_le (by norm_num)).log
      (fun p hp => ((hsol ε he).2.2.2.2.2.1 p hp).ne')
  obtain ⟨hWr, hWΩ, hWφ⟩ := bnc0906_translated_window_of_quadrant_of_inputs
    hq hΛ ha hJ hε₀ hmem hl hδL hθ.1 hw (hθ.2.trans hηwidth) hd
    (fun ε he => (add_le_add_right hθ.2 _).trans (hX ε he)) hBn05
    ⟨restrict (fun ε he => (hsol ε he).2.2.2.1.of_le (by norm_num)) hquadrant.1,
      restrict hlogreg hquadrant.2.1,
      restrict (fun ε he => (hsol ε he).2.2.2.2.1.of_le (by norm_num)) hquadrant.2.2⟩
  have hmap (ε : ℝ) (he : ε ∈ Icc εa εb) : MapsTo (τ ε) Q (D ε) := by
    rintro ⟨x,y⟩ ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩
    have heq : τ ε (x,y) = shift ε (-x,y) := by
      ext <;> dsimp [τ,shift,bnc0906Translate] <;> ring
    rw [heq]
    exact hshift ε he (show (-x,y) ∈ bncQuadrant 0 η from
      ⟨⟨by linarith,by linarith⟩,⟨hy,by linarith⟩⟩)
  have removeClamp {j : ℕ} {f : ℝ → ℝ × ℝ → ℝ}
      (hreg : ∀ ε ∈ Icc εa εb, ContDiffOn ℝ j (f ε) (D ε))
      (hquad : UniformJetLimit j (bncQuadrant 0 η)
        (fun k => f (εn k) ∘ shift (εn k)) (f ε₀ ∘ shift ε₀))
      (hc : ∀ w : List Bool, w.length ≤ j → TendstoUniformlyOn
        (fun k p => wordPartial (D (εn k)) w (f (εn k)) (p.1,min p.2 (uEps (εn k))))
        (wordPartial (D ε₀) w (f ε₀)) atTop L)
      (w : List Bool) (hj : w.length ≤ j) :
      TendstoUniformlyOn (fun k => wordPartial (D (εn k)) w (f (εn k)))
        (wordPartial (D ε₀) w (f ε₀)) atTop L := by
    have hcd (ε : ℝ) (he : ε ∈ Icc εa εb) :
        ContDiffOn ℝ j (f ε ∘ shift ε) (bncQuadrant 0 η) :=
      (hreg ε he).comp (by dsimp [shift]; fun_prop) (hshift ε he)
    have htrans (ε : ℝ) : (f ε ∘ shift ε) ∘ bnc0906Translate 0 = f ε ∘ τ ε := by
      funext p
      simp [shift,τ,bnc0906Translate,Function.comp_def,sub_eq_neg_add,add_comm]
    have hQ : UniformJetLimit j Q (fun k => f (εn k) ∘ τ (εn k)) (f ε₀ ∘ τ ε₀) := by
      have hh := bnc0906_reflect_quadrant_limit hη (fun k => hcd _ (hmem k)) (hcd _ hε₀) hquad
      change UniformJetLimit j Q (fun k => (f (εn k) ∘ shift (εn k)) ∘ bnc0906Translate 0)
        ((f ε₀ ∘ shift ε₀) ∘ bnc0906Translate 0) at hh
      simpa only [htrans] using hh
    have limits := (bnc0906_translated_jet_limit_iff
      ((uniqueDiffOn_Icc hη).prod (uniqueDiffOn_Icc hη)) (hsol _ hε₀).2.1
      (fun k => (hsol _ (hmem k)).2.1) (hmap _ hε₀) (fun k => hmap _ (hmem k))
      (fun k => hreg _ (hmem k)) (hreg _ hε₀)).1 hQ
    have hj' : (w.length : WithTop ℕ∞) ≤ j := by exact_mod_cast hj
    have hcont := Gt10Ck.contDiffOn_wordPartial (hsol _ hε₀).2.1 w 0
      (by simpa using (hreg _ hε₀).of_le hj')
    exact bnc0906_left_limit_of_quadrant_and_clamp hd.1 hη hfit hu
      (hcont.continuousOn.comp (by unfold bnc0906Translate; fun_prop) (hmap _ hε₀))
      (limits w hj) (hc w hj)
  have hr := removeClamp (fun ε he => (hsol ε he).2.2.2.1.of_le (by norm_num))
    hquadrant.1 hclamped.1
  have hω := removeClamp hlogreg hquadrant.2.1 hclamped.2.1
  have hφ := removeClamp (fun ε he => (hsol ε he).2.2.2.2.1.of_le (by norm_num))
    hquadrant.2.2 hclamped.2.2
  have hLK : L ⊆ K ε₀ := fun _ hp =>
    ⟨hp.1.1.1, hp.1.1.2.1.trans hp.1.1.2.2, hp.1.1.2.1,
      hp.1.1.2.2.trans (le_add_of_nonneg_right hη.le)⟩
  have hLn : ∀ᶠ k in atTop, L ⊆ K (εn k) := by
    filter_upwards [hu.eventually (lt_mem_nhds (show uEps ε₀-d/2 < uEps ε₀ by linarith)),
      (hu.add_const η).eventually (lt_mem_nhds (lt_add_of_pos_right (uEps ε₀) hη))] with k htop hx p hp
    exact ⟨hp.1.1.1, hp.2.trans htop.le, hp.1.1.2.1, hp.1.1.2.2.trans hx.le⟩
  have transfer {f : ℝ → ℝ × ℝ → ℝ} (w : List Bool)
      (hreg : ∀ ε ∈ Icc εa εb, ContDiffOn ℝ w.length (f ε) (D ε))
      (hl : TendstoUniformlyOn (fun k => wordPartial (D (εn k)) w (f (εn k)))
        (wordPartial (D ε₀) w (f ε₀)) atTop L) :
      TendstoUniformlyOn (fun k => wordPartial (K (εn k)) w (f (εn k)))
        (wordPartial (K ε₀) w (f ε₀)) atTop L := by
    refine (hl.congr (hLn.mono fun k hk p hp => ?_)).congr_right (fun p hp => ?_)
    · exact (GtCore148.gt22_words_subset (hcut _ (hmem k)) (hunique _ (hmem k))
        (hsol _ (hmem k)).2.1 w (hreg _ (hmem k)) (hk hp)).symm
    · exact (GtCore148.gt22_words_subset (hcut _ hε₀) (hunique _ hε₀)
        (hsol _ hε₀).2.1 w (hreg _ hε₀) (hLK hp)).symm
  refine ⟨hWr, hWΩ, hWφ, bnc0906_fixed_strip_physical_c2 hd.1 hleft hδL
    (lt_add_of_pos_right _ hη) hu (hu.add_const η)
    (hsolK ε₀ hε₀) (fun k => hsolK _ (hmem k)) ?_ ?_ ?_⟩
  · intro w hw
    have hw' : (w.length : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hw.trans (by decide : 2 ≤ 3)
    exact transfer w (fun ε he => ((hsol ε he).2.2.1.of_le hw').log
      (fun p hp => ((hsol ε he).2.2.2.2.2.1 p hp).ne')) (hω w hw)
  · intro w hw
    have hw' : (w.length : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hw.trans (by decide : 2 ≤ 4)
    exact transfer w (fun ε he => (hsol ε he).2.2.2.1.of_le hw') (hr w (hw.trans (by decide)))
  · intro w hw
    have hw' : (w.length : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hw.trans (by decide : 2 ≤ 3)
    exact transfer w (fun ε he => (hsol ε he).2.2.2.2.1.of_le hw') (hφ w hw)

end CriticalCollapse.BnChainD
