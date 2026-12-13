module

public import CriticalCollapse.Proofs.BnChainD.BulkInitialJets
public import CriticalCollapse.Proofs.BnChainD.PositiveJetComposition

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology BnChainC GGGou2 GtCt14

/-- Graph nodes BNC09-06 and BNC09-07 ( and L.371–373).
On the starting characteristic the two transported pure second jets
converge uniformly. This uses the physical lapse and scalar limits on
the translated window and the ambient scalar and log-lapse limits on
the far-left strip. The logarithmic conversion is taken on the closed
window before transferring the jets back to the moving polygons. -/
theorem bnc0907_initial_second_limits_of_physical_window
    {a c d δ η Λ : ℝ} {cn : ℕ → ℝ}
    {D : Set (ℝ × ℝ)} {Dn : ℕ → Set (ℝ × ℝ)}
    {Ωn rn φn : ℕ → ℝ × ℝ → ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hδ : 0 < δ) (hδd : δ ≤ d) (hdη : d ≤ η)
    (hc : Tendsto cn atTop (𝓝 c))
    (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hsoln : ∀ n, IsDoubleNullSolution 3 Λ (Dn n) (Ωn n) (rn n) (φn n)) :
    let ω := fun p => Real.log (Ω p)
    let ωn := fun n p => Real.log (Ωn n p)
    let W : Set (ℝ × ℝ) :=
      {p | p.2 ≤ 0 ∧ 0 ≤ p.1+p.2 ∧ p.1+p.2 ≤ δ ∧ p.1 ≤ d} ∪
        (Icc 0 η ×ˢ Icc 0 η)
    let L := leftStrip a c δ ∩ {p | p.1 ≤ c-d/2}
    let τ := fun n => bnc0906Translate (cn n)
    let τ₀ := bnc0906Translate c
    UniqueDiffOn ℝ W →
    MapsTo τ₀ W D →
    (∀ n, MapsTo (τ n) W (Dn n)) →
    UniformJetLimit 2 W (fun n => Ωn n ∘ τ n) (Ω ∘ τ₀) →
    UniformJetLimit 2 W (fun n => φn n ∘ τ n) (φ ∘ τ₀) →
    (∀ w : List Bool, w.length ≤ 2 →
      TendstoUniformlyOn (fun n => wordPartial (Dn n) w (ωn n))
        (wordPartial D w ω) atTop L) →
    (∀ w : List Bool, w.length ≤ 2 →
      TendstoUniformlyOn (fun n => wordPartial (Dn n) w (φn n))
        (wordPartial D w φ) atTop L) →
    TendstoUniformlyOn
      (fun n u => partialU (Dn n) (partialU (Dn n) (φn n))
        (min u (cn n), min u (cn n)+δ/2))
      (fun u => partialU D (partialU D φ) (u,u+δ/2)) atTop (Icc a c) ∧
    TendstoUniformlyOn
      (fun n u => partialU (Dn n) (partialU (Dn n) (ωn n))
        (min u (cn n), min u (cn n)+δ/2))
      (fun u => partialU D (partialU D ω) (u,u+δ/2)) atTop (Icc a c) := by
  intro ω ωn W L τ τ₀ hW hm hmn hΩ hφ hωleft hφleft
  have hWc : IsCompact W := by
    have hbox : IsCompact (Icc 0 d ×ˢ Icc (-d) 0) := isCompact_Icc.prod isCompact_Icc
    refine (hbox.of_isClosed_subset ?_ ?_).union (isCompact_Icc.prod isCompact_Icc)
    · exact (isClosed_le continuous_snd continuous_const).inter
        ((isClosed_le continuous_const (continuous_fst.add continuous_snd)).inter
          ((isClosed_le (continuous_fst.add continuous_snd) continuous_const).inter
            (isClosed_le continuous_fst continuous_const)))
    · rintro ⟨x,y⟩ ⟨hy,hxy,_,hx⟩
      exact ⟨⟨by linarith,hx⟩,⟨by linarith,hy⟩⟩
  have hreg : ContDiffOn ℝ 2 Ω D := hsol.2.2.1.of_le (by norm_num)
  have hregn (n : ℕ) : ContDiffOn ℝ 2 (Ωn n) (Dn n) :=
    (hsoln n).2.2.1.of_le (by norm_num)
  have hpos (p : ℝ × ℝ) (hp : p ∈ D) : 0 < Ω p := hsol.2.2.2.2.2.1 p hp
  have hposn (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ Dn n) : 0 < Ωn n p :=
    (hsoln n).2.2.2.2.2.1 p hp
  have hω : UniformJetLimit 2 W (fun n => ωn n ∘ τ n) (ω ∘ τ₀) :=
    bnc0907_log_lapse_jet_limit hWc hW
      (fun n => (hregn n).comp (by
        change ContDiffOn ℝ 2 (fun p : ℝ × ℝ => (cn n-p.1, cn n+p.2)) W
        fun_prop) (hmn n))
      (hreg.comp (by
        change ContDiffOn ℝ 2 (fun p : ℝ × ℝ => (c-p.1, c+p.2)) W
        fun_prop) hm)
      (fun n p hp => hposn n _ (hmn n hp)) (fun p hp => hpos _ (hm hp)) hΩ
  have hωreg : ContDiffOn ℝ 2 ω D := hreg.log (fun p hp => (hpos p hp).ne')
  have hωregn (n : ℕ) : ContDiffOn ℝ 2 (ωn n) (Dn n) :=
    (hregn n).log (fun p hp => (hposn n p hp).ne')
  exact ⟨bnc0907_initial_word_limits_of_window hδ hδd hdη hc hsol.2.1
      (fun n => (hsoln n).2.1) (hsol.2.2.2.2.1.of_le (by norm_num))
      (fun n => (hsoln n).2.2.2.2.1.of_le (by norm_num))
      hW hm hmn hφ hφleft [true,true] (by decide),
    bnc0907_initial_word_limits_of_window hδ hδd hdη hc hsol.2.1
      (fun n => (hsoln n).2.1) hωreg hωregn hW hm hmn hω hωleft [true,true] (by decide)⟩

end CriticalCollapse.BnChainD
