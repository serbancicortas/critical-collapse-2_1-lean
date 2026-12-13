module

public import CriticalCollapse.Proofs.BnChainD.BulkStartCurve
public import CriticalCollapse.Proofs.BnChainD.TranslatedConvergence

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology BnChainC GGGou2 GtCt14

/-- Graph nodes BNC09-06 and BNC09-07 ( and L.371–373).
The translated closed-window limit and the ambient far-left jet limit
supply all starting-characteristic jets through order two. The words are
taken in the actual moving polygons before evaluating at the clamped points. -/
theorem bnc0907_initial_word_limits_of_window
    {a c d δ η : ℝ} {cn : ℕ → ℝ}
    {D : Set (ℝ × ℝ)} {Dn : ℕ → Set (ℝ × ℝ)}
    {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hδ : 0 < δ) (hδd : δ ≤ d) (hdη : d ≤ η)
    (hc : Tendsto cn atTop (𝓝 c))
    (hD : UniqueDiffOn ℝ D) (hDn : ∀ n, UniqueDiffOn ℝ (Dn n))
    (hf : ContDiffOn ℝ 2 f D) (hfn : ∀ n, ContDiffOn ℝ 2 (fn n) (Dn n)) :
    let W : Set (ℝ × ℝ) :=
      {p | p.2 ≤ 0 ∧ 0 ≤ p.1+p.2 ∧ p.1+p.2 ≤ δ ∧ p.1 ≤ d} ∪
        (Icc 0 η ×ˢ Icc 0 η)
    let L := leftStrip a c δ ∩ {p | p.1 ≤ c-d/2}
    UniqueDiffOn ℝ W →
    MapsTo (bnc0906Translate c) W D →
    (∀ n, MapsTo (bnc0906Translate (cn n)) W (Dn n)) →
    UniformJetLimit 2 W (fun n => fn n ∘ bnc0906Translate (cn n))
      (f ∘ bnc0906Translate c) →
    (∀ w : List Bool, w.length ≤ 2 →
      TendstoUniformlyOn (fun n => wordPartial (Dn n) w (fn n))
        (wordPartial D w f) atTop L) →
    ∀ w : List Bool, w.length ≤ 2 →
      TendstoUniformlyOn
        (fun n u => wordPartial (Dn n) w (fn n) (min u (cn n), min u (cn n)+δ/2))
        (fun u => wordPartial D w f (u,u+δ/2)) atTop (Icc a c) := by
  intro W L hW hm hmn hlimit hleft w hw
  have hkw : (w.length : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hw
  have hword := Gt10Ck.contDiffOn_wordPartial hD w 0
    (by simpa using hf.of_le hkw)
  have hcont : ContinuousOn (wordPartial D w f ∘ bnc0906Translate c) W :=
    hword.continuousOn.comp (by unfold bnc0906Translate; fun_prop) hm
  have htranslated := (bnc0906_translated_jet_limit_iff hW hD hDn hm hmn hfn hf).mp hlimit
  exact bnc0907_initial_curve_jet_limit hδ hδd hdη hc hcont
    (htranslated w hw) (hleft w hw)

end CriticalCollapse.BnChainD
