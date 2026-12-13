module

public import CriticalCollapse.Proofs.BnChainD.TranslatedJets
public import CriticalCollapse.Proofs.BnChainD.JetDomainTransfer

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainD
open Set Filter Topology GGGou2 GtCt14

/-- Graph node BNC09-06: convergence of
the actual null-coordinate jets evaluated at the moving translated
points is equivalent to classical jet convergence of the translated
fields. Moving carriers, the reflection signs and closed endpoints
are handled internally at every derivative order. -/
theorem bnc0906_translated_jet_limit_iff {S D : Set (ℝ × ℝ)}
    {Dn : ℕ → Set (ℝ × ℝ)} {cn : ℕ → ℝ} {c : ℝ} {k : ℕ}
    (hS : UniqueDiffOn ℝ S) (hD : UniqueDiffOn ℝ D)
    (hDn : ∀ n, UniqueDiffOn ℝ (Dn n))
    (hm : MapsTo (bnc0906Translate c) S D)
    (hmn : ∀ n, MapsTo (bnc0906Translate (cn n)) S (Dn n))
    {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hfn : ∀ n, ContDiffOn ℝ k (fn n) (Dn n)) (hf : ContDiffOn ℝ k f D) :
    UniformJetLimit k S (fun n => fn n ∘ bnc0906Translate (cn n)) (f ∘ bnc0906Translate c) ↔
      ∀ w : List Bool, w.length ≤ k → TendstoUniformlyOn
        (fun n p => wordPartial (Dn n) w (fn n) (bnc0906Translate (cn n) p))
        (fun p => wordPartial D w f (bnc0906Translate c p)) atTop S := by
  rw [bnc0906_uniformJetLimit_iff_words]
  have he (w : List Bool) (hw : w.length ≤ k) (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ S) :
      dist (wordPartial S w (f ∘ bnc0906Translate c) p)
        (wordPartial S w (fn n ∘ bnc0906Translate (cn n)) p) =
      dist (wordPartial D w f (bnc0906Translate c p))
        (wordPartial (Dn n) w (fn n) (bnc0906Translate (cn n) p)) := by
    have hkw : (w.length : WithTop ℕ∞) ≤ k := by exact_mod_cast hw
    rw [bnc0906_translated_words hS (hDn n) (hmn n) w ((hfn n).of_le hkw) hp,
      bnc0906_translated_words hS hD hm w (hf.of_le hkw) hp,
      Real.dist_eq,Real.dist_eq,← mul_sub,abs_mul]
    simp
  constructor
  · intro hl w hw
    have hh := hl w hw
    rw [Metric.tendstoUniformlyOn_iff] at hh ⊢
    intro ε hε
    filter_upwards [hh ε hε] with n hn p hp
    rw [← he w hw n p hp]
    exact hn p hp
  · intro hl w hw
    have hh := hl w hw
    rw [Metric.tendstoUniformlyOn_iff] at hh ⊢
    intro ε hε
    filter_upwards [hh ε hε] with n hn p hp
    rw [he w hw n p hp]
    exact hn p hp

end CriticalCollapse.BnChainD
