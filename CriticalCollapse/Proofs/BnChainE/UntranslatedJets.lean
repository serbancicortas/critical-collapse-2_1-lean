module

public import CriticalCollapse.Proofs.BnChainE.ConeJetTransfer

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology Bnc181

/-- Graph node BND-THMp, removing translation for the actual W
. The near/bulk error is measured
using the translated solutions' within jets. Translation calculus
identifies these with the original W; the extended reference gives
uniform continuity even when the comparison point lies below a.
The conclusion holds on every closed original-cone segment strictly
inside the comparison polygon. -/
theorem bndThmp_untranslated_W
    {a c H σ Z X Λ : ℝ} {s Hn : ℕ → ℝ}
    {Ω r φ : ℕ → ℝ × ℝ → ℝ} {Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ}
    (hac : a < c) (hZX : Z < X) (hXH : X ≤ H) (hσ : 0 < σ)
    (hs : Tendsto s atTop (𝓝 0))
    (hB : ∀ n, IsDoubleNullSolution 3 Λ
      (bnc04Domain a (c+s n) (Hn n+s n)) (Ω n) (r n) (φ n))
    (hB₀ : IsDoubleNullSolution 3 Λ (bnc04Domain (a-σ) c H) Ω₀ r₀ φ₀)
    (hcut : ∀ᶠ n in atTop, X ≤ Hn n)
    (htranslated : ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ p ∈ bnc04Domain (a-s n) c X,
        bndJetError
          (bndJet (bnc04Domain (a-s n) c (Hn n))
            (bndField (fun p => Ω n (p.1+s n,p.2+s n))
              (fun p => r n (p.1+s n,p.2+s n))
              (fun p => φ n (p.1+s n,p.2+s n))) p)
          (bndJet (bnc04Domain (a-σ) c H) (bndField Ω₀ r₀ φ₀) p) < ε) :
    TendstoUniformlyOn
      (fun n ξ => bndJet (bnc04Domain a (c+s n) (Hn n+s n))
        (bndField (Ω n) (r n) (φ n)) (a,ξ))
      (fun ξ => bndJet (bnc04Domain (a-σ) c H) (bndField Ω₀ r₀ φ₀) (a,ξ))
      atTop (Icc a Z) := by
  have hshift (n : ℕ) : IsDoubleNullSolution 3 Λ
      (bnc04Domain (a-s n) c (Hn n))
      (fun p => Ω n (p.1+s n,p.2+s n))
      (fun p => r n (p.1+s n,p.2+s n))
      (fun p => φ n (p.1+s n,p.2+s n)) := by
    have himage := bndShift_polygon a (c+s n) (Hn n+s n) (s n)
    simp only [add_sub_cancel_right] at himage
    exact bndShift_solution himage (hB n)
  apply bndThmp_untranslate_cone hac hZX hσ hs
    ((bndThmp_jet_continuous hB₀.2.1 (bndBulk_field_regular hB₀)).mono
      (fun p hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hXH⟩))
  intro ε hε
  filter_upwards [hcut,htranslated ε hε] with n hcn hn p hp
  have hpQ : p ∈ bnc04Domain (a-s n) c (Hn n) :=
    ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hcn⟩
  have hm : MapsTo (fun p : ℝ × ℝ => (p.1+s n,p.2+s n))
      (bnc04Domain (a-s n) c (Hn n)) (bnc04Domain a (c+s n) (Hn n+s n)) := by
    intro q hq
    exact ⟨by linarith [hq.1],by linarith [hq.2.1],
      by linarith [hq.2.2.1],by linarith [hq.2.2.2]⟩
  have he := bndShift_jet (hB n).2.1 (hshift n).2.1
    ((bndBulk_field_regular (hB n)).of_le (by norm_num)) hm hpQ
  rw [dist_eq_norm,← he]
  exact (bndBulk_error_dominates _ _).1.trans_lt (hn p hp)

end CriticalCollapse.BnChainE
