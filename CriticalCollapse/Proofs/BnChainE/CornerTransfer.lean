module

public import CriticalCollapse.Proofs.BnChainE.LogJetTransfer
public import CriticalCollapse.Proofs.BnChainE.CornerWindow
public import CriticalCollapse.Proofs.BnChainD.TranslatedConvergence

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology BnChainD GtCt14 Loc4b GGGou2

/-- Graph node BND-NC, actual shifted scalar jets
. Every ordered C2
jet of a simultaneous null translation is the original jet at
the translated point, with derivatives on their actual carriers. -/
theorem bndNc_shift_scalar_jet {D Q : Set (ℝ × ℝ)} {s : ℝ}
    {f : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D) (hQ : UniqueDiffOn ℝ Q)
    (hf : ContDiffOn ℝ 2 f D)
    (hm : MapsTo (fun p : ℝ × ℝ => (p.1+s,p.2+s)) Q D)
    {p : ℝ × ℝ} (hp : p ∈ Q) :
    bnc05Jet Q (fun q => f (q.1+s,q.2+s)) p = bnc05Jet D f (p.1+s,p.2+s) := by
  have hfirst (b : Bool) : EqOn (pd Q b (fun q => f (q.1+s,q.2+s)))
      (fun q => pd D b f (q.1+s,q.2+s)) Q := by
    intro q hq
    cases b
    · exact bndShift_partial hQ (hf.differentiableOn two_ne_zero) hm hq (0,1)
    · exact bndShift_partial hQ (hf.differentiableOn two_ne_zero) hm hq (1,0)
  have hsecond (b a : Bool) :
      pd Q b (pd Q a (fun q => f (q.1+s,q.2+s))) p =
        pd D b (pd D a f) (p.1+s,p.2+s) := by
    rw [pd_congr b (hfirst a) hp]
    have hd := (pd_contDiffOn hD hf a).differentiableOn one_ne_zero
    cases b
    · exact bndShift_partial hQ hd hm hp (0,1)
    · exact bndShift_partial hQ hd hm hp (1,0)
  funext j
  fin_cases j
  · rfl
  · exact hfirst true hp
  · exact hfirst false hp
  · exact hsecond true true
  · exact hsecond false true
  · exact hsecond true false
  · exact hsecond false false

/-- Graph node BND-NC, reflection signs in the source convergence
.
Classical C2 convergence on the translated window gives uniform
convergence of the complete physical jet evaluated there. The
minus signs of all first-coordinate derivatives are eliminated
inside the proof, including the two mixed orders. -/
theorem bndNc_reflected_jet_limit
    {S D : Set (ℝ × ℝ)} {Dn : ℕ → Set (ℝ × ℝ)}
    {cn : ℕ → ℝ} {c : ℝ}
    (hS : UniqueDiffOn ℝ S) (hD : UniqueDiffOn ℝ D)
    (hDn : ∀ n, UniqueDiffOn ℝ (Dn n))
    (hm : MapsTo (bnc0906Translate c) S D)
    (hmn : ∀ n, MapsTo (bnc0906Translate (cn n)) S (Dn n))
    {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hfn : ∀ n, ContDiffOn ℝ 2 (fn n) (Dn n)) (hf : ContDiffOn ℝ 2 f D)
    (hl : UniformJetLimit 2 S (fun n => fn n ∘ bnc0906Translate (cn n))
      (f ∘ bnc0906Translate c)) :
    TendstoUniformlyOn (fun n p => bnc05Jet (Dn n) (fn n) (bnc0906Translate (cn n) p))
      (fun p => bnc05Jet D f (bnc0906Translate c p)) atTop S := by
  have hw := (bnc0906_translated_jet_limit_iff hS hD hDn hm hmn hfn hf).mp hl
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hw [] (by simp)) η hη,
    Metric.tendstoUniformlyOn_iff.mp (hw [true] (by simp)) η hη,
    Metric.tendstoUniformlyOn_iff.mp (hw [false] (by simp)) η hη,
    Metric.tendstoUniformlyOn_iff.mp (hw [true,true] (by simp)) η hη,
    Metric.tendstoUniformlyOn_iff.mp (hw [false,true] (by simp)) η hη,
    Metric.tendstoUniformlyOn_iff.mp (hw [true,false] (by simp)) η hη,
    Metric.tendstoUniformlyOn_iff.mp (hw [false,false] (by simp)) η hη]
    with n h0 hU hV hUU hVU hUV hVV p hp
  apply (dist_pi_lt_iff hη).mpr
  intro j
  fin_cases j
  · exact h0 p hp
  · exact hU p hp
  · exact hV p hp
  · exact hUU p hp
  · exact hVU p hp
  · exact hUV p hp
  · exact hVV p hp

/-- Graph node BND-NC, physical upper-strip comparison
. The translated corner-window
jet convergence is transferred to the exact shifted physical
solutions and to the extended reference. The old and extended
reference agree on the old domain, so their endpoint derivatives
are identified internally rather than assumed equal. -/
theorem bndNc_corner_scalar
    {d δ δStar η c : ℝ} {cn : ℕ → ℝ}
    {D E : Set (ℝ × ℝ)} {Dn Qn : ℕ → Set (ℝ × ℝ)}
    {fn : ℕ → ℝ × ℝ → ℝ} {f g : ℝ × ℝ → ℝ}
    (hδη : δ ≤ η) (hδStar : δ ≤ δStar)
    (hD : UniqueDiffOn ℝ D) (hDn : ∀ n, UniqueDiffOn ℝ (Dn n))
    (hQn : ∀ n, UniqueDiffOn ℝ (Qn n)) (hE : UniqueDiffOn ℝ E)
    (hDE : D ⊆ E) (hg : ContDiffOn ℝ 2 g E)
    (hfn : ∀ n, ContDiffOn ℝ 2 (fn n) (Dn n)) (heq : EqOn f g D)
    (hm : MapsTo (bnc0906Translate c) (bndNcWindow d δStar η) D)
    (hshift : ∀ n, MapsTo (fun p : ℝ × ℝ => (p.1+(cn n-c),p.2+(cn n-c))) (Qn n) (Dn n))
    (hstrip : ∀ᶠ n in atTop, ∀ p : ℝ × ℝ,
      c-d ≤ p.1 → p.1 ≤ c → p.1 ≤ p.2 → p.2 ≤ p.1+δ → p ∈ Qn n)
    (hl : TendstoUniformlyOn
      (fun n p => bnc05Jet (Dn n) (fn n) (bnc0906Translate (cn n) p))
      (fun p => bnc05Jet D f (bnc0906Translate c p)) atTop (bndNcWindow d δStar η)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ p : ℝ × ℝ,
      c-d ≤ p.1 → p.1 ≤ c → p.1 ≤ p.2 → p.2 ≤ p.1+δ →
        ‖bnc05Jet (Qn n) (fun q => fn n (q.1+(cn n-c),q.2+(cn n-c))) p-
          bnc05Jet E g p‖ < ε := by
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl ε hε,hstrip]
    with n hn hsn p hp₁ hp₂ hp₃ hp₄
  have hp := bndNc_upper_window hδη hδStar ⟨hp₁,hp₂,hp₃,hp₄⟩
  have hcancel : bnc0906Translate c (bnc0906Untranslate c p)=p := by
    ext <;> dsimp [bnc0906Translate,bnc0906Untranslate] <;> ring
  have hpD : p ∈ D := by simpa only [hcancel] using hm hp
  have href : bnc05Jet D f p=bnc05Jet E g p :=
    (bnc05_jet_congr heq hpD).trans (bnc05_jet_subset hDE hD hE hg hpD)
  have hmove : bnc0906Translate (cn n) (bnc0906Untranslate c p)=
      (p.1+(cn n-c),p.2+(cn n-c)) := by
    ext <;> dsimp [bnc0906Translate,bnc0906Untranslate] <;> ring
  rw [bndNc_shift_scalar_jet (hDn n) (hQn n) (hfn n) (hshift n)
    (hsn p hp₁ hp₂ hp₃ hp₄)]
  have hh := hn _ hp
  rw [hcancel,hmove,href,dist_eq_norm,norm_sub_rev] at hh
  exact hh

end CriticalCollapse.BnChainE
