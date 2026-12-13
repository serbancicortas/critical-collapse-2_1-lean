module

public import CriticalCollapse.Proofs.BnChainD.TranslatedJets

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainD
open Set Filter Topology GGGou2

/-- Inverse of the translated coordinates of,
used to return from the translated strip to a fixed physical point. -/
def bnc0906Untranslate (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (c-p.1,p.2-c)

/-- Graph node BNC09-06: uniform
convergence survives evaluation at uniformly converging moving
arguments in the same compact carrier. Eventual domain membership
suffices, so no restriction is imposed on early sequence terms. -/
theorem bnc0906_moving_arguments {X E : Type*} [PseudoMetricSpace E]
    {Q : Set X} {S : Set E} (hS : IsCompact S)
    {fn : ℕ → E → ℝ} {f : E → ℝ} (hf : ContinuousOn f S)
    {qn : ℕ → X → E} {q : X → E}
    (hm : MapsTo q Q S) (hmn : ∀ᶠ n in atTop, MapsTo (qn n) Q S)
    (hl : TendstoUniformlyOn fn f atTop S)
    (hq : TendstoUniformlyOn qn q atTop Q) :
    TendstoUniformlyOn (fun n x => fn n (qn n x)) (fun x => f (q x)) atTop Q := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (hS.uniformContinuousOn_of_continuous hf) (ε/2) (by positivity)
  filter_upwards [hmn,Metric.tendstoUniformlyOn_iff.mp hl (ε/2) (by positivity),
    Metric.tendstoUniformlyOn_iff.mp hq δ hδ] with n hn hfn hqn x hx
  have ha := hfn (qn n x) (hn hx)
  have hb := hd (q x) (hm hx) (qn n x) (hn hx) (hqn x hx)
  exact (dist_triangle (f (q x)) (f (qn n x)) (fn n (qn n x))).trans_lt (by linarith)

/-- Graph node BNC09-06: undoing the moving
translation gives uniform convergence of every actual physical jet
on a fixed unshifted substrip. Continuity of the limiting word follows
from its classical regularity; it is not a separate modulus input. -/
theorem bnc0906_unshifted_word_limit {S D Q : Set (ℝ × ℝ)}
    {Dn : ℕ → Set (ℝ × ℝ)} {cn : ℕ → ℝ} {c : ℝ}
    (hS : IsCompact S) (hD : UniqueDiffOn ℝ D)
    (hm : MapsTo (bnc0906Translate c) S D)
    (hQ : MapsTo (bnc0906Untranslate c) Q S)
    (hQn : ∀ᶠ n in atTop, MapsTo (bnc0906Untranslate (cn n)) Q S)
    (hc : Tendsto cn atTop (𝓝 c)) (w : List Bool)
    {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ w.length f D)
    (hl : TendstoUniformlyOn
      (fun n p => wordPartial (Dn n) w (fn n) (bnc0906Translate (cn n) p))
      (fun p => wordPartial D w f (bnc0906Translate c p)) atTop S) :
    TendstoUniformlyOn (fun n => wordPartial (Dn n) w (fn n))
      (wordPartial D w f) atTop Q := by
  have hword := Gt10Ck.contDiffOn_wordPartial hD w 0 (by simpa using hf)
  have hcont : ContinuousOn (fun p => wordPartial D w f (bnc0906Translate c p)) S :=
    hword.continuousOn.comp (by unfold bnc0906Translate; fun_prop) hm
  have hdist (n : ℕ) (p : ℝ × ℝ) :
      dist (bnc0906Untranslate (cn n) p) (bnc0906Untranslate c p) = |cn n-c| := by
    simp only [bnc0906Untranslate,Prod.dist_eq,Real.dist_eq]
    have h1 : cn n-p.1-(c-p.1)=cn n-c := by ring
    have h2 : p.2-cn n-(p.2-c)=-(cn n-c) := by ring
    rw [h1,h2,abs_neg,max_self]
  have harg : TendstoUniformlyOn (fun n => bnc0906Untranslate (cn n))
      (bnc0906Untranslate c) atTop Q := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hc ε hε] with n hn p _
    rw [dist_comm,hdist]
    simpa only [Real.dist_eq] using hn
  have hh := bnc0906_moving_arguments hS hcont hQ hQn hl harg
  have cancel (s : ℝ) (p : ℝ × ℝ) :
      bnc0906Translate s (bnc0906Untranslate s p)=p := by
    ext <;> dsimp [bnc0906Translate,bnc0906Untranslate] <;> ring
  simpa only [cancel] using hh

end CriticalCollapse.BnChainD
