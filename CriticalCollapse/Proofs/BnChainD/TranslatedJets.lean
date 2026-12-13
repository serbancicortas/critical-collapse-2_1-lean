module

public import CriticalCollapse.Proofs.GtCore148.HigherWords
public import CriticalCollapse.Proofs.BnChainD.MetricJetConvergence

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainD
open Set Filter Topology GGGou2 GtCt14

/-- The translated coordinates tau_epsilon of:
the first coordinate reverses direction, and the second preserves it. -/
def bnc0906Translate (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (c-p.1,c+p.2)

/-- Graph node BNC09-06: the two actual
within-domain derivatives in the translated chart, including every
boundary point. Only the source and target carriers are used. -/
theorem bnc0906_translated_partials {S D : Set (ℝ × ℝ)} {c : ℝ}
    (hS : UniqueDiffOn ℝ S) (hm : MapsTo (bnc0906Translate c) S D)
    {f : ℝ × ℝ → ℝ} (hf : DifferentiableOn ℝ f D) :
    EqOn (partialU S (f ∘ bnc0906Translate c))
      (fun p => -partialU D f (bnc0906Translate c p)) S ∧
    EqOn (partialV S (f ∘ bnc0906Translate c))
      (fun p => partialV D f (bnc0906Translate c p)) S := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have ht (p : ℝ × ℝ) : HasFDerivAt (bnc0906Translate c) L p := by
    convert ((hasFDerivAt_const c p).sub (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).prodMk
      ((hasFDerivAt_const c p).add (hasFDerivAt_snd (𝕜 := ℝ) (p := p))) using 1
    · rfl
    · simp [L]
  have hd (p : ℝ × ℝ) (hp : p ∈ S) :
      fderivWithin ℝ (f ∘ bnc0906Translate c) S p =
        (fderivWithin ℝ f D (bnc0906Translate c p)).comp L :=
    ((hf _ (hm hp)).hasFDerivWithinAt.comp p (ht p).hasFDerivWithinAt hm).fderivWithin (hS p hp)
  constructor
  · intro p hp
    change (fderivWithin ℝ (f ∘ bnc0906Translate c) S p) (1,0) = _
    rw [hd p hp]
    simpa [L,partialU] using map_neg (fderivWithin ℝ f D (bnc0906Translate c p)) ((1,0) : ℝ × ℝ)
  · intro p hp
    simp [partialV,hd p hp,L,ContinuousLinearMap.comp_apply]

/-- Graph node BNC09-06: all ordered
within-domain derivative words acquire exactly one minus sign for
each first-coordinate derivative under tau_epsilon. -/
theorem bnc0906_translated_words {S D : Set (ℝ × ℝ)} {c : ℝ}
    (hS : UniqueDiffOn ℝ S) (hD : UniqueDiffOn ℝ D)
    (hm : MapsTo (bnc0906Translate c) S D) (w : List Bool)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ w.length f D) :
    EqOn (wordPartial S w (f ∘ bnc0906Translate c))
      (fun p => (-1 : ℝ) ^ w.count true * wordPartial D w f (bnc0906Translate c p)) S := by
  induction w with
  | nil => intro p _; simp [wordPartial]
  | cons b w ih =>
    have cf : ContDiffOn ℝ w.length f D := hf.of_le (by
      norm_cast; simp only [List.length_cons]; omega)
    have cw : ContDiffOn ℝ 1 (wordPartial D w f) D :=
      Gt10Ck.contDiffOn_wordPartial hD w 1 (by
        simpa only [List.length_cons,Nat.add_comm 1] using hf)
    have ct : ContDiffOn ℝ 1 (wordPartial D w f ∘ bnc0906Translate c) S :=
      cw.comp (by unfold bnc0906Translate; fun_prop) hm
    have he := ih cf
    have ht := bnc0906_translated_partials hS hm (cw.differentiableOn one_ne_zero)
    intro p hp
    cases b
    · change partialV S (wordPartial S w (f ∘ bnc0906Translate c)) p = _
      rw [Calc.partialV_congr he hp]
      unfold partialV
      have hmul := fderivWithin_const_mul (hS p hp) (ct.differentiableOn one_ne_zero p hp) ((-1 : ℝ)^w.count true)
      dsimp only [Function.comp_def] at hmul
      rw [hmul]
      change (-1 : ℝ)^w.count true * partialV S (wordPartial D w f ∘ bnc0906Translate c) p = _
      rw [ht.2 hp]
      simp [wordPartial]
    · change partialU S (wordPartial S w (f ∘ bnc0906Translate c)) p = _
      rw [Calc.partialU_congr he hp]
      unfold partialU
      have hmul := fderivWithin_const_mul (hS p hp) (ct.differentiableOn one_ne_zero p hp) ((-1 : ℝ)^w.count true)
      dsimp only [Function.comp_def] at hmul
      rw [hmul]
      change (-1 : ℝ)^w.count true * partialU S (wordPartial D w f ∘ bnc0906Translate c) p = _
      rw [ht.1 hp]
      simp [wordPartial,pow_succ]

end CriticalCollapse.BnChainD
