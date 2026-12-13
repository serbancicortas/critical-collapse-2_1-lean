module

public import CriticalCollapse.Proofs.BnChainA.JetAlgebra

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology GtCt14 Loc4b Loc4Thm171

/-- Within-domain chain rule for the two coordinate directions. -/
private theorem positive_partial_comp {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    {f : ℝ × ℝ → ℝ} {F : ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ D)
    (hf : DifferentiableWithinAt ℝ f D p) (hF : DifferentiableAt ℝ F (f p))
    (b : Bool) :
    pd D b (F ∘ f) p = deriv F (f p) * pd D b f p := by
  have h := (hF.hasDerivAt.hasFDerivAt.comp_hasFDerivWithinAt p
    hf.hasFDerivWithinAt).fderivWithin (hu p hp)
  cases b <;> simp [pd, partialU, partialV, h, mul_comm]

/-- Graph node BNC09-07, change of lapse variable.
Smooth composition preserves uniform closed-domain jets of positive
fields. Compactness and convergence supply a positive lower bound on
the tail from positivity of the limit. -/
private theorem positive_jet_comp {D : Set (ℝ × ℝ)} (hc : IsCompact D)
    (hu : UniqueDiffOn ℝ D) {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hfnpos : ∀ n p, p ∈ D → 0 < fn n p) (hfpos : ∀ p ∈ D, 0 < f p)
    {k : ℕ} {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ k F (Ioi 0))
    (hfn : ∀ n, ContDiffOn ℝ k (fn n) D) (hf : ContDiffOn ℝ k f D)
    (hl : UniformJetLimit k D fn f) :
    UniformJetLimit k D (fun n => F ∘ fn n) (F ∘ f) := by
  have values {F : ℝ → ℝ} (hF : ContinuousOn F (Ioi 0)) (hf : ContinuousOn f D)
      (hl : TendstoUniformlyOn fn f atTop D) :
      TendstoUniformlyOn (fun n => F ∘ fn n) (F ∘ f) atTop D := by
    rcases D.eq_empty_or_nonempty with he | hne
    · simp [Metric.tendstoUniformlyOn_iff, he]
    obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn hne hf
    obtain ⟨q, _, hmax⟩ := hc.exists_isMaxOn hne hf
    let m := f p / 2
    have hm : 0 < m := half_pos (hfpos p hp)
    let K := Icc m (f q + m)
    have hK : K ⊆ Ioi 0 := fun _ hx => hm.trans_le hx.1
    have hmem : ∀ x ∈ D, f x ∈ K := by
      intro x hx
      have hlo : f p ≤ f x := hmin hx
      have hhi : f x ≤ f q := hmax hx
      exact ⟨by dsimp [m]; linarith [hfpos p hp], hhi.trans (by linarith)⟩
    have htail : ∀ᶠ n in atTop, ∀ x ∈ D, fn n x ∈ K := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl m hm] with n hn x hx
      have he := hn x hx
      rw [Real.dist_eq] at he
      have hlo : f p ≤ f x := hmin hx
      have hhi : f x ≤ f q := hmax hx
      exact ⟨by dsimp [m] at *; linarith [(abs_lt.mp he).2],
        by linarith [(abs_lt.mp he).1]⟩
    exact UniformContinuousOn.comp_tendstoUniformlyOn_eventually htail hmem
      (isCompact_Icc.uniformContinuousOn_of_continuous (hF.mono hK)) hl
  induction k generalizing F with
  | zero => exact values hF.continuousOn hf.continuousOn hl
  | succ k ih =>
    have hlow : (k : WithTop ℕ∞) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_succ k
    have hdF : ContDiffOn ℝ k (deriv F) (Ioi 0) :=
      hF.deriv_of_isOpen isOpen_Ioi (by norm_cast)
    have hdiff (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ F x :=
      (hF.differentiableOn (by norm_cast) x hx).differentiableAt
        (isOpen_Ioi.mem_nhds hx)
    have hcomp := ih hdF (fun n => (hfn n).of_le hlow) (hf.of_le hlow)
      (uniformJetLimit_mono (Nat.le_succ k) hl)
    have hregn (n : ℕ) : ContDiffOn ℝ k (deriv F ∘ fn n) D :=
      hdF.comp ((hfn n).of_le hlow) (hfnpos n)
    have hreg : ContDiffOn ℝ k (deriv F ∘ f) D :=
      hdF.comp (hf.of_le hlow) hfpos
    have h1 : ((k + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have finish (b : Bool)
        (hn : ∀ n, ContDiffOn ℝ k (pd D b (fn n)) D)
        (h : ContDiffOn ℝ k (pd D b f) D)
        (hlim : UniformJetLimit k D (fun n => pd D b (fn n)) (pd D b f)) :
        UniformJetLimit k D (fun n => pd D b (F ∘ fn n)) (pd D b (F ∘ f)) :=
      BnChainA.bnc09RpLoc_jet_congr
        (BnChainA.bnc09RpLoc_jet_mul hc hu hregn hn hreg h hcomp hlim)
        (fun n p hp => (positive_partial_comp hu hp
          ((hfn n).differentiableOn h1 p hp) (hdiff _ (hfnpos n p hp)) b).symm)
        (fun p hp => (positive_partial_comp hu hp
          (hf.differentiableOn h1 p hp) (hdiff _ (hfpos p hp)) b).symm)
    exact ⟨values hF.continuousOn hf.continuousOn hl.1,
      finish true (fun n => Calc.contDiffOn_partialU hu (hfn n))
        (Calc.contDiffOn_partialU hu hf) hl.2.1,
      finish false (fun n => Calc.contDiffOn_partialV hu (hfn n))
        (Calc.contDiffOn_partialV hu hf) hl.2.2⟩

/-- Graph node BNC09-07. The physical lapse
limit on a compact carrier supplies the uniform logarithmic lapse jets
needed for transport. -/
theorem bnc0907_log_lapse_jet_limit {D : Set (ℝ × ℝ)} (hc : IsCompact D)
    (hu : UniqueDiffOn ℝ D) {k : ℕ}
    {Ωn : ℕ → ℝ × ℝ → ℝ} {Ω : ℝ × ℝ → ℝ}
    (hΩn : ∀ n, ContDiffOn ℝ k (Ωn n) D) (hΩ : ContDiffOn ℝ k Ω D)
    (hposn : ∀ n p, p ∈ D → 0 < Ωn n p) (hpos : ∀ p ∈ D, 0 < Ω p)
    (hlim : UniformJetLimit k D Ωn Ω) :
    UniformJetLimit k D (fun n p => Real.log (Ωn n p)) (fun p => Real.log (Ω p)) :=
  positive_jet_comp hc hu hposn hpos
    (Real.contDiffOn_log.mono fun _ hx => ne_of_gt hx) hΩn hΩ hlim

end CriticalCollapse.BnChainD
