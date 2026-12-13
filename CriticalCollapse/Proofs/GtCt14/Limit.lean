module

public import CriticalCollapse.Proofs.CextO.PartialExtension
public import CriticalCollapse.Proofs.Calc.OneSide
public import CriticalCollapse.Proofs.Calc.PartialCalc

/-!
# GT-CT-14, step 1: closedness of the ball under uniform convergence of jets

 (step 1): the set `𝔅` is closed in the product of the `C³`, `C²`,
`C²` sup-norms, and the Banach fixed point (step 5, L.362) needs this completeness. The analytic
input is the classical statement that on a closed convex carrier `T ⊆ closure (interior T)` a
sequence of `Cⁿ(T)` functions (within-`T` derivatives) whose coordinate partials up to
order `n` are uniformly Cauchy converges to a `Cⁿ(T)` function, with the partials converging to
the partials of the limit.
-/

@[expose] public section

namespace CriticalCollapse.GtCt14

open Set Filter Topology CextO

/-- Linearity of the reconstructed derivative in its two coordinates. -/
theorem derivativeFromPartials_sub (a b a' b' : ℝ) :
    derivativeFromPartials a b - derivativeFromPartials a' b' =
      derivativeFromPartials (a - a') (b - b') := by
  ext <;> simp [derivativeFromPartials]

/-- Continuity of the reconstructed derivative field. -/
theorem continuousOn_derivativeFromPartials {T : Set (ℝ × ℝ)} {gU gV : ℝ × ℝ → ℝ}
    (hU : ContinuousOn gU T) (hV : ContinuousOn gV T) :
    ContinuousOn (fun p => derivativeFromPartials (gU p) (gV p)) T :=
  (hU.smul continuousOn_const).add (hV.smul continuousOn_const)

/-- Uniform convergence of the two partials gives uniform convergence of the reconstructed
derivatives. -/
theorem tendstoUniformlyOn_derivativeFromPartials {s : Set (ℝ × ℝ)}
    {aU aV : ℕ → ℝ × ℝ → ℝ} {gU gV : ℝ × ℝ → ℝ}
    (hU : TendstoUniformlyOn aU gU atTop s) (hV : TendstoUniformlyOn aV gV atTop s) :
    TendstoUniformlyOn (fun k p => derivativeFromPartials (aU k p) (aV k p))
      (fun p => derivativeFromPartials (gU p) (gV p)) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at hU hV ⊢
  intro ε hε
  filter_upwards [hU (ε / 4) (by positivity), hV (ε / 4) (by positivity)] with k hk1 hk2 p hp
  have h1 := hk1 p hp
  have h2 := hk2 p hp
  rw [Real.dist_eq] at h1 h2
  rw [dist_eq_norm, derivativeFromPartials_sub]
  have := norm_derivativeFromPartials_le (M := ε / 4) (by positivity) h1.le h2.le
  linarith

/-- First-order limit step (closedness of `𝔅`): if `C¹(T)` functions
converge uniformly on `T` and both within-`T` partials converge uniformly to continuous limits,
then the limit has the reconstructed derivative within `T` at every point of `T`. -/
theorem hasFDerivWithinAt_of_uniformLimit {T : Set (ℝ × ℝ)} (hconv : Convex ℝ T)
    (hcl : T ⊆ closure (interior T))
    {fs : ℕ → ℝ × ℝ → ℝ} {f gU gV : ℝ × ℝ → ℝ}
    (hfs : ∀ k, ContDiffOn ℝ 1 (fs k) T)
    (hf : TendstoUniformlyOn fs f atTop T)
    (hgU : TendstoUniformlyOn (fun k => partialU T (fs k)) gU atTop T)
    (hgV : TendstoUniformlyOn (fun k => partialV T (fs k)) gV atTop T)
    (hcU : ContinuousOn gU T) (hcV : ContinuousOn gV T) {p : ℝ × ℝ} (hp : p ∈ T) :
    HasFDerivWithinAt f (derivativeFromPartials (gU p) (gV p)) T p := by
  have hsT : interior T ⊆ T := interior_subset
  have hder : ∀ k, ∀ x ∈ interior T, HasFDerivAt (fs k)
      (derivativeFromPartials (partialU T (fs k) x) (partialV T (fs k) x)) x := by
    intro k x hx
    rw [derivativeFromPartials_eq]
    have hd : DifferentiableWithinAt ℝ (fs k) T x :=
      (hfs k).differentiableOn one_ne_zero x (hsT hx)
    exact hd.hasFDerivWithinAt.hasFDerivAt (mem_interior_iff_mem_nhds.mp hx)
  have hint : ∀ x ∈ interior T, HasFDerivAt f (derivativeFromPartials (gU x) (gV x)) x := by
    intro x hx
    exact hasFDerivAt_of_tendstoUniformlyOn isOpen_interior
      ((tendstoUniformlyOn_derivativeFromPartials hgU hgV).mono hsT) hder
      (fun y hy => hf.tendsto_at (hsT hy)) hx
  have hfc : ContinuousOn f T :=
    hf.continuousOn (Frequently.of_forall fun k => (hfs k).continuousOn)
  exact Calc.hasFDerivWithinAt_of_continuousOn_extension hconv.interior hsT hcl hint hfc
    (continuousOn_derivativeFromPartials hcU hcV) hp

/-- Identification of the partials of the limit. -/
theorem partials_of_uniformLimit {T : Set (ℝ × ℝ)} (hconv : Convex ℝ T)
    (hu : UniqueDiffOn ℝ T) (hcl : T ⊆ closure (interior T))
    {fs : ℕ → ℝ × ℝ → ℝ} {f gU gV : ℝ × ℝ → ℝ}
    (hfs : ∀ k, ContDiffOn ℝ 1 (fs k) T)
    (hf : TendstoUniformlyOn fs f atTop T)
    (hgU : TendstoUniformlyOn (fun k => partialU T (fs k)) gU atTop T)
    (hgV : TendstoUniformlyOn (fun k => partialV T (fs k)) gV atTop T)
    (hcU : ContinuousOn gU T) (hcV : ContinuousOn gV T) {p : ℝ × ℝ} (hp : p ∈ T) :
    partialU T f p = gU p ∧ partialV T f p = gV p := by
  have h := (hasFDerivWithinAt_of_uniformLimit hconv hcl hfs hf hgU hgV hcU hcV hp).fderivWithin
    (hu p hp)
  constructor
  · simp [partialU, h, derivativeFromPartials]
  · simp [partialV, h, derivativeFromPartials]

/-- Uniform convergence on `T` of all ordered within-`T` coordinate partials of order `≤ n`
of `fs k` to the corresponding partials of `f` (the convergence of,
"the product of the `C³`, `C²`, `C²` sup-norms"). -/
def UniformJetLimit : ℕ → Set (ℝ × ℝ) → (ℕ → ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) → Prop
  | 0, T, fs, f => TendstoUniformlyOn fs f atTop T
  | n + 1, T, fs, f => TendstoUniformlyOn fs f atTop T ∧
      UniformJetLimit n T (fun k => partialU T (fs k)) (partialU T f) ∧
      UniformJetLimit n T (fun k => partialV T (fs k)) (partialV T f)

/-- All ordered within-`T` coordinate partials of order `≤ n` are uniformly Cauchy on `T`. -/
def UniformJetCauchy : ℕ → Set (ℝ × ℝ) → (ℕ → ℝ × ℝ → ℝ) → Prop
  | 0, T, fs => UniformCauchySeqOn fs atTop T
  | n + 1, T, fs => UniformCauchySeqOn fs atTop T ∧
      UniformJetCauchy n T (fun k => partialU T (fs k)) ∧
      UniformJetCauchy n T (fun k => partialV T (fs k))

theorem UniformJetLimit.tendsto {n : ℕ} {T : Set (ℝ × ℝ)} {fs : ℕ → ℝ × ℝ → ℝ}
    {f : ℝ × ℝ → ℝ} (h : UniformJetLimit n T fs f) : TendstoUniformlyOn fs f atTop T := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem UniformJetCauchy.cauchy {n : ℕ} {T : Set (ℝ × ℝ)} {fs : ℕ → ℝ × ℝ → ℝ}
    (h : UniformJetCauchy n T fs) : UniformCauchySeqOn fs atTop T := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

/-- Only the values on `T` of the limit matter. -/
theorem UniformJetLimit.congr {T : Set (ℝ × ℝ)} :
    ∀ {n : ℕ} {fs : ℕ → ℝ × ℝ → ℝ} {f g : ℝ × ℝ → ℝ},
      UniformJetLimit n T fs f → EqOn f g T → UniformJetLimit n T fs g
  | 0, _, _, _, h, he => h.congr_right he
  | n + 1, _, _, _, h, he =>
      ⟨h.1.congr_right he,
        UniformJetLimit.congr (n := n) h.2.1 (fun _ hx => Calc.partialU_congr he hx),
        UniformJetLimit.congr (n := n) h.2.2 (fun _ hx => Calc.partialV_congr he hx)⟩

/-- Pointwise limit of a uniformly Cauchy sequence. -/
theorem exists_tendstoUniformlyOn_of_uniformCauchy {T : Set (ℝ × ℝ)} {fs : ℕ → ℝ × ℝ → ℝ}
    (h : UniformCauchySeqOn fs atTop T) : ∃ f : ℝ × ℝ → ℝ, TendstoUniformlyOn fs f atTop T := by
  refine ⟨fun p => limUnder atTop (fun k => fs k p), ?_⟩
  exact h.tendstoUniformlyOn_of_tendsto fun p hp => (h.cauchySeq hp).tendsto_limUnder

/-- (closedness / completeness behind step 1): a sequence of `Cⁿ(T)`
functions whose ordered partials of order `≤ n` are uniformly Cauchy on `T` has a `Cⁿ(T)` limit,
with every ordered partial of order `≤ n` converging uniformly to that of the limit. -/
theorem exists_contDiffOn_uniformJetLimit {T : Set (ℝ × ℝ)} (hconv : Convex ℝ T)
    (hu : UniqueDiffOn ℝ T) (hcl : T ⊆ closure (interior T)) :
    ∀ (n : ℕ) (fs : ℕ → ℝ × ℝ → ℝ), (∀ k, ContDiffOn ℝ n (fs k) T) →
      UniformJetCauchy n T fs → ∃ f, ContDiffOn ℝ n f T ∧ UniformJetLimit n T fs f
  | 0, fs, hfs, hc => by
      obtain ⟨f, hf⟩ := exists_tendstoUniformlyOn_of_uniformCauchy (UniformJetCauchy.cauchy hc)
      refine ⟨f, ?_, hf⟩
      have h0 : ContinuousOn f T :=
        hf.continuousOn (Frequently.of_forall fun k => (hfs k).continuousOn)
      exact_mod_cast contDiffOn_zero.mpr h0
  | n + 1, fs, hfs, hc => by
      obtain ⟨hc0, hcU, hcV⟩ := hc
      obtain ⟨gU, hgUc, hgU⟩ := exists_contDiffOn_uniformJetLimit hconv hu hcl n
        (fun k => partialU T (fs k)) (fun k => Calc.contDiffOn_partialU hu (hfs k)) hcU
      obtain ⟨gV, hgVc, hgV⟩ := exists_contDiffOn_uniformJetLimit hconv hu hcl n
        (fun k => partialV T (fs k)) (fun k => Calc.contDiffOn_partialV hu (hfs k)) hcV
      obtain ⟨f, hf⟩ := exists_tendstoUniformlyOn_of_uniformCauchy hc0
      have hfs1 : ∀ k, ContDiffOn ℝ 1 (fs k) T := fun k =>
        (hfs k).of_le (by exact_mod_cast Nat.le_add_left 1 n)
      have hd : ∀ p ∈ T, HasFDerivWithinAt f (derivativeFromPartials (gU p) (gV p)) T p :=
        fun p hp => hasFDerivWithinAt_of_uniformLimit hconv hcl hfs1 hf hgU.tendsto hgV.tendsto
          hgUc.continuousOn hgVc.continuousOn hp
      have hpar : ∀ p ∈ T, partialU T f p = gU p ∧ partialV T f p = gV p :=
        fun p hp => partials_of_uniformLimit hconv hu hcl hfs1 hf hgU.tendsto hgV.tendsto
          hgUc.continuousOn hgVc.continuousOn hp
      have hCG : ContDiffOn ℝ n (fun p => derivativeFromPartials (gU p) (gV p)) T :=
        (hgUc.smul contDiffOn_const).add (hgVc.smul contDiffOn_const)
      refine ⟨f, ?_, hf, hgU.congr fun p hp => (hpar p hp).1.symm,
        hgV.congr fun p hp => (hpar p hp).2.symm⟩
      have horder : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by simp
      rw [horder, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hu]
      exact ⟨by simp, _, hCG, hd⟩

end CriticalCollapse.GtCt14
