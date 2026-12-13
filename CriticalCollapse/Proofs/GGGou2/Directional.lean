module

public import CriticalCollapse.Proofs.GGGou2.RectangleRegularity
public import CriticalCollapse.Proofs.Calc.Schwarz
public import CriticalCollapse.Proofs.Goursat.GT17

@[expose] public section

namespace CriticalCollapse.GGGou2

open Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Graph node GG-GOU (GTCONT-GAPS L.111-113): Schwarz on a product for any
finite-dimensional real target, obtained from the landed scalar result by coordinates. -/
theorem schwarz_finite [FiniteDimensional ℝ E] {I J : Set ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected) (hJnt : J.Nontrivial)
    {g gu gv gvu : ℝ × ℝ → E} (hg : ContinuousOn g (I ×ˢ J))
    (hgu : ContinuousOn gu (I ×ˢ J)) (hgv : ContinuousOn gv (I ×ˢ J))
    (hgvu : ContinuousOn gvu (I ×ˢ J))
    (hdu : ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun s => g (s, p.2)) (gu p) I p.1)
    (hdv : ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun t => g (p.1, t)) (gv p) J p.2)
    (hdvu : ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun t => gu (p.1, t)) (gvu p) J p.2) :
    ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun s => gv (s, p.2)) (gvu p) I p.1 := by
  let e := (Module.finBasis ℝ E).equivFunL
  intro p hp
  have hcoord : ∀ i, HasDerivWithinAt (fun s => e (gv (s, p.2)) i) (e (gvu p) i) I p.1 := by
    intro i
    let L : E →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
    exact Calc.b0Schwarz_mixedPartials hI hJ hJnt
      (L.continuous.comp_continuousOn hg) (L.continuous.comp_continuousOn hgu)
      (L.continuous.comp_continuousOn hgv) (L.continuous.comp_continuousOn hgvu)
      (fun q hq => L.hasFDerivAt.comp_hasDerivWithinAt q.1 (hdu q hq))
      (fun q hq => L.hasFDerivAt.comp_hasDerivWithinAt q.2 (hdv q hq))
      (fun q hq => L.hasFDerivAt.comp_hasDerivWithinAt q.2 (hdvu q hq)) p hp
  have h := e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt p.1
    (hasDerivWithinAt_pi.mpr hcoord)
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using h

/-- Continuous pure `u` derivatives through order `n` (the pure words in
GTCONT-GAPS L.70, L.115-162). This is an unfrozen analysis carrier. -/
def URegular (I J : Set ℝ) : ℕ → (ℝ × ℝ → E) → Prop
  | 0, f => ContinuousOn f (I ×ˢ J)
  | n + 1, f => ContinuousOn f (I ×ˢ J) ∧ ∃ a : ℝ × ℝ → E,
      URegular I J n a ∧
      ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun u => f (u, p.2)) (a p) I p.1

/-- Graph node GG-GOU (GTCONT-GAPS L.70): pure regularity includes continuity. -/
theorem URegular.continuousOn {I J : Set ℝ} {n : ℕ} {f : ℝ × ℝ → E}
    (h : URegular I J n f) : ContinuousOn f (I ×ˢ J) := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

/-- Graph node GG-GOU (GTCONT-GAPS L.100-110): continuous linear maps preserve
continuous pure derivatives, with the same derivative order. -/
theorem URegular.clm {I J : Set ℝ} {n : ℕ} {f : ℝ × ℝ → E}
    (h : URegular I J n f) (L : E →L[ℝ] F) : URegular I J n (fun p => L (f p)) := by
  induction n generalizing f with
  | zero => exact L.continuous.comp_continuousOn h
  | succ n ih =>
    obtain ⟨hc, a, ha, hd⟩ := h
    exact ⟨L.continuous.comp_continuousOn hc, _, ih ha,
      fun p hp => L.hasFDerivAt.comp_hasDerivWithinAt p.1 (hd p hp)⟩

/-- Graph node GG-GOU (GTCONT-GAPS L.100-110): pairs of pure derivative jets
form the pure derivative jet of the pair. -/
theorem URegular.prodMk {I J : Set ℝ} {n : ℕ} {f : ℝ × ℝ → E} {g : ℝ × ℝ → F}
    (hf : URegular I J n f) (hg : URegular I J n g) :
    URegular I J n (fun p => (f p, g p)) := by
  induction n generalizing f g with
  | zero => exact ContinuousOn.prodMk hf hg
  | succ n ih =>
    obtain ⟨hfc, a, ha, hda⟩ := hf
    obtain ⟨hgc, b, hb, hdb⟩ := hg
    exact ⟨hfc.prodMk hgc, _, ih ha hb, fun p hp => (hda p hp).prodMk (hdb p hp)⟩

/-- Graph node GG-GOU (GTCONT-GAPS L.70): `C^n` provides continuous
pure `u` derivatives through order `n`, with actual one-sided slice derivatives. -/
theorem uRegular_of_contDiffOn {I J : Set ℝ} (hs : UniqueDiffOn ℝ (I ×ˢ J))
    {n : ℕ} {f : ℝ × ℝ → E} (hf : ContDiffOn ℝ n f (I ×ˢ J)) :
    URegular I J n f := by
  induction n generalizing f with
  | zero => exact hf.continuousOn
  | succ n ih =>
    let a := fun p => fderivWithin ℝ f (I ×ˢ J) p (1, 0)
    have ha : ContDiffOn ℝ n a (I ×ˢ J) :=
      (hf.fderivWithin hs (m := n) (by push_cast; exact le_rfl)).clm_apply contDiffOn_const
    refine ⟨hf.continuousOn, a, ih ha, fun p hp => ?_⟩
    have hline : HasDerivWithinAt (fun s : ℝ => (s, p.2)) (1, 0) I p.1 :=
      (hasDerivWithinAt_id p.1 I).prodMk (hasDerivWithinAt_const p.1 I p.2)
    exact (hf.differentiableOn (by simp) p hp).hasFDerivWithinAt.comp_hasDerivWithinAt
      p.1 hline (show MapsTo (fun s : ℝ => (s, p.2)) I (I ×ˢ J) from
        fun s hs' => ⟨hs', hp.2⟩)

/-- Graph node GG-GOU (GTCONT-GAPS L.70): lowering pure regularity by one order. -/
theorem URegular.of_succ {I J : Set ℝ} {n : ℕ} {f : ℝ × ℝ → E}
    (hf : URegular I J (n + 1) f) : URegular I J n f := by
  induction n generalizing f with
  | zero => exact hf.continuousOn
  | succ n ih =>
    obtain ⟨hc, a, ha, hd⟩ := hf
    exact ⟨hc, a, ih ha, hd⟩

/-- Graph node GG-GOU (GTCONT-GAPS L.111-113): the reflected Schwarz implication,
from `∂u(∂v g)` to `∂v(∂u g)`, including the boundary. -/
theorem schwarz_finite_reverse [FiniteDimensional ℝ E] {I J : Set ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected) (hInt : I.Nontrivial)
    {g gu gv guv : ℝ × ℝ → E} (hg : ContinuousOn g (I ×ˢ J))
    (hgu : ContinuousOn gu (I ×ˢ J)) (hgv : ContinuousOn gv (I ×ˢ J))
    (hguv : ContinuousOn guv (I ×ˢ J))
    (hdu : ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun s => g (s, p.2)) (gu p) I p.1)
    (hdv : ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun t => g (p.1, t)) (gv p) J p.2)
    (hduv : ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun s => gv (s, p.2)) (guv p) I p.1) :
    ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun t => gu (p.1, t)) (guv p) J p.2 := by
  have h := schwarz_finite (I := J) (J := I) hJ hI hInt
    (g := fun q => g (q.2, q.1)) (gu := fun q => gv (q.2, q.1))
    (gv := fun q => gu (q.2, q.1)) (gvu := fun q => guv (q.2, q.1))
    (hg.comp (Continuous.continuousOn (by fun_prop)) (fun q hq => ⟨hq.2, hq.1⟩))
    (hgv.comp (Continuous.continuousOn (by fun_prop)) (fun q hq => ⟨hq.2, hq.1⟩))
    (hgu.comp (Continuous.continuousOn (by fun_prop)) (fun q hq => ⟨hq.2, hq.1⟩))
    (hguv.comp (Continuous.continuousOn (by fun_prop)) (fun q hq => ⟨hq.2, hq.1⟩))
    (fun q hq => hdv (q.2, q.1) ⟨hq.2, hq.1⟩)
    (fun q hq => hdu (q.2, q.1) ⟨hq.2, hq.1⟩)
    (fun q hq => hduv (q.2, q.1) ⟨hq.2, hq.1⟩)
  exact fun p hp => h (p.2, p.1) ⟨hp.2, hp.1⟩

/-- Graph node GG-GOU (GTCONT-GAPS L.70): the `u` component of a full
within-domain derivative is an actual one-variable slice derivative. -/
theorem hasDerivWithinAt_sliceU {I J : Set ℝ} {f : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hp : p ∈ I ×ˢ J) (hf : DifferentiableWithinAt ℝ f (I ×ˢ J) p) :
    HasDerivWithinAt (fun u => f (u, p.2))
      (fderivWithin ℝ f (I ×ˢ J) p (1, 0)) I p.1 := by
  have hl : HasDerivWithinAt (fun s : ℝ => (s, p.2)) (1, 0) I p.1 :=
    (hasDerivWithinAt_id p.1 I).prodMk (hasDerivWithinAt_const p.1 I p.2)
  exact hf.hasFDerivWithinAt.comp_hasDerivWithinAt p.1 hl
    (show MapsTo (fun s : ℝ => (s, p.2)) I (I ×ˢ J) from fun s hs => ⟨hs, hp.2⟩)

/-- Graph node GG-GOU (GTCONT-GAPS L.70): regularity of the full `u` derivative. -/
theorem contDiffOn_sliceU {I J : Set ℝ} (hs : UniqueDiffOn ℝ (I ×ˢ J))
    {n : ℕ} {f : ℝ × ℝ → E} (hf : ContDiffOn ℝ (n + 1 : ℕ) f (I ×ˢ J)) :
    ContDiffOn ℝ n (fun p => fderivWithin ℝ f (I ×ˢ J) p (1, 0)) (I ×ˢ J) :=
  (hf.fderivWithin hs (m := n) (by push_cast; exact le_rfl)).clm_apply contDiffOn_const

/-- Graph node GG-GOU (GTCONT-GAPS Steps B-D, L.111-162): pure `u`
derivatives of order `n+1`, together with a `C^n` `v` derivative, give full `C^(n+1)`
regularity. Repeated Schwarz supplies every mixed word. -/
theorem contDiffOn_of_uRegular_and_vDerivative [FiniteDimensional ℝ E]
    {I J : Set ℝ} (hI : I.OrdConnected) (hJ : J.OrdConnected)
    (hInt : I.Nontrivial) (hint : (interior (I ×ˢ J)).Nonempty)
    {n : ℕ} {g H : ℝ × ℝ → E} (hg : URegular I J (n + 1) g)
    (hH : ContDiffOn ℝ n H (I ×ˢ J))
    (hdv : ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun t => g (p.1, t)) (H p) J p.2) :
    ContDiffOn ℝ (n + 1 : ℕ) g (I ×ˢ J) := by
  induction n generalizing g H with
  | zero =>
    obtain ⟨hc, a, ha, hd⟩ := hg
    exact contDiffOn_succ_of_slices (n := 0) hI.convex hJ.convex hint hc
      (contDiffOn_zero.mpr ha) hH hd hdv
  | succ n ih =>
    obtain ⟨hc, a, ha, hd⟩ := hg
    let Hu := fun p => fderivWithin ℝ H (I ×ˢ J) p (1, 0)
    have hs := uniqueDiffOn_convex (hI.convex.prod hJ.convex) hint
    have hHu : ContDiffOn ℝ n Hu (I ×ˢ J) := contDiffOn_sliceU hs hH
    have hHuD : ∀ p ∈ I ×ˢ J,
        HasDerivWithinAt (fun s => H (s, p.2)) (Hu p) I p.1 :=
      fun p hp => hasDerivWithinAt_sliceU hp (hH.differentiableOn (by simp) p hp)
    have hda := schwarz_finite_reverse hI hJ hInt hc ha.continuousOn hH.continuousOn
      hHu.continuousOn hd hdv hHuD
    have haC := ih ha hHu hda
    exact contDiffOn_succ_of_slices (n := n + 1) hI.convex hJ.convex hint hc haC hH hd hdv

end CriticalCollapse.GGGou2
