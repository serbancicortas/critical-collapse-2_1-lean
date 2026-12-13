module

public import CriticalCollapse.Proofs.BnChainA.JetAlgebra
public import CriticalCollapse.Proofs.BnChainA.WaveJetLimit
public import CriticalCollapse.Proofs.CtxHol.System

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology Goursat GtCt14 Loc4Thm171

/-- Graph node BNC09-Rp-LOC#limit-c3, metric transport convergence
: integration along a fixed closed rectangle
preserves uniform convergence, uniformly in the variable endpoint.
The proof uses the actual interval integral, including reversed edges. -/
theorem bnc09RpLoc_vertical_integral_limit {a b d e : ℝ}
    {Fn : ℕ → ℝ × ℝ → ℝ} {F : ℝ × ℝ → ℝ}
    (hFn : ∀ n, ContinuousOn (Fn n) (uIcc a b ×ˢ uIcc d e))
    (hF : ContinuousOn F (uIcc a b ×ˢ uIcc d e))
    (hl : TendstoUniformlyOn Fn F atTop (uIcc a b ×ˢ uIcc d e)) :
    TendstoUniformlyOn (fun n p => ∫ t in d..p.2, Fn n (p.1,t))
      (fun p => ∫ t in d..p.2, F (p.1,t)) atTop (uIcc a b ×ˢ uIcc d e) := by
  let L := |e-d|
  have hL : 0 ≤ L := abs_nonneg _
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  let B := δ/(2*(L+1))
  have hB : 0 < B := by dsimp [B]; positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl B hB] with n hn
  intro p hp
  have hm : MapsTo (fun t : ℝ => (p.1,t)) (uIcc d p.2) (uIcc a b ×ˢ uIcc d e) := by
    intro t ht
    exact ⟨hp.1,uIcc_subset_uIcc left_mem_uIcc hp.2 ht⟩
  have ci : IntervalIntegrable (fun t => Fn n (p.1,t)) MeasureTheory.volume d p.2 :=
    ((hFn n).comp (by fun_prop) hm).intervalIntegrable
  have cj : IntervalIntegrable (fun t => F (p.1,t)) MeasureTheory.volume d p.2 :=
    (hF.comp (by fun_prop) hm).intervalIntegrable
  have hlen : |p.2-d| ≤ L := by
    by_cases hde : d ≤ e
    · have hh : d ≤ p.2 ∧ p.2 ≤ e := by simpa [uIcc_of_le hde] using hp.2
      dsimp [L]
      rw [abs_of_nonneg (by linarith : 0 ≤ p.2-d),abs_of_nonneg (by linarith : 0 ≤ e-d)]
      linarith
    · have hh : e ≤ p.2 ∧ p.2 ≤ d := by simpa [uIcc_of_ge (le_of_not_ge hde)] using hp.2
      dsimp [L]
      rw [abs_of_nonpos (by linarith : p.2-d ≤ 0),abs_of_nonpos (by linarith : e-d ≤ 0)]
      linarith
  have hb : ‖∫ t in d..p.2, Fn n (p.1,t)-F (p.1,t)‖ ≤ B*L := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const _).trans
      (mul_le_mul_of_nonneg_left hlen hB.le)
    intro t ht
    have hh := hn (p.1,t) (hm (uIoc_subset_uIcc ht))
    simpa only [Real.dist_eq,Real.norm_eq_abs,abs_sub_comm] using hh.le
  have hbound : B*L < δ := by
    dsimp [B]
    have hd : 0 < 2*(L+1) := by positivity
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ hd).mpr (by nlinarith)
  rw [dist_comm,Real.dist_eq,← Real.norm_eq_abs,← intervalIntegral.integral_sub ci cj]
  exact hb.trans_lt hbound

/-- Graph node BNC09-Rp-LOC#limit-c3, pure metric transports
: the actual wave equation and convergent
prescribed pure edge derivatives yield uniform limits of both pure
top derivatives. The forcing and its derivatives are the literal ones. -/
theorem bnc09RpLoc_wave_pure_limits {a b d e : ℝ}
    (hab : a ≠ b) (hde : d ≠ e) {k : ℕ}
    {fn Hn : ℕ → ℝ × ℝ → ℝ} {H : ℝ × ℝ → ℝ} {Eu Ev : ℝ → ℝ}
    (hfn : ∀ n, ContDiffOn ℝ (k+1 : ℕ) (fn n) (uIcc a b ×ˢ uIcc d e))
    (hfn2 : ∀ n, ContDiffOn ℝ 2 (fn n) (uIcc a b ×ˢ uIcc d e))
    (hHn : ∀ n, ContDiffOn ℝ k (Hn n) (uIcc a b ×ˢ uIcc d e))
    (hH : ContDiffOn ℝ k H (uIcc a b ×ˢ uIcc d e))
    (heq : ∀ n, EqOn (partialU (uIcc a b ×ˢ uIcc d e)
      (partialV (uIcc a b ×ˢ uIcc d e) (fn n))) (Hn n) (uIcc a b ×ˢ uIcc d e))
    (lh : UniformJetLimit k (uIcc a b ×ˢ uIcc d e) Hn H)
    (lu : TendstoUniformlyOn (fun n => iteratedDerivWithin (k+1)
      (fun u => fn n (u,d)) (uIcc a b)) Eu atTop (uIcc a b))
    (lv : TendstoUniformlyOn (fun n => iteratedDerivWithin (k+1)
      (fun v => fn n (a,v)) (uIcc d e)) Ev atTop (uIcc d e)) :
    (∃ U, TendstoUniformlyOn (fun n => (partialU (uIcc a b ×ˢ uIcc d e))^[k+1] (fn n))
      U atTop (uIcc a b ×ˢ uIcc d e)) ∧
    (∃ V, TendstoUniformlyOn (fun n => (partialV (uIcc a b ×ˢ uIcc d e))^[k+1] (fn n))
      V atTop (uIcc a b ×ˢ uIcc d e)) := by
  let Q := uIcc a b ×ˢ uIcc d e
  have hu : UniqueDiffOn ℝ Q := uniqueDiffOn_convex
    ((convex_uIcc _ _).prod (convex_uIcc _ _)) (GGGou2.rectangle_interior_nonempty hab hde)
  have pureU {j : ℕ} {an : ℕ → ℝ × ℝ → ℝ} {A : ℝ × ℝ → ℝ}
      (hl : UniformJetLimit j Q an A) : TendstoUniformlyOn
      (fun n => (partialU Q)^[j] (an n)) ((partialU Q)^[j] A) atTop Q := by
    induction j generalizing an A with
    | zero => exact hl
    | succ j ih => simpa only [Function.iterate_succ_apply] using ih hl.2.1
  have pureV {j : ℕ} {an : ℕ → ℝ × ℝ → ℝ} {A : ℝ × ℝ → ℝ}
      (hl : UniformJetLimit j Q an A) : TendstoUniformlyOn
      (fun n => (partialV Q)^[j] (an n)) ((partialV Q)^[j] A) atTop Q := by
    induction j generalizing an A with
    | zero => exact hl
    | succ j ih => simpa only [Function.iterate_succ_apply] using ih hl.2.2
  have cUn (n : ℕ) : ContinuousOn ((partialU Q)^[k] (Hn n)) Q :=
    (Loc4.contDiffOn_iterate_dirD (e := (1,0)) hu k 0 (by simpa only [Nat.zero_add] using hHn n)).continuousOn
  have cU : ContinuousOn ((partialU Q)^[k] H) Q :=
    (Loc4.contDiffOn_iterate_dirD (e := (1,0)) hu k 0 (by simpa only [Nat.zero_add] using hH)).continuousOn
  have cVn (n : ℕ) : ContinuousOn ((partialV Q)^[k] (Hn n)) Q :=
    (Calc.contDiffOn_iterate_partialV hu k 0 (by simpa only [Nat.zero_add] using hHn n)).continuousOn
  have cV : ContinuousOn ((partialV Q)^[k] H) Q :=
    (Calc.contDiffOn_iterate_partialV hu k 0 (by simpa only [Nat.zero_add] using hH)).continuousOn
  have iU := bnc09RpLoc_vertical_integral_limit cUn cU (pureU lh)
  have cVns (n : ℕ) : ContinuousOn (fun p => (partialV Q)^[k] (Hn n) (p.2,p.1))
      (uIcc d e ×ˢ uIcc a b) :=
    (cVn n).comp (by fun_prop) (fun _ hp => ⟨hp.2,hp.1⟩)
  have cVs : ContinuousOn (fun p => (partialV Q)^[k] H (p.2,p.1))
      (uIcc d e ×ˢ uIcc a b) :=
    cV.comp (by fun_prop) (fun _ hp => ⟨hp.2,hp.1⟩)
  have lVs : TendstoUniformlyOn (fun n p => (partialV Q)^[k] (Hn n) (p.2,p.1))
      (fun p => (partialV Q)^[k] H (p.2,p.1)) atTop (uIcc d e ×ˢ uIcc a b) :=
    ((pureV lh).comp Prod.swap).mono (fun _ hp => ⟨hp.2,hp.1⟩)
  have iV := bnc09RpLoc_vertical_integral_limit cVns cVs lVs
  have iV' := (iV.comp Prod.swap).mono (s' := Q) (fun _ hp => ⟨hp.2,hp.1⟩)
  have eU := (lu.comp Prod.fst).mono (s' := Q) (fun _ hp => hp.1)
  have eV := (lv.comp Prod.snd).mono (s' := Q) (fun _ hp => hp.2)
  constructor
  · refine ⟨_,(eU.add iU).congr (Eventually.of_forall (fun n p hp => ?_))⟩
    exact (CtxHol.ctxHol_wave_transportU hab hde (hfn n) (hfn2 n) (hHn n) (heq n) p hp).symm
  · refine ⟨_,(eV.add iV').congr (Eventually.of_forall (fun n p hp => ?_))⟩
    exact (CtxHol.ctxHol_wave_transportV hab hde (hfn n) (hfn2 n) (hHn n) (heq n) p hp).symm

end CriticalCollapse.BnChainA
