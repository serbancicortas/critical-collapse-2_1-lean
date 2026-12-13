module

public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section

namespace CriticalCollapse.BnChainB

open Set Function
open scoped ContDiff

/-- Graph node BNCD-CH, exact one-sided chain rules (BNCD-CLOSE §3.5).
Both domain and target may be closed chart sides. -/
theorem bncdCH_chain_rules {s t : Set ℝ} {x f : ℝ → ℝ}
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hx : ContDiffOn ℝ 3 x s) (hf : ContDiffOn ℝ 3 f t)
    (hmap : MapsTo x s t) {z : ℝ} (hz : z ∈ s) :
    derivWithin (f ∘ x) s z = derivWithin f t (x z)*derivWithin x s z ∧
    iteratedDerivWithin 2 (f ∘ x) s z =
      iteratedDerivWithin 2 f t (x z)*(derivWithin x s z)^2+
      derivWithin f t (x z)*iteratedDerivWithin 2 x s z ∧
    iteratedDerivWithin 3 (f ∘ x) s z =
      iteratedDerivWithin 3 f t (x z)*(derivWithin x s z)^3+
      3*iteratedDerivWithin 2 f t (x z)*iteratedDerivWithin 2 x s z*derivWithin x s z+
      derivWithin f t (x z)*iteratedDerivWithin 3 x s z := by
  exact ⟨derivWithin_comp z (hf.differentiableOn (by norm_num) _ (hmap hz))
    (hx.differentiableOn (by norm_num) _ hz) hmap,
    iteratedDerivWithin_comp_two ((hf.of_le (by norm_num)) _ (hmap hz))
      ((hx.of_le (by norm_num)) _ hz) ht hs hz hmap,
    iteratedDerivWithin_comp_three (hf _ (hmap hz)) (hx _ hz) ht hs hz hmap⟩

/-- Graph node BNCD-CH, quantitative Bell-polynomial estimate
(BNCD-CLOSE §3.5). The constant is fixed by the input bounds before
choosing a chart, scalar, or evaluation point. -/
theorem bncdCH_composition_bound (K M : ℝ) (hK : 0 ≤ K) (hM : 0 ≤ M)
    {s t : Set ℝ} {x f : ℝ → ℝ}
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hx : ContDiffOn ℝ 3 x s) (hf : ContDiffOn ℝ 3 f t)
    (hmap : MapsTo x s t)
    (hxB : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ z ∈ s,
      |iteratedDerivWithin j x s z| ≤ K)
    (hfB : ∀ j : ℕ, j ≤ 3 → ∀ y ∈ t,
      |iteratedDerivWithin j f t y| ≤ M) :
    ContDiffOn ℝ 3 (f ∘ x) s ∧
    ∀ j : ℕ, j ≤ 3 → ∀ z ∈ s,
      |iteratedDerivWithin j (f ∘ x) s z| ≤ 5*M*(K+1)^3 := by
  refine ⟨hf.comp hx hmap, ?_⟩
  intro j hj z hz
  have hf0 := hfB 0 (by omega) (x z) (hmap hz)
  have hf1 := hfB 1 (by omega) (x z) (hmap hz)
  have hf2 := hfB 2 (by omega) (x z) (hmap hz)
  have hf3 := hfB 3 (by omega) (x z) (hmap hz)
  have hx1 := hxB 1 (by omega) (by omega) z hz
  have hx2 := hxB 2 (by omega) (by omega) z hz
  have hx3 := hxB 3 (by omega) (by omega) z hz
  simp only [iteratedDerivWithin_zero, iteratedDerivWithin_one] at hf0 hf1 hx1
  have he := bncdCH_chain_rules hs ht hx hf hmap hz
  have hpow : 1 ≤ (K+1)^3 := one_le_pow₀ (show 1 ≤ K+1 by linarith)
  have hKp : K ≤ (K+1)^3 := by nlinarith [sq_nonneg K]
  have hK2 : K^2 ≤ (K+1)^3 := by nlinarith [sq_nonneg K]
  have hK3 : K^3 ≤ (K+1)^3 := by
    gcongr
    linarith
  interval_cases j
  · simp only [iteratedDerivWithin_zero]
    exact hf0.trans (by nlinarith)
  · simp only [iteratedDerivWithin_one]
    rw [he.1,abs_mul]
    exact (mul_le_mul hf1 hx1 (abs_nonneg _) hM).trans (by nlinarith)
  · rw [he.2.1]
    calc
      _ ≤ |iteratedDerivWithin 2 f t (x z)*(derivWithin x s z)^2|+
          |derivWithin f t (x z)*iteratedDerivWithin 2 x s z| := abs_add_le _ _
      _ ≤ M*K^2+M*K := by
        simp only [abs_mul,abs_pow]
        gcongr
      _ ≤ 5*M*(K+1)^3 := by nlinarith
  · rw [he.2.2]
    calc
      _ ≤ |iteratedDerivWithin 3 f t (x z)*(derivWithin x s z)^3|+
          |3*iteratedDerivWithin 2 f t (x z)*iteratedDerivWithin 2 x s z*derivWithin x s z|+
          |derivWithin f t (x z)*iteratedDerivWithin 3 x s z| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ M*K^3+3*M*K*K+M*K := by
        simp only [abs_mul,abs_pow,show |(3 : ℝ)| = 3 by norm_num]
        gcongr
      _ ≤ 5*M*(K+1)^3 := by nlinarith

/-- Graph node BNCD-CH, compact-interval jet bound (BNCD-CLOSE §3.5).
A fixed C3 function on a nondegenerate closed interval has bounded
within-interval jets through order three. -/
theorem bncdCH_compact_jet_bound {a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContDiffOn ℝ 3 f (Icc a b)) :
    ∃ M > 0, ∀ j : ℕ, j ≤ 3 → ∀ z ∈ Icc a b,
      |iteratedDerivWithin j f (Icc a b) z| ≤ M := by
  have hbound (i : Fin 4) : ∃ M > 0, ∀ z ∈ Icc a b,
      |iteratedDerivWithin i.val f (Icc a b) z| ≤ M := by
    have hc := (hf.continuousOn_iteratedDerivWithin
      (show (i.val : ℕ∞ω) ≤ 3 by exact_mod_cast (show i.val ≤ 3 by omega))
      (uniqueDiffOn_Icc hab)).abs
    obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr hab.le) hc
    refine ⟨|iteratedDerivWithin i.val f (Icc a b) z|+1, by positivity, ?_⟩
    intro y hy
    exact (hmax hy).trans (by linarith)
  choose M hM hMB using hbound
  refine ⟨∑ i, M i, Finset.sum_pos (fun i _ => hM i) Finset.univ_nonempty, ?_⟩
  intro j hj z hz
  let i : Fin 4 := ⟨j,by omega⟩
  exact (hMB i z hz).trans
    (Finset.single_le_sum (fun k _ => (hM k).le) (Finset.mem_univ i))

/-- Graph node BNCD-CH, logarithmic lapse correction (BNCD-CLOSE §3.5).
The uniform constant is chosen from K alone. Only four derivatives of the
coordinate are required, including at the one-sided chart endpoints. -/
theorem bncdCH_log_jacobian (K : ℝ) (hK : 1 ≤ K) :
    ∃ C > 0, ∀ (s : Set ℝ), UniqueDiffOn ℝ s → ∀ x : ℝ → ℝ,
      ContDiffOn ℝ 4 x s →
      (∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ z ∈ s,
        |iteratedDerivWithin j x s z| ≤ K) →
      (∀ z ∈ s, K⁻¹ ≤ derivWithin x s z) →
      ContDiffOn ℝ 3 (fun z => Real.log (derivWithin x s z)) s ∧
      ∀ j : ℕ, j ≤ 3 → ∀ z ∈ s,
        |iteratedDerivWithin j (fun y => Real.log (derivWithin x s y)) s z| ≤ C := by
  have hK0 : 0 < K := by linarith
  let a := 1/(K+1)
  let b := K+1
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by
    dsimp [a,b]
    apply (div_lt_iff₀ (by positivity : 0 < K+1)).mpr
    nlinarith
  have hlog : ContDiffOn ℝ 3 Real.log (Icc a b) :=
    contDiffOn_id.log (fun z hz => ne_of_gt (ha.trans_le hz.1))
  obtain ⟨L,hL,hLB⟩ := bncdCH_compact_jet_bound hab hlog
  refine ⟨5*L*(K+1)^3, by positivity, ?_⟩
  intro s hs x hx hxB hlower
  have hdx : ContDiffOn ℝ 3 (derivWithin x s) s :=
    hx.derivWithin hs (by norm_num)
  have hm : MapsTo (derivWithin x s) s (Icc a b) := by
    intro z hz
    have hfirst := hxB 1 (by omega) (by omega) z hz
    simp only [iteratedDerivWithin_one] at hfirst
    refine ⟨?_, (le_abs_self _).trans (hfirst.trans (by dsimp [b]; linarith))⟩
    have hlo : a ≤ K⁻¹ := by
      dsimp [a]
      simpa only [one_div] using
        (one_div_le_one_div_of_le hK0 (show K ≤ K+1 by linarith))
    exact hlo.trans (hlower z hz)
  have hdB : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ z ∈ s,
      |iteratedDerivWithin j (derivWithin x s) s z| ≤ K := by
    intro j hj1 hj3 z hz
    rw [← iteratedDerivWithin_succ']
    exact hxB (j+1) (by omega) (by omega) z hz
  exact bncdCH_composition_bound K L hK0.le hL.le hs
    (uniqueDiffOn_Icc hab) hdx hlog hm hdB hLB

/-- Graph node BNCD-CH, pure scalar and logarithmic lapse transfer
(BNCD-CLOSE §3.5). The lapse correction is included directly in the
conclusion; the constant depends only on the chart and field bounds. -/
theorem bncdCH_scalar_lapse (K M : ℝ) (hK : 1 ≤ K) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (s t : Set ℝ), UniqueDiffOn ℝ s → UniqueDiffOn ℝ t →
      ∀ x f ell : ℝ → ℝ,
      ContDiffOn ℝ 4 x s → ContDiffOn ℝ 3 f t → ContDiffOn ℝ 3 ell t →
      MapsTo x s t →
      (∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ z ∈ s,
        |iteratedDerivWithin j x s z| ≤ K) →
      (∀ z ∈ s, K⁻¹ ≤ derivWithin x s z) →
      (∀ j : ℕ, j ≤ 3 → ∀ y ∈ t,
        |iteratedDerivWithin j f t y| ≤ M ∧ |iteratedDerivWithin j ell t y| ≤ M) →
      ContDiffOn ℝ 3 (f ∘ x) s ∧
      ContDiffOn ℝ 3 (fun z => ell (x z)+Real.log (derivWithin x s z)) s ∧
      ∀ j : ℕ, j ≤ 3 → ∀ z ∈ s,
        |iteratedDerivWithin j (f ∘ x) s z| ≤ C ∧
        |iteratedDerivWithin j (fun y => ell (x y)+Real.log (derivWithin x s y)) s z| ≤ C := by
  obtain ⟨L,hL,hlog⟩ := bncdCH_log_jacobian K hK
  let A := 5*M*(K+1)^3
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A+L,by positivity,?_⟩
  intro s t hs ht x f ell hx hf hell hm hxB hlower hfield
  have hx3 : ContDiffOn ℝ 3 x s := hx.of_le (by norm_num)
  have hxB3 : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ z ∈ s,
      |iteratedDerivWithin j x s z| ≤ K := by
    intro j hj1 hj3 z hz
    exact hxB j hj1 (by omega) z hz
  obtain ⟨hfcomp,hfB⟩ := bncdCH_composition_bound K M (by linarith) hM
    hs ht hx3 hf hm hxB3 (fun j hj z hz => (hfield j hj z hz).1)
  obtain ⟨hellcomp,hellB⟩ := bncdCH_composition_bound K M (by linarith) hM
    hs ht hx3 hell hm hxB3 (fun j hj z hz => (hfield j hj z hz).2)
  obtain ⟨hlc,hlB⟩ := hlog s hs x hx hxB hlower
  refine ⟨hfcomp,hellcomp.add hlc,?_⟩
  intro j hj z hz
  refine ⟨(hfB j hj z hz).trans (by dsimp [A]; linarith),?_⟩
  rw [show (fun y => ell (x y)+Real.log (derivWithin x s y)) =
    (ell ∘ x)+(fun y => Real.log (derivWithin x s y)) from rfl,
    iteratedDerivWithin_add hz hs
      ((hellcomp.of_le (by exact_mod_cast hj)) z hz)
      ((hlc.of_le (by exact_mod_cast hj)) z hz)]
  exact (abs_add_le _ _).trans (add_le_add (hellB j hj z hz) (hlB j hj z hz))

end CriticalCollapse.BnChainB
