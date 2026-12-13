module

public import Mathlib

@[expose] public section

/-!
# External nodes `EXT:banach-fixed-point`, `EXT:arzela-ascoli`, `EXT:ivt`

Each theorem is a wrapper, proved from Mathlib, stating the node's SOURCE_CONCLUSION directly.
-/

namespace CriticalCollapse
namespace Ext154

open Set Filter Topology Function
open scoped NNReal

/-- Graph node EXT:banach-fixed-point (external:textbook#banach-fixed-point): a contraction
`f` (Lipschitz constant `K < 1`) of a nonempty complete metric space has a unique fixed point.
(Nonemptiness is part of the textbook statement; the empty space has no fixed point.) -/
theorem extBanachFixedPoint {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {K : ℝ≥0} (hK : K < 1) {f : X → X} (hf : LipschitzWith K f) :
    ∃! x, f x = x := by
  have hc : ContractingWith K f := ⟨hK, hf⟩
  refine ⟨ContractingWith.fixedPoint f hc, ContractingWith.fixedPoint_isFixedPt hc, ?_⟩
  intro y hy
  exact ContractingWith.fixedPoint_unique hc hy

/-- Graph node EXT:banach-fixed-point (as used by BNC09-00, GT-CT-14, CTX-VC, LOC4-THM):
the fixed point is unique and every Picard iterate sequence `f^[n] x₀` converges to it. -/
theorem extBanachFixedPoint_iterates {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {K : ℝ≥0} (hK : K < 1) {f : X → X} (hf : LipschitzWith K f) :
    ∃ x, f x = x ∧ (∀ y, f y = y → y = x) ∧ ∀ x₀, Tendsto (fun n => f^[n] x₀) atTop (𝓝 x) := by
  have hc : ContractingWith K f := ⟨hK, hf⟩
  refine ⟨ContractingWith.fixedPoint f hc, ContractingWith.fixedPoint_isFixedPt hc,
    fun y hy => ContractingWith.fixedPoint_unique hc hy, fun x₀ => ?_⟩
  exact ContractingWith.tendsto_iterate_fixedPoint hc x₀

/-- Graph node EXT:banach-fixed-point (closed-set form, as used for the closed balls `B`, `B(M)`,
`B'` of GT-CT-14, LOC4-THM, BNC09-00): a self-map `f` of a nonempty complete subset `s` of a
metric space with `Lipschitz` constant `K < 1` on `s` has a unique fixed point in `s`, and every
Picard iterate sequence started in `s` converges to it. -/
theorem extBanachFixedPoint_on {X : Type*} [MetricSpace X] {s : Set X} (hs : IsComplete s)
    (hne : s.Nonempty) {K : ℝ≥0} (hK : K < 1) {f : X → X} (hmaps : MapsTo f s s)
    (hf : LipschitzOnWith K f s) :
    ∃! x, x ∈ s ∧ f x = x ∧ ∀ x₀ ∈ s, Tendsto (fun n => f^[n] x₀) atTop (𝓝 x) := by
  have hc : ContractingWith K (hmaps.restrict f s s) := ⟨hK, hf.mapsToRestrict hmaps⟩
  obtain ⟨x₁, hx₁⟩ := hne
  obtain ⟨y, hys, hfy, hty, -⟩ := ContractingWith.exists_fixedPoint' hs hmaps hc hx₁
    (edist_ne_top _ _)
  have hconv : ∀ x₀ ∈ s, Tendsto (fun n => f^[n] x₀) atTop (𝓝 y) := by
    intro x₀ hx₀
    obtain ⟨y', hys', hfy', hty', -⟩ := ContractingWith.exists_fixedPoint' hs hmaps hc hx₀
      (edist_ne_top _ _)
    have : y' = y := by
      have := hf.dist_le_mul y' hys' y hys
      have hd : dist y' y ≤ K * dist y' y := by
        simpa [hfy.eq, hfy'.eq] using this
      have h0 : 0 ≤ dist y' y := dist_nonneg
      have : dist y' y = 0 := by
        by_contra hne
        have hpos : 0 < dist y' y := lt_of_le_of_ne h0 (Ne.symm hne)
        have : (K : ℝ) < 1 := by exact_mod_cast hK
        nlinarith
      exact dist_eq_zero.1 this
    exact this ▸ hty'
  refine ⟨y, ⟨hys, hfy, hconv⟩, ?_⟩
  rintro z ⟨hzs, hfz, -⟩
  have := hf.dist_le_mul z hzs y hys
  have hd : dist z y ≤ K * dist z y := by simpa [hfy.eq, hfz] using this
  have hK' : (K : ℝ) < 1 := by exact_mod_cast hK
  have h0 : 0 ≤ dist z y := dist_nonneg
  have : dist z y = 0 := by
    by_contra hne
    have hpos : 0 < dist z y := lt_of_le_of_ne h0 (Ne.symm hne)
    nlinarith
  exact dist_eq_zero.1 this

/-- Graph node EXT:arzela-ascoli (external:textbook#arzela-ascoli): a uniformly bounded,
equicontinuous sequence of continuous functions on a compact set `K` (values in a proper metric
normed space, e.g. `ℝⁿ`) has a uniformly convergent subsequence; the limit is continuous on `K`.
Equicontinuity is pointwise (`∀ x ∈ K, ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ y ∈ K, dist y x < δ → ...`),
which on compact `K` is equivalent to the uniform ε-δ form. -/
theorem extArzelaAscoli {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E]
    [ProperSpace E] {K : Set X} (hK : IsCompact K) (f : ℕ → X → E)
    (hcont : ∀ n, ContinuousOn (f n) K)
    (hbdd : ∃ C : ℝ, ∀ n, ∀ x ∈ K, ‖f n x‖ ≤ C)
    (hequi : ∀ x ∈ K, ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ y ∈ K, dist y x < δ → dist (f n y) (f n x) < ε) :
    ∃ (φ : ℕ → ℕ) (g : X → E), StrictMono φ ∧ ContinuousOn g K ∧
      TendstoUniformlyOn (fun n => f (φ n)) g atTop K := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  obtain ⟨C, hC⟩ := hbdd
  let F : ℕ → (BoundedContinuousFunction K E) := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨fun x => f n x, (hcont n).domRestrict⟩
  have hF : ∀ n (x : K), F n x = f n x := fun n x => rfl
  have hequiF : Equicontinuous (fun n (x : K) => F n x) := by
    intro x₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hequi x₀ x₀.2 ε hε
    filter_upwards [Metric.ball_mem_nhds x₀ hδ] with y hy
    intro n
    rw [dist_comm]
    exact h n y y.2 hy
  set A : Set (BoundedContinuousFunction K E) := range F with hA
  have hcomp : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : E) C)
      (isCompact_closedBall _ _) A ?_ ?_
    · rintro g x ⟨n, rfl⟩
      simpa [hF] using hC n x x.2
    · have h := hequiF.comp (fun g : A => Classical.choose g.2)
      convert h using 2 with g
      funext x
      exact (DFunLike.congr_fun (Classical.choose_spec g.2) x).symm
  obtain ⟨G, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (x := fun n => F n)
    (fun n => subset_closure ⟨n, rfl⟩)
  refine ⟨φ, fun x => if h : x ∈ K then G ⟨x, h⟩ else 0, hφ, ?_, ?_⟩
  · have : ContinuousOn (fun x => if h : x ∈ K then G ⟨x, h⟩ else 0) K := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : K.domRestrict (fun x => if h : x ∈ K then G ⟨x, h⟩ else 0) = G := by
        funext x; simp [Set.domRestrict, x.2]
      rw [this]; exact G.continuous
    exact this
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have := (Metric.tendsto_atTop.1 hlim) ε hε
    obtain ⟨N, hN⟩ := this
    filter_upwards [eventually_ge_atTop N] with n hn x hx
    have h1 := hN n hn
    have h2 := BoundedContinuousFunction.dist_coe_le_dist (f := G) (g := F (φ n)) ⟨x, hx⟩
    simp only [hF, dite_eq_left_of_eq_true (eq_true hx)] at h2 ⊢
    rw [dist_comm] at h1
    exact lt_of_le_of_lt h2 h1

/-- Graph node EXT:ivt (external:textbook#ivt): if `f` is continuous on `[a,b]` (`a ≤ b`) and
`y` lies between `f a` and `f b`, there is `x ∈ [a,b]` with `f x = y`. -/
theorem extIvt {f : ℝ → ℝ} {a b y : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hy : y ∈ uIcc (f a) (f b)) : ∃ x ∈ Icc a b, f x = y := by
  have := intermediate_value_uIcc (a := a) (b := b) (f := f) (by rwa [uIcc_of_le hab]) hy
  rw [uIcc_of_le hab] at this
  exact this

end Ext154
end CriticalCollapse
