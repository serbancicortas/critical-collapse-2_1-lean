module

public import Mathlib

@[expose] public section

/-!
# The Schwarz–Peano theorem on mixed partial derivatives (external node `EXT:schwarz-peano`)

Mathlib's symmetry of second derivatives (`ContDiffAt.isSymmSndFDerivAt`,
`second_derivative_symmetric`) assumes Fréchet differentiability of the first derivative. The
consumers MG-W3V#bondi-forms, GT-17 step 1 ("Rudin 9.41, valid on the closed rectangle with one-sided derivatives") and BNC09-04 use the weaker Peano form: if `∂ₓf`, `∂ᵧf` and `∂ᵧ∂ₓf` exist and `∂ᵧ∂ₓf` is continuous,
then `∂ₓ∂ᵧf` exists and equals `∂ᵧ∂ₓf`.

We prove it (Rudin, *Principles*, Thm 9.41) on a product `I ×ˢ J` of two intervals of `ℝ`
(open, closed or half-open), with all partial derivatives taken *within* the intervals along
coordinate lines (one-sided at boundary points), which covers both the open-set form
(`schwarzPeano_open`) and the closed-rectangle form with one-sided derivatives used by GT-17.
Partial derivatives are written along the coordinate lines `x ↦ f (x, y)` and `y ↦ f (x, y)`.
-/

namespace CriticalCollapse
namespace Ext

open Set Filter Topology Metric

/-- In an interval with at least two points, every point is an accumulation point. -/
lemma nhdsWithin_diff_singleton_neBot_of_ordConnected {J : Set ℝ} (hJ : J.OrdConnected)
    (hJn : J.Nontrivial) {y : ℝ} (hy : y ∈ J) : (𝓝[J \ {y}] y).NeBot := by
  obtain ⟨z, hz, hzy⟩ := hJn.exists_ne y
  rcases lt_or_gt_of_ne hzy with hlt | hlt
  · have hsub : Ioo z y ⊆ J \ {y} := fun t ht =>
      ⟨hJ.out hz hy (Ioo_subset_Icc_self ht), ne_of_lt ht.2⟩
    have := right_nhdsWithin_Ioo_neBot hlt
    exact this.mono (nhdsWithin_mono _ hsub)
  · have hsub : Ioo y z ⊆ J \ {y} := fun t ht =>
      ⟨hJ.out hy hz (Ioo_subset_Icc_self ht), ne_of_gt ht.1⟩
    have := left_nhdsWithin_Ioo_neBot hlt
    exact this.mono (nhdsWithin_mono _ hsub)

/-- External node EXT:schwarz-peano (form used by MG-W3V#bondi-forms, GT-17 step 1,
BNC09-04): **Schwarz–Peano theorem, pointwise form on a product of intervals** (Rudin 9.41).
Let `I, J ⊆ ℝ` be intervals and `p = (a, b) ∈ I ×ˢ J`, where `b` is an accumulation point of
`J`. Suppose that on `I ×ˢ J` the partial derivatives `∂ₓf = fx`, `∂ᵧf = fy` and
`∂ᵧ(∂ₓf) = fyx` exist (within `I`, resp. `J`, along coordinate lines), and that `fyx` is
continuous at `p` within `I ×ˢ J`. Then `∂ₓ(∂ᵧf)` exists at `p` (within `I`) and equals
`fyx p`. No continuity of `f`, `fx` or `fy` is needed. -/
theorem schwarzPeano_rect {I J : Set ℝ} (hI : I.OrdConnected) (hJ : J.OrdConnected)
    {f fx fy fyx : ℝ × ℝ → ℝ}
    (hfx : ∀ q ∈ I ×ˢ J, HasDerivWithinAt (fun x => f (x, q.2)) (fx q) I q.1)
    (hfy : ∀ q ∈ I ×ˢ J, HasDerivWithinAt (fun y => f (q.1, y)) (fy q) J q.2)
    (hfyx : ∀ q ∈ I ×ˢ J, HasDerivWithinAt (fun y => fx (q.1, y)) (fyx q) J q.2)
    {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) (hJp : (𝓝[J \ {p.2}] p.2).NeBot)
    (hc : ContinuousWithinAt fyx (I ×ˢ J) p) :
    HasDerivWithinAt (fun x => fy (x, p.2)) (fyx p) I p.1 := by
  obtain ⟨a, b⟩ := p
  obtain ⟨ha, hb⟩ := hp
  simp only at ha hb hJp hfx hfy hfyx ⊢
  set L := fyx (a, b) with hL
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousWithinAt_iff.mp hc (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun x hx hxd => ?_⟩
  obtain ⟨hxI, hxa⟩ := hx
  have hxa' : x ≠ a := hxa
  rw [Real.dist_eq] at hxd
  -- inner mean value estimate: `|fx(t,y') - fx(t,b) - (y'-b) L| ≤ (ε/2) |y'-b|`
  have hinner : ∀ t ∈ uIcc a x, ∀ y' ∈ J, |y' - b| < δ →
      |fx (t, y') - fx (t, b) - (y' - b) * L| ≤ ε / 2 * |y' - b| := by
    intro t ht y' hy' hy'd
    have htI : t ∈ I := hI.uIcc_subset ha hxI ht
    have hta : |t - a| < δ := by
      have := abs_sub_left_of_mem_uIcc ht
      linarith
    have hT : uIcc b y' ⊆ J := hJ.uIcc_subset hb hy'
    have hderiv : ∀ s ∈ uIcc b y', HasDerivWithinAt (fun s => fx (t, s) - s * L)
        (fyx (t, s) - L) (uIcc b y') s := by
      intro s hs
      have h1 := (hfyx (t, s) ⟨htI, hT hs⟩).mono hT
      have h2 : HasDerivWithinAt (fun s : ℝ => s * L) L (uIcc b y') s := by
        simpa using ((hasDerivAt_id s).mul_const L).hasDerivWithinAt
      exact h1.sub h2
    have hbound : ∀ s ∈ uIcc b y', ‖fyx (t, s) - L‖ ≤ ε / 2 := by
      intro s hs
      have hsb : |s - b| < δ := by
        have := abs_sub_left_of_mem_uIcc hs
        linarith
      have hdist : dist (t, s) (a, b) < δ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt hta hsb
      have := hδc ⟨htI, hT hs⟩ hdist
      rw [Real.dist_eq] at this
      rw [Real.norm_eq_abs]; exact this.le
    have := (convex_uIcc b y').norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    calc |fx (t, y') - fx (t, b) - (y' - b) * L|
        = |fx (t, y') - y' * L - (fx (t, b) - b * L)| := by ring_nf
      _ ≤ ε / 2 * |y' - b| := this
  -- outer mean value estimate on the rectangle increment
  have houter : ∀ y' ∈ J, |y' - b| < δ →
      |(f (x, y') - f (x, b)) - (f (a, y') - f (a, b)) - (x - a) * (y' - b) * L| ≤
        ε / 2 * |y' - b| * |x - a| := by
    intro y' hy' hy'd
    have hS : uIcc a x ⊆ I := hI.uIcc_subset ha hxI
    have hderiv : ∀ t ∈ uIcc a x, HasDerivWithinAt
        (fun t => f (t, y') - f (t, b) - t * ((y' - b) * L))
        (fx (t, y') - fx (t, b) - (y' - b) * L) (uIcc a x) t := by
      intro t ht
      have h1 := (hfx (t, y') ⟨hS ht, hy'⟩).mono hS
      have h2 := (hfx (t, b) ⟨hS ht, hb⟩).mono hS
      have h3 : HasDerivWithinAt (fun t : ℝ => t * ((y' - b) * L)) ((y' - b) * L)
          (uIcc a x) t := by
        simpa using ((hasDerivAt_id t).mul_const ((y' - b) * L)).hasDerivWithinAt
      exact (h1.sub h2).sub h3
    have hbound : ∀ t ∈ uIcc a x, ‖fx (t, y') - fx (t, b) - (y' - b) * L‖ ≤ ε / 2 * |y' - b| := by
      intro t ht
      rw [Real.norm_eq_abs]; exact hinner t ht y' hy' hy'd
    have := (convex_uIcc a x).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    calc |(f (x, y') - f (x, b)) - (f (a, y') - f (a, b)) - (x - a) * (y' - b) * L|
        = |f (x, y') - f (x, b) - x * ((y' - b) * L) - (f (a, y') - f (a, b) - a * ((y' - b) * L))|
          := by ring_nf
      _ ≤ ε / 2 * |y' - b| * |x - a| := this
  -- let `y' → b`
  have hlim : Tendsto (fun y' => slope (fun y => f (x, y)) b y' - slope (fun y => f (a, y)) b y'
      - (x - a) * L) (𝓝[J \ {b}] b) (𝓝 (fy (x, b) - fy (a, b) - (x - a) * L)) := by
    have h1 := (hasDerivWithinAt_iff_tendsto_slope.mp (hfy (x, b) ⟨hxI, hb⟩))
    have h2 := (hasDerivWithinAt_iff_tendsto_slope.mp (hfy (a, b) ⟨ha, hb⟩))
    exact (h1.sub h2).sub tendsto_const_nhds
  have hev : ∀ᶠ y' in 𝓝[J \ {b}] b, |slope (fun y => f (x, y)) b y' -
      slope (fun y => f (a, y)) b y' - (x - a) * L| ≤ ε / 2 * |x - a| := by
    have hball : ∀ᶠ y' in 𝓝[J \ {b}] b, y' ∈ ball b δ :=
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds b hδ)
    filter_upwards [hball, self_mem_nhdsWithin] with y' hy'b hy'J
    obtain ⟨hy'J, hy'ne⟩ := hy'J
    have hne : y' - b ≠ 0 := sub_ne_zero.mpr hy'ne
    rw [mem_ball, Real.dist_eq] at hy'b
    have h := houter y' hy'J hy'b
    rw [slope_def_field, slope_def_field]
    have heq : (f (x, y') - f (x, b)) / (y' - b) - (f (a, y') - f (a, b)) / (y' - b) - (x - a) * L
        = ((f (x, y') - f (x, b)) - (f (a, y') - f (a, b)) - (x - a) * (y' - b) * L) / (y' - b) := by
      field_simp
    rw [heq, abs_div]
    rw [div_le_iff₀ (abs_pos.mpr hne)]
    calc _ ≤ ε / 2 * |y' - b| * |x - a| := h
      _ = ε / 2 * |x - a| * |y' - b| := by ring
  have hle : |fy (x, b) - fy (a, b) - (x - a) * L| ≤ ε / 2 * |x - a| :=
    le_of_tendsto hlim.abs hev
  have hxa0 : 0 < |x - a| := abs_pos.mpr (sub_ne_zero.mpr hxa')
  rw [Real.dist_eq, slope_def_field]
  have heq : (fy (x, b) - fy (a, b)) / (x - a) - L = (fy (x, b) - fy (a, b) - (x - a) * L) / (x - a) := by
    field_simp
  rw [heq, abs_div, div_lt_iff₀ hxa0]
  calc _ ≤ ε / 2 * |x - a| := hle
    _ < ε * |x - a| := by nlinarith

/-- External node EXT:schwarz-peano (form used by MG-W3V#bondi-forms, GT-17 step 1,
BNC09-04): **Schwarz–Peano theorem on a product of intervals** (closed rectangle with one-sided
derivatives, or any product of intervals). Let `I, J ⊆ ℝ` be intervals, `J` with at least two
points. If `∂ₓf = fx`, `∂ᵧf = fy` and `∂ᵧ(∂ₓf) = fyx` exist on `I ×ˢ J` (within `I`, resp.
`J`, along coordinate lines) and `fyx` is continuous on `I ×ˢ J`, then `∂ₓ(∂ᵧf)` exists on
`I ×ˢ J` (within `I`) and equals `fyx`. -/
theorem schwarzPeano_rect_on {I J : Set ℝ} (hI : I.OrdConnected) (hJ : J.OrdConnected)
    (hJn : J.Nontrivial) {f fx fy fyx : ℝ × ℝ → ℝ}
    (hfx : ∀ q ∈ I ×ˢ J, HasDerivWithinAt (fun x => f (x, q.2)) (fx q) I q.1)
    (hfy : ∀ q ∈ I ×ˢ J, HasDerivWithinAt (fun y => f (q.1, y)) (fy q) J q.2)
    (hfyx : ∀ q ∈ I ×ˢ J, HasDerivWithinAt (fun y => fx (q.1, y)) (fyx q) J q.2)
    (hc : ContinuousOn fyx (I ×ˢ J)) :
    ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun x => fy (x, p.2)) (fyx p) I p.1 :=
  fun p hp => schwarzPeano_rect hI hJ hfx hfy hfyx hp
    (nhdsWithin_diff_singleton_neBot_of_ordConnected hJ hJn hp.2) (hc p hp)

/-- External node EXT:schwarz-peano (form used by MG-W3V#bondi-forms, BNC09-04): **Schwarz–Peano
theorem on an open set** (the textbook statement). Let `U ⊆ ℝ²` be open. If the partial
derivatives `∂ₓf = fx`, `∂ᵧf = fy` and `∂ᵧ(∂ₓf) = fyx` exist at every point of `U` and `fyx`
is continuous at `p ∈ U`, then `∂ₓ(∂ᵧf)` exists at `p` and equals `fyx p`. In particular, if
`f, ∂ₓf, ∂ᵧf, ∂ᵧ∂ₓf` exist and are continuous on `U`, then `∂ₓ∂ᵧf` exists on `U` and equals
`∂ᵧ∂ₓf`. -/
theorem schwarzPeano_open {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f fx fy fyx : ℝ × ℝ → ℝ}
    (hfx : ∀ q ∈ U, HasDerivAt (fun x => f (x, q.2)) (fx q) q.1)
    (hfy : ∀ q ∈ U, HasDerivAt (fun y => f (q.1, y)) (fy q) q.2)
    (hfyx : ∀ q ∈ U, HasDerivAt (fun y => fx (q.1, y)) (fyx q) q.2)
    {p : ℝ × ℝ} (hp : p ∈ U) (hc : ContinuousAt fyx p) :
    HasDerivAt (fun x => fy (x, p.2)) (fyx p) p.1 := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU p hp
  have hprod : ball p.1 ρ ×ˢ ball p.2 ρ ⊆ U := by
    rw [ball_prod_same]; exact hball
  have hI : (ball p.1 ρ).OrdConnected := by
    rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo
  have hJ : (ball p.2 ρ).OrdConnected := by
    rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo
  have hJn : (ball p.2 ρ).Nontrivial := by
    refine ⟨p.2, mem_ball_self hρ, p.2 + ρ / 2, ?_, by linarith⟩
    rw [mem_ball, Real.dist_eq]
    rw [show p.2 + ρ / 2 - p.2 = ρ / 2 by ring, abs_of_pos (by positivity)]
    linarith
  have hpmem : p ∈ ball p.1 ρ ×ˢ ball p.2 ρ := ⟨mem_ball_self hρ, mem_ball_self hρ⟩
  have h := schwarzPeano_rect hI hJ
    (fun q hq => (hfx q (hprod hq)).hasDerivWithinAt)
    (fun q hq => (hfy q (hprod hq)).hasDerivWithinAt)
    (fun q hq => (hfyx q (hprod hq)).hasDerivWithinAt) hpmem
    (nhdsWithin_diff_singleton_neBot_of_ordConnected hJ hJn hpmem.2) hc.continuousWithinAt
  exact h.hasDerivAt (ball_mem_nhds _ hρ)

end Ext
end CriticalCollapse
