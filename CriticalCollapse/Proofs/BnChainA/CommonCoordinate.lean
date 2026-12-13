module

public import CriticalCollapse.Proofs.BnChainA.CoordinateInverse

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology
open scoped ContDiff

/-- BNC-01: the additive constant chosen
by the actual smooth coordinate construction. -/
noncomputable def bnc01Kappa (n : ℕ) (vStar : ℝ) : ℝ :=
  bnc01Coordinate vStar (B0.b0Vchart n) (vStar/2)-B0.b0Vchart n (vStar/2)

/-- BNC-01: the single source coordinate
as a function of old V, continued by V+kappa for V nonnegative. -/
noncomputable def bnc01CommonCoordinate (n : ℕ) (vStar V : ℝ) : ℝ :=
  if V < 0 then bnc01Coordinate vStar (B0.b0Vchart n) (GammaCe.inverseOutgoingChart n V)
  else V+bnc01Kappa n vStar

/-- Graph node BNC-01, the polynomial inverse of the source power
chart. -/
theorem bnc01_power_inverse {n : ℕ} (hn : 1 ≤ n) {v : ℝ} (hv : v < 0) :
    GammaCe.inverseOutgoingChart n (B0.b0Vchart n v)=v := by
  rw [GammaCe.inverseOutgoingChart_eq_b0vOfV]
  have hn' : (2*(n:ℝ)) ≠ 0 := by
    have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
    positivity
  unfold B0.b0vOfV B0.b0Vchart
  rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg v) _),one_div,
    Real.rpow_inv_rpow (abs_nonneg v) hn',abs_of_neg hv,neg_neg]

/-- Graph node BNC-01, the common coordinate agrees exactly with
V+kappa on an open neighbourhood of V=0.
In particular the seam has no derivative singularity. -/
theorem bnc01_common_eq_translation {n : ℕ} (hn : 1 ≤ n)
    {vStar : ℝ} (hvStar : vStar < 0) {V : ℝ}
    (hV : B0.b0Vchart n (vStar/2) ≤ V) :
    bnc01CommonCoordinate n vStar V=V+bnc01Kappa n vStar := by
  by_cases hneg : V < 0
  · have hv : GammaCe.inverseOutgoingChart n V < 0 := by
      rw [GammaCe.inverseOutgoingChart_eq_b0vOfV]
      exact B0.b0vOfV_neg hneg
    have hid : B0.b0Vchart n (GammaCe.inverseOutgoingChart n V)=V := by
      rw [GammaCe.inverseOutgoingChart_eq_b0vOfV,B0.b0Vchart_b0vOfV hn hneg]
    have hhalf : vStar/2 < 0 := by linarith
    have hleft : vStar/2 ≤ GammaCe.inverseOutgoingChart n V :=
      (B0.b0Vchart_le_iff hn hhalf hv).mp (by rwa [hid])
    have he := bnc01_coordinate_eq_exterior hvStar (bnc01_power_chart hn).1
      (bnc01_power_chart hn).2 _ ⟨hleft,hv⟩
    simpa only [bnc01CommonCoordinate,ite_eq_left hneg,hid,bnc01Kappa] using he
  · simp only [bnc01CommonCoordinate,ite_eq_right hneg]

/-- Graph node BNC-01, derivative of the actual negative branch
. Both factors are proved positive from
the constructed h and the polynomial inverse. -/
theorem bnc01_common_negative_derivative {n : ℕ} (hn : 1 ≤ n)
    {vStar : ℝ} (hvStar : vStar < 0) {V : ℝ} (hV : V < 0) :
    HasDerivAt (bnc01CommonCoordinate n vStar)
      (bnc01Slope vStar (B0.b0Vchart n) (GammaCe.inverseOutgoingChart n V)*
        GammaCe.outgoingJacobian n V) V ∧
    0 < deriv (bnc01CommonCoordinate n vStar) V := by
  have hv : GammaCe.inverseOutgoingChart n V < 0 := by
    rw [GammaCe.inverseOutgoingChart_eq_b0vOfV]
    exact B0.b0vOfV_neg hV
  have hd := (bnc01_coordinate_hasDerivAt hvStar (bnc01_power_chart hn).1
    (bnc01_power_chart hn).2 hv).comp V (GammaCe.inverseOutgoingChart_hasDerivAt n V)
  have hd' : HasDerivAt (bnc01CommonCoordinate n vStar)
      (bnc01Slope vStar (B0.b0Vchart n) (GammaCe.inverseOutgoingChart n V)*
        GammaCe.outgoingJacobian n V) V := hd.congr_of_eventuallyEq (by
    filter_upwards [gt_mem_nhds hV] with W hW
    exact ite_eq_left hW)
  refine ⟨hd',?_⟩
  rw [hd'.deriv]
  exact mul_pos ((bnc01_slope_properties hvStar (bnc01_power_chart hn).1
    (bnc01_power_chart hn).2).2.1 _ hv) (GammaCe.outgoingJacobian_pos hn hV)

/-- Graph node BNC-01, the global V-to-xi chart is smooth through
V=0 and has positive derivative everywhere.
The exact affine neighbourhood proves all seam derivatives directly. -/
theorem bnc01_common_smooth {n : ℕ} (hn : 1 ≤ n)
    {vStar : ℝ} (hvStar : vStar < 0) :
    ContDiff ℝ ∞ (bnc01CommonCoordinate n vStar) ∧
    StrictMono (bnc01CommonCoordinate n vStar) ∧
    ∀ V : ℝ, 0 < deriv (bnc01CommonCoordinate n vStar) V := by
  have ha : B0.b0Vchart n (vStar/2) < 0 := B0.b0Vchart_neg (by linarith)
  have hlocal (V : ℝ) (hV : 0 ≤ V) :
      bnc01CommonCoordinate n vStar =ᶠ[𝓝 V] fun W => W+bnc01Kappa n vStar := by
    filter_upwards [lt_mem_nhds (ha.trans_le hV)] with W hW
    exact bnc01_common_eq_translation hn hvStar hW.le
  have hc : ContDiff ℝ ∞ (bnc01CommonCoordinate n vStar) := by
    apply contDiff_iff_contDiffAt.mpr
    intro V
    by_cases hV : V < 0
    · have hv : GammaCe.inverseOutgoingChart n V < 0 := by
        rw [GammaCe.inverseOutgoingChart_eq_b0vOfV]
        exact B0.b0vOfV_neg hV
      have hinner : ContDiff ℝ ∞ (GammaCe.inverseOutgoingChart n) := by
        unfold GammaCe.inverseOutgoingChart
        fun_prop
      have hout := (bnc01_coordinate_smooth hvStar (bnc01_power_chart hn).1
        (bnc01_power_chart hn).2).1.contDiffAt (isOpen_Iio.mem_nhds hv)
      exact (hout.comp V hinner.contDiffAt).congr_of_eventuallyEq (by
        filter_upwards [gt_mem_nhds hV] with W hW
        exact ite_eq_left hW)
    · have hlin : ContDiff ℝ ∞ (fun W : ℝ => W+bnc01Kappa n vStar) := by fun_prop
      exact hlin.contDiffAt.congr_of_eventuallyEq (hlocal V (le_of_not_gt hV))
  have hp : ∀ V : ℝ, 0 < deriv (bnc01CommonCoordinate n vStar) V := by
    intro V
    by_cases hV : V < 0
    · exact (bnc01_common_negative_derivative hn hvStar hV).2
    · have hd := ((hasDerivAt_id V).add_const (bnc01Kappa n vStar)).congr_of_eventuallyEq
        (hlocal V (le_of_not_gt hV))
      rw [hd.deriv]
      norm_num
  exact ⟨hc,strictMono_of_deriv_pos hp,hp⟩

/-- Graph node BNC-01, source centre identity in the one global
coordinate. -/
theorem bnc01_common_centre {n : ℕ} (hn : 1 ≤ n)
    {vStar u : ℝ} (hvStar : vStar < 0) (hu : u ≤ vStar) :
    bnc01CommonCoordinate n vStar (B0.b0VGamma n u)=u := by
  have hu0 : u < 0 := hu.trans_lt hvStar
  change bnc01CommonCoordinate n vStar (B0.b0Vchart n u)=u
  rw [bnc01CommonCoordinate,ite_eq_left (B0.b0Vchart_neg hu0),bnc01_power_inverse hn hu0]
  exact bnc01_coordinate_eq_identity hvStar (bnc01_power_chart hn).1
    (bnc01_power_chart hn).2 hu

/-- Graph node BNC-01, C4 maps, inverses and common finite bounds
on the full old-V range, including V=0.
These constants are chosen before every epsilon-family restriction. -/
theorem bnc01_common_compact_charts {n : ℕ} (hn : 1 ≤ n)
    {vStar : ℝ} (hvStar : vStar < 0) {A B : ℝ} (hAB : A < B) :
    let H := bnc01CommonCoordinate n vStar
    DoubleNull.IsIncrDiffeoOn 4 H (Function.invFunOn H (Icc A B))
      (Icc A B) (Icc (H A) (H B)) ∧
    ∃ C > 0, ∀ j : ℕ, j ≤ 4 →
      (∀ V ∈ Icc A B, |iteratedDerivWithin j H (Icc A B) V| ≤ C) ∧
      (∀ ξ ∈ Icc (H A) (H B),
        |iteratedDerivWithin j (Function.invFunOn H (Icc A B)) (Icc (H A) (H B)) ξ| ≤ C) := by
  intro H
  obtain ⟨hc,_,hp⟩ := bnc01_common_smooth hn hvStar
  apply bnc01_compact_diffeomorphism hAB (hc.of_le (by simp)).contDiffOn
  intro V hV
  rw [(hc.differentiable (by simp) V).hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hAB V hV)]
  exact hp V

end CriticalCollapse.BnChainA
