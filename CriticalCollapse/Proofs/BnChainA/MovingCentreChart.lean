module

public import CriticalCollapse.Proofs.BnChainA.SourceConeMinimum

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology B0 DoubleNull Geom BnChainB

/-- BNASM-C0: the forward common-chart
Jacobian has a uniform upper bound on the fixed cone, for every
admissible choice of the smoothing point. -/
theorem bnasmC0_moving_chart_upper {n : ℕ} (hn : 1 ≤ n) {A : ℝ} :
    ∃ C > 0, ∀ vStar < 0, ∀ B > A, ∀ V ∈ Icc A B,
      derivWithin (bnc01CommonCoordinate n vStar) (Icc A B) V ≤ C := by
  let J := GammaCe.outgoingJacobian n
  have hcont : Continuous J := by unfold J GammaCe.outgoingJacobian; fun_prop
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc A 0) hcont.continuousOn
  refine ⟨max 1 D,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro vStar hs B hAB V hV
  have hd := (bnc01_common_smooth hn hs).1.differentiable (by simp) V
  rw [hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hAB V hV)]
  by_cases hneg : V < 0
  · let v := GammaCe.inverseOutgoingChart n V
    have hv : v < 0 := by
      rw [show v = GammaCe.inverseOutgoingChart n V from rfl,
        GammaCe.inverseOutgoingChart_eq_b0vOfV]
      exact b0vOfV_neg hneg
    have hdv := ((bnc01_power_chart hn).1.differentiableOn (by simp) v hv)
      |>.differentiableAt (isOpen_Iio.mem_nhds hv)
    have hinv : HasDerivAt id (deriv (b0Vchart n) v * J V) V := by
      apply (hdv.hasDerivAt.comp V (GammaCe.inverseOutgoingChart_hasDerivAt n V)).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds hneg] with W hW
      change W = b0Vchart n (GammaCe.inverseOutgoingChart n W)
      rw [GammaCe.inverseOutgoingChart_eq_b0vOfV,b0Vchart_b0vOfV hn hW]
    have hprod : deriv (b0Vchart n) v * J V = 1 := by
      simpa [J] using hinv.deriv.symm
    have hJD : |J V| ≤ D := by simpa only [Real.norm_eq_abs] using hD V ⟨hV.1,hneg.le⟩
    have hJ : J V ≤ max 1 D :=
      (le_abs_self _).trans (hJD.trans (le_max_right _ _))
    let t := bnc01Transition vStar v
    have ht := (bnc01_transition_properties hs).2.1 v
    have hTerm : t ≤ t * max 1 D := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (le_max_left (1:ℝ) D) ht.1
    rw [(bnc01_common_negative_derivative hn hs hneg).1.deriv]
    change ((1-t)+t*deriv (b0Vchart n) v)*J V ≤ max 1 D
    rw [add_mul,mul_assoc,hprod,mul_one]
    calc
      (1-t)*J V+t ≤ (1-t)*max 1 D+t*max 1 D :=
        add_le_add (mul_le_mul_of_nonneg_left hJ (sub_nonneg.mpr ht.2)) hTerm
      _ = max 1 D := by ring
  · have ha : b0Vchart n (vStar/2) < V :=
      (b0Vchart_neg (by linarith : vStar/2 < 0)).trans_le (le_of_not_gt hneg)
    have he : HasDerivAt (bnc01CommonCoordinate n vStar) 1 V := by
      apply ((hasDerivAt_id V).add_const (bnc01Kappa n vStar)).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds ha] with W hW
      exact bnc01_common_eq_translation hn hs hW.le
    rw [he.deriv]
    exact le_max_left _ _

/-- BNASM-C0: a uniform positive old-V
cone bound passes to the common chart even when the smoothing point and
the retained right endpoint vary. The derivative bound includes both
closed endpoints and uses the inverse of the actual truncated chart. -/
theorem bnasmC0_moving_chart_transfer {n : ℕ} (hn : 1 ≤ n)
    {Λ uIn d : ℝ} (hu : uIn < 0) (hd : 0 < d) :
    ∃ c₀ > 0, c₀ ≤ d ∧
    ∀ uS vStar : ℝ, uIn < uS → uS ≤ vStar → vStar < 0 →
    ∀ B ≥ (0:ℝ),
    let H := bnc01CommonCoordinate n vStar
    let T := Icc (b0VGamma n uIn) B
    let Tξ := Icc uIn (H B)
    let G := Function.invFunOn H T
    let D := bndRetainedOldV n uIn uS B
    ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ D Ω r φ →
      (∀ V ∈ T, d ≤ partialV D r (uIn,V)) →
      (∀ V ∈ T, c₀ ≤ partialV D r (uIn,V)) ∧
      (∀ ξ ∈ Tξ, c₀ ≤ derivWithin (fun y => r (uIn,G y)) Tξ ξ) := by
  let A := b0VGamma n uIn
  have hA : A < 0 := b0Vchart_neg hu
  obtain ⟨C,hC,upper⟩ := bnasmC0_moving_chart_upper hn (A := A)
  refine ⟨min d (d/C),lt_min hd (div_pos hd hC),min_le_left _ _,?_⟩
  intro uS vStar hS hvS hvStar B hB H T Tξ G D Ω r φ hs lower
  have hAB := hA.trans_le hB
  have hStart : H A = uIn := bnc01_common_centre hn hvStar (hS.le.trans hvS)
  have hMono : StrictMono H := (bnc01_common_smooth hn hvStar).2.1
  have hBξ : uIn < H B := by rw [← hStart]; exact hMono hAB
  have hChart := (bnc01_common_compact_charts hn hvStar hAB).1
  change IsIncrDiffeoOn 4 H G T (Icc (H A) (H B)) at hChart
  rw [hStart] at hChart
  have hSlice : ∀ V ∈ T, (uIn,V) ∈ D := fun V hV => ⟨le_rfl,hS.le,hV.1,hV.2⟩
  refine ⟨fun V hV => (min_le_left _ _).trans (lower V hV),?_⟩
  intro ξ hξ
  let V := G ξ
  have hVT : V ∈ T := hChart.mapsTo_inv hξ
  have he : H V = ξ := hChart.rightInvOn hξ
  have hUpperT : derivWithin H T V ≤ C := upper vStar hvStar B hAB V hVT
  have hGpos := hChart.symm.derivWithin_pos (by norm_num : 1 ≤ 4) hξ
  have hRecip := hChart.derivWithin_inv_mul (by norm_num : 1 ≤ 4) hVT
  rw [he] at hRecip
  have hFactor : C⁻¹ ≤ derivWithin G Tξ ξ := by
    apply (inv_le_iff_one_le_mul₀' hC).2
    calc
      1 = derivWithin G Tξ ξ * derivWithin H T V := hRecip.symm
      _ ≤ derivWithin G Tξ ξ * C := mul_le_mul_of_nonneg_left hUpperT hGpos.le
      _ = C * derivWithin G Tξ ξ := mul_comm _ _
  have hr := GammaCe.trace_hasDerivWithinAt hSlice
    (hs.2.2.2.1.differentiableOn (by norm_num) (uIn,V) (hSlice V hVT))
  have hg := (hChart.contDiffOn_inv.differentiableOn (by norm_num) ξ hξ).hasDerivWithinAt
  have hprod := (hr.comp ξ hg hChart.mapsTo_inv).derivWithin (uniqueDiffOn_Icc hBξ ξ hξ)
  change derivWithin (fun y => r (uIn,G y)) Tξ ξ =
    partialV D r (uIn,V) * derivWithin G Tξ ξ at hprod
  rw [hprod]
  apply (min_le_right _ _).trans
  rw [div_eq_mul_inv]
  exact mul_le_mul (lower V hVT) hFactor (inv_nonneg.mpr hC.le)
    (hd.le.trans (lower V hVT))

end CriticalCollapse.BnChainA
