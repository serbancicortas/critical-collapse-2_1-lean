module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.FullChart
public import CriticalCollapse.Proofs.BdSmall2.BdSmall
public import CriticalCollapse.Proofs.Rrx294.CoordinateIntegral

@[expose] public section

namespace CriticalCollapse.Cond

open Set MeasureTheory B0 Elem Gt36 Rrx294 DoubleNull

/-- The terminal zero-edge lapse controls the compression of the entire negative
interval. The power of four comes from the prescribed terminal time. -/
theorem regionIIEpsilonPart2_chartLower {Λ c ε V : ℝ} {D : Set (ℝ × ℝ)}
    {O r φ : ℝ × ℝ → ℝ} {A : ℝ} (hA : 1 ≤ A)
    (he : 0 < ε) (he1 : ε < 1) (hV : V ≤ 0)
    (hs : IsDoubleNullSolution 3 Λ D O r φ)
    (dom : ∀ z ∈ Icc V 0, (uEps ε,z) ∈ D)
    (hr : ∀ z ∈ Icc V 0, 0 ≤ r (uEps ε,z))
    (hv : ∀ z ∈ Icc V 0, 0 < partialV D r (uEps ε,z))
    (hg : bondiGamma D O r (uEps ε,0) ≤ A*|uEps ε|^(-2:ℝ)) :
    (A⁻¹*(4:ℝ)^(-(c^2+2))) * |V| ≤ |tildeVMap D c (uEps ε) ε O r V| := by
  let T := |uEps ε|
  let g := fun z => bondiGamma D O r (uEps ε,z)
  let s := ε*(2-ε)
  let f := fun z => (2*T^(c^2)/g z)^s
  have hT := abs_pos.mpr (uEps_neg he).ne
  have hT1 : T ≤ 1 := by
    dsimp [T]; rw [abs_uEps]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (one_div_pos.mpr he).le)
  have hs0 : 0 ≤ s := mul_nonneg he.le (by linarith only [he1])
  have mono := regionIIEpsilonPart2_terminalGamma_mono hs dom hr hv
  have posg z (hz : z ∈ Icc V 0) : 0 < g z :=
    div_pos (hs.2.2.2.2.2.1 _ (dom z hz)) (hv z hz)
  have lo z (hz : z ∈ Icc V 0) : A⁻¹ * (4:ℝ)^(-(c^2+2)) ≤ f z := by
    let b := A⁻¹*T^(c^2+2)
    have bpos : 0 ≤ b := mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hA)) (Real.rpow_nonneg hT.le _)
    have hpow : T^(c^2+2)*T^(-2:ℝ) = T^(c^2) := by
      rw [← Real.rpow_add hT]; congr 1; ring
    have hgz : g z ≤ A*T^(-2:ℝ) := (mono hz ⟨hV,le_rfl⟩ hz.2).trans hg
    have hb : b ≤ 2*T^(c^2)/g z := by
      rw [le_div_iff₀ (posg z hz)]
      calc
        _ ≤ b*(A*T^(-2:ℝ)) := mul_le_mul_of_nonneg_left hgz bpos
        _ = T^(c^2) := by dsimp only [b]; rw [mul_mul_mul_comm,inv_mul_cancel₀ (zero_lt_one.trans_le hA).ne',one_mul,hpow]
        _ ≤ _ := by linarith only [Real.rpow_nonneg hT.le (c^2)]
    have bound := rrP_coordinateJacobianBounds (G := b) (a := c^2) (W := 0) (m := 1)
      hA hT hT1 le_rfl zero_le_one (by positivity) zero_le_one he he1 (bn01_abs_rpow_neg_two_eps he)
    have hbase : A⁻¹ ≤ 2*A := by
      have := (inv_le_one₀ (zero_lt_one.trans_le hA)).2 hA
      linarith
    simp only [Real.rpow_one,add_zero] at bound
    exact (bound le_rfl (mul_le_mul_of_nonneg_right hbase (Real.rpow_nonneg hT.le _))).1.trans
      (Real.rpow_le_rpow bpos hb hs0)
  have hmap : MapsTo (fun z : ℝ => (uEps ε,z)) (Icc V 0) D := dom
  have hO := hs.2.2.1.continuousOn.comp (by fun_prop : ContinuousOn (fun z : ℝ => (uEps ε,z)) _) hmap
  have hr' := (contDiffOn_partialV (n := 3) hs.2.2.2.1 hs.2.1).continuousOn.comp
    (by fun_prop : ContinuousOn (fun z : ℝ => (uEps ε,z)) _) hmap
  have hg' : ContinuousOn g (Icc V 0) := hO.div hr' (fun z hz => (hv z hz).ne')
  have hf : ContinuousOn f (Icc V 0) := (Real.continuous_rpow_const hs0).comp_continuousOn
    (continuousOn_const.div hg' (fun z hz => (posg z hz).ne'))
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hf
  exact (rrP_tildeV_comparability le_rfl hV
    (mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hA)) (by positivity)) hf
    (fun z hz => ⟨lo z hz,hM (mem_image_of_mem _ hz)⟩)).1

/-- The physical seam is exponentially narrow in epsilon. Its full width
can be charged to the frozen square-root remainder after uniform chart compression. -/
theorem regionIIEpsilonPart2_stripWidthCutoff {n : ℕ} (hn : 1 ≤ n) {k : ℝ} (hk : 0 < k) :
    ∃ e > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) e, ∀ v ∈ Icc (uEps ε) 0, ∀ W : ℝ,
      k*|b0Vchart n v| ≤ |W| → |b0Vchart n v| ≤ ε*|W|^(1/2:ℝ) := by
  let p := 1/(2*(n:ℝ))
  have hp := chartExp_pos hn
  let M := max 1 (Real.sqrt k)⁻¹
  obtain ⟨e,he,_,small⟩ := BdSmall2.bdSmall (half_pos hp) (le_max_left 1 (Real.sqrt k)⁻¹)
  refine ⟨e,he,?_⟩
  intro ε hε v hv W hW
  let V := |b0Vchart n v|
  have hV : 0 ≤ V := abs_nonneg _
  have hVp : V ≤ |uEps ε|^p := by
    change |- |v|^p| ≤ _
    rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (abs_le_abs_of_nonpos hv.2 hv.1) hp.le
  have hroot : Real.sqrt V ≤ |uEps ε|^(p/2) := by
    rw [← show p*(1/2:ℝ) = p/2 by ring,Real.rpow_mul (abs_nonneg _),← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hVp
  have hscale := (mul_le_mul (le_max_right 1 (Real.sqrt k)⁻¹) hroot (Real.sqrt_nonneg _)
    (zero_le_one.trans (le_max_left _ _))).trans (small ε hε.1 hε.2.le)
  have hkr := Real.sqrt_pos.2 hk
  have hVε : Real.sqrt V ≤ ε*Real.sqrt k := (div_le_iff₀ hkr).mp (by simpa only [div_eq_inv_mul] using hscale)
  have hprod := Real.sqrt_le_sqrt hW
  rw [Real.sqrt_mul hk.le] at hprod
  rw [← Real.sqrt_eq_rpow]
  calc
    V = Real.sqrt V * Real.sqrt V := (Real.mul_self_sqrt hV).symm
    _ ≤ (ε*Real.sqrt k)*Real.sqrt V := mul_le_mul_of_nonneg_right hVε (Real.sqrt_nonneg _)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod hε.1.le

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_chartLower
#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_stripWidthCutoff
