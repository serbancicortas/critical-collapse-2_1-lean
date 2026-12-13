module

public import CriticalCollapse.Proofs.RiBoot.VLimits

@[expose] public section

namespace CriticalCollapse.RiBoot

open GarfExact GarfEight Set Filter Topology

/--: |u| on the source curve C,
parametrized by its outgoing V coordinate. -/
noncomputable def matchingU (c K n V : ℝ) : ℝ :=
  ((-V)^(2*n)/K)^(1/(c^2+2))

/-- Graph node R1F-GAR4: the inverse
curve parameter is positive for each negative V. -/
theorem r1fGar4_matchingUPositive (c : ℝ) {K n V : ℝ} (hK : 0 < K) (hV : V < 0) :
    0 < matchingU c K n V :=
  Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos (neg_pos.2 hV) _) hK) _

/-- Graph node R1F-GAR4: both
matching-curve parametrizations are exactly inverse. -/
theorem r1fGar4_matchingInverse (c : ℝ) {K n V : ℝ}
    (hn : 0 < n) (hK : 0 < K) (hV : V < 0) :
    matchingV c K n (matchingU c K n V) = V := by
  have hT : 0 < -V := neg_pos.2 hV
  have hbase : 0 < (-V)^(2*n)/K := div_pos (Real.rpow_pos_of_pos hT _) hK
  have he : 0 < c^2+2 := by positivity
  have hpow : (matchingU c K n V)^(c^2+2) = (-V)^(2*n)/K := by
    dsimp only [matchingU]
    rw [← Real.rpow_mul hbase.le,show (1/(c^2+2))*(c^2+2) = 1 by field_simp]
    exact Real.rpow_one _
  unfold matchingV
  rw [hpow,mul_div_cancel₀ _ hK.ne',← Real.rpow_mul hT.le,
    show (2*n)*(1/(2*n)) = 1 by field_simp]
  simp only [Real.rpow_one,neg_neg]

/-- Graph node R1F-GAR4: V tends to
zero along C exactly when its positive radius parameter U does. -/
theorem r1fGar4_matchingUTendsto (c : ℝ) {K n : ℝ} (hn : 0 < n) (hK : 0 < K) :
    Tendsto (matchingU c K n) (𝓝[<] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  have hneg : Tendsto (fun V : ℝ => -V) (𝓝[<] (0:ℝ)) (𝓝 0) := by
    have hi : Tendsto (fun V : ℝ => V) (𝓝[<] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hi.neg
  have hp := hneg.rpow_const_nhds_zero (show 0 < 2*n by positivity)
  have hq : Tendsto (fun V : ℝ => (-V)^(2*n)/K) (𝓝[<] (0:ℝ)) (𝓝 0) := by
    simpa using hp.div_const K
  have ht := hq.rpow_const_nhds_zero (show 0 < 1/(c^2+2) by positivity)
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · exact ht
  · filter_upwards [self_mem_nhdsWithin] with V hV
    exact r1fGar4_matchingUPositive c hK hV

/-- Graph node R1F-GAR4: the full
V-form limit, with precisely V approaching zero from below on C. -/
theorem r1fGar4_vLimit (c K : ℝ) {n : ℝ} (hn : 0 < n) (hK : 0 < K) :
    Tendsto (fun V =>
      iteratedDerivWithin 3 (chartG c n (-matchingU c K n V)) (Iio 0) V/|V|^(n-4))
      (𝓝[<] (0:ℝ)) (𝓝 (-Real.sqrt 2*c*n*(n-1)*(n-2)*(n-3))) := by
  have h := (r1fGar4_matchingVLimit c K hn hK).comp (r1fGar4_matchingUTendsto c hn hK)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with V hV
  simp only [Function.comp_apply,garfMatchingCurve,r1fGar4_matchingInverse c hn hK hV]

/-- Graph node R1F-GAR4: at the paper's
n=4 parameter the actual third V derivative tends to -12 sqrt(7). -/
theorem r1fGar4_vLimit_four (K : ℝ) (hK : 0 < K) :
    Tendsto (fun V =>
      iteratedDerivWithin 3 (chartG (Real.sqrt (7/8)) 4
        (-matchingU (Real.sqrt (7/8)) K 4 V)) (Iio 0) V)
      (𝓝[<] (0:ℝ)) (𝓝 (-12*Real.sqrt 7)) := by
  have h := r1fGar4_vLimit (Real.sqrt (7/8)) K (n := 4) (by norm_num) hK
  rw [r1fGar4_vFour] at h
  simpa using h

/-- Graph node R1F-GAR4: the printed n=4
numerical value is not universal in c; the node's real-c scope needs a
parameter specialization for this last numerical equality. -/
theorem r1fGar4_fourNotUniversal :
    ¬ (∀ c : ℝ, -Real.sqrt 2*c*(4:ℝ)*(4-1)*(4-2)*(4-3) = -12*Real.sqrt 7) := by
  intro h
  have h0 := h 0
  norm_num at h0

/-- Graph node R1F-GAR4: even the paper's
c²=7/8 relation leaves two signs; the negative sign gives the opposite coefficient. -/
theorem r1fGar4_negativeFour :
    -Real.sqrt 2*(-Real.sqrt (7/8:ℝ))*(4:ℝ)*(4-1)*(4-2)*(4-3) = 12*Real.sqrt 7 := by
  have h := r1fGar4_vFour
  nlinarith

end CriticalCollapse.RiBoot
