module

public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Proofs.RrChainD.SourceSeamInWholeCone

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set Filter Topology Elem NCData RrChainA RrChainC RrChainD Rrx294

/-- RIIE1-E (E4). After shrinking the per-cone epsilon cap, the actual
fixed incoming cone crosses the outgoing anomaly seam in the first
strip. The matching and terminal power labels lie in the negative
half-unit interval. The cone cutoff is chosen uniformly. -/
theorem firstStrip_fixedConeLabels {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ uIn ∈ Ico (-U) (0 : ℝ),
      ∃ E > 0, ∀ eps ∈ Ioo (0 : ℝ) E,
        let c := b0c n
        let a := firstStripPowerV c eps (vCurveEps c Λ eps uIn)
        let s := firstStripPowerV c eps (uEps eps)
        let b := firstStripPowerV c eps (epsilonSeam c Λ eps)
        (-1/2 : ℝ) ≤ a ∧ a < s ∧ s < b ∧ b < 0 ∧ uIn < uEps eps := by
  obtain ⟨U₀,hU₀,e,he,he₁,hSeam⟩ := strip2G_sourceSeamBetween n hn hΛ
  obtain ⟨lo,hlo,hi,hhi,hCoeff⟩ := rrP_uniformCurveCoefficient hn hΛ
  let N := 2*(n:ℝ)
  let U := min U₀ (min (1/(hi+1)) ((1/2:ℝ)^N))
  have hN : 0 < N := by
    have hn₀ : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    dsimp [N]
    positivity
  refine ⟨U,lt_min hU₀ (lt_min (by positivity) (by positivity)),?_⟩
  intro uIn hu
  let X := |uIn|
  have hX : 0 < X := abs_pos.mpr hu.2.ne
  have hXU : X ≤ U := by
    dsimp only [X]
    rw [abs_of_neg hu.2]
    exact neg_le.mp hu.1
  have hX₀ : X ≤ U₀ := hXU.trans (min_le_left _ _)
  have hXhi : X ≤ 1/(hi+1) := hXU.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hXN : X ≤ (1/2:ℝ)^N := hXU.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hX₁ : X ≤ 1 := hXN.trans (Real.rpow_le_one (by norm_num) (by norm_num) hN.le)
  have hNear : ∀ᶠ eps in 𝓝[>] (0:ℝ), max uIn (-(lo*X^3)) < uEps eps :=
    (bn01_tendsto_zero.mono_right nhdsWithin_le_nhds).eventually
      (eventually_gt_nhds (max_lt hu.2 (neg_lt_zero.mpr (by positivity))))
  obtain ⟨e₀,he₀,hSmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hNear
  refine ⟨min e e₀,lt_min he he₀,?_⟩
  intro eps hε c a s b
  have hεe : eps ≤ e := hε.2.le.trans (min_le_left _ _)
  have hε16 : eps ≤ 1/16 := hεe.trans he₁
  have hOrders : max uIn (-(lo*X^3)) < uEps eps := hSmall (show eps ∈ Ioo (0:ℝ) e₀ from ⟨hε.1,hε.2.trans_le (min_le_right _ _)⟩)
  have huE : uIn < uEps eps := (le_max_left _ _).trans_lt hOrders
  have ht : uEps eps < 0 := uEps_neg hε.1
  obtain ⟨hTerminal,hBelow,hBg,_,_⟩ := hSeam uIn hu.2 hX₀ eps hε.1 hεe huE
  have hbneg := hBelow.trans hBg
  have hc := b0c_sq_eq n hn
  obtain ⟨hc0,hc1⟩ := (b0Par_c_sq_mem n hn).1
  let x := (cEps c eps)^2
  let d := 1-x
  have hx : x ≤ c^2 :=
    (rrP_parameterShifts hc0 hc1 hε.1.le hε16).2.2.2.2.1
  have hd : 0 < d := sub_pos.mpr (hx.trans_lt hc1)
  have hdn : 1/N ≤ d := by
    have heq := b0Par_c_sq n hn
    change c^2 = 1-1/N at heq
    dsimp only [d]
    linarith only [hx,heq]
  have hce : cEps c eps ≠ 0 :=
    mul_ne_zero (by linarith only [hε16]) (ne_of_gt (b0Par_c_pos n hn))
  let K := curveCoeffEps c Λ eps
  obtain ⟨hKlo,hKhi⟩ := hCoeff c eps hc hε.1.le hε16
  have hK : 0 < K := hlo.trans_le hKlo
  have hv := rrP_curveFormula (Λ := Λ) hce uIn
  have hvneg : vCurveEps c Λ eps uIn < 0 := by
    rw [hv]
    exact neg_lt_zero.mpr (mul_pos hK (Real.rpow_pos_of_pos hX _))
  have hLower : lo*X^3 ≤ |vCurveEps c Λ eps uIn| := by
    rw [abs_of_neg hvneg,hv,neg_neg]
    apply mul_le_mul hKlo _ (by positivity) hK.le
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hX hX₁ (by
      norm_num
      linarith only [hx,hc1])
  have hvTop : vCurveEps c Λ eps uIn < uEps eps := by
    rw [abs_of_neg hvneg] at hLower
    exact (show vCurveEps c Λ eps uIn ≤ -(lo*X^3) by linarith only [hLower]).trans_lt
      ((le_max_right _ _).trans_lt hOrders)
  have hUpper : |vCurveEps c Λ eps uIn| ≤ X := by
    rw [abs_of_neg hvneg,hv,neg_neg,show x+2 = (x+1)+1 by ring,
      Real.rpow_add hX,Real.rpow_one,← mul_assoc]
    have hXp : X^(x+1) ≤ X := by
      nth_rw 2 [← Real.rpow_one X]
      exact Real.rpow_le_rpow_of_exponent_ge hX hX₁ (by linarith only [sq_nonneg (cEps c eps)])
    have hKX : hi*X ≤ 1 := by
      have H := (le_div_iff₀ (show 0 < hi+1 by positivity)).mp hXhi
      nlinarith only [H,hX]
    exact (mul_le_mul_of_nonneg_right
      ((mul_le_mul hKhi hXp (by positivity) hhi.le).trans hKX) hX.le).trans_eq (one_mul _)
  have hPower (v : ℝ) : firstStripPowerV c eps v = -|v|^d := by
    unfold firstStripPowerV firstStripIndex
    congr 2
    change 1/(2*(1/(2*d))) = d
    field_simp
  have hMono {v w : ℝ} (hv₀ : w < 0) (hvw : v < w) :
      firstStripPowerV c eps v < firstStripPowerV c eps w := by
    rw [hPower,hPower,abs_of_neg (hvw.trans hv₀),abs_of_neg hv₀]
    exact neg_lt_neg (Real.rpow_lt_rpow (neg_nonneg.mpr hv₀.le) (neg_lt_neg hvw) hd)
  refine ⟨?_,hMono ht hvTop,hMono hbneg hTerminal,?_,huE⟩
  · change -1/2 ≤ firstStripPowerV c eps (vCurveEps c Λ eps uIn)
    rw [hPower]
    have hV := (abs_pos.mpr hvneg.ne)
    have hPow : |vCurveEps c Λ eps uIn|^d ≤ 1/2 := calc
      _ ≤ |vCurveEps c Λ eps uIn|^(1/N) :=
        Real.rpow_le_rpow_of_exponent_ge hV (hUpper.trans hX₁) hdn
      _ ≤ ((1/2:ℝ)^N)^(1/N) :=
        Real.rpow_le_rpow (abs_nonneg _) (hUpper.trans hXN) (by positivity)
      _ = 1/2 := by
        rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/2),
          show N*(1/N)=1 by field_simp, Real.rpow_one]
    linarith only [hPow]
  · change firstStripPowerV c eps (epsilonSeam c Λ eps) < 0
    rw [hPower]
    exact neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hbneg.ne) _)


/-- RIIE1-E (E4) and RIIE1-CIN. The power-coordinate interval between
the matching and terminal labels is the exact outgoing image of the
first-strip fibre at the incoming time. -/
theorem firstStrip_fixedConePowerImage {c Λ uIn eps : ℝ}
    (hIndex : 0 < firstStripIndex c eps)
    (hIn : uIn ≤ uEps eps)
    (hEnds : vCurveEps c Λ eps uIn ≤ epsilonSeam c Λ eps)
    (hNeg : epsilonSeam c Λ eps < 0) :
    firstStripPowerV c eps '' {v : ℝ | (uIn,v) ∈ firstStrip c Λ uIn eps} =
      Icc (firstStripPowerV c eps (vCurveEps c Λ eps uIn))
        (firstStripPowerV c eps (epsilonSeam c Λ eps)) := by
  let a := vCurveEps c Λ eps uIn
  let b := epsilonSeam c Λ eps
  have hFibre : {v : ℝ | (uIn,v) ∈ firstStrip c Λ uIn eps} = Icc a b := by
    ext v
    constructor
    · intro hv
      exact ⟨hv.1.2.2.1,hv.2⟩
    · intro hv
      exact ⟨⟨le_rfl,hIn,hv.1,hv.2.trans hNeg.le⟩,hv.2⟩
  let d := 1/(2*firstStripIndex c eps)
  have hd : 0 < d := by dsimp [d]; positivity
  have hCont : Continuous fun v : ℝ => -|v|^d :=
    (continuous_abs.rpow_const (fun _ => Or.inr hd.le)).neg
  have hMono : MonotoneOn (firstStripPowerV c eps) (Icc a b) := by
    intro v hv w hw h
    change -|v|^d ≤ -|w|^d
    rw [abs_of_neg (hv.2.trans_lt hNeg),abs_of_neg (hw.2.trans_lt hNeg)]
    exact neg_le_neg (Real.rpow_le_rpow (neg_nonneg.mpr (hw.2.trans hNeg.le)) (neg_le_neg h) hd.le)
  rw [hFibre]
  exact hCont.continuousOn.image_Icc_of_monotoneOn hEnds hMono

end CriticalCollapse.EpsChainB
