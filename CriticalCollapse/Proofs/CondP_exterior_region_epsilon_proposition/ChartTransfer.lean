module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.Geometry
public import CriticalCollapse.Proofs.Spb235.Common
public import CriticalCollapse.Proofs.Rrx294.CoordinateBounds
public import CriticalCollapse.Proofs.NCData.Regions
public import CriticalCollapse.Proofs.P66ExtA.UniformSmallness
public import CriticalCollapse.Proofs.P66ExtA.JacobianRange
public import CriticalCollapse.Proofs.P66ExtA.PowerCoordinate
public import CriticalCollapse.Proofs.Model2.DiffeoOf
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology B0 DoubleNull

/-- On the terminal interval the corrected chart equals the chart prescribed in
the exterior predecessor statements, including both endpoints. -/
theorem exteriorTildeVMap_eq_predecessor {n : ℕ} {Λ a b S V₀ c ε : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hb : b ∈ Ico a 0) (hS : S ≤ 0) (hV : 0 < V₀)
    (hCentre : b0VGamma n b ≤ S)
    (hs : IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ) :
    let old := Icc S V₀
    let γ := fun v => Ω (b, v) / derivWithin (fun z => r (b, z)) old v
    EqOn (tildeVMap (b0P n a V₀) c b ε Ω r) (Rrx294.tildeV ε (c ^ 2) |b| γ) old := by
  intro old γ x hx
  have hUnique : UniqueDiffOn ℝ old := uniqueDiffOn_Icc (hS.trans_lt hV)
  have hSlice : MapsTo (fun v : ℝ => (b, v)) old (b0P n a V₀) :=
    fun v hv => ⟨hb.1, hb.2, hCentre.trans hv.1, hv.2⟩
  change (∫ v in (0 : ℝ)..x,
      (2 * |b| ^ (c ^ 2) / (Ω (b,v) / partialV (b0P n a V₀) r (b,v))) ^ (ε * (2 - ε))) =
    ∫ v in (0 : ℝ)..x, (2 * |b| ^ (c ^ 2) / γ v) ^ (ε * (2 - ε))
  apply intervalIntegral.integral_congr
  intro v hv
  have hv' : v ∈ old := (convex_Icc S V₀).ordConnected.uIcc_subset
    ⟨hS, hV.le⟩ hx hv
  have hd := (Spb235.hasDerivWithinAt_vslice
    (hs.2.2.2.1.differentiableOn (by norm_num) _ (hSlice hv')) hSlice).derivWithin (hUnique _ hv')
  simp only [γ, hd]

/-- The absolute derivative used by the corrected frozen seam matching equation
is positive at every interior label of the background terminal cone. -/
theorem exteriorTildeVMap_hasDerivAt {n : ℕ} {Λ a b S V₀ c ε : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hb : b ∈ Ico a 0) (hV : 0 < V₀)
    (hS : S ∈ Ioo (b0VGamma n b) V₀) (hε : 0 < ε * (2 - ε))
    (hs : IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ)
    (hr : 0 < partialV (b0P n a V₀) r (b, S)) :
    ∃ d > 0, HasDerivAt (tildeVMap (b0P n a V₀) c b ε Ω r) d S := by
  let P := b0P n a V₀
  let J := Icc (b0VGamma n b) V₀
  let f := fun v : ℝ =>
    (2 * |b| ^ (c ^ 2) / (Ω (b,v) / partialV P r (b,v))) ^ (ε * (2 - ε))
  have hMaps : MapsTo (fun v : ℝ => (b,v)) J P :=
    fun _ hv => ⟨hb.1, hb.2, hv.1, hv.2⟩
  have hΩpos (v : ℝ) (hv : v ∈ J) : 0 < Ω (b,v) :=
    hs.2.2.2.2.2.1 _ (hMaps hv)
  have hΩ : ContinuousOn (fun v => Ω (b,v)) J :=
    hs.2.2.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hMaps
  have hrV : ContinuousOn (fun v => partialV P r (b,v)) J :=
    (DoubleNull.contDiffOn_partialV (n := 0) (hs.2.2.2.1.of_le (by norm_num)) hs.2.1).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hMaps
  have hf : ContinuousOn f J := by
    have hEq : f = fun v =>
        (2 * |b| ^ (c ^ 2) * partialV P r (b,v) / Ω (b,v)) ^ (ε * (2 - ε)) := by
      funext v
      dsimp only [f]
      rw [div_div_eq_mul_div]
    rw [hEq]
    exact ((continuousOn_const.mul hrV).div hΩ (fun v hv => (hΩpos v hv).ne')).rpow_const
      (fun _ _ => Or.inr hε.le)
  have hpos : 0 < f S := by
    exact Real.rpow_pos_of_pos (div_pos (mul_pos (by norm_num)
      (Real.rpow_pos_of_pos (abs_pos.mpr hb.2.ne) _)) (div_pos (hΩpos S ⟨hS.1.le, hS.2.le⟩) hr)) _
  have hJ : J ∈ 𝓝 S := Icc_mem_nhds hS.1 hS.2
  have h0 : 0 ∈ J := ⟨(b0Vchart_neg hb.2).le, hV.le⟩
  have hSS : S ∈ J := ⟨hS.1.le, hS.2.le⟩
  have hfint : IntervalIntegrable f MeasureTheory.volume 0 S :=
    (hf.mono ((convex_Icc _ _).ordConnected.uIcc_subset h0 hSS)).intervalIntegrable
  refine ⟨f S, hpos, intervalIntegral.integral_hasDerivAt_right hfint ?_ (hf.continuousAt hJ)⟩
  exact ⟨J, hJ, hf.aestronglyMeasurable measurableSet_Icc⟩

/-- For sufficiently small cones and perturbations the seam is strictly
inside the full terminal cone. This supplies the endpoint hypotheses for the
chart equality and the absolute derivative. -/
theorem exteriorCorrectedSeam_in_fullCone (n : ℕ) (hn : 4 ≤ n) {c Λ : ℝ}
    (hc : 0 < c) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ a ∈ Ico (-U) 0, ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      let b := uEpsVal ε
      let S := coordV n (vCurve ((1 - ε) * c) Λ b)
      b ∈ Ioo a 0 ∧ S ∈ Ioo (b0VGamma n b) 0 ∧ ε < 1 := by
  let T := NCData.curveCoeffEps c Λ 0 ^ (-(1 / (c ^ 2 + 1)))
  have hT : 0 < T := by
    have hK : 0 < NCData.curveCoeffEps c Λ 0 := by
      unfold NCData.curveCoeffEps
      exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
    exact Real.rpow_pos_of_pos hK _
  refine ⟨T / 2, half_pos hT, ?_⟩
  intro a ha
  have hAbs : |a| < T := by
    rw [abs_of_neg ha.2]
    linarith only [ha.1, hT]
  obtain ⟨σ, hσ, hOrder⟩ :=
    NCData.exists_smallEps_orderCutoff hΛ hc.ne' hAbs
  obtain ⟨θ, hθ, hCut⟩ :=
    P66ExtA.cutoff_uniform_threshold (abs_pos.mpr ha.2.ne) (lt_min one_pos hσ)
  refine ⟨θ, hθ.1, ?_⟩
  intro ε hε b S
  obtain ⟨hεmin, _, hAbsE⟩ := hCut ε hε
  have hb0 : b < 0 := Elem.uEps_neg hε.1
  have hab : a < b := by
    change |b| < |a| at hAbsE
    rw [abs_of_neg hb0, abs_of_neg ha.2] at hAbsE
    linarith
  have heσ : ε < σ := hεmin.2.trans_le (min_le_right _ _)
  have he1 : ε < 1 := hεmin.2.trans_le (min_le_left _ _)
  obtain ⟨hce, hSmall⟩ := hOrder ε hε.1 heσ
  have hv0 := NCData.vCurveEps_neg c Λ ε b hΛ hce hb0
  have hbv := NCData.vCurveEps_gt_u_onInterval hΛ hce ha.2 hb0 hSmall b ⟨hab.le, le_rfl⟩
  have heq : vCurve ((1 - ε) * c) Λ b = NCData.vCurveEps c Λ ε b := by
    change -(4 ^ zC ((1 - ε) * c) * |Λ| ^ (1 / ((1 - ε) * c) ^ 2) *
        |b| ^ (1 + alphaC ((1 - ε) * c) / ((1 - ε) * c) ^ 2)) =
      -(4 ^ zC ((1 - ε) * c)) * |Λ| ^ (1 / ((1 - ε) * c) ^ 2) *
        |b| ^ (1 + alphaC ((1 - ε) * c) / ((1 - ε) * c) ^ 2)
    ring
  refine ⟨⟨hab, hb0⟩, ?_, he1⟩
  dsimp only [S]
  rw [heq]
  exact ⟨(b0Vchart_lt_iff (by omega) hb0 hv0).mpr hbv, b0Vchart_neg hv0⟩

/-- The exterior size rows give an epsilon-independent lower bound for the
corrected chart width, before any perturbed development is chosen. -/
theorem exteriorTildeVMap_uniformWidth {n : ℕ} {Λ a V₀ c ε A : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hV : 0 < V₀) (hc : c ^ 2 ≤ 1) (hε : ε ∈ Ioo (0 : ℝ) 1) (hA : 1 ≤ A)
    (hs : IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ) :
    let b := uEpsVal ε
    let P := b0P n a V₀
    b ∈ Ico a 0 →
    (∀ v ∈ Icc 0 V₀,
      A⁻¹ * |b| ^ (c ^ 2) ≤ Ω (b,v) ∧ Ω (b,v) ≤ A * |b| ^ (c ^ 2) ∧
      A⁻¹ * |b| ^ (c ^ 2 + 2) ≤ partialV P r (b,v) ∧
      partialV P r (b,v) ≤ A * |b| ^ (c ^ 2 + 2)) →
    let VSharp := (128 * A ^ 2)⁻¹ * V₀ / 2
    VSharp ∈ Ioo 0 V₀ ∧ 2 * VSharp ≤ tildeVMap P c b ε Ω r V₀ := by
  intro b P hb hSize VSharp
  let q := c ^ 2
  let G := fun v : ℝ => 2 * |b| ^ q / (Ω (b,v) / partialV P r (b,v))
  let F := fun v : ℝ => G v ^ (ε * (2 - ε))
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hU : |b| = (2 : ℝ) ^ (-1 / ε) := by
    unfold b uEpsVal
    rw [abs_neg, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _), neg_div]
  have hb0 := abs_pos.mpr hb.2.ne
  have hMap : MapsTo (fun v : ℝ => (b,v)) (Icc 0 V₀) P := fun _ hv =>
    ⟨hb.1, hb.2, (b0Vchart_neg hb.2).le.trans hv.1, hv.2⟩
  have hΩ (v : ℝ) (hv : v ∈ Icc 0 V₀) : 0 < Ω (b,v) :=
    hs.2.2.2.2.2.1 _ (hMap hv)
  have hFormula : G = fun v => 2 * |b| ^ q * partialV P r (b,v) / Ω (b,v) := by
    funext v
    exact div_div_eq_mul_div _ _ _
  have hCont : ContinuousOn F (Icc 0 V₀) := by
    have hΩC := hs.2.2.1.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hMap
    have hVC := (DoubleNull.contDiffOn_partialV (n := 0)
      (hs.2.2.2.1.of_le (by norm_num)) hs.2.1).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hMap
    dsimp only [F]
    rw [hFormula]
    exact ((continuousOn_const.mul hVC).div hΩC (fun v hv => (hΩ v hv).ne')).rpow_const
      (fun _ _ => Or.inr (mul_nonneg hε.1.le (by linarith [hε.2])))
  let k : ℝ := (128 * A ^ 2)⁻¹
  have hk : 0 < k := by dsimp [k]; positivity
  have hk1 : k ≤ 1 := by
    dsimp [k]
    rw [inv_eq_one_div, div_le_one (by positivity : (0 : ℝ) < 128 * A ^ 2)]
    nlinarith [one_le_pow₀ (n := 2) hA]
  have hLower (v : ℝ) (hv : v ∈ Icc 0 V₀) : k ≤ F v := by
    obtain ⟨hΩlo, hΩhi, hrLo, hrHi⟩ := hSize v hv
    have hL : 0 < |b| ^ q := Real.rpow_pos_of_pos hb0 _
    have hR : 0 < |b| ^ (q + 2) := Real.rpow_pos_of_pos hb0 _
    have hrv : 0 < partialV P r (b,v) := (mul_pos (inv_pos.mpr hA0) hR).trans_le hrLo
    have hGlo : (2 / A ^ 2) * |b| ^ (q + 2) ≤ G v := by
      rw [hFormula]
      apply (le_div_iff₀ (hΩ v hv)).mpr
      calc
        _ ≤ ((2 / A ^ 2) * |b| ^ (q + 2)) * (A * |b| ^ q) :=
          mul_le_mul_of_nonneg_left hΩhi (by positivity)
        _ = (2 * |b| ^ q) * (A⁻¹ * |b| ^ (q + 2)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hrLo (by positivity)
    have hGhi : G v ≤ (2 * A ^ 2) * |b| ^ (q + 2) := by
      rw [hFormula]
      apply (div_le_iff₀ (hΩ v hv)).mpr
      calc
        _ ≤ (2 * |b| ^ q) * (A * |b| ^ (q + 2)) :=
          mul_le_mul_of_nonneg_left hrHi (by positivity)
        _ = ((2 * A ^ 2) * |b| ^ (q + 2)) * (A⁻¹ * |b| ^ q) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hΩlo (by positivity)
    have bound := (P66ExtA.inverseJacobian_range hε.1 hε.2.le (sq_nonneg c) hc hA hU
      hGlo hGhi).2.2
    have hG : 0 < G v := div_pos (by positivity) (div_pos (hΩ v hv) hrv)
    have hF : 0 < F v := Real.rpow_pos_of_pos hG _
    rw [Real.rpow_neg hG.le] at bound
    change (F v)⁻¹ ≤ 128 * A ^ 2 at bound
    have hB : 0 < 128 * A ^ 2 := by positivity
    simpa only [inv_inv] using (inv_le_inv₀ hB (inv_pos.mpr hF)).mpr bound
  have hi : IntervalIntegrable F MeasureTheory.volume 0 V₀ := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hV.le]
  have hIntegral := intervalIntegral.integral_mono_on hV.le
    (intervalIntegrable_const (c := k)) hi hLower
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm V₀ k] at hIntegral
  have hVS : VSharp = k * V₀ / 2 := rfl
  refine ⟨⟨by rw [hVS]; positivity, ?_⟩, ?_⟩
  · rw [hVS]
    have hm := mul_le_mul_of_nonneg_right hk1 hV.le
    linarith
  · rw [hVS, show 2 * (k * V₀ / 2) = k * V₀ by ring]
    exact hIntegral

/-- The corrected terminal chart is a closed-interval diffeomorphism across
zero. The strip image and the exterior rectangle consequently use a single
rectangular derivative domain. -/
theorem exteriorTildeVMap_domain {n : ℕ} {Λ a b S V₀ c ε : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hb : b ∈ Ico a 0) (hS : S < 0) (hV : 0 < V₀)
    (hCentre : b0VGamma n b ≤ S)
    (hs : IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ)
    (hr : ∀ p ∈ b0P n a V₀, 0 < partialV (b0P n a V₀) r p) :
    let T := tildeVMap (b0P n a V₀) c b ε Ω r
    let S₂ := (fun p : ℝ × ℝ => (p.1, T p.2)) '' (Icc a b ×ˢ Icc S 0)
    let E := Icc a b ×ˢ Icc 0 (T V₀)
    T 0 = 0 ∧ T S < 0 ∧ 0 < T V₀ ∧
    IsIncrDiffeoOn 4 T (Function.invFunOn T (Icc S V₀))
      (Icc S V₀) (Icc (T S) (T V₀)) ∧
    S₂ ∪ E = Icc a b ×ˢ Icc (T S) (T V₀) := by
  intro T S₂ E
  let P := b0P n a V₀
  let J := Icc S V₀
  let γ := fun v : ℝ => Ω (b,v) / partialV P r (b,v)
  let K := 2 * |b| ^ (c ^ 2)
  have hK : 0 < K :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr hb.2.ne) _)
  have hMaps : MapsTo (fun v : ℝ => (b,v)) J P :=
    fun _ hv => ⟨hb.1, hb.2, hCentre.trans hv.1, hv.2⟩
  have hPos (v : ℝ) (hv : v ∈ J) : 0 < γ v :=
    div_pos (hs.2.2.2.2.2.1 _ (hMaps hv)) (hr _ (hMaps hv))
  have hγ : ContDiffOn ℝ 3 γ J :=
    (hs.2.2.1.div (DoubleNull.contDiffOn_partialV (n := 3) hs.2.2.2.1 hs.2.1)
      (fun p hp => (hr p hp).ne')).comp (contDiffOn_const.prodMk contDiffOn_id) hMaps
  obtain ⟨hZero, _, _, hT, _, _, _, _, hDT, _, _⟩ :=
    P66ExtA.powerCoordinate_chart hS.le hV hK hγ hPos (s := ε * (2 - ε))
  have hZero : T 0 = 0 := hZero
  have hTJ : ContDiffOn ℝ 4 T J := hT
  have hDT' (v : ℝ) (hv : v ∈ J) : 0 < derivWithin T J v := by
    change 0 < derivWithin (fun x => ∫ w in (0 : ℝ)..x, (K / γ w) ^ (ε * (2 - ε))) J v
    rw [hDT v hv]
    exact Real.rpow_pos_of_pos (div_pos hK (hPos v hv)) _
  have hJ : J.Nontrivial :=
    ⟨S, left_mem_Icc.mpr (hS.trans hV).le, V₀, right_mem_Icc.mpr (hS.trans hV).le,
      (hS.trans hV).ne⟩
  have hChart := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos
    ordConnected_Icc hJ hTJ (by norm_num) hDT'
  have hLo : T S < 0 := hZero ▸ hChart.strictMonoOn
    (left_mem_Icc.mpr (hS.trans hV).le) ⟨hS.le, hV.le⟩ hS
  have hHi : 0 < T V₀ := hZero ▸ hChart.strictMonoOn
    ⟨hS.le, hV.le⟩ (right_mem_Icc.mpr (hS.trans hV).le) hV
  have hImg : T '' Icc S 0 = Icc (T S) 0 := by
    calc
      _ = Icc (T S) (T 0) :=
        (hTJ.continuousOn.mono (Icc_subset_Icc le_rfl hV.le)).image_Icc_of_monotoneOn
          hS.le (hChart.strictMonoOn.monotoneOn.mono (Icc_subset_Icc le_rfl hV.le))
      _ = _ := by rw [hZero]
  have hS₂ : S₂ = Icc a b ×ˢ Icc (T S) 0 := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hq.1, hImg ▸ mem_image_of_mem T hq.2⟩
    · intro hp
      obtain ⟨v, hv, he⟩ := (hImg.symm ▸ hp.2 : p.2 ∈ T '' Icc S 0)
      exact ⟨(p.1,v), ⟨hp.1,hv⟩, Prod.ext rfl he⟩
  refine ⟨hZero, hLo, hHi, ?_, ?_⟩
  · have him : T '' J = Icc (T S) (T V₀) :=
      hTJ.continuousOn.image_Icc_of_monotoneOn (hS.trans hV).le hChart.strictMonoOn.monotoneOn
    exact him ▸ hChart
  · rw [hS₂]
    ext p
    constructor
    · rintro (hp | hp)
      · exact ⟨hp.1, hp.2.1, hp.2.2.trans hHi.le⟩
      · exact ⟨hp.1, hLo.le.trans hp.2.1, hp.2.2⟩
    · intro hp
      rcases le_total p.2 0 with hv | hv
      · exact Or.inl ⟨hp.1, hp.2.1, hv⟩
      · exact Or.inr ⟨hp.1, hv, hp.2.2⟩

end CriticalCollapse.Cond
