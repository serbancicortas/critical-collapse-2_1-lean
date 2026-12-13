module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set MeasureTheory ContinuousLinearMap
open scoped Convolution Topology

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L634): mollifying a continuous
field whose weak time derivative vanishes gives a classical zero time
derivative wherever the translated smoothing kernel stays in the domain. -/
lemma weak_zero_mollified_derivative {U : Set (ℝ × ℝ)} {K : ℝ × ℝ → ℝ}
    (hK : Continuous K)
    (hw : ∀ τ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) τ → HasCompactSupport τ →
      tsupport τ ⊆ U → (∫ q, K q * fderiv ℝ τ q (1,0)) = 0)
    (φ : ContDiffBump (0 : ℝ × ℝ)) {p : ℝ × ℝ}
    (hp : Metric.closedBall p φ.rOut ⊆ U) :
    HasDerivAt (fun s => (K ⋆[lsmul ℝ ℝ, volume] φ.normed volume) (s,p.2)) 0 p.1 := by
  let : Measure.IsAddLeftInvariant (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let κ := φ.normed volume
  let τ : ℝ × ℝ → ℝ := fun q => κ (p-q)
  have hκ : ContDiff ℝ (⊤ : ℕ∞) κ := φ.contDiff_normed
  have hcτ : ContDiff ℝ (⊤ : ℕ∞) τ := hκ.comp (contDiff_const.sub contDiff_id)
  have hsτ : HasCompactSupport τ := φ.hasCompactSupport_normed.comp_homeomorph
    (Homeomorph.subLeft p)
  have htτ : tsupport τ ⊆ U := by
    intro q hq
    have he := (Set.ext_iff.mp (tsupport_comp_eq_preimage κ (Homeomorph.subLeft p)) q).mp hq
    change p-q ∈ tsupport κ at he
    rw [φ.tsupport_normed_eq] at he
    apply hp
    simpa only [Metric.mem_closedBall, dist_zero_right, dist_eq_norm, sub_zero, norm_sub_rev] using he
  have hτd : ∀ q, fderiv ℝ τ q (1,0) = -(fderiv ℝ κ (p-q) (1,0)) := by
    intro q
    have hd := (hκ.differentiable (by simp) (p-q)).hasFDerivAt.comp q
      ((hasFDerivAt_const p q).sub (hasFDerivAt_id q))
    change fderiv ℝ (κ ∘ (fun t => p-t)) q (1,0) = _
    rw [hd.fderiv]
    simp
  have hwτ := hw τ hcτ hsτ htτ
  simp_rw [hτd, mul_neg] at hwτ
  rw [integral_neg] at hwτ
  have hz : ((K ⋆[(lsmul ℝ ℝ).precompR (ℝ × ℝ), volume] fderiv ℝ κ) p) (1,0) = 0 := by
    rw [convolution_precompR_apply _ hK.locallyIntegrable (φ.hasCompactSupport_normed.fderiv ℝ)
      (hκ.continuous_fderiv (by simp))]
    change (∫ q, K q * fderiv ℝ κ (p-q) (1,0)) = 0
    linarith only [hwτ]
  have hκc : HasCompactSupport κ := φ.hasCompactSupport_normed
  have hd := hκc.hasFDerivAt_convolution_right
    (μ := (volume : Measure (ℝ × ℝ))) (lsmul ℝ ℝ)
      (hK.locallyIntegrable (μ := (volume : Measure (ℝ × ℝ)))) (hκ.of_le (by simp)) p
  have hds := hd.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  rw [hz] at hds
  convert! hds using 1

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L634): a continuous function
with zero weak time derivative is constant on each compact time segment
contained in the open domain. This proves the source's mollification step. -/
lemma weak_zero_section_const {U : Set (ℝ × ℝ)} {K : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hK : Continuous K)
    (hw : ∀ τ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) τ → HasCompactSupport τ →
      tsupport τ ⊆ U → (∫ q, K q * fderiv ℝ τ q (1,0)) = 0)
    {a b x : ℝ} (hab : a ≤ b) (hseg : ∀ s ∈ Icc a b, (s,x) ∈ U) :
    K (a,x) = K (b,x) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let S := (fun s : ℝ => (s,x)) '' Icc a b
  have hS : IsCompact S := isCompact_Icc.image (continuous_id.prodMk continuous_const)
  have hSU : S ⊆ U := by
    rintro q ⟨s,hs,rfl⟩
    exact hseg s hs
  obtain ⟨δ,hδ,hδU⟩ := hS.exists_cthickening_subset_open hU hSU
  let φ : ℕ → ContDiffBump (0 : ℝ × ℝ) := fun n =>
    ⟨δ / (n + 1 : ℝ) / 2, δ / (n + 1 : ℝ), by positivity,
      by
        have hn : 0 < δ / (n + 1 : ℝ) := by positivity
        linarith⟩
  have hle : ∀ n, (φ n).rOut ≤ δ := by
    intro n
    change δ / (n + 1 : ℝ) ≤ δ
    exact div_le_self hδ.le (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)
  have hd : ∀ n s, s ∈ Icc a b →
      HasDerivAt (fun t => (K ⋆[lsmul ℝ ℝ, volume] (φ n).normed volume) (t,x)) 0 s := by
    intro n s hs
    apply weak_zero_mollified_derivative hK hw (φ n) (p := (s,x))
    exact (Metric.closedBall_subset_closedBall (hle n)).trans
      ((Metric.closedBall_subset_cthickening (mem_image_of_mem _ hs) δ).trans hδU)
  have he : ∀ n, (K ⋆[lsmul ℝ ℝ, volume] (φ n).normed volume) (a,x) =
      (K ⋆[lsmul ℝ ℝ, volume] (φ n).normed volume) (b,x) := by
    intro n
    have hc : ContinuousOn (fun t => (K ⋆[lsmul ℝ ℝ, volume] (φ n).normed volume) (t,x))
        (Icc a b) := fun s hs => (hd n s hs).continuousAt.continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc
      (fun s hs => hd n s ⟨hs.1.le,hs.2.le⟩) (intervalIntegrable_const (c := (0 : ℝ)))
    simp only [intervalIntegral.integral_zero] at hftc
    linarith only [hftc]
  have hφ : Filter.Tendsto (fun n => (φ n).rOut) Filter.atTop (𝓝 0) := by
    change Filter.Tendsto (fun n : ℕ => δ / (n + 1 : ℝ)) Filter.atTop (𝓝 0)
    simpa only [mul_zero, mul_one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
  have hsymm : (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip = lsmul ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change v * u = u * v
    exact mul_comm v u
  have ha := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hφ hK (a,x)
  have hb := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hφ hK (b,x)
  simp_rw [convolution_symm (lsmul ℝ ℝ) hsymm] at ha hb
  exact tendsto_nhds_unique ha (by simpa only [he] using hb)

end CriticalCollapse.Mgp282
