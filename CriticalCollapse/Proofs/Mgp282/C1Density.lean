module

public import CriticalCollapse.Proofs.Mgp282.SmoothTests
public import CriticalCollapse.Proofs.Mgp282.CompactLimit

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set MeasureTheory Filter
open scoped Topology

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L631): a first-order weak
identity with continuous coefficients extends from smooth compact tests
to C¹ compact tests, by normalized convolution and dominated convergence. -/
lemma c1_test_extension {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {A B C : ℝ × ℝ → ℝ} (hA : ContinuousOn A U) (hB : ContinuousOn B U)
    (hC : ContinuousOn C U)
    (hw : ∀ τ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) τ → HasCompactSupport τ →
      tsupport τ ⊆ U →
      (∫ q, A q * τ q) + (∫ q, B q * fderiv ℝ τ q (1,0)) +
        (∫ q, C q * fderiv ℝ τ q (0,1)) = 0)
    {θ : ℝ × ℝ → ℝ} (hθ : ContDiff ℝ 1 θ) (hs : HasCompactSupport θ)
    (ht : tsupport θ ⊆ U) :
    (∫ q, A q * θ q) + (∫ q, B q * fderiv ℝ θ q (1,0)) +
      (∫ q, C q * fderiv ℝ θ q (0,1)) = 0 := by
  obtain ⟨δ,hδ,hδU⟩ := hs.isCompact.exists_cthickening_subset_open hU ht
  let K := Metric.cthickening δ (tsupport θ)
  have hK : IsCompact K := hs.isCompact.cthickening
  let φ : ℕ → ContDiffBump (0 : ℝ × ℝ) := fun n =>
    ⟨δ / (n + 1 : ℝ) / 2, δ / (n + 1 : ℝ), by positivity, by
      have hn : 0 < δ / (n + 1 : ℝ) := by positivity
      linarith⟩
  have hφle : ∀ n, (φ n).rOut ≤ δ := by
    intro n
    exact div_le_self hδ.le (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)
  have hφlim : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => δ / (n + 1 : ℝ)) atTop (𝓝 0)
    simpa only [mul_zero, mul_one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
  let θn := fun n => smoothTest (φ n) θ
  have hnreg : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (θn n) ∧ HasCompactSupport (θn n) :=
    fun n => smoothTest_regular (φ n) hθ.continuous hs
  have hns : ∀ n, tsupport (θn n) ⊆ K := fun n => smoothTest_support (φ n) hs (hφle n)
  obtain ⟨C0,hC0⟩ := hs.exists_bound_of_continuous hθ.continuous
  have hC0pos : 0 ≤ C0 := (norm_nonneg (θ 0)).trans (hC0 0)
  have hnB : ∀ n q, ‖θn n q‖ ≤ C0 := fun n q =>
    smoothTest_bound (φ n) hθ.continuous hC0pos hC0 q
  have hlim0 := compact_integral_limit hK (hA.mono hδU)
    (fun n => (hnreg n).1.continuous) hns hnB
    (fun q => (smoothTest_tendsto hφlim hθ hs q (1,0)).1)
  have hlimD : ∀ v : ℝ × ℝ, ∀ D : ℝ × ℝ → ℝ, ContinuousOn D U →
      Tendsto (fun n => ∫ q, D q * fderiv ℝ (θn n) q v) atTop
        (𝓝 (∫ q, D q * fderiv ℝ θ q v)) := by
    intro v D hD
    have hdcont : Continuous (fun q => fderiv ℝ θ q v) :=
      (hθ.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hdcompact : HasCompactSupport (fun q => fderiv ℝ θ q v) :=
      hs.isCompact.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_fderiv_apply_subset ℝ v)
    obtain ⟨Cv,hCv⟩ := hdcompact.exists_bound_of_continuous hdcont
    have hCvpos : 0 ≤ Cv := (norm_nonneg (fderiv ℝ θ 0 v)).trans (hCv 0)
    apply compact_integral_limit hK (hD.mono hδU)
      (fun n => ((hnreg n).1.continuous_fderiv (by simp)).clm_apply continuous_const)
      (fun n => (tsupport_fderiv_apply_subset ℝ v).trans (hns n))
    · intro n q
      change ‖fderiv ℝ (smoothTest (φ n) θ) q v‖ ≤ Cv
      rw [smoothTest_direction (φ n) hθ hs]
      exact smoothTest_bound (φ n) hdcont hCvpos hCv q
    · exact fun q => (smoothTest_tendsto hφlim hθ hs q v).2
  have hlim := (hlim0.add (hlimD (1,0) B hB)).add (hlimD (0,1) C hC)
  have he : ∀ n, (∫ q, A q * θn n q) + (∫ q, B q * fderiv ℝ (θn n) q (1,0)) +
      (∫ q, C q * fderiv ℝ (θn n) q (0,1)) = 0 := fun n =>
    hw (θn n) (hnreg n).1 (hnreg n).2 ((hns n).trans hδU)
  have hz : Tendsto (fun n => (∫ q, A q * θn n q) +
      (∫ q, B q * fderiv ℝ (θn n) q (1,0)) +
      (∫ q, C q * fderiv ℝ (θn n) q (0,1))) atTop (𝓝 0) := by
    simpa only [he] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  exact tendsto_nhds_unique hlim hz

end CriticalCollapse.Mgp282
