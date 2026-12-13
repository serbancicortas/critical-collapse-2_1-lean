module

public import CriticalCollapse.Proofs.MiscBGB.CommonRegionITransfer
public import CriticalCollapse.Proofs.MiscBGB.RegionIRadiusRefined
public import CriticalCollapse.Proofs.MiscBGB.FirstStripWeights

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set B0 Elem Ri211 Gt36

/-- IIF-BG power-coordinate support (arXiv v1 L.1301): the actual chart
has exactly the integer-power weights used in the Region I conversion. -/
theorem background_chart_nat_weights {n : ℕ} (hn : 4 ≤ n)
    {v : ℝ} (hv : v < 0) :
    |B0.b0Vchart n v|^(2*n) = |v| ∧
    |B0.b0Vchart n v|^(2*n-1) = |B0.b0Vchart n v|^(2*(n:ℝ)-1) ∧
    |B0.b0Vchart n v|^(n-1) = |B0.b0Vchart n v|^((n:ℝ)-1) := by
  have hi := (background_power_chart 2 hn).leftInvOn hv
  have habs := congrArg abs hi
  change |-|B0.b0Vchart n v|^(2*(n:ℝ))| = |v| at habs
  rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at habs
  constructor
  · simpa only [← Real.rpow_natCast,Nat.cast_mul,Nat.cast_ofNat] using habs
  · constructor
    · rw [← Real.rpow_natCast]
      congr 1
      rw [Nat.cast_sub (by omega : 1 ≤ 2*n)]
      norm_num
    · rw [← Real.rpow_natCast]
      congr 1
      rw [Nat.cast_sub (by omega : 1 ≤ n)]
      norm_num

/-- IIF-BG actual common-chart Region I bounds (II-F-CLOSE section
2.1 S1-S6): full U9 estimates, the exact power Jacobian and the actual
solution give every source row away from the centre. The geometric
sixth-width is a domain restriction for this helper; the source-strip
root derives it from its actual epsilon curve. One coefficient and
cutoff precede all cones and points. -/
theorem bgCommon_regionI_firstStripBounds {n : ℕ} (hn : 4 ≤ n)
    {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ U ≤ bgSourceCutoff hn hΛ ∧
    ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
      let D := B0.toUV n '' B0.b0D uIn
      let O := bgCommonLapse hn hΛ uIn
      let r := bgCommonRadius hn hΛ uIn
      let phi := bgCommonScalar hn hΛ uIn
      let g := bondiGamma D O r
      ∀ p ∈ regionK (b0c n^2)
          ((4:ℝ)^(zC (b0c n)-1)*|Λ|^(1/b0c n^2)) uIn,
        |p.2| ≤ |p.1|/6 →
        let P := B0.toUV n p
        |P.1|/3 ≤ r P ∧ r P ≤ |P.1| ∧ |partialU D r P| ≤ 1 ∧
        O P = g P * partialV D r P ∧ O P ≤ C*|P.1|^(b0c n^2) ∧
        partialV D r P ≤ C*(|P.1|^(b0c n^2+2)+|P.2|^(2*(n:ℝ)-1)) ∧
        g P ≤ C*|P.1|^(b0c n^2)/
          (|P.1|^(b0c n^2+2)+|P.2|^(2*(n:ℝ)-1)) ∧
        |partialU D phi P| ≤ C*|P.1|^(-1:ℝ) ∧
        |partialV D phi P| ≤ C*
          (|P.2|^((n:ℝ)-1)*|P.1|^(-1/2:ℝ)+|P.1|^(b0c n^2+1)) := by
  obtain ⟨C0,hC0,U0,hU0,hU01,hU0S,H0⟩ := bgSource_regionI_bounds hn hΛ
  obtain ⟨C1,hC1,U1,hU1,_,_,H1⟩ := bgSource_regionI_radius_errors hn hΛ
  let U := min U0 (min U1 (min (u9SourceCutoff hn hΛ) (12*C1)⁻¹))
  have hU : 0 < U := lt_min hU0 (lt_min hU1
    (lt_min (u9SourceCutoff_spec hn hΛ).1 (by positivity)))
  have hUU0 : U ≤ U0 := min_le_left _ _
  have hUU1 : U ≤ U1 := (min_le_right _ _).trans (min_le_left _ _)
  have hU9 : U ≤ u9SourceCutoff hn hΛ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUC : U ≤ (12*C1)⁻¹ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let K := (4:ℝ)^(zC (b0c n)-1)*|Λ|^(1/b0c n^2)
  have hK : 0 < K := by
    dsimp [K]
    have := abs_pos.mpr hΛ.ne
    positivity
  let B := 1+K^(-(b0c n^2))
  have hB : 0 < B := by dsimp [B]; positivity
  let C := 1+2*(n:ℝ)*C0+2*(n:ℝ)+B*C0+C0
  have hnR : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hC : 0 < C := by dsimp [C]; positivity
  have h2C : 2*(n:ℝ)*C0 ≤ C := by dsimp [C]; nlinarith only [hC0,hnR,mul_pos hB hC0]
  have hnC : 2*(n:ℝ) ≤ C := by dsimp [C]; nlinarith only [hC0,hnR,mul_pos hB hC0]
  have hBC : B*C0 ≤ C := by dsimp [C]; nlinarith only [hC0,hnR,mul_pos hB hC0]
  have h0C : C0 ≤ C := by dsimp [C]; nlinarith only [hC0,hnR,mul_pos hB hC0]
  refine ⟨U,hU,hUU0.trans hU01,hUU0.trans hU0S,C,hC,?_⟩
  intro uIn huIn D O r phi g p hp hwidth P
  have hcut : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; linarith only [huIn.1]
  have huS : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0 :=
    ⟨by linarith only [huIn.1,hUU0.trans hU0S],huIn.2⟩
  have hpD := bgSource_regionI_subset hn hΛ uIn hp
  have hv0 : p.2 < 0 := hpD.2.2
  have hUp : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  have hUU : |p.1| ≤ U := by
    rw [abs_of_neg hp.2.1]
    linarith only [hp.1,huIn.1]
  have hUle1 := hUU.trans (hUU0.trans hU01)
  have hsol := (bgSource_solution hn hΛ uIn huS).1 2 le_rfl
  have hRchain := bgCommon_regionI_pullback_partials hn hΛ uIn huS (hcut.trans hU9)
    (hsol.2.2.2.1.of_le (by norm_num)) p hp
  have hPchain := bgCommon_regionI_pullback_partials hn hΛ uIn huS (hcut.trans hU9)
    (hsol.2.2.2.2.1.of_le (by norm_num)) p hp
  change partialU D r P = _ ∧ partialV D r P = _ at hRchain
  change partialU D phi P = _ ∧ partialV D phi P = _ at hPchain
  have hPf : P.1 = p.1 := rfl
  have hPs : P.2 = B0.b0Vchart n p.2 := rfl
  have hi := (background_power_chart 2 hn).leftInvOn hv0
  have hr : r P = bgSourceRadius hn hΛ uIn p := by
    change bgSourceRadius hn hΛ uIn (p.1,B0.b0vOfV n (B0.b0Vchart n p.2)) = _
    rw [hi]
  have hO : O P = (2*(n:ℝ)*|B0.b0Vchart n p.2|^(2*(n:ℝ)-1))*bgSourceLapse hn hΛ uIn p := by
    change bgCommonLapse hn hΛ uIn (B0.toUV n p) = _
    rw [bgCommon_lapse_eq hn hΛ uIn _ (B0.b0Vchart_neg hv0)]
    change _ * bgSourceLapse hn hΛ uIn (p.1,B0.b0vOfV n (B0.b0Vchart n p.2)) = _
    rw [hi]
    rfl
  have hb := H0 uIn huIn.2 (hcut.trans hUU0) p hp
  have he := H1 uIn huIn.2 (hcut.trans hUU1) p hp
  have hCU : C1*|p.1| ≤ 1/12 := by
    have hh := mul_le_mul_of_nonneg_left (hUU.trans hUC) hC1.le
    have heq : C1*(12*C1)⁻¹ = (1/12:ℝ) := by field_simp
    rwa [heq] at hh
  have hRad := regionI_source_radius_normalized hUp hUle1 (abs_nonneg p.2)
    hwidth hC1.le hCU (r := bgSourceRadius hn hΛ uIn p)
    (by simpa only [abs_of_neg hp.2.1,abs_of_neg hv0,neg_sub_neg] using he.1)
  have hweights := background_chart_nat_weights hn hv0
  have hRawRegion : K*|p.1|^(b0c n^2+2) ≤ |B0.b0Vchart n p.2|^(2*n) := by
    rw [hweights.1,abs_of_neg hv0]
    have hh := hp.2.2.2
    change p.2 ≤ -(K*|p.1|^(b0c n^2+2)) at hh
    linarith only [hh]
  have hrawScalar : |partialV (regionK (b0c n^2) K uIn) (bgSourceScalar hn hΛ uIn) p| ≤
      C0*(|p.1| * |B0.b0Vchart n p.2|^(2*n))^(-1/2:ℝ) := by
    rw [hweights.1]
    simpa only [abs_mul] using hb.2.2.2.2.2.2.2.2.2
  have hrows := iifBg_caseI_outgoing_bounds hn (b0Par_c_sq n hn) hUp hUle1
    (abs_pos.mpr (B0.b0Vchart_neg hv0).ne) hK hC0.le hRawRegion
    (by simpa only [hweights.1] using hb.2.2.2.2.2.2.1)
    (by simpa only [hweights.1] using hb.2.2.2.2.2.2.2.1)
    ⟨hb.1,hb.2.1⟩ hrawScalar
  dsimp only at hrows
  rw [hweights.2.1,hweights.2.2] at hrows
  have hJ : 0 < 2*(n:ℝ)*|B0.b0Vchart n p.2|^(2*(n:ℝ)-1) := by
    have := abs_pos.mpr (B0.b0Vchart_neg (n := n) hv0).ne
    positivity
  have hg : g P = bgSourceLapse hn hΛ uIn p /
      partialV (regionK (b0c n^2) K uIn) (bgSourceRadius hn hΛ uIn) p := by
    change O P / partialV D r P = _
    rw [hO,hRchain.2,mul_div_mul_left _ _ hJ.ne']
  have hrv : 0 < partialV D r P := by
    rw [hRchain.2]
    exact mul_pos hJ (by linarith only [hb.1])
  simp only [hPf,hPs]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [hr] using hRad.1
  · simpa only [hr] using hRad.2
  · rw [hRchain.1]
    exact abs_le.mpr ⟨by linarith only [hb.2.2.2.1],by linarith only [hb.2.2.1]⟩
  · exact (div_mul_cancel₀ _ hrv.ne').symm
  · rw [hO]
    exact hrows.1.trans
      (mul_le_mul_of_nonneg_right h2C (by positivity))
  · rw [hRchain.2]
    exact hrows.2.1.trans
      (mul_le_mul_of_nonneg_right hnC (by positivity))
  · rw [hg]
    exact hrows.2.2.1.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hBC (by positivity)) (by positivity))
  · rw [hPchain.1]
    have hh := hb.2.2.2.2.2.2.2.2.1
    simpa only [Real.rpow_neg_one,div_eq_mul_inv] using
      hh.trans (div_le_div_of_nonneg_right h0C (abs_nonneg _))
  · rw [hPchain.2]
    exact hrows.2.2.2.1.trans
      (mul_le_mul_of_nonneg_right h2C (by positivity))

end CriticalCollapse.MiscBGB
