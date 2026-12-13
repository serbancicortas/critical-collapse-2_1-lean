module

public import CriticalCollapse.Proofs.RiiOwnerB.ChartComparisons
public import CriticalCollapse.Proofs.RiiOwnerB.RadiusLower
public import CriticalCollapse.Proofs.RiiOwnerB.RegionGeometry
public import CriticalCollapse.Proofs.Riixi300.BulkGammaDvr

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set DoubleNull

/-- Graph node RII-C0B (arXiv v1 L.1744): first derivatives of the actual pulled
back source field. Both derivatives are within their stated carriers. -/
theorem chart_partials {n : ℕ} {D P : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hP : UniqueDiffOn ℝ P) (hneg : ∀ p ∈ P, p.2 < 0)
    (hmap : MapsTo (Eiib299.chartW n) P D) (hf : DifferentiableOn ℝ f D)
    {p : ℝ × ℝ} (hp : p ∈ P) :
    partialU P (fun q => f (Eiib299.chartW n q)) p = partialU D f (Eiib299.chartW n p) ∧
    partialV P (fun q => f (Eiib299.chartW n q)) p =
      (2 * (n : ℝ) * |p.2| ^ (2 * n - 1)) * partialV D f (Eiib299.chartW n p) := by
  have hd := (hf _ (hmap hp)).hasFDerivWithinAt.comp p
    (Eiib299.chartW_hasFDerivAt (hneg p hp)).hasFDerivWithinAt hmap
  constructor
  · simpa [Function.comp_def, ContinuousLinearMap.comp_apply, Eiib299.chartW,
      ContinuousLinearMap.prod_apply, smul_eq_mul, partialU] using
      partialU_eq_of_hasFDerivWithinAt hd (hP p hp)
  · have h := partialV_eq_of_hasFDerivWithinAt hd (hP p hp)
    have he : (0, 2 * (n : ℝ) * |p.2| ^ (2 * n - 1)) =
        (2 * (n : ℝ) * |p.2| ^ (2 * n - 1)) • ((0, 1) : ℝ × ℝ) := by simp
    have he' : partialV P (fun q => f (Eiib299.chartW n q)) p =
        fderivWithin ℝ f D (Eiib299.chartW n p) (0, 2 * (n : ℝ) * |p.2| ^ (2 * n - 1)) := by
      simpa [Function.comp_def, ContinuousLinearMap.comp_apply, Eiib299.chartW,
        ContinuousLinearMap.prod_apply, smul_eq_mul, partialV] using h
    rw [he, map_smul, smul_eq_mul] at he'
    exact he'

/-- Graph node RII-C0B (RII-MAIN-GAPS §5.2): every C0 inequality, the incoming
radius error and the mixed-radius bound for the actual source fields, at one
cutoff and coefficient before either canonical sign, fields and domains.
This supplies the quantitative part; the boundary extensions are separate. -/
theorem riiC0B_source_bounds (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ D : Set (ℝ × ℝ), ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      regionII c Λ uIn ⊆ D →
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCurveCData c Λ uIn D A Ω2 r φ →
      (∀ q ∈ regionII c Λ uIn,
        |Ω2 q / partialV D r q - gammaA c Λ q| ≤
          |q.1| ^ ((2 - alphaC c) / 2) *
            (|q.2| ^ (c ^ 2) * |q.1| ^ (-c ^ 2) + |q.1| ^ (2 : ℕ))⁻¹ ∧
        |partialV D r q - dvRA c Λ q| ≤
          |q.1| ^ ((2 - alphaC c) / 2) *
            (1 + |q.1| ^ (c ^ 2 + 2) * |q.2| ^ (-c ^ 2))) →
      let P := regionIIV n c Λ uIn
      let w := Eiib299.chartW n
      let R : ℝ × ℝ → ℝ := fun p => r (w p)
      let O : ℝ × ℝ → ℝ := fun p =>
        (2 * (n : ℝ) * |p.2| ^ (2 * (n : ℝ) - 1)) * Ω2 (w p)
      ∀ p ∈ P,
        (|p.1| / 4 ≤ R p ∧ R p ≤ |p.1| ∧ 0 < R p) ∧
        (C⁻¹ * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤
            O p / partialV P R p ∧
          O p / partialV P R p ≤ C *
            (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹) ∧
        (C⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV P R p ∧
          partialV P R p ≤ C * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
        (C⁻¹ * |p.1| ^ (c ^ 2) ≤ O p ∧ O p ≤ C * |p.1| ^ (c ^ 2)) ∧
        |partialU P R p + 1 / 2| ≤ C * |p.1| ^ (2 : ℕ) ∧
        |partialU P (partialV P R) p| ≤ C * |p.1| ^ (c ^ 2 + 1) := by
  obtain ⟨UP, hUP, B, hB, HP⟩ := Rii283.Universal.preliminaryBoundsII_bootstrapInput n hn Λ hΛ A hA
  obtain ⟨UR, hUR, HR⟩ := riiC0B_radius_lower n hn Λ hΛ A hA
  let C₀ := 2 * (n : ℝ) * B
  let C := 1 + C₀ + B + |Λ| * C₀
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₀C : C₀ ≤ C := by dsimp [C]; linarith [mul_nonneg (abs_nonneg Λ) hC₀.le]
  have hBC : B ≤ C := by dsimp [C]; linarith [mul_nonneg (abs_nonneg Λ) hC₀.le]
  have hLC : |Λ| * C₀ / 2 ≤ C := by
    have : 0 ≤ |Λ| * C₀ := by positivity
    dsimp [C]; linarith
  refine ⟨min 1 (min UP UR), lt_min (by norm_num) (lt_min hUP hUR), C, hC, ?_⟩
  intro c hc uIn huIn D Ω2 r φ hsub hsol hdata hboot P w R O p hp
  have huP : uIn ∈ Ico (-UP) 0 :=
    ⟨by linarith [huIn.1, min_le_right 1 (min UP UR), min_le_left UP UR], huIn.2⟩
  have huR : uIn ∈ Ico (-UR) 0 :=
    ⟨by linarith [huIn.1, min_le_right 1 (min UP UR), min_le_right UP UR], huIn.2⟩
  have hn1 : 1 ≤ n := by omega
  have hneg : ∀ q ∈ P, q.2 < 0 := fun q hq =>
    ((SmallB151.regionIIV_iff hn1 c Λ uIn q).1 hq).2.2.2
  have hw : MapsTo w P (regionII c Λ uIn) := by
    intro q hq
    rcases hq with ⟨z, hz, rfl⟩
    simpa only [w, Eiib299.chartW, SmallB151.negPow_coordV hn1 hz.2.2.2.le] using hz
  have hwp := hw hp
  have hcne : c ≠ 0 := by
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hcs : 0 < c ^ 2 := by rw [hc]; exact div_pos (by linarith) (by positivity)
    exact fun hz => by simp [hz] at hcs
  have hself : w p ∈ Rii283.regionIIUVRect c Λ uIn (w p).1 (w p).2 := by
    exact ⟨hwp, le_rfl,
      (Riixi300.vCurve_le_iff_le_uCurve hcne hΛ hwp.2.1 hwp.2.2.2).1 hwp.2.2.1,
      hwp.2.2.1, le_rfl⟩
  have hrect : Rii283.regionIIUVRect c Λ uIn (w p).1 (w p).2 ⊆ D :=
    fun _ hq => hsub hq.1
  have hboot' := fun q (hq : q ∈ Rii283.regionIIUVRect c Λ uIn (w p).1 (w p).2) => hboot q hq.1
  have H := HP c hc uIn huP D Ω2 r φ _ _ hwp hrect hsol hdata hboot' _ hself
  have Hrad := HR c hc uIn huR D Ω2 r φ _ _ hwp hrect hsol hdata hboot' _ hself
  have hPu := (regionIIV_calculus hn hc hΛ (uIn := uIn)).1
  have hmap : MapsTo w P D := fun _ hq => hsub (hw hq)
  have hder := chart_partials hPu hneg hmap (hsol.2.2.2.1.differentiableOn (by norm_num)) hp
  have he : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; rfl
  have hJ : (2 * (n : ℝ) * |p.2| ^ (2 * n - 1)) =
      2 * (n : ℝ) * |p.2| ^ (2 * (n : ℝ) - 1) := by rw [← he, Real.rpow_natCast]
  rw [hJ] at hder
  have Hchart := c0_comparisons_chart hn1 hc (hneg p hp) hB
    ⟨H.1, H.2.1⟩ ⟨H.2.2.1, H.2.2.2.1⟩ ⟨H.2.2.2.2.1, H.2.2.2.2.2.1⟩
  dsimp only at Hchart
  have hCi : C⁻¹ ≤ C₀⁻¹ := inv_anti₀ hC₀ hC₀C
  have hmix := Rii283.mixed_pullback_chart hPu hneg hmap
    (hsol.2.2.2.1.differentiableOn (by norm_num))
    ((contDiffOn_partialV (n := 2) hsol.2.2.2.1 hsol.2.1).differentiableOn (by norm_num)) hp
  have heq := (hsol.2.2.2.2.2.2 _ (hsub hwp)).2.1
  have hm : partialU P (partialV P R) p = (Λ / 2) * O p * R p := by
    rw [hmix, hJ]
    dsimp only [O, R]
    linear_combination (2 * (n : ℝ) * |p.2| ^ (2 * (n : ℝ) - 1)) / 2 * heq
  refine ⟨Hrad, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hder.2]
    exact ⟨(mul_le_mul_of_nonneg_right hCi (by positivity)).trans Hchart.2.1.1,
      Hchart.2.1.2.trans (mul_le_mul_of_nonneg_right hC₀C (by positivity))⟩
  · rw [hder.2]
    exact ⟨(mul_le_mul_of_nonneg_right hCi (by positivity)).trans Hchart.2.2.1.1,
      Hchart.2.2.1.2.trans (mul_le_mul_of_nonneg_right hC₀C (by positivity))⟩
  · exact ⟨(mul_le_mul_of_nonneg_right hCi (by positivity)).trans Hchart.2.2.2.1,
      Hchart.2.2.2.2.trans (mul_le_mul_of_nonneg_right hC₀C (by positivity))⟩
  · rw [hder.1]
    exact H.2.2.2.2.2.2.2.trans (mul_le_mul_of_nonneg_right hBC (by positivity))
  · have hposO : 0 < O p := by
      dsimp [O]
      exact mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr (hneg p hp).ne) _))
        (hsol.2.2.2.2.2.1 _ (hsub hwp))
    rw [hm, abs_mul, abs_mul, abs_div, show |(2 : ℝ)| = 2 by norm_num, abs_of_pos hposO,
      abs_of_pos Hrad.2.2]
    have hbO : O p ≤ C₀ * |p.1| ^ (c ^ 2) := Hchart.2.2.2.2
    have hx : 0 < |p.1| := abs_pos.mpr hwp.2.1.ne
    have hpw : |p.1| ^ (c ^ 2 + 1) = |p.1| ^ (c ^ 2) * |p.1| :=
      Real.rpow_add_one hx.ne' _
    rw [hpw]
    have hposO : 0 ≤ O p := by dsimp [O]; positivity
    calc
      |Λ| / 2 * O p * R p ≤ (|Λ| * C₀ / 2) * (|p.1| ^ (c ^ 2) * |p.1|) := by
        have hrup : R p ≤ |p.1| := Hrad.2.1
        have hprod := mul_le_mul hbO hrup Hrad.2.2.le (by positivity : 0 ≤ C₀ * |p.1| ^ (c ^ 2))
        convert mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ |Λ| / 2) using 1 <;> ring
      _ ≤ C * (|p.1| ^ (c ^ 2) * |p.1|) := mul_le_mul_of_nonneg_right hLC (by positivity)

end CriticalCollapse.RiiOwnerB
