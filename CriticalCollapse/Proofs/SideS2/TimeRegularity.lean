module

public import CriticalCollapse.Proofs.SideS2.OuterRegularity
public import CriticalCollapse.Proofs.SideS2.RadialMajorant

/-! # Joint continuity ingredients for the time derivative in GT-CT-S3a
Source: L.235–244.
-/

@[expose] public section
namespace CriticalCollapse.SideS2

open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.Legendre CriticalCollapse.LegendreK CriticalCollapse.SideS

/-- The time kernel derivative with the C¹ extension used to justify source L.244. -/
noncomputable def sideK1T (ρ σ s : ℝ) : ℝ :=
  sideKappa ρ σ * sideP1ExtD (sideZ ρ σ s) * sZs σ ρ s

/-- The time inner formula with the C¹ kernel extension (source L.235). -/
noncomputable def sideWT1 (g : ℝ × ℝ → ℝ) (ρ σ t : ℝ) : ℝ :=
  sideKappa ρ σ * (g (σ, t + (ρ - σ)) - g (σ, t - (ρ - σ))) +
    ∫ s in -(ρ - σ)..(ρ - σ), sideK1T ρ σ s * g (σ, t - s)

/-- Graph node GT-CT-S3a (L.235): the time extension agrees with the original inner formula. -/
lemma sideWT1_eq {ρ σ t : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ) (g : ℝ × ℝ → ℝ) :
    sideWT1 g ρ σ t = sideWT g ρ σ t := by
  unfold sideWT1 sideWT
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (by linarith)] at hs
  have hz := one_le_sideZ hσ (show (ρ, s) ∈ sideRegion σ from ⟨hσρ, abs_le.2 hs⟩)
  simp only [sideK1T, (sideP1Ext_eq hz).2, gS, sM, sideKappa]
  ring

/-- Graph node GT-CT-S3a (L.244): joint continuity of the time inner formula
in logarithmic radial coordinates. -/
lemma continuous_sideWT1_exp {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    Continuous (fun q : ℝ × ℝ × ℝ => sideWT1 g (exp q.1) (exp q.2.1) q.2.2) := by
  have hr : Continuous (fun p : (ℝ × ℝ × ℝ) × ℝ => exp p.1.1) := by fun_prop
  have hs : Continuous (fun p : (ℝ × ℝ × ℝ) × ℝ => exp p.1.2.1) := by fun_prop
  have hz : Continuous (fun p : (ℝ × ℝ × ℝ) × ℝ => sideZ (exp p.1.1) (exp p.1.2.1) p.2) := by
    unfold sideZ
    exact ((hr.pow 2).add (hs.pow 2) |>.sub (continuous_snd.pow 2)).div
      ((continuous_const.mul hr).mul hs) (fun p => by positivity)
  have hκ : Continuous (fun p : (ℝ × ℝ × ℝ) × ℝ => sideKappa (exp p.1.1) (exp p.1.2.1)) := by
    unfold sideKappa
    exact continuous_const.mul ((hr.mul hs).rpow_const (fun p => Or.inl (by
      change exp p.1.1 * exp p.1.2.1 ≠ 0; positivity)))
  have hK : Continuous (fun p : (ℝ × ℝ × ℝ) × ℝ => sideK1T (exp p.1.1) (exp p.1.2.1) p.2) := by
    unfold sideK1T sZs
    exact (hκ.mul (continuous_sideP1Ext.2.comp hz)).mul
      (continuous_snd.neg.div (hr.mul hs) (fun p => by positivity))
  have hg' : Continuous (fun p : (ℝ × ℝ × ℝ) × ℝ => g (exp p.1.2.1, p.1.2.2 - p.2)) :=
    hg.comp (by fun_prop)
  have hI := continuous_integral_endpoints
    (F := fun (q : ℝ × ℝ × ℝ) s => sideK1T (exp q.1) (exp q.2.1) s * g (exp q.2.1, q.2.2 - s))
    (a := fun q : ℝ × ℝ × ℝ => -(exp q.1 - exp q.2.1))
    (b := fun q : ℝ × ℝ × ℝ => exp q.1 - exp q.2.1)
    (hK.mul hg') (by fun_prop) (by fun_prop)
  have hκ' : Continuous (fun q : ℝ × ℝ × ℝ => sideKappa (exp q.1) (exp q.2.1)) := by
    have h := hκ.comp (show Continuous (fun q : ℝ × ℝ × ℝ => (q, (0 : ℝ))) by fun_prop)
    exact h
  exact (hκ'.mul ((hg.comp (by fun_prop)).sub (hg.comp (by fun_prop)))).add hI

/-- Graph node GT-CT-S3a (L.244): a local `σ^(-1/2)` bound for the time
formula, valid on both sides of the moving endpoint. -/
lemma abs_mul_sideWT1_le {g : ℝ × ℝ → ℝ} {M R ρ σ t : ℝ}
    (hgM : ∀ p, |g p| ≤ M) (hR : 0 < R)
    (hρ : ρ ∈ Icc (R / 2) (2 * R)) (hσ : σ ∈ Ioc 0 (2 * R)) :
    |σ * sideWT1 g ρ σ t| ≤ radialMajorant R M σ := by
  have hσ0 : 0 < σ := hσ.1
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by linarith) hρ.1
  have hσρ : σ ≤ 4 * ρ := by linarith [hσ.2, hρ.1]
  have hM : 0 ≤ M := (abs_nonneg (g (0, 0))).trans (hgM _)
  have hκ : 0 ≤ sideKappa ρ σ := by unfold sideKappa; positivity
  have hC : 0 ≤ sideKappa ρ σ * (5 / (8 * σ)) * M := by positivity
  have hl : |ρ - σ| ≤ 5 * ρ := by rw [abs_le]; constructor <;> linarith
  have hk : ∀ s ∈ uIcc (-(ρ - σ)) (ρ - σ), |sideK1T ρ σ s| ≤ sideKappa ρ σ * (5 / (8 * σ)) := by
    intro s hs
    have hz := (sideZ_bounds_reversed hρ0 hσ.1 hσρ hs).1
    have hsabs : |s| ≤ |ρ - σ| := by
      rcases le_total σ ρ with h | h
      · rw [uIcc_of_le (by linarith)] at hs
        rw [abs_of_nonneg (by linarith : 0 ≤ ρ - σ)]
        exact abs_le.2 hs
      · rw [uIcc_of_ge (by linarith)] at hs
        rw [abs_of_nonpos (by linarith : ρ - σ ≤ 0)]
        exact abs_le.2 (by constructor <;> linarith [hs.1, hs.2])
    unfold sideK1T sZs
    rw [abs_mul, abs_mul, abs_of_nonneg hκ, (sideP1Ext_eq hz).2,
      abs_div, abs_neg, abs_of_pos (by positivity : 0 < ρ * σ)]
    calc
      _ ≤ sideKappa ρ σ * (1 / 8) * ((5 * ρ) / (ρ * σ)) := by
        have hss := hsabs.trans hl
        have hD := (legendrePExt_deriv_bounds hz).2
        gcongr
      _ = _ := by field_simp [hρ0.ne', hσ.1.ne']
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -(ρ - σ)) (b := ρ - σ) (C := sideKappa ρ σ * (5 / (8 * σ)) * M)
    (f := fun s => sideK1T ρ σ s * g (σ, t - s)) (fun s hs => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hk s (uIoc_subset_uIcc hs)) (hgM _) (abs_nonneg _) (by positivity))
  rw [Real.norm_eq_abs, show ρ - σ - -(ρ - σ) = 2 * (ρ - σ) by ring,
    abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ))] at hi
  have he : |g (σ, t + (ρ - σ)) - g (σ, t - (ρ - σ))| ≤ 2 * M :=
    (abs_sub _ _).trans (by linarith [hgM (σ, t - (ρ - σ)), hgM (σ, t + (ρ - σ))])
  have hW : |sideWT1 g ρ σ t| ≤ sideKappa ρ σ * (2 + 25 * ρ / (4 * σ)) * M := by
    unfold sideWT1
    calc
      _ ≤ |sideKappa ρ σ * (g (σ, t + (ρ - σ)) - g (σ, t - (ρ - σ)))| +
        |∫ s in -(ρ - σ)..(ρ - σ), sideK1T ρ σ s * g (σ, t - s)| := abs_add_le _ _
      _ ≤ sideKappa ρ σ * (2 * M) +
        (sideKappa ρ σ * (5 / (8 * σ)) * M) * (2 * |ρ - σ|) := by
        rw [abs_mul, abs_of_nonneg hκ]
        exact add_le_add (mul_le_mul_of_nonneg_left he hκ) hi
      _ ≤ sideKappa ρ σ * (2 * M) +
        (sideKappa ρ σ * (5 / (8 * σ)) * M) * (2 * (5 * ρ)) := by gcongr
      _ = _ := by field_simp; ring
  rw [abs_mul, abs_of_pos hσ.1]
  calc
    _ ≤ σ * (sideKappa ρ σ * (2 + 25 * ρ / (4 * σ)) * M) := mul_le_mul_of_nonneg_left hW hσ.1.le
    _ = sideKappa ρ σ * (2 * σ + 25 * ρ / 4) * M := by field_simp [hσ.1.ne']
    _ ≤ sideKappa ρ σ * (67 * R) * M := by gcongr; linarith [hσ.2, hρ.2]
    _ ≤ ((1 / 2) * (R / 2) ^ (-(1 / 2 : ℝ)) * σ ^ (-(1 / 2 : ℝ))) * (67 * R) * M := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (sideKappa_le_local hR hρ.1 hσ.1) (by positivity)) hM
    _ = _ := by unfold radialMajorant; ring

end CriticalCollapse.SideS2
