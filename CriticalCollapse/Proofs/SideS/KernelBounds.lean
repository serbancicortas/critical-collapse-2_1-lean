module

public import CriticalCollapse.Proofs.LegendreK.Kernel
public import CriticalCollapse.Proofs.LegendreK.P3
public import CriticalCollapse.Proofs.Abel.SidewaysS2
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Sideways kernel bounds for GT-CT-S1 and GT-CT-S3a

The operators and triangle are those defined from in
`Proofs/Abel/SidewaysS.lean`. This file records pointwise consequences of P3 and the landed
Riemann kernel theorem, for use in the graph nodes at L.220 and L.228–244.
-/

@[expose] public section

namespace CriticalCollapse.SideS

open Real Set MeasureTheory intervalIntegral CriticalCollapse.Abel CriticalCollapse.LegendreK

/-- On the sideways integration region, `0 ≤ K ≤ κ`; this is P3 (`P ≤ 1`) and GT-CT-K. -/
lemma sideK_le_kappa {ρ σ s : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ)
    (hs : |s| ≤ ρ - σ) : 0 ≤ sideK ρ σ s ∧ sideK ρ σ s ≤ sideKappa ρ σ := by
  have hρ : 0 < ρ := lt_of_lt_of_le hσ hσρ
  have hz : 1 ≤ CriticalCollapse.Abel.sideZ ρ σ s := by
    rw [CriticalCollapse.Abel.sideZ, le_div_iff₀ (by positivity)]
    have hs2 : s ^ 2 ≤ (ρ - σ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    nlinarith
  have hp0 := legendreP_pos hz
  have hp1 := legendreP_le_one hz
  have hpow : 0 < (ρ * σ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
  constructor
  · unfold sideK
    positivity
  · unfold sideK sideKappa
    nlinarith [mul_le_mul_of_nonneg_left hp1 (show 0 ≤ (1 / 2 : ℝ) * (ρ * σ) ^ (-(1 / 2 : ℝ)) by positivity)]

/-- The elementary integral `∫₀ʳ √x dx = 2r^(3/2)/3`, used in GT-CT-S1. -/
lemma sqrtIntegral (r : ℝ) : (∫ x in (0 : ℝ)..r, Real.sqrt x) = (2 / 3) * r ^ (3 / 2 : ℝ) := by
  rw [show (fun x : ℝ => Real.sqrt x) = (fun x => x ^ (1 / 2 : ℝ)) by
    funext x; rw [Real.sqrt_eq_rpow]]
  rw [integral_rpow (Or.inl (by norm_num : -1 < (1 / 2 : ℝ))), Real.zero_rpow (by norm_num : (1 / 2 : ℝ) + 1 ≠ 0), show (1 / 2 : ℝ) + 1 = (3 / 2 : ℝ) by norm_num]
  ring
/-- The beta integral `∫₀ʳ √(x/r)(r−x) dx = 4r²/15` in GT-CT-S1. -/
lemma sqrtBeta (r : ℝ) (hr : 0 < r) :
    (∫ x in (0 : ℝ)..r, Real.sqrt (x / r) * (r - x)) = (4 / 15) * r ^ 2 := by
  have hpoint : ∀ x ∈ Set.uIcc (0 : ℝ) r,
      Real.sqrt (x / r) * (r - x) =
        (r / Real.sqrt r) * Real.sqrt x - (1 / Real.sqrt r) * (x * Real.sqrt x) := by
    intro x hx
    have hx0 : 0 ≤ x := by rw [uIcc_of_le hr.le] at hx; exact hx.1
    rw [Real.sqrt_div hx0 r]
    have hrS : Real.sqrt r ≠ 0 := (Real.sqrt_pos.2 hr).ne'
    field_simp
  have hpointInt :
    (∫ x in (0 : ℝ)..r, Real.sqrt (x / r) * (r - x)) =
      (r / Real.sqrt r) * (∫ x in (0 : ℝ)..r, Real.sqrt x) -
        (1 / Real.sqrt r) * (∫ x in (0 : ℝ)..r, x * Real.sqrt x) := by
    rw [intervalIntegral.integral_congr (fun x hx => hpoint x (by simpa [uIcc_of_le hr.le] using hx)), intervalIntegral.integral_sub]
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    · exact (continuous_const.mul continuous_sqrt).intervalIntegrable 0 r
    · exact (continuous_const.mul (continuous_id.mul continuous_sqrt)).intervalIntegrable 0 r
  have hpowPoint : ∀ x ∈ Set.uIcc (0 : ℝ) r,
      x * Real.sqrt x = x ^ (3 / 2 : ℝ) := by
    intro x hx
    have hx' : x ∈ Set.Icc (0 : ℝ) r := by simpa [uIcc_of_le hr.le] using hx
    have hx0 : 0 ≤ x := hx'.1
    rw [Real.sqrt_eq_rpow, mul_comm, show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
      Real.rpow_add' hx0 (by norm_num : (1 / 2 : ℝ) + 1 ≠ 0)]
    simp only [Real.rpow_one]
  have hpow : (∫ x in (0 : ℝ)..r, x * Real.sqrt x) =
      (2 / 5) * r ^ (5 / 2 : ℝ) := by
    rw [intervalIntegral.integral_congr (fun x hx => hpowPoint x (by simpa [uIcc_of_le hr.le] using hx)),
      integral_rpow (Or.inl (by norm_num : -1 < (3 / 2 : ℝ))),
      Real.zero_rpow (by norm_num : (3 / 2 : ℝ) + 1 ≠ 0),
      show (3 / 2 : ℝ) + 1 = (5 / 2 : ℝ) by norm_num]
    ring
  rw [hpointInt, sqrtIntegral, hpow]
  have hrS : Real.sqrt r ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  have hr2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
  have hp3 : r ^ (3 / 2 : ℝ) = Real.sqrt r * r := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.rpow_add hr, Real.sqrt_eq_rpow]
    simp
  have hp5 : r ^ (5 / 2 : ℝ) = Real.sqrt r * r ^ 2 := by
    rw [show (5 / 2 : ℝ) = (1 / 2 : ℝ) + 2 by norm_num, Real.rpow_add hr, Real.sqrt_eq_rpow]
    simp
  rw [hp3, hp5]
  field_simp
  norm_num


/-- The inner sideways integral is bounded using `K ≤ κ`. -/
lemma abs_sideW_le_kappa {g : ℝ × ℝ → ℝ} {M ρ σ t : ℝ}
    (hg : ∀ p, |g p| ≤ M) (hσ : 0 < σ) (hσρ : σ ≤ ρ) :
    |sideW g ρ σ t| ≤ 2 * (ρ - σ) * sideKappa ρ σ * M := by
  have hInt := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -(ρ - σ)) (b := ρ - σ)
    (C := sideKappa ρ σ * M)
    (f := fun s => sideK ρ σ s * g (σ, t - s)) (fun s hs => by
      rw [uIoc_of_le (by linarith)] at hs
      obtain ⟨hk0, hk⟩ := sideK_le_kappa hσ hσρ (abs_le.2 ⟨hs.1.le, hs.2⟩)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk0]
      exact mul_le_mul hk (hg _) (abs_nonneg _)
        (show 0 ≤ sideKappa ρ σ by
          unfold sideKappa
          exact le_of_lt (mul_pos (by norm_num) (Real.rpow_pos_of_pos (mul_pos (lt_of_lt_of_le hσ hσρ) hσ) _))))
  unfold sideW
  rw [Real.norm_eq_abs, show ρ - σ - -(ρ - σ) = 2 * (ρ - σ) by ring,
    abs_of_nonneg (by linarith : 0 ≤ 2 * (ρ - σ))] at hInt
  simpa [mul_assoc, mul_left_comm, mul_comm] using hInt


/-- The prefactor identity `2σ κ(ρ,σ) = √(σ/ρ)` for positive radii. -/
lemma two_mul_sigma_sideKappa {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) :
    2 * σ * sideKappa ρ σ = Real.sqrt (σ / ρ) := by
  unfold sideKappa
  rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul hρ.le,
    Real.sqrt_div hσ.le ρ]
  have hσs : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.2 hσ).ne'
  have hρs : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.2 hρ).ne'
  have hsq : Real.sqrt σ ^ 2 = σ := Real.sq_sqrt hσ.le
  field_simp
  rw [hsq]

/-- Global form of the GT-CT-S1 size estimate, before restricting data to `Δ_J`. -/
theorem abs_sideS_le_global {g : ℝ × ℝ → ℝ} {M ρ t : ℝ}
    (hg : Continuous g) (hgM : ∀ p, |g p| ≤ M) (hρ : 0 ≤ ρ) :
    |sideS g (ρ, t)| ≤ (4 / 15) * ρ ^ 2 * M := by
  rcases hρ.eq_or_lt with hρ0 | hρpos
  · subst ρ
    simp [sideS]
  have hAE : AEStronglyMeasurable (fun σ => σ * sideW g ρ σ t)
      (volume.restrict (Ioc 0 ρ)) := aestronglyMeasurable_sideW hg t
  have hOuterInt : IntervalIntegrable (fun σ => σ * sideW g ρ σ t) volume 0 ρ := by
    have hConst : IntervalIntegrable (fun _ : ℝ => 2 * ρ * M) volume 0 ρ := intervalIntegrable_const
    have hAE' : AEStronglyMeasurable (fun σ => σ * sideW g ρ σ t)
        (volume.restrict (uIoc 0 ρ)) := by rw [uIoc_of_le hρpos.le]; exact hAE
    refine hConst.mono_fun' hAE' ?_
    rw [uIoc_of_le hρpos.le]
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun σ hσ => ?_)
    have hs := CriticalCollapse.Abel.abs_mul_sideW_le (f := g) (ρ := ρ) (t := t) hgM hσ.1 hσ.2
    simpa [Real.norm_eq_abs] using hs
  have hMajorInt : IntervalIntegrable
      (fun σ => Real.sqrt (σ / ρ) * (ρ - σ) * M) volume 0 ρ := by
    exact (continuous_sqrt.comp (continuous_id.div_const ρ)).mul
      (continuous_const.sub continuous_id) |>.mul continuous_const |>.intervalIntegrable 0 ρ
  have hAbsBound : ∀ σ ∈ Set.Icc (0 : ℝ) ρ,
      |σ * sideW g ρ σ t| ≤ Real.sqrt (σ / ρ) * (ρ - σ) * M := by
    intro σ hσ
    rcases eq_or_lt_of_le hσ.1 with hzero | hpos
    · subst σ
      simp
    have hW := abs_sideW_le_kappa (g := g) (M := M) (ρ := ρ) (t := t) hgM hpos hσ.2
    rw [abs_mul, abs_of_pos hpos]
    calc σ * |sideW g ρ σ t|
        ≤ σ * (2 * (ρ - σ) * sideKappa ρ σ * M) :=
          mul_le_mul_of_nonneg_left hW hpos.le
      _ = (2 * σ * sideKappa ρ σ) * (ρ - σ) * M := by ring
      _ = Real.sqrt (σ / ρ) * (ρ - σ) * M := by rw [two_mul_sigma_sideKappa hρpos hpos]
  have hAbsInt : IntervalIntegrable (fun σ => |σ * sideW g ρ σ t|) volume 0 ρ :=
    hOuterInt.abs
  have hMono := intervalIntegral.integral_mono_on hρpos.le hAbsInt hMajorInt hAbsBound
  have hNorm := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hρpos.le
    (f := fun σ => σ * sideW g ρ σ t)
  have hBeta := sqrtBeta ρ hρpos
  unfold sideS
  change |∫ σ in (0 : ℝ)..ρ, σ * sideW g ρ σ t| ≤ _
  calc |∫ σ in (0 : ℝ)..ρ, σ * sideW g ρ σ t|
      ≤ ∫ σ in (0 : ℝ)..ρ, |σ * sideW g ρ σ t| := hNorm
    _ ≤ ∫ σ in (0 : ℝ)..ρ, Real.sqrt (σ / ρ) * (ρ - σ) * M := hMono
    _ = (4 / 15) * ρ ^ 2 * M := by
      rw [show (fun σ : ℝ => Real.sqrt (σ / ρ) * (ρ - σ) * M) =
        (fun σ => M * (Real.sqrt (σ / ρ) * (ρ - σ))) by funext σ; ring,
        intervalIntegral.integral_const_mul, hBeta]
      ring


/-- Clamp an arbitrary point into `Δ_J`, to extend the data in the S1 carrier (L.220). -/
noncomputable def sideProject (t₀ δ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  let r := max 0 (min q.1 (δ / 2))
  (r, max (t₀ + r) (min q.2 (t₀ + δ - r)))

/-- Continuity of the triangle clamp used to extend `C⁰(Δ_J)` data. -/
lemma continuous_sideProject (t₀ δ : ℝ) : Continuous (sideProject t₀ δ) := by
  unfold sideProject
  have hc : Continuous fun q : ℝ × ℝ => max 0 (min q.1 (δ / 2)) :=
    continuous_const.max (continuous_fst.min continuous_const)
  have ht : Continuous fun q : ℝ × ℝ =>
      max (t₀ + max 0 (min q.1 (δ / 2)))
        (min q.2 (t₀ + δ - max 0 (min q.1 (δ / 2)))) := by
    exact (continuous_const.add hc).max
      (continuous_snd.min (continuous_const.sub hc))
  exact hc.prodMk ht

/-- The clamp takes every plane point into the closed sideways triangle. -/
lemma sideProject_mem {t₀ δ : ℝ} (hδ : 0 ≤ δ) (q : ℝ × ℝ) :
    sideProject t₀ δ q ∈ sideTriangle t₀ δ := by
  change 0 ≤ max 0 (min q.1 (δ / 2)) ∧
    max 0 (min q.1 (δ / 2)) ≤ δ / 2 ∧
    t₀ + max 0 (min q.1 (δ / 2)) ≤
      max (t₀ + max 0 (min q.1 (δ / 2))) (min q.2 (t₀ + δ - max 0 (min q.1 (δ / 2)))) ∧
    max (t₀ + max 0 (min q.1 (δ / 2))) (min q.2 (t₀ + δ - max 0 (min q.1 (δ / 2)))) ≤
      t₀ + δ - max 0 (min q.1 (δ / 2))
  set c := max 0 (min q.1 (δ / 2))
  have hc0 : 0 ≤ c := le_max_left _ _
  have hc1 : c ≤ δ / 2 := max_le (by linarith) (min_le_right _ _)
  have hcb : t₀ + c ≤ t₀ + δ - c := by linarith
  exact ⟨hc0, hc1, le_max_left _ _, max_le hcb (min_le_right _ _)⟩

/-- The clamp fixes points already in the closed sideways triangle. -/
lemma sideProject_eq_self {t₀ δ : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ sideTriangle t₀ δ) : sideProject t₀ δ p = p := by
  obtain ⟨hp0, hp1, hp2, hp3⟩ := hp
  have hr : max 0 (min p.1 (δ / 2)) = p.1 := by
    rw [min_eq_left hp1, max_eq_right hp0]
  simp only [sideProject, hr]
  rw [min_eq_left hp3, max_eq_right hp2]

/-- The triangle-level size estimate for any stated supremum bound on `g`. -/
theorem abs_sideS_le_triangle {t₀ δ M : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (sideTriangle t₀ δ))
    (hgM : ∀ q ∈ sideTriangle t₀ δ, |g q| ≤ M) :
    ∀ p ∈ sideTriangle t₀ δ, |sideS g p| ≤ (4 / 15) * p.1 ^ 2 * M := by
  intro p hp
  rcases p with ⟨ρ, t⟩
  have hδ : 0 ≤ δ := by obtain ⟨hρ, hρδ, _, _⟩ := hp; linarith
  let gext : ℝ × ℝ → ℝ := fun q => g (sideProject t₀ δ q)
  have hgext : Continuous gext := by
    apply hg.comp_continuous (continuous_sideProject t₀ δ)
    intro q
    exact sideProject_mem hδ q
  have hgextM : ∀ q, |gext q| ≤ M := by
    intro q
    exact hgM _ (sideProject_mem hδ q)
  have hagree : EqOn gext g (sideTriangle t₀ δ) := by
    intro q hq
    simp only [gext]
    rw [sideProject_eq_self hq]
  have hpρ : 0 ≤ ρ := hp.1
  have hglobal := abs_sideS_le_global (M := M) (ρ := ρ) (t := t) hgext hgextM hpρ
  rw [sideS_congr hagree hp] at hglobal
  simpa using hglobal

/-- Supremum norm of continuous data on the closed sideways triangle `Δ_J`. -/
noncomputable def sideC0Norm (t₀ δ : ℝ) (g : ℝ × ℝ → ℝ) : ℝ :=
  sSup ((fun q => |g q|) '' sideTriangle t₀ δ)

lemma abs_le_sideC0Norm {t₀ δ : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (sideTriangle t₀ δ)) {p : ℝ × ℝ}
    (hp : p ∈ sideTriangle t₀ δ) : |g p| ≤ sideC0Norm t₀ δ g := by
  obtain ⟨B, hB⟩ := (isCompact_sideTriangle t₀ δ).exists_bound_of_continuousOn (hg.abs)
  have hbdd : BddAbove ((fun q => |g q|) '' sideTriangle t₀ δ) := by
    refine ⟨B, ?_⟩
    rintro x ⟨q, hq, rfl⟩
    simpa [Real.norm_eq_abs] using hB q hq
  exact le_csSup hbdd ⟨p, hp, rfl⟩

/-- Graph node GT-CT-S1: the size estimate for `S` on `Δ_J`. -/
theorem gtCtS1_size {t₀ δ : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (sideTriangle t₀ δ)) :
    ∀ p ∈ sideTriangle t₀ δ,
      |sideS g p| ≤ (4 / 15) * p.1 ^ 2 * sideC0Norm t₀ δ g := by
  have hbound : ∀ q ∈ sideTriangle t₀ δ, |g q| ≤ sideC0Norm t₀ δ g := by
    intro q hq
    exact abs_le_sideC0Norm hg hq
  exact abs_sideS_le_triangle hg hbound

end CriticalCollapse.SideS
