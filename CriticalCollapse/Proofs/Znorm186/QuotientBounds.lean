module

public import CriticalCollapse.Proofs.Znorm186.ScalarJets

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 CtxSmall3 CtxSmall CtxSmall2 SmallSet2 Loc4 Loc4b CentreExt DoubleNull

/-- Graph nodes C3X-H2, C3X-H3 (358): the first
reciprocal derivative has value at most `4L` when Q≤2 and |dR|≤L. -/
theorem reciprocal_first_abs {D : Set (ℝ × ℝ)} {R : ℝ × ℝ → ℝ} {L : ℝ}
    (hD : UniqueDiffOn ℝ D) (hR : ContDiffOn ℝ 2 R D)
    (hRp : ∀ p ∈ D, R p ≠ 0) (hL : 0 ≤ L)
    (hQ : ∀ p ∈ D, |(R p)⁻¹| ≤ 2)
    (hR1 : ∀ i : Bool, ∀ p ∈ D, |pd D i R p| ≤ L) :
    ∀ i : Bool, ∀ p ∈ D, |pd D i (fun p => (R p)⁻¹) p| ≤ 4*L := by
  intro i p hp
  rw [GC3.pd_inv hD (hR.differentiableOn (by norm_num)) hRp i hp]
  calc
    |(-1:ℝ)*(pd D i R p*((R p)⁻¹*(R p)⁻¹))| = |pd D i R p| * |(R p)⁻¹| * |(R p)⁻¹| := by
      simp only [abs_mul,abs_neg,abs_one,one_mul]; ring
    _ ≤ L*2*2 := by gcongr; exacts [hR1 i p hp,hQ p hp,hQ p hp]
    _ = _ := by ring

/-- Graph nodes C3X-H2, C3X-H3 (358): the
second reciprocal derivative has value at most `24L²`. -/
theorem reciprocal_second_abs {D : Set (ℝ × ℝ)} {R : ℝ × ℝ → ℝ} {L : ℝ}
    (hD : UniqueDiffOn ℝ D) (hR : ContDiffOn ℝ 2 R D)
    (hRp : ∀ p ∈ D, R p ≠ 0) (hL : 1 ≤ L)
    (hQ : ∀ p ∈ D, |(R p)⁻¹| ≤ 2)
    (hR1 : ∀ i : Bool, ∀ p ∈ D, |pd D i R p| ≤ L)
    (hR2 : ∀ i j : Bool, ∀ p ∈ D, |pd D i (pd D j R) p| ≤ L) :
    ∀ i j : Bool, ∀ p ∈ D, |pd D i (pd D j (fun p => (R p)⁻¹)) p| ≤ 24*L^2 := by
  intro i j p hp
  rw [reciprocal_second hD hR hRp i j hp]
  have hA : |2*(R p)⁻¹^3*pd D i R p*pd D j R p| ≤ 16*L^2 := by
    calc _ = 2* |(R p)⁻¹|^3* |pd D i R p| * |pd D j R p| := by simp only [abs_mul,abs_pow]; norm_num
      _ ≤ 2*2^3*L*L := by gcongr; exacts [hQ p hp,hR1 i p hp,hR1 j p hp]
      _ = _ := by ring
  have hB : |(R p)⁻¹^2*pd D i (pd D j R) p| ≤ 4*L := by
    calc _ = |(R p)⁻¹|^2* |pd D i (pd D j R) p| := by rw [abs_mul,abs_pow]
      _ ≤ 2^2*L := by gcongr; exacts [hQ p hp,hR2 i j p hp]
      _ = _ := by ring
  have h := abs_sub (2*(R p)⁻¹^3*pd D i R p*pd D j R p)
    ((R p)⁻¹^2*pd D i (pd D j R) p)
  nlinarith [sq_nonneg (L-1)]

/-- Graph node C3X-H3: the precise lower-order
second reciprocal factor estimate is `10⁵ L₂⁵(1+Z₂)`, with no
quadratic dependence on the top seminorm. -/
theorem reciprocal_second_zNorm {t₀ δ α L Z : ℝ}
    (hδ : 0 < δ) (hL : 1 ≤ L) (hZ : 0 ≤ Z)
    {R : ℝ × ℝ → ℝ} (hR : ContDiffOn ℝ 2 R (deltaJ t₀ δ))
    (hRp : ∀ p ∈ deltaJ t₀ δ, R p ≠ 0)
    (nQ : zNorm α (deltaJ t₀ δ) (fun p => (R p)⁻¹) ≤ ENNReal.ofReal (14*L))
    (nR : ∀ i : Bool, zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) i R) ≤ ENNReal.ofReal (4*L))
    (nR2 : ∀ i j : Bool, zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) i (pd (deltaJ t₀ δ) j R)) ≤
      ENNReal.ofReal (L+3*Z)) :
    ∀ i j : Bool, zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) i (pd (deltaJ t₀ δ) j (fun p => (R p)⁻¹))) ≤
      ENNReal.ofReal (10^5*L^5*(1+Z)) := by
  let D := deltaJ t₀ δ
  have hL0 : 0 ≤ L := by linarith
  have nQ2 := zNorm_mul_bound (by positivity : 0 ≤ 14*L) nQ nQ
  have nQ3 := zNorm_mul_bound (by positivity : 0 ≤ (14*L)*(14*L)) nQ2 nQ
  intro i j
  have nRprod := zNorm_mul_bound (by positivity : 0 ≤ 4*L) (nR i) (nR j)
  have hA := zNorm_mul3_le_real (α := α) (Ω := D) 2 ((14*L)*(14*L)*(14*L)) ((4*L)*(4*L))
    _ _ (by positivity) nQ3 nRprod
  have hB := zNorm_mul_bound (by positivity : 0 ≤ (14*L)*(14*L)) nQ2 (nR2 i j)
  have hEq : EqOn (pd D i (pd D j (fun p => (R p)⁻¹)))
      (fun p => 2*(((R p)⁻¹*(R p)⁻¹)*(R p)⁻¹)*(pd D i R p*pd D j R p) -
        ((R p)⁻¹*(R p)⁻¹)*pd D i (pd D j R) p) D := by
    intro p hp
    rw [reciprocal_second (uniqueDiffOn_deltaJ t₀ hδ) hR hRp i j hp]
    ring
  rw [zNorm_congr hEq]
  refine ((zNorm_sub α D _ _).trans (add_le_add hA hB)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  norm_num only [abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hL2 : L^2 ≤ L^5 := by
    calc L^2 ≤ L^2*L^3 := le_mul_of_one_le_right (by positivity) (by nlinarith [mul_nonneg (show 0 ≤ L-1 by linarith) (sq_nonneg L)])
      _ = _ := by ring
  have hL3 : L^3 ≤ L^5 := by
    calc L^3 ≤ L^3*L^2 := le_mul_of_one_le_right (by positivity) (by nlinarith [sq_nonneg (L-1)])
      _ = _ := by ring
  nlinarith [mul_nonneg hZ (show 0 ≤ L^5-L^2 by linarith),pow_nonneg hL0 5,
    mul_nonneg hZ (pow_nonneg hL0 5)]

end CriticalCollapse.Znorm186
