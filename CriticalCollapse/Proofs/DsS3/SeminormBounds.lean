module

public import CriticalCollapse.Proofs.DsS3.Geometry

/-! # Passing the C3X-DS pair estimates to the two Z seminorms
Source: L.261–268. This file contains only
Euclidean geometry, real powers, and the landed supremum definitions.
-/

@[expose] public section
namespace CriticalCollapse.DsS3
open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.SideS CriticalCollapse.SideS2 CriticalCollapse.SideS3
  CriticalCollapse.ZClass

/-- Graph node C3X-DS (L.264–268): the Lipschitz part loses exactly
`δ^(1-β)` when converted to the β seminorm. -/
lemma distance_le_power {δ d β : ℝ} (hd : 0 < d) (hdδ : d ≤ δ) (hβ : β ≤ 1) :
    d ≤ δ^(1-β)*d^β := by
  calc
    _ = d^(1-β)*d^β := by rw [← Real.rpow_add hd]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hd.le hdδ (by linarith)) (Real.rpow_nonneg hd.le _)

/-- Graph node C3X-DS (L.264): `√R ≤ (3/4)√δ` for the triangle radii `R ≤ δ/2`. -/
lemma sqrt_radius_le {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R) (hRδ : R ≤ δ/2) :
    sqrt R ≤ (3/4)*sqrt δ := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg R) (by positivity : 0 ≤ (3/4:ℝ)*sqrt δ)).mp
  rw [mul_pow,Real.sq_sqrt hR,Real.sq_sqrt hδ]
  nlinarith

/-- Graph node C3X-DS (L.264): the weighted Lipschitz part has the same
smallness exponent `1-β = 3/2-α`. -/
lemma weighted_distance_le_power {δ R d α : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R)
    (hRδ : R ≤ δ/2) (hd : 0 < d) (hdδ : d ≤ δ) (hα : α ≤ 1) :
    (4/3)*sqrt R*d ≤ δ^(1-(α-1/2))*d^α := by
  have hs := sqrt_radius_le hδ.le hR hRδ
  have hp : sqrt δ*δ^(1-α) = δ^(1-(α-1/2)) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hδ]
    congr 1
    ring
  calc
    _ = (4/3)*sqrt R*(d^(1-α)*d^α) := by rw [← Real.rpow_add hd]; norm_num
    _ ≤ (4/3)*((3/4)*sqrt δ)*(δ^(1-α)*d^α) := by
      gcongr
    _ = (sqrt δ*δ^(1-α))*d^α := by ring
    _ = _ := by rw [hp]

/-- Graph node C3X-DS (L.265): near-pair geometry converts the Hölder
term `10√R d^α` to `8R d^β`. -/
lemma near_holder_coefficient {R d α : ℝ} (hR : 0 ≤ R) (hd : 0 < d) (hdR : d ≤ R/2) :
    10*sqrt R*d^α ≤ 8*R*d^(α-1/2) := by
  have hs : sqrt R*sqrt d ≤ (4/5)*R := by
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg R) (Real.sqrt_nonneg d))
      (by positivity : 0 ≤ (4/5:ℝ)*R)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt hR,Real.sq_sqrt hd.le]
    nlinarith [mul_le_mul_of_nonneg_left hdR hR]
  have hp : d^α = sqrt d*d^(α-1/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hd]
    congr 1
    ring
  rw [hp]
  calc
    _ = 10*(sqrt R*sqrt d)*d^(α-1/2) := by ring
    _ ≤ 10*((4/5)*R)*d^(α-1/2) := by gcongr
    _ = _ := by ring

/-- Graph node C3X-DS (L.264–268), analytic assembly lemma: radial sup
bounds and the near-pair estimate imply the source β and weighted seminorm bounds. -/
theorem c3xDS_seminorms_of_pair_bounds {t₀ δ α A M : ℝ} (hδ : 0 < δ)
    (hα : 1/2 < α) (hα1 : α < 1) (hA : 0 ≤ A) (hM : 0 ≤ M)
    {f : ℝ × ℝ → ℝ}
    (hRad : ∀ x ∈ sideTriangle t₀ δ, |f x| ≤ (4/3)*x.1*M)
    (hNear : ∀ x ∈ sideTriangle t₀ δ, ∀ y ∈ sideTriangle t₀ δ,
      0 < zDist x y → zDist x y ≤ max x.1 y.1/2 →
      |f x-f y| ≤ 10*sqrt (max x.1 y.1)*zDist x y^α*A+(4/3)*zDist x y*M) :
    holderSemi (α-1/2) (sideTriangle t₀ δ) f ≤
      ENNReal.ofReal (4*δ*A+(16/3)*δ^(1-(α-1/2))*M) ∧
    weightedSemi α (sideTriangle t₀ δ) f ≤
      ENNReal.ofReal (5*δ*A+δ^(1-(α-1/2))*M) := by
  have hdiam (x : ℝ × ℝ) (hx : x ∈ sideTriangle t₀ δ)
      (y : ℝ × ℝ) (hy : y ∈ sideTriangle t₀ δ) : zDist x y ≤ δ :=
    zDist_le_of_mem_sidewaysTriangle hx hy
  refine ⟨holderSemi_le_ofReal ?_,weightedSemi_le_ofReal ?_⟩
  · intro x hx y hy hxy
    have hd := zDist_pos hxy
    have hdδ := hdiam x hx y hy
    have hR : 0 ≤ max x.1 y.1 := hx.1.trans (le_max_left _ _)
    have hRδ : max x.1 y.1 ≤ δ/2 := max_le hx.2.1 hy.2.1
    have hdp := distance_le_power hd hdδ (β := α-1/2) (by linarith)
    by_cases hnear : zDist x y ≤ max x.1 y.1/2
    · have hb := hNear x hx y hy hd hnear
      have hc := near_holder_coefficient hR hd hnear (α := α)
      have hcδ : 10*sqrt (max x.1 y.1)*zDist x y^α ≤ 4*δ*zDist x y^(α-1/2) :=
        hc.trans (mul_le_mul_of_nonneg_right (by linarith :
          8*max x.1 y.1 ≤ 4*δ) (Real.rpow_nonneg hd.le _))
      calc
        _ ≤ 10*sqrt (max x.1 y.1)*zDist x y^α*A+(4/3)*zDist x y*M := hb
        _ ≤ (4*δ*zDist x y^(α-1/2))*A+
            (4/3)*(δ^(1-(α-1/2))*zDist x y^(α-1/2))*M := by gcongr
        _ ≤ _ := by
          have hp := Real.rpow_nonneg hδ.le (1-(α-1/2))
          have hq := Real.rpow_nonneg hd.le (α-1/2)
          nlinarith [mul_nonneg hp (mul_nonneg hq hM)]
    · have hfar : x.1+y.1 ≤ 4*zDist x y := by
        have h1 := le_max_left x.1 y.1
        have h2 := le_max_right x.1 y.1
        linarith
      have hab := (abs_sub (f x) (f y)).trans (add_le_add (hRad x hx) (hRad y hy))
      calc
        _ ≤ (4/3)*(x.1+y.1)*M := by linarith [hab]
        _ ≤ (16/3)*zDist x y*M := by nlinarith [mul_le_mul_of_nonneg_right hfar hM]
        _ ≤ (16/3)*(δ^(1-(α-1/2))*zDist x y^(α-1/2))*M := by gcongr
        _ ≤ _ := by
          have hp := mul_nonneg hA (Real.rpow_nonneg hd.le (α-1/2))
          nlinarith
  · intro x hx y hy hd hdx
    have hdδ := hdiam x hx y hy
    have hR : 0 ≤ max x.1 y.1 := hx.1.trans (le_max_left _ _)
    have hRδ : max x.1 y.1 ≤ δ/2 := max_le hx.2.1 hy.2.1
    have hnear : zDist x y ≤ max x.1 y.1/2 :=
      hdx.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num))
    have hb := hNear x hx y hy hd hnear
    have hs : sqrt x.1 ≤ sqrt (max x.1 y.1) := Real.sqrt_le_sqrt (le_max_left _ _)
    have hp := weighted_distance_le_power hδ hR hRδ hd hdδ hα1.le
    rw [← Real.sqrt_eq_rpow]
    calc
      _ ≤ sqrt (max x.1 y.1)*|f x-f y| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      _ ≤ sqrt (max x.1 y.1)*(10*sqrt (max x.1 y.1)*zDist x y^α*A+(4/3)*zDist x y*M) := by gcongr
      _ = 10*(max x.1 y.1)*zDist x y^α*A+((4/3)*sqrt (max x.1 y.1)*zDist x y)*M := by
        rw [show sqrt (max x.1 y.1)*(10*sqrt (max x.1 y.1)*zDist x y^α*A+(4/3)*zDist x y*M) =
          10*(sqrt (max x.1 y.1))^2*zDist x y^α*A+((4/3)*sqrt (max x.1 y.1)*zDist x y)*M by ring,
          Real.sq_sqrt hR]
      _ ≤ 5*δ*zDist x y^α*A+(δ^(1-(α-1/2))*zDist x y^α)*M := by
        have hcoeff : 10*max x.1 y.1 ≤ 5*δ := by linarith
        exact add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hd.le _)) hA)
          (mul_le_mul_of_nonneg_right hp hM)
      _ = _ := by ring

end CriticalCollapse.DsS3
