module

public import CriticalCollapse.Section4.RegionIIRect
public import CriticalCollapse.Section4.KappaLN
public import CriticalCollapse.Proofs.Energy2.UCVC
public import CriticalCollapse.Proofs.Elem.B0Par
public import CriticalCollapse.Proofs.SmallB151.CurviTriangle

@[expose] public section

namespace CriticalCollapse.SmallB151

open Set

/-- `V_𝒞(u) = V(v_𝒞(u))` (arXiv v1 L.1477) is `-K |u|^{2-α}` for every real `u`, with `K > 0`. -/
theorem VC_eq_neg (n : ℕ) (hn : 1 ≤ n) (c : ℝ) (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n))
    (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ K > 0, ∀ u : ℝ, coordV n (vCurve c Λ u) = -(K * |u| ^ (2 - alphaC c)) := by
  obtain ⟨K, hK, h⟩ := Energy2.abs_VC_eq n hn c hcn Λ hΛ
  refine ⟨K, hK, fun u => ?_⟩
  have hnp : coordV n (vCurve c Λ u) ≤ 0 := by
    unfold coordV
    have := Real.rpow_nonneg (abs_nonneg (vCurve c Λ u)) (1 / (2 * (n : ℝ)))
    linarith
  have := h u
  have e : |coordV n (vCurve c Λ u)| = K * |u| ^ (2 - alphaC c) := this
  rw [← e, abs_of_nonpos hnp]
  ring

/-- Exponent `γ = 2 - α = (6n-1)/(4n²) ∈ (0,1)`. -/
theorem two_sub_alphaC_mem (n : ℕ) (hn : 4 ≤ n) (c : ℝ)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) : 2 - alphaC c ∈ Ioo (0 : ℝ) 1 := by
  have h := Energy2.two_sub_alpha_eq n (by omega) c hcn
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  unfold alphaC
  rw [h]
  constructor
  · apply div_pos <;> nlinarith
  · rw [div_lt_one (by nlinarith)]
    nlinarith

theorem continuous_negPow {K γ : ℝ} (hγ : 0 ≤ γ) :
    Continuous (fun u : ℝ => -(K * |u| ^ γ)) := by
  have : Continuous (fun u : ℝ => |u| ^ γ) :=
    (Real.continuous_rpow_const hγ).comp continuous_abs
  fun_prop

theorem strictMonoOn_negPow {K γ : ℝ} (hK : 0 < K) (hγ : 0 < γ) :
    StrictMonoOn (fun u : ℝ => -(K * |u| ^ γ)) (Iic 0) := by
  intro x hx y hy hxy
  simp only
  have hx' : |x| = -x := abs_of_nonpos hx
  have hy' : |y| = -y := abs_of_nonpos hy
  rw [hx', hy']
  have : (-y) ^ γ < (-x) ^ γ := Real.rpow_lt_rpow (by simpa using hy) (by linarith) hγ
  nlinarith

theorem convexOn_negPow {K γ : ℝ} (hK : 0 < K) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ConvexOn ℝ (Iic 0) (fun u : ℝ => -(K * |u| ^ γ)) := by
  have hc := (Real.concaveOn_rpow hγ0.le hγ1)
  refine ⟨convex_Iic 0, ?_⟩
  intro x hx y hy s t hs ht hst
  have hx' : |x| = -x := abs_of_nonpos hx
  have hy' : |y| = -y := abs_of_nonpos hy
  have hxy : s * x + t * y ≤ 0 := by
    have : x ≤ 0 := hx
    have : y ≤ 0 := hy
    nlinarith
  have hz' : |s * x + t * y| = -(s * x + t * y) := abs_of_nonpos hxy
  simp only [smul_eq_mul, hx', hy']
  rw [hz']
  have h := hc.2 (show -x ∈ Ici (0 : ℝ) by simpa using hx) (show -y ∈ Ici (0 : ℝ) by simpa using hy)
    hs ht hst
  simp only [smul_eq_mul] at h
  have e : -(s * x + t * y) = s * -x + t * -y := by ring
  rw [e]
  nlinarith

/-- `v_𝒞(u_𝒞(v)) = v` for `v ≤ 0` (the two parametrizations of `𝒞`, arXiv v1 L.1360-1362 are
mutually inverse). -/
theorem vCurve_uCurve {c Λ : ℝ} (hc : c ^ 2 ≠ 0) (hΛ : Λ ≠ 0) {v : ℝ} (hv : v ≤ 0) :
    vCurve c Λ (uCurve c Λ v) = v := by
  set a := c ^ 2 with ha
  have hapos : 0 < a := lt_of_le_of_ne (sq_nonneg c) (Ne.symm hc)
  have hp : 1 + alphaC c / a = a + 2 := by
    unfold alphaC; rw [← ha]; field_simp; ring
  have hq : a + alphaC c = a * (a + 2) := by unfold alphaC; rw [← ha]; ring
  set z := zC c with hz
  have hΛp : 0 < |Λ| := abs_pos.mpr hΛ
  have h1 : |uCurve c Λ v| = (4 : ℝ) ^ (-(a * z) / (a + alphaC c)) *
      |Λ| ^ (-1 / (a + alphaC c)) * |v| ^ (a / (a + alphaC c)) := by
    unfold uCurve
    rw [abs_neg, abs_of_nonneg (by positivity)]
  have hv' : 0 ≤ |v| := abs_nonneg v
  have f1 : (((4 : ℝ) ^ (-(a * z) / (a + alphaC c))) ^ (1 + alphaC c / a)) = (4 : ℝ) ^ (-z) := by
    rw [← Real.rpow_mul (by norm_num), hp, hq]
    congr 1
    have : a + 2 ≠ 0 := by positivity
    field_simp
  have f2 : ((|Λ| ^ (-1 / (a + alphaC c))) ^ (1 + alphaC c / a)) = |Λ| ^ (-(1 / a)) := by
    rw [← Real.rpow_mul hΛp.le, hp, hq]
    congr 1
    have : a + 2 ≠ 0 := by positivity
    field_simp
  have f3 : ((|v| ^ (a / (a + alphaC c))) ^ (1 + alphaC c / a)) = |v| := by
    rw [← Real.rpow_mul hv', hp, hq]
    have : a / (a * (a + 2)) * (a + 2) = 1 := by
      have : a + 2 ≠ 0 := by positivity
      field_simp
    rw [this, Real.rpow_one]
  have hz1 : (4 : ℝ) ^ z * (4 : ℝ) ^ (-z) = 1 := by
    rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  have hz2 : |Λ| ^ (1 / a) * |Λ| ^ (-(1 / a)) = 1 := by
    rw [← Real.rpow_add hΛp, add_neg_cancel, Real.rpow_zero]
  have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ (-(a * z) / (a + alphaC c)) := by positivity
  have h5 : (0 : ℝ) ≤ |Λ| ^ (-1 / (a + alphaC c)) := by positivity
  have h6 : (0 : ℝ) ≤ |v| ^ (a / (a + alphaC c)) := by positivity
  unfold vCurve
  rw [← ha, h1, Real.mul_rpow (mul_nonneg h4 h5) h6, Real.mul_rpow h4 h5, f1, f2, f3]
  have : (4 : ℝ) ^ zC c * |Λ| ^ (1 / a) * ((4 : ℝ) ^ (-z) * |Λ| ^ (-(1 / a)) * |v|) = |v| := by
    rw [← hz]
    calc (4 : ℝ) ^ z * |Λ| ^ (1 / a) * ((4 : ℝ) ^ (-z) * |Λ| ^ (-(1 / a)) * |v|)
        = ((4 : ℝ) ^ z * (4 : ℝ) ^ (-z)) * (|Λ| ^ (1 / a) * |Λ| ^ (-(1 / a))) * |v| := by ring
      _ = |v| := by rw [hz1, hz2]; ring
  rw [this, abs_of_nonpos hv]
  ring

end CriticalCollapse.SmallB151
