module

public import CriticalCollapse.Proofs.BnChainC.Transport
public import CriticalCollapse.Proofs.BnChainB.Algebra

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set DoubleNull

/-- Graph node BNC-08#step-4:
the lower commuted scalar wave row is bounded by the already known
second scalar and radius jets. It is not an independent third-jet
input to the next transport equation. -/
theorem bnc08_scalar_uuv_bound {Λ C ρ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hr : ρ ≤ r p)
    (hru : |partialU D r p| ≤ C) (hrv : |partialV D r p| ≤ C)
    (hruu : |partialU D (partialU D r) p| ≤ C)
    (hruv : |partialU D (partialV D r) p| ≤ C)
    (hpu : |partialU D φ p| ≤ C) (hpv : |partialV D φ p| ≤ C)
    (hpuu : |partialU D (partialU D φ) p| ≤ C)
    (hpuv : |partialU D (partialV D φ) p| ≤ C) :
    |partialU D (partialU D (partialV D φ)) p| ≤ 3*C^2/ρ := by
  have hr0 : 0 < r p := hρ.trans_le hr
  rw [bnc08_scalar_transport_identity hs hp hr0.ne']
  have he : -(partialV D r p/(2*r p))*partialU D (partialU D φ) p-
      (partialU D (partialU D r) p*partialV D φ p+
        3*partialU D r p*partialU D (partialV D φ) p+
        partialU D (partialV D r) p*partialU D φ p)/(2*r p) =
      -(partialV D r p*partialU D (partialU D φ) p+
        partialU D (partialU D r) p*partialV D φ p+
        3*partialU D r p*partialU D (partialV D φ) p+
        partialU D (partialV D r) p*partialU D φ p)/(2*r p) := by ring
  rw [he,abs_div,abs_neg,abs_of_pos (mul_pos (by norm_num) hr0)]
  have hn : |partialV D r p*partialU D (partialU D φ) p+
      partialU D (partialU D r) p*partialV D φ p+
      3*partialU D r p*partialU D (partialV D φ) p+
      partialU D (partialV D r) p*partialU D φ p| ≤ 6*C^2 := by
    calc
      _ ≤ |partialV D r p| * |partialU D (partialU D φ) p|+
          |partialU D (partialU D r) p| * |partialV D φ p|+
          3*|partialU D r p| * |partialU D (partialV D φ) p|+
          |partialU D (partialV D r) p| * |partialU D φ p| := by
            grw [abs_add_le,abs_add_le,abs_add_le]
            norm_num [abs_mul]
      _ ≤ C*C+C*C+3*C*C+C*C := by gcongr
      _ = 6*C^2 := by ring
  calc
    _ ≤ (6*C^2)/(2*ρ) := div_le_div₀ (by positivity) hn (by positivity) (by linarith)
    _ = 3*C^2/ρ := by ring

/-- Graph node BNC-08#step-4:
the differentiated radius wave equation uses first derivatives only. -/
theorem bnc08_radius_uuv_bound {Λ C : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hC : 0 ≤ C)
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ D)
    (hr : |r p| ≤ C) (hΩ : |Ω p| ≤ C)
    (hru : |partialU D r p| ≤ C) (hΩu : |partialU D Ω p| ≤ C) :
    |partialU D (partialU D (partialV D r)) p| ≤ |Λ| * C^2 := by
  have dr := hs.2.2.2.1.differentiableOn (by norm_num) p hp
  have dΩ := hs.2.2.1.differentiableOn (by norm_num) p hp
  have he : EqOn (partialU D (partialV D r)) (fun q => (Λ/2)*(Ω q*r q)) D := by
    intro q hq
    linarith [(hs.2.2.2.2.2.2 q hq).2.1]
  rw [partialU_congr he hp,
    GT03.partialU_const_mul (g := fun q => Ω q*r q) (Λ/2) (hs.2.1 p hp) (dΩ.fun_mul dr),
    partialU_mul (f := Ω) (g := r) (hs.2.1 p hp) dΩ dr]
  calc
    _ ≤ (|Λ|/2)*(|partialU D Ω p| * |r p|+|Ω p| * |partialU D r p|) := by
      rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      gcongr
      grw [abs_add_le]
      rw [abs_mul,abs_mul]
    _ ≤ (|Λ|/2)*(C*C+C*C) := by gcongr
    _ = |Λ| * C^2 := by ring

/-- Graph nodes BNC-08#step-4 and BN-05f: the squared-lapse pure second derivative follows from
the bounded first and second logarithmic jets, without a third
logarithmic derivative or a general exponential-jet premise. -/
theorem bnc08_lapse_uu_bound {Λ C : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hC : 0 ≤ C)
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ D)
    (hΩ : |Ω p| ≤ C)
    (hw : |partialU D (fun q => Real.log (Ω q)) p| ≤ C)
    (hww : |partialU D (partialU D (fun q => Real.log (Ω q))) p| ≤ C) :
    |partialU D (partialU D Ω) p| ≤ C^3+C^2 := by
  let ω := fun q => Real.log (Ω q)
  have cw : ContDiffOn ℝ 3 ω D := hs.2.2.1.log
    (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have dΩ := hs.2.2.1.differentiableOn (by norm_num) p hp
  have dωu := (contDiffOn_partialU (n := 2) cw hs.2.1).differentiableOn (by norm_num) p hp
  have he : EqOn (partialU D Ω) (fun q => Ω q*partialU D ω q) D := by
    intro q hq
    exact (BnChainB.bncdALG_lapse_derivative hs.2.1
      (hs.2.2.1.of_le (by norm_num)) hq (hs.2.2.2.2.2.1 q hq)).2
  rw [partialU_congr he hp,partialU_mul (hs.2.1 p hp) dΩ dωu,he hp]
  calc
    _ ≤ |Ω p| * |partialU D ω p| * |partialU D ω p|+
        |Ω p| * |partialU D (partialU D ω) p| := by
      grw [abs_add_le]
      rw [abs_mul,abs_mul,abs_mul]
    _ ≤ C*C*C+C*C := by gcongr
    _ = C^3+C^2 := by ring

end CriticalCollapse.BnChainC
