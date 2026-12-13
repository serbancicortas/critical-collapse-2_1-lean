module

public import CriticalCollapse.Proofs.B0x287.S1Finite

@[expose] public section

namespace CriticalCollapse.B0x287

open Set B0

section
variable {R S : Set (ℝ × ℝ)} (hd : Reg41LocalDomain R R)
variable {r l φ : ℝ × ℝ → ℝ}

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure:
finite-order extension algebra for the scalar wave source. -/
theorem s1FullGood_G (m : ℕ)
    (hrs : ContDiffOn ℝ (m + 1 : ℕ) r R) (hps : ContDiffOn ℝ (m + 1 : ℕ) φ R)
    (hrn : ∀ p ∈ R, r p ≠ 0)
    (hri : Reg41FullGood R R S m (fun p => (r p)⁻¹))
    (hru : Reg41FullGood R R S m (partialU R r))
    (hrv : Reg41FullGood R R S m (partialV R r))
    (hpu : Reg41FullGood R R S m (partialU R φ))
    (hpv : Reg41FullGood R R S m (partialV R φ)) :
    Reg41FullGood R R S m (reg41G R r φ) := by
  have hruS := s1Partial_contDiff hd hrs true
  have hrvS := s1Partial_contDiff hd hrs false
  have hpuS := s1Partial_contDiff hd hps true
  have hpvS := s1Partial_contDiff hd hps false
  simp only [reg41Partial_true, reg41Partial_false] at hruS hrvS hpuS hpvS
  have hriS : ContDiffOn ℝ m (fun p => (r p)⁻¹) R :=
    (hrs.of_le (by norm_cast; omega)).inv hrn
  have hsumS := (hruS.mul hpvS).add (hrvS.mul hpuS)
  have hsum := s1FullGood_add hd m (hruS.mul hpvS) (hrvS.mul hpuS)
    (s1FullGood_mul hd m hruS hpvS hru hpv)
    (s1FullGood_mul hd m hrvS hpuS hrv hpu)
  have hprod := s1FullGood_mul hd m hsumS hriS hsum hri
  exact s1FullGood_neg hd m (contDiffOn_const.mul (hsumS.mul hriS))
    (s1FullGood_mul hd m contDiffOn_const (hsumS.mul hriS)
      (reg41FullGood_const hd m _) hprod)

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure (L.334-336): finite-order
extension algebra for the logarithmic lapse source. -/
theorem s1FullGood_HL (m : ℕ) (Λ : ℝ)
    (hls : ContDiffOn ℝ m l R) (hps : ContDiffOn ℝ (m + 1 : ℕ) φ R)
    (hl : Reg41FullGood R R S m l)
    (hpu : Reg41FullGood R R S m (partialU R φ))
    (hpv : Reg41FullGood R R S m (partialV R φ)) :
    Reg41FullGood R R S m (reg41HL R Λ l φ) := by
  have hpuS := s1Partial_contDiff hd hps true
  have hpvS := s1Partial_contDiff hd hps false
  simp only [reg41Partial_true, reg41Partial_false] at hpuS hpvS
  exact s1FullGood_add hd m (hpuS.mul hpvS).neg (contDiffOn_const.mul hls.exp)
    (s1FullGood_neg hd m (hpuS.mul hpvS) (s1FullGood_mul hd m hpuS hpvS hpu hpv))
    (s1FullGood_mul hd m contDiffOn_const hls.exp (reg41FullGood_const hd m _)
      (s1FullGood_exp hd m hls hl))

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure (L.334-337): finite-order
extension algebra for the radius source. -/
theorem s1FullGood_HR (m : ℕ) (Λ : ℝ)
    (hls : ContDiffOn ℝ m l R) (hrs : ContDiffOn ℝ m r R)
    (hl : Reg41FullGood R R S m l) (hr : Reg41FullGood R R S m r) :
    Reg41FullGood R R S m (reg41HR Λ l r) := by
  exact s1FullGood_mul hd m contDiffOn_const (hls.exp.mul hrs)
    (reg41FullGood_const hd m _)
    (s1FullGood_mul hd m hls.exp hrs (s1FullGood_exp hd m hls hl) hr)

end

end CriticalCollapse.B0x287
