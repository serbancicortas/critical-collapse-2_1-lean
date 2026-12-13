module

public import CriticalCollapse.Proofs.Reg41b.Sources
public import CriticalCollapse.Proofs.Reg41b.FullJets

@[expose] public section

namespace CriticalCollapse.B0

open Set

section
variable {R A S : Set (ℝ × ℝ)} (hd : Reg41LocalDomain R A)
variable {r l φ : ℝ × ℝ → ℝ}

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure:
Leibniz algebra for pure directional derivatives of the scalar wave source. -/
theorem reg41FullGood_G (m : ℕ)
    (hrs : Reg41LocalSmooth R A r) (hps : Reg41LocalSmooth R A φ)
    (hrn : ∀ p ∈ A, r p ≠ 0)
    (hri : Reg41FullGood R A S m (fun p => (r p)⁻¹))
    (hru : Reg41FullGood R A S m (partialU R r))
    (hrv : Reg41FullGood R A S m (partialV R r))
    (hpu : Reg41FullGood R A S m (partialU R φ))
    (hpv : Reg41FullGood R A S m (partialV R φ)) :
    Reg41FullGood R A S m (reg41G R r φ) := by
  have hruS := reg41LocalSmooth_partial hd true hrs
  have hrvS := reg41LocalSmooth_partial hd false hrs
  have hpuS := reg41LocalSmooth_partial hd true hps
  have hpvS := reg41LocalSmooth_partial hd false hps
  simp only [reg41Partial_true, reg41Partial_false] at hruS hrvS hpuS hpvS
  have hsumS := reg41LocalSmooth_add (reg41LocalSmooth_mul hruS hpvS) (reg41LocalSmooth_mul hrvS hpuS)
  have hsum := reg41FullGood_add hd m (reg41LocalSmooth_mul hruS hpvS)
    (reg41LocalSmooth_mul hrvS hpuS)
    (reg41FullGood_mul hd m hruS hpvS hru hpv)
    (reg41FullGood_mul hd m hrvS hpuS hrv hpu)
  have hprodS := reg41LocalSmooth_mul hsumS (reg41LocalSmooth_inv hrs hrn)
  have hprod := reg41FullGood_mul hd m hsumS (reg41LocalSmooth_inv hrs hrn) hsum hri
  have hcS : Reg41LocalSmooth R A (fun _ => (2 : ℝ)⁻¹) := fun _ _ _ => contDiffWithinAt_const
  exact reg41FullGood_neg hd m (reg41LocalSmooth_mul hcS hprodS)
    (reg41FullGood_mul hd m hcS hprodS (reg41FullGood_const hd m _) hprod)

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure:
Leibniz algebra for the lapse source. -/
theorem reg41FullGood_HL (m : ℕ) (Λ : ℝ)
    (hls : Reg41LocalSmooth R A l) (hps : Reg41LocalSmooth R A φ)
    (hl : Reg41FullGood R A S m l)
    (hpu : Reg41FullGood R A S m (partialU R φ))
    (hpv : Reg41FullGood R A S m (partialV R φ)) :
    Reg41FullGood R A S m (reg41HL R Λ l φ) := by
  have hpuS := reg41LocalSmooth_partial hd true hps
  have hpvS := reg41LocalSmooth_partial hd false hps
  simp only [reg41Partial_true, reg41Partial_false] at hpuS hpvS
  have hcS : Reg41LocalSmooth R A (fun _ => Λ / 2) := fun _ _ _ => contDiffWithinAt_const
  exact reg41FullGood_add hd m (reg41LocalSmooth_neg (reg41LocalSmooth_mul hpuS hpvS))
    (reg41LocalSmooth_mul hcS (reg41LocalSmooth_exp hls))
    (reg41FullGood_neg hd m (reg41LocalSmooth_mul hpuS hpvS)
      (reg41FullGood_mul hd m hpuS hpvS hpu hpv))
    (reg41FullGood_mul hd m hcS (reg41LocalSmooth_exp hls) (reg41FullGood_const hd m _)
      (reg41FullGood_exp hd m hls hl))

include hd in
/-- Graph node B0-REG41#S1-mixed-to-pure:
Leibniz algebra for the radius wave source. -/
theorem reg41FullGood_HR (m : ℕ) (Λ : ℝ)
    (hls : Reg41LocalSmooth R A l) (hrs : Reg41LocalSmooth R A r)
    (hl : Reg41FullGood R A S m l) (hr : Reg41FullGood R A S m r) :
    Reg41FullGood R A S m (reg41HR Λ l r) := by
  have hcS : Reg41LocalSmooth R A (fun _ => Λ / 2) := fun _ _ _ => contDiffWithinAt_const
  exact reg41FullGood_mul hd m hcS (reg41LocalSmooth_mul (reg41LocalSmooth_exp hls) hrs)
    (reg41FullGood_const hd m _)
    (reg41FullGood_mul hd m (reg41LocalSmooth_exp hls) hrs (reg41FullGood_exp hd m hls hl) hr)


end

end CriticalCollapse.B0
