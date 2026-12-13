module

public import CriticalCollapse.Proofs.Ext244.ReciprocalJets

/- Reused from the partial analytic development, with source references and
within-domain conventions retained. -/

@[expose] public section
namespace CriticalCollapse.Ext244
open Set

/-- P52G-LR, an intermediate for P52G-FB (P52-GAPS L85–88):
the reciprocal Leibniz recurrence is invariant under the source jet scales
x*t^j and x⁻¹*t^j. This is an algebraic identity, with no derivative or
regularity hypothesis. -/
theorem p52gLr_reciprocal_rescale {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (X R : ℕ → ℝ) (hX : X 0 ≠ 0) (m : ℕ)
    (hr : R (m+1) = -(X 0)⁻¹ * ∑ j ∈ Finset.range (m+1),
      ((m+1).choose (j+1):ℝ)*X (j+1)*R (m-j)) :
    x*R (m+1)/t^(m+1) = -(X 0/(x*t^0))⁻¹ *
      ∑ j ∈ Finset.range (m+1), ((m+1).choose (j+1):ℝ)*
        (X (j+1)/(x*t^(j+1)))*(x*R (m-j)/t^(m-j)) := by
  have hsum : (∑ j ∈ Finset.range (m+1), ((m+1).choose (j+1):ℝ)*
      (X (j+1)/(x*t^(j+1)))*(x*R (m-j)/t^(m-j))) =
      (∑ j ∈ Finset.range (m+1), ((m+1).choose (j+1):ℝ)*X (j+1)*R (m-j))/t^(m+1) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    have hpow : t^(m+1) = t^(j+1)*t^(m-j) := by
      rw [← pow_add]
      congr 1
      have := Finset.mem_range.mp hj
      omega
    rw [hpow]
    field_simp
  rw [hsum,hr]
  simp only [pow_zero,mul_one]
  field_simp

/-- P52G-LR, an intermediate for P52G-FB (P52-GAPS L85–88):
uniform all-order reciprocal bounds and differences for classical jets on
two possibly different source intervals. The coefficient precedes x, t,
rho, both intervals, fields and evaluation points. -/
theorem p52gLr_reciprocal_weighted (n : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (J H : Set ℝ), UniqueDiffOn ℝ J → UniqueDiffOn ℝ H →
      ∀ (f g : ℝ → ℝ), ContDiffOn ℝ n f J → ContDiffOn ℝ n g H →
      (∀ v ∈ J, f v ≠ 0) → (∀ z ∈ H, g z ≠ 0) →
      ∀ (v z x t ρ : ℝ), v ∈ J → z ∈ H → 0 < x → 0 < t → 0 ≤ ρ →
      x/4 ≤ f v → x/4 ≤ g z →
      (∀ j ≤ n, |iteratedDerivWithin j f J v| ≤ C*x*t^j) →
      (∀ j ≤ n, |iteratedDerivWithin j g H z| ≤ C*x*t^j) →
      (∀ j ≤ n, |iteratedDerivWithin j f J v-iteratedDerivWithin j g H z| ≤ C*ρ*x*t^j) →
      ∀ j ≤ n,
        |iteratedDerivWithin j (fun y => (f y)⁻¹) J v| ≤ (A/x)*t^j ∧
        |iteratedDerivWithin j (fun y => (g y)⁻¹) H z| ≤ (A/x)*t^j ∧
        |iteratedDerivWithin j (fun y => (f y)⁻¹) J v-
          iteratedDerivWithin j (fun y => (g y)⁻¹) H z| ≤ (A/x)*ρ*t^j := by
  obtain ⟨A,hA,hbound⟩ := p52gLr_reciprocal_sequence_bounds n C hC
  refine ⟨A,hA,?_⟩
  intro J H hJ hH f g hf hg hfn hgn v z x t ρ hv hz hx ht hρ hfv hgz hfb hgb hdiff
  let X := fun j => iteratedDerivWithin j f J v/(x*t^j)
  let Y := fun j => iteratedDerivWithin j g H z/(x*t^j)
  let R := fun j => x*iteratedDerivWithin j (fun y => (f y)⁻¹) J v/t^j
  let S := fun j => x*iteratedDerivWithin j (fun y => (g y)⁻¹) H z/t^j
  have hX0 : 1/4 ≤ X 0 := by
    dsimp [X]
    simpa only [iteratedDerivWithin_zero,pow_zero,mul_one] using (le_div_iff₀ hx).mpr (show (1/4:ℝ)*x ≤ f v by linarith)
  have hY0 : 1/4 ≤ Y 0 := by
    dsimp [Y]
    simpa only [iteratedDerivWithin_zero,pow_zero,mul_one] using (le_div_iff₀ hx).mpr (show (1/4:ℝ)*x ≤ g z by linarith)
  have hX : ∀ j ≤ n, |X j| ≤ C := by
    intro j hj
    dsimp [X]
    rw [abs_div,abs_of_pos (mul_pos hx (pow_pos ht j))]
    apply (div_le_iff₀ (mul_pos hx (pow_pos ht j))).mpr
    simpa only [mul_assoc] using hfb j hj
  have hY : ∀ j ≤ n, |Y j| ≤ C := by
    intro j hj
    dsimp [Y]
    rw [abs_div,abs_of_pos (mul_pos hx (pow_pos ht j))]
    apply (div_le_iff₀ (mul_pos hx (pow_pos ht j))).mpr
    simpa only [mul_assoc] using hgb j hj
  have hD : ∀ j ≤ n, |X j-Y j| ≤ C*ρ := by
    intro j hj
    dsimp [X,Y]
    rw [← sub_div,abs_div,abs_of_pos (mul_pos hx (pow_pos ht j))]
    apply (div_le_iff₀ (mul_pos hx (pow_pos ht j))).mpr
    simpa only [mul_assoc] using hdiff j hj
  have hR0 : R 0 = (X 0)⁻¹ := by dsimp [R,X]; simp only [iteratedDerivWithin_zero,pow_zero,mul_one,div_one]; field_simp
  have hS0 : S 0 = (Y 0)⁻¹ := by dsimp [S,Y]; simp only [iteratedDerivWithin_zero,pow_zero,mul_one,div_one]; field_simp
  have hR : ∀ m < n, R (m+1) = -(X 0)⁻¹ *
      ∑ j ∈ Finset.range (m+1), ((m+1).choose (j+1):ℝ)*X (j+1)*R (m-j) := by
    intro m hm
    exact p52gLr_reciprocal_rescale hx ht
      (fun j => iteratedDerivWithin j f J v)
      (fun j => iteratedDerivWithin j (fun y => (f y)⁻¹) J v)
      (by simpa only [iteratedDerivWithin_zero] using hfn v hv) m
      (p52gLr_reciprocal_recurrence hJ (hf.of_le (by exact_mod_cast (show m+1 ≤ n by omega))) hfn hv)
  have hS : ∀ m < n, S (m+1) = -(Y 0)⁻¹ *
      ∑ j ∈ Finset.range (m+1), ((m+1).choose (j+1):ℝ)*Y (j+1)*S (m-j) := by
    intro m hm
    exact p52gLr_reciprocal_rescale hx ht
      (fun j => iteratedDerivWithin j g H z)
      (fun j => iteratedDerivWithin j (fun y => (g y)⁻¹) H z)
      (by simpa only [iteratedDerivWithin_zero] using hgn z hz) m
      (p52gLr_reciprocal_recurrence hH (hg.of_le (by exact_mod_cast (show m+1 ≤ n by omega))) hgn hz)
  have hh := hbound X Y R S ρ hρ hX0 hY0 hX hY hD hR0 hS0 hR hS
  intro j hj
  obtain ⟨hr,hs,hd⟩ := hh j hj
  have hnorm (a b : ℝ) (hb : 0 ≤ b) (ha : |x*a/t^j| ≤ b) : |a| ≤ (b/x)*t^j := by
    rw [abs_div,abs_mul,abs_of_pos hx,abs_of_pos (pow_pos ht j)] at ha
    have hh : x*|a| ≤ b*t^j := (div_le_iff₀ (pow_pos ht j)).mp ha
    calc
      |a| ≤ (b*t^j)/x := (le_div_iff₀ hx).mpr (by nlinarith)
      _ = _ := by ring
  refine ⟨hnorm _ A hA.le hr,hnorm _ A hA.le hs,?_⟩
  have hd' : |x*(iteratedDerivWithin j (fun y => (f y)⁻¹) J v-
      iteratedDerivWithin j (fun y => (g y)⁻¹) H z)/t^j| ≤ A*ρ := by
    convert hd using 1
    dsimp [R,S]
    congr 1
    ring
  have hfinal := hnorm _ (A*ρ) (mul_nonneg hA.le hρ) hd'
  simpa only [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using hfinal

end CriticalCollapse.Ext244
