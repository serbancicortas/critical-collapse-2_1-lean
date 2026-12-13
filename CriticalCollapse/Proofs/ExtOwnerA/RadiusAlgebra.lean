module

public import CriticalCollapse.Proofs.Fb241.Convolution

@[expose] public section
namespace CriticalCollapse.ExtOwnerA

/-- Graph node P5IMP-A1 (P51-P52-IMPROVE §2.5): telescope the complete
commuted Ray-v products. Every factor is a lower jet, so no top lapse or
scalar derivative is assumed. The relative scale is rho=V|u|^w. -/
theorem radius_constraint_jet_difference_bound (n : ℕ) {x t ρ C Δ : ℝ}
    (r r₀ ell ell₀ phi phi₀ : ℕ → ℝ)
    (hx : 0 ≤ x) (ht : 0 ≤ t) (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hr : ∀ j ≤ n+1, |r j| ≤ C*x*t^j)
    (hr₀ : ∀ j ≤ n+1, |r₀ j| ≤ C*x*t^j)
    (hdr : ∀ j ≤ n+1, |r j-r₀ j| ≤ C*ρ*x*t^j)
    (hl : ∀ j : ℕ, 1 ≤ j → j ≤ n+1 → |ell j| ≤ C*t^j)
    (hl₀ : ∀ j : ℕ, 1 ≤ j → j ≤ n+1 → |ell₀ j| ≤ C*t^j)
    (hdl : ∀ j : ℕ, 1 ≤ j → j ≤ n+1 → |ell j-ell₀ j| ≤ C*ρ*t^j)
    (hphi : ∀ j : ℕ, 1 ≤ j → j ≤ n+1 → |phi j| ≤ C*t^j)
    (hphi₀ : ∀ j : ℕ, 1 ≤ j → j ≤ n+1 → |phi₀ j| ≤ C*t^j)
    (hdphi : ∀ j : ℕ, 1 ≤ j → j ≤ n+1 → |phi j-phi₀ j| ≤ C*ρ*t^j)
    (heq : Δ =
      ((∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*ell (j+1)*r (n-j+1))-
        ∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*r j*
          (∑ l ∈ Finset.range (n-j+1), ((n-j).choose l:ℝ)*phi (l+1)*phi (n-j-l+1)))-
      ((∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*ell₀ (j+1)*r₀ (n-j+1))-
        ∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*r₀ j*
          (∑ l ∈ Finset.range (n-j+1), ((n-j).choose l:ℝ)*phi₀ (l+1)*phi₀ (n-j-l+1)))) :
    |Δ| ≤ ((2:ℝ)^(n+1)*C*C+(2:ℝ)^(n+1)*C*((2:ℝ)^(n+1)*C*C))*ρ*x*t^(n+2) := by
  have hshift (f : ℕ → ℝ) (hf : ∀ j : ℕ, 1 ≤ j → j ≤ n+1 → |f j| ≤ C*t^j)
      (j : ℕ) (hj : j ≤ n) : |f (j+1)| ≤ C*t*t^j := by
    simpa only [pow_succ,mul_assoc,mul_left_comm,mul_comm t] using hf (j+1) (by omega) (by omega)
  have hdshift (f g : ℕ → ℝ)
      (hf : ∀ j : ℕ, 1 ≤ j → j ≤ n+1 → |f j-g j| ≤ C*ρ*t^j)
      (j : ℕ) (hj : j ≤ n) : |f (j+1)-g (j+1)| ≤ C*ρ*t*t^j := by
    simpa only [pow_succ,mul_assoc,mul_left_comm,mul_comm t] using hf (j+1) (by omega) (by omega)
  have hfirst := Fb241.p52gLr_convolution hC hC ht (mul_nonneg hx ht) ht hρ
    (fun j => ell (j+1)) (fun j => r (j+1)) (fun j => ell₀ (j+1)) (fun j => r₀ (j+1))
    (hshift ell hl)
    (fun j hj => (hr (j+1) (by omega)).trans_eq (by rw [pow_succ]; ring))
    (hshift ell₀ hl₀)
    (fun j hj => (hr₀ (j+1) (by omega)).trans_eq (by rw [pow_succ]; ring))
    (hdshift ell ell₀ hdl)
    (fun j hj => (hdr (j+1) (by omega)).trans_eq (by rw [pow_succ]; ring))
  let sq := fun j => ∑ l ∈ Finset.range (j+1), (j.choose l:ℝ)*phi (l+1)*phi (j-l+1)
  let sq₀ := fun j => ∑ l ∈ Finset.range (j+1), (j.choose l:ℝ)*phi₀ (l+1)*phi₀ (j-l+1)
  let B := (2:ℝ)^(n+1)*C*C
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsquare (j : ℕ) (hj : j ≤ n) :
      |sq j| ≤ B*(t*t)*t^j ∧ |sq₀ j| ≤ B*(t*t)*t^j ∧
      |sq j-sq₀ j| ≤ B*ρ*(t*t)*t^j := by
    have hh := Fb241.p52gLr_convolution hC hC ht ht ht hρ
      (fun l => phi (l+1)) (fun l => phi (l+1)) (fun l => phi₀ (l+1)) (fun l => phi₀ (l+1))
      (fun l hl' => hshift phi hphi l (hl'.trans hj))
      (fun l hl' => hshift phi hphi l (hl'.trans hj))
      (fun l hl' => hshift phi₀ hphi₀ l (hl'.trans hj))
      (fun l hl' => hshift phi₀ hphi₀ l (hl'.trans hj))
      (fun l hl' => hdshift phi phi₀ hdphi l (hl'.trans hj))
      (fun l hl' => hdshift phi phi₀ hdphi l (hl'.trans hj))
    have h1 : (2:ℝ)^j*C*C ≤ B := by
      dsimp only [B]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by omega)) hC) hC
    have h2 : (2:ℝ)^(j+1)*C*C ≤ B := by
      dsimp only [B]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by omega)) hC) hC
    refine ⟨hh.1.trans ?_,hh.2.1.trans ?_,hh.2.2.trans ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ t*t*t^j by positivity)]
    · nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ t*t*t^j by positivity)]
    · nlinarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ ρ*t*t*t^j by positivity)]
  have hsecond := Fb241.p52gLr_convolution hC hB hx (mul_nonneg ht ht) ht hρ
    r sq r₀ sq₀ (fun j hj => hr j (by omega)) (fun j hj => (hsquare j hj).1)
    (fun j hj => hr₀ j (by omega)) (fun j hj => (hsquare j hj).2.1)
    (fun j hj => hdr j (by omega)) (fun j hj => (hsquare j hj).2.2)
  have hh := abs_sub
    ((∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*ell (j+1)*r (n-j+1))-
      (∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*ell₀ (j+1)*r₀ (n-j+1)))
    ((∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*r j*sq (n-j))-
      (∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*r₀ j*sq₀ (n-j)))
  have hΔ : Δ =
      ((∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*ell (j+1)*r (n-j+1))-
        (∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*ell₀ (j+1)*r₀ (n-j+1)))-
      ((∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*r j*sq (n-j))-
        (∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*r₀ j*sq₀ (n-j))) := by
    rw [heq]
    dsimp only [sq,sq₀]
    ring
  rw [hΔ]
  apply hh.trans
  apply (add_le_add hfirst.2.2 hsecond.2.2).trans_eq
  dsimp only [B]
  rw [pow_add t n 2,pow_two]
  ring

end CriticalCollapse.ExtOwnerA
