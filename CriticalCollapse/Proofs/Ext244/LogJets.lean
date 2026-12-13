module

public import CriticalCollapse.Proofs.Ext244.Rescale
public import CriticalCollapse.Proofs.Ext244.Convolution

/- Reused from the partial analytic development, with source references and
within-domain conventions retained. -/

@[expose] public section
namespace CriticalCollapse.Ext244
open Set

/-- P52G-LR, an intermediate for P52G-FB (P52-GAPS L87):
the classical within-domain logarithmic jet is the Leibniz convolution
of the next radius jet and the reciprocal-radius jets. -/
theorem p52gLr_log_jet_formula {J : Set ℝ} {f : ℝ → ℝ} {n : ℕ}
    (hJ : UniqueDiffOn ℝ J) (hf : ContDiffOn ℝ (n+1:ℕ) f J)
    (hnz : ∀ v ∈ J, f v ≠ 0) {v : ℝ} (hv : v ∈ J) :
    iteratedDerivWithin (n+1) (fun t => Real.log (f t)) J v =
      ∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*
        iteratedDerivWithin (j+1) f J v *
        iteratedDerivWithin (n-j) (fun t => (f t)⁻¹) J v := by
  have hdf : ContDiffOn ℝ n (derivWithin f J) J := hf.derivWithin hJ (by norm_cast)
  have hif : ContDiffOn ℝ n (fun t => (f t)⁻¹) J :=
    (hf.of_le (by exact_mod_cast (Nat.le_succ n))).inv hnz
  have he : EqOn (derivWithin (fun t => Real.log (f t)) J)
      ((derivWithin f J)*(fun t => (f t)⁻¹)) J := by
    intro t ht
    have hh := ((hf.differentiableOn (by exact_mod_cast (show n+1 ≠ 0 by omega)) t ht).hasDerivWithinAt.log
      (hnz t ht)).derivWithin (hJ t ht)
    simpa only [Pi.mul_apply,div_eq_mul_inv] using hh
  rw [iteratedDerivWithin_succ',iteratedDerivWithin_congr he hv,
    iteratedDerivWithin_mul hv hJ (hdf v hv) (hif v hv)]
  apply Finset.sum_congr rfl
  intro j _hj
  rw [← iteratedDerivWithin_succ']

/-- P52G-LR, an intermediate for P52G-FB (P52-GAPS L79–88):
all normal logarithmic jets, and their relative differences, on two source
domains. This proves the analytic normal-jet part of LR1–LR2 from the
source radius-jet scales and differences. It uses only ContDiffOn and
within-domain derivatives, including boundary points. -/
theorem p52gLr_log_weighted (k : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (J H : Set ℝ), UniqueDiffOn ℝ J → UniqueDiffOn ℝ H →
      ∀ (f g : ℝ → ℝ), ContDiffOn ℝ k f J → ContDiffOn ℝ k g H →
      (∀ v ∈ J, f v ≠ 0) → (∀ z ∈ H, g z ≠ 0) →
      ∀ (v z x t ρ : ℝ), v ∈ J → z ∈ H → 0 < x → 0 < t → 0 ≤ ρ →
      x/4 ≤ f v → x/4 ≤ g z →
      (∀ j ≤ k, |iteratedDerivWithin j f J v| ≤ C*x*t^j) →
      (∀ j ≤ k, |iteratedDerivWithin j g H z| ≤ C*x*t^j) →
      (∀ j ≤ k, |iteratedDerivWithin j f J v-iteratedDerivWithin j g H z| ≤ C*ρ*x*t^j) →
      ∀ m : ℕ, 1 ≤ m → m ≤ k →
        |iteratedDerivWithin m (fun y => Real.log (f y)) J v| ≤ K*t^m ∧
        |iteratedDerivWithin m (fun y => Real.log (g y)) H z| ≤ K*t^m ∧
        |iteratedDerivWithin m (fun y => Real.log (f y)) J v-
          iteratedDerivWithin m (fun y => Real.log (g y)) H z| ≤ K*ρ*t^m := by
  obtain ⟨A,hA,hinverse⟩ := p52gLr_reciprocal_weighted k C hC
  let K := (2:ℝ)^(k+1)*C*A
  have hC0 : 0 < C := by linarith
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro J H hJ hH f g hf hg hfn hgn v z x t ρ hv hz hx ht hρ hfv hgz hfb hgb hdiff m hm hmk
  have hi := hinverse J H hJ hH f g hf hg hfn hgn v z x t ρ hv hz hx ht hρ hfv hgz hfb hgb hdiff
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hfb' : ∀ j ≤ n, |iteratedDerivWithin (j+1) f J v| ≤ C*(x*t)*t^j := by
    intro j hj
    convert hfb (j+1) (by omega) using 1; ring
  have hgb' : ∀ j ≤ n, |iteratedDerivWithin (j+1) g H z| ≤ C*(x*t)*t^j := by
    intro j hj
    convert hgb (j+1) (by omega) using 1; ring
  have hdf' : ∀ j ≤ n,
      |iteratedDerivWithin (j+1) f J v-iteratedDerivWithin (j+1) g H z| ≤ C*ρ*(x*t)*t^j := by
    intro j hj
    convert hdiff (j+1) (by omega) using 1; ring
  have hri : ∀ j ≤ n, |iteratedDerivWithin j (fun y => (f y)⁻¹) J v| ≤ A*x⁻¹*t^j := by
    intro j hj
    simpa only [div_eq_mul_inv] using (hi j (by omega)).1
  have hsi : ∀ j ≤ n, |iteratedDerivWithin j (fun y => (g y)⁻¹) H z| ≤ A*x⁻¹*t^j := by
    intro j hj
    simpa only [div_eq_mul_inv] using (hi j (by omega)).2.1
  have hdi : ∀ j ≤ n,
      |iteratedDerivWithin j (fun y => (f y)⁻¹) J v-
        iteratedDerivWithin j (fun y => (g y)⁻¹) H z| ≤ A*ρ*x⁻¹*t^j := by
    intro j hj
    simpa only [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using (hi j (by omega)).2.2
  have hc := p52gLr_convolution hC0.le hA.le (mul_pos hx ht).le (inv_pos.mpr hx).le ht.le hρ
    (fun j => iteratedDerivWithin (j+1) f J v)
    (fun j => iteratedDerivWithin j (fun y => (f y)⁻¹) J v)
    (fun j => iteratedDerivWithin (j+1) g H z)
    (fun j => iteratedDerivWithin j (fun y => (g y)⁻¹) H z)
    hfb' hri hgb' hsi hdf' hdi
  rw [← p52gLr_log_jet_formula hJ (hf.of_le (by exact_mod_cast hmk)) hfn hv,
    ← p52gLr_log_jet_formula hH (hg.of_le (by exact_mod_cast hmk)) hgn hz] at hc
  have he (B : ℝ) : B*(x*t)*x⁻¹*t^n = B*t^(n+1) := by
    rw [pow_succ]
    field_simp
  have heρ (B : ℝ) : B*ρ*(x*t)*x⁻¹*t^n = B*ρ*t^(n+1) := by
    rw [he]
  have hpow1 : (2:ℝ)^n ≤ (2:ℝ)^(k+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpow2 : (2:ℝ)^(n+1) ≤ (2:ℝ)^(k+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨hc.1.trans ?_,hc.2.1.trans ?_,hc.2.2.trans ?_⟩
  · rw [he]
    dsimp [K]
    gcongr
  · rw [he]
    dsimp [K]
    gcongr
  · rw [heρ]
    dsimp [K]
    gcongr

end CriticalCollapse.Ext244
