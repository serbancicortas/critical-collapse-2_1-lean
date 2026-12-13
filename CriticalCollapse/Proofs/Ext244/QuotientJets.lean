module

public import CriticalCollapse.Proofs.Ext244.Rescale
public import CriticalCollapse.Proofs.Ext244.Convolution

/- Reused from the partial analytic development, with source references and
within-domain conventions retained. -/

@[expose] public section
namespace CriticalCollapse.Ext244
open Set

/-- P52G-LR, an intermediate for P52G-FB (P52-GAPS L87–88):
all quotient jets y/r and their relative differences obey the mixed
log-radius scales. The two domains may differ; the source application
takes y = partialU r on each vertical slice. -/
theorem p52gLr_quotient_weighted (n : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (J H : Set ℝ), UniqueDiffOn ℝ J → UniqueDiffOn ℝ H →
      ∀ (f g y z : ℝ → ℝ), ContDiffOn ℝ n f J → ContDiffOn ℝ n g H →
      ContDiffOn ℝ n y J → ContDiffOn ℝ n z H →
      (∀ v ∈ J, f v ≠ 0) → (∀ v ∈ H, g v ≠ 0) →
      ∀ (v q x t ρ : ℝ), v ∈ J → q ∈ H → 0 < x → 0 < t → 0 ≤ ρ →
      x/4 ≤ f v → x/4 ≤ g q →
      (∀ j ≤ n, |iteratedDerivWithin j f J v| ≤ C*x*t^j) →
      (∀ j ≤ n, |iteratedDerivWithin j g H q| ≤ C*x*t^j) →
      (∀ j ≤ n, |iteratedDerivWithin j f J v-iteratedDerivWithin j g H q| ≤ C*ρ*x*t^j) →
      (∀ j ≤ n, |iteratedDerivWithin j y J v| ≤ C*t^j) →
      (∀ j ≤ n, |iteratedDerivWithin j z H q| ≤ C*t^j) →
      (∀ j ≤ n, |iteratedDerivWithin j y J v-iteratedDerivWithin j z H q| ≤ C*ρ*t^j) →
      ∀ j ≤ n,
        |iteratedDerivWithin j (fun v => y v/f v) J v| ≤ (K/x)*t^j ∧
        |iteratedDerivWithin j (fun v => z v/g v) H q| ≤ (K/x)*t^j ∧
        |iteratedDerivWithin j (fun v => y v/f v) J v-
          iteratedDerivWithin j (fun v => z v/g v) H q| ≤ (K/x)*ρ*t^j := by
  obtain ⟨A,hA,hinv⟩ := p52gLr_reciprocal_weighted n C hC
  let K := (2:ℝ)^(n+1)*C*A
  have hC0 : 0 < C := by linarith
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro J H hJ hH f g y z hf hg hy hz hfn hgn v q x t ρ hv hq hx ht hρ hfv hgq
    hfb hgb hd hY hZ hdYZ j hj
  have hi := hinv J H hJ hH f g hf hg hfn hgn v q x t ρ hv hq hx ht hρ hfv hgq hfb hgb hd
  have hc := p52gLr_convolution (n := j) hC0.le hA.le (by norm_num : (0:ℝ) ≤ 1)
    (inv_pos.mpr hx).le ht.le hρ
    (fun a => iteratedDerivWithin a y J v)
    (fun a => iteratedDerivWithin a (fun v => (f v)⁻¹) J v)
    (fun a => iteratedDerivWithin a z H q)
    (fun a => iteratedDerivWithin a (fun v => (g v)⁻¹) H q)
    (fun a ha => by simpa using hY a (ha.trans hj))
    (fun a ha => by simpa only [div_eq_mul_inv] using (hi a (ha.trans hj)).1)
    (fun a ha => by simpa using hZ a (ha.trans hj))
    (fun a ha => by simpa only [div_eq_mul_inv] using (hi a (ha.trans hj)).2.1)
    (fun a ha => by simpa using hdYZ a (ha.trans hj))
    (fun a ha => by simpa only [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
      using (hi a (ha.trans hj)).2.2)
  have hfI : ContDiffOn ℝ j (fun v => (f v)⁻¹) J := (hf.of_le (by exact_mod_cast hj)).inv hfn
  have hgI : ContDiffOn ℝ j (fun v => (g v)⁻¹) H := (hg.of_le (by exact_mod_cast hj)).inv hgn
  have hyj : ContDiffOn ℝ j y J := hy.of_le (by exact_mod_cast hj)
  have hzj : ContDiffOn ℝ j z H := hz.of_le (by exact_mod_cast hj)
  rw [← iteratedDerivWithin_mul hv hJ (hyj v hv) (hfI v hv),
    ← iteratedDerivWithin_mul hq hH (hzj q hq) (hgI q hq)] at hc
  change |iteratedDerivWithin j (fun v => y v*(f v)⁻¹) J v| ≤ _ ∧
      |iteratedDerivWithin j (fun v => z v*(g v)⁻¹) H q| ≤ _ ∧
      |iteratedDerivWithin j (fun v => y v*(f v)⁻¹) J v-
        iteratedDerivWithin j (fun v => z v*(g v)⁻¹) H q| ≤ _ at hc
  simp only [div_eq_mul_inv]
  have hpow1 : (2:ℝ)^j ≤ (2:ℝ)^(n+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpow2 : (2:ℝ)^(j+1) ≤ (2:ℝ)^(n+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨hc.1.trans ?_,hc.2.1.trans ?_,hc.2.2.trans ?_⟩
  · dsimp [K]
    simp only [mul_one]
    gcongr
  · dsimp [K]
    simp only [mul_one]
    gcongr
  · dsimp [K]
    simp only [mul_one]
    calc
      _ = (2:ℝ)^(j+1)*C*A*x⁻¹*ρ*t^j := by ring
      _ ≤ _ := by gcongr

end CriticalCollapse.Ext244
