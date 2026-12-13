module

public import CriticalCollapse.Proofs.Mgi284.WeightedCalculus

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2#coeff-kappa`, MASS-GAP L514: the higher radial
moment in the psi part of e1 is controlled by rstar^(3+2rho) times its energy bulk. -/
theorem mgH2_bulk_moment_model {k : ℕ} {Λ R ρ : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a)))
    {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
    (h1v : u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩) (hρ : 0 ≤ ρ)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (bondiImage D r a)) :
    (∫ s in (uB D r u₀)..(uB D r u₁),
      ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, y ^ (4 + 2 * ρ) * f (s,y) ^ 2) ≤
      r (u₀,a) ^ (3 + 2 * ρ) * (∫ s in (uB D r u₀)..(uB D r u₁),
      ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, y * f (s,y) ^ 2) := by
  let U := bondiImage D r a
  let rs := r (u₀,a)
  let A := fun q : ℝ × ℝ => q.2 ^ (4 + 2 * ρ) * f q ^ 2
  let B := fun q : ℝ × ℝ => rs ^ (3 + 2 * ρ) * (q.2 * f q ^ 2)
  have hAc : ContinuousOn A U :=
    (continuousOn_snd.rpow_const (fun _ _ => Or.inr (by linarith))).mul (hf.pow 2)
  have hBc : ContinuousOn B U := continuousOn_const.mul (continuousOn_snd.mul (hf.pow 2))
  have hR := generatorRadius_slice_facts hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
  have hh := mgH1Imp_weighted_double_mono hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
    (ρ := 0) (F := A) (G := B) (by norm_num) hAc
    (fun _ _ _ => by simp only [neg_zero,Real.rpow_zero,one_mul]) hBc
    (fun _ _ _ => by simp only [neg_zero,Real.rpow_zero,one_mul]) (fun t ht y hy => ?_)
  swap
  · have hyr : y ≤ rs := (hy.2.le.trans (hR.1 t ht).2.2.1).trans hr₁.2
    have hp : y ^ (4 + 2 * ρ) = y ^ (3 + 2 * ρ) * y := by
      rw [← Real.rpow_add_one' hy.1.le (by linarith)]
      congr 1
      ring
    have hpow := Real.rpow_le_rpow hy.1.le hyr (show 0 ≤ 3 + 2 * ρ by linarith)
    dsimp only [A,B]
    rw [hp,mul_assoc]
    exact mul_le_mul_of_nonneg_right hpow (mul_nonneg hy.1.le (sq_nonneg _))
  simpa only [A,B,rs,intervalIntegral.integral_const_mul] using hh

end CriticalCollapse.Mgi284
