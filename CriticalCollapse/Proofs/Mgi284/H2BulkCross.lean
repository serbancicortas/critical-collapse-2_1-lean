module

public import CriticalCollapse.Proofs.Mgi284.WeightedCalculus

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2#coeff-kappa`, MASS-GAP L511: weighted bulk Cauchy–Schwarz
for the e₄ multiplier, including the centre. -/
theorem mgH2_bulk_cross_squared {k : ℕ} {Λ R ρ : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a)))
    {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
    (h1v : u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩) (hρ : 0 ≤ ρ)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (bondiImage D r a)) :
    (∫ s in (uB D r u₀)..(uB D r u₁),
      ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, y ^ (1 + ρ) * |f (s,y)|) ^ 2 ≤
      (∫ s in (uB D r u₀)..(uB D r u₁),
        ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, y ^ (1 + 2 * ρ)) *
      (∫ s in (uB D r u₀)..(uB D r u₁),
        ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, y * f (s,y) ^ 2) := by
  let U := bondiImage D r a
  let A := fun q : ℝ × ℝ => q.2 ^ (1 + 2 * ρ)
  let C := fun q : ℝ × ℝ => q.2 ^ (1 + ρ) * |f q|
  let B := fun q : ℝ × ℝ => q.2 * f q ^ 2
  let J := fun F : ℝ × ℝ → ℝ => ∫ s in (uB D r u₀)..(uB D r u₁),
    ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, F (s,y)
  have hAc : ContinuousOn A U := continuousOn_snd.rpow_const (fun _ _ => Or.inr (by linarith))
  have hCc : ContinuousOn C U := (continuousOn_snd.rpow_const (fun _ _ => Or.inr (by linarith))).mul hf.abs
  have hBc : ContinuousOn B U := continuousOn_snd.mul (hf.pow 2)
  have hpoly : ∀ l : ℝ, 0 ≤ J A * (l * l) + (-2 * J C) * l + J B := by
    intro l
    let P := fun q => l ^ 2 * A q + (-2 * l) * C q
    have hPc : ContinuousOn P U := (continuousOn_const.mul hAc).add (continuousOn_const.mul hCc)
    have hlin1 := mgH1Imp_weighted_bulk_linear hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
      (ρ := 0) (by norm_num) hAc hCc (l ^ 2) (-2 * l)
    have hlin2 := mgH1Imp_weighted_bulk_linear hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
      (ρ := 0) (by norm_num) hPc hBc 1 1
    simp only [neg_zero,Real.rpow_zero,one_mul] at hlin1 hlin2
    have ha : 0 < a := hu.1.trans_lt hu.2
    have hs01 := (uB_strictMono hd hDp hΛ ha.le).monotoneOn
      ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans h01,h1a.le⟩ h01
    have hR := generatorRadius_slice_facts hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
    have hn : 0 ≤ J (fun q => P q + B q) := by
      apply intervalIntegral.integral_nonneg hs01
      intro s hs
      obtain ⟨t,ht,rfl⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
      apply intervalIntegral.integral_nonneg (hR.1 t ht).2.1
      intro y hy
      have hp1 : y ^ (1 + ρ) = y * y ^ ρ := by
        rw [add_comm,Real.rpow_add_one' hy.1 (by linarith),mul_comm]
      have hp2 : y ^ (1 + 2 * ρ) = y * (y ^ ρ) ^ 2 := by
        have hh : (y ^ ρ) ^ 2 = y ^ (2 * ρ) := by
          rw [← Real.rpow_natCast (y ^ ρ) 2,← Real.rpow_mul hy.1]
          congr 1
          norm_num only [Nat.cast_ofNat]
          ring
        rw [hh,add_comm,Real.rpow_add_one' hy.1 (by linarith),mul_comm]
      have hh := mul_nonneg hy.1 (sq_nonneg (l * y ^ ρ - |f (uB D r t,y)|))
      dsimp only [P,A,B,C]
      rw [hp1,hp2]
      rw [sub_sq,sq_abs] at hh
      convert hh using 1; ring
    change J (fun q => P q + B q) = J P + J B at hlin2
    change J P = l ^ 2 * J A + (-2 * l) * J C at hlin1
    rw [hlin2,hlin1] at hn
    nlinarith only [hn]
  have hd := discrim_le_zero hpoly
  unfold discrim at hd
  change J C ^ 2 ≤ J A * J B
  nlinarith only [hd]

end CriticalCollapse.Mgi284
