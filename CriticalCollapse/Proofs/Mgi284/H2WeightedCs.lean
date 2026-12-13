module

public import CriticalCollapse.Proofs.Mgi284.WeightedCalculus

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2#coeff-kappa`, MASS-GAP L512–514: weighted bulk
Cauchy–Schwarz with the source r^-ρ measure, including centre arrival. -/
theorem mgH2_weighted_bulk_cs {k : ℕ} {Λ R ρ : ℝ} {φd : ℝ → ℝ}
  {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
  (hΛ : Λ < 0) (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
  (hd : IsDevelopment k Λ R φd D Ω r φ)
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
  {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a)))
  {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
  (h1v : u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩)

    (hρ : ρ < 1) {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (bondiImage D r a)) (hg : ContinuousOn g (bondiImage D r a)) :
    (∫ s in (uB D r u₀)..(uB D r u₁),
      ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, y ^ (-ρ) * (f (s,y) * g (s,y))) ^ 2 ≤
    (∫ s in (uB D r u₀)..(uB D r u₁),
      ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, y ^ (-ρ) * f (s,y) ^ 2) *
    (∫ s in (uB D r u₀)..(uB D r u₁),
      ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, y ^ (-ρ) * g (s,y) ^ 2) := by
  let U := bondiImage D r a
  let J := fun F : ℝ × ℝ → ℝ => ∫ s in (uB D r u₀)..(uB D r u₁),
    ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, y ^ (-ρ) * F (s,y)
  let A := fun q => f q ^ 2
  let C := fun q => f q * g q
  let B := fun q => g q ^ 2
  have hAc : ContinuousOn A U := hf.pow 2
  have hCc : ContinuousOn C U := hf.mul hg
  have hBc : ContinuousOn B U := hg.pow 2
  have hpoly : ∀ l : ℝ, 0 ≤ J A * (l * l) + (-2 * J C) * l + J B := by
    intro l
    let P := fun q => l ^ 2 * A q + (-2 * l) * C q
    have hPc : ContinuousOn P U := (continuousOn_const.mul hAc).add (continuousOn_const.mul hCc)
    have hlin1 := mgH1Imp_weighted_bulk_linear hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
      hρ hAc hCc (l ^ 2) (-2 * l)
    have hlin2 := mgH1Imp_weighted_bulk_linear hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
      hρ hPc hBc 1 1
    simp only [one_mul] at hlin2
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
      have hh := mul_nonneg (Real.rpow_nonneg hy.1 (-ρ)) (sq_nonneg (l * f (uB D r t,y) - g (uB D r t,y)))
      dsimp only [P,A,B,C]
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
