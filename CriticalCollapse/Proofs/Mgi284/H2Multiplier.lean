module

public import CriticalCollapse.Proofs.Mgi284.H2CrossEnergy
public import CriticalCollapse.Proofs.Mgi284.H2FluxBulk

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2#coeff-kappa`, MASS-GAP L511: the exact 3.5r*^(2+ρ)E
weighted bulk multiplier, with both actual energy bulk bounds discharged. -/
theorem mgH2_bulk_multiplier_model {k : ℕ} {Λ R ρ : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a)))
    {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
    (h1v : u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩) (hρ : 0 ≤ ρ) :
    let U := bondiImage D r a
    let w := bondiW D r φ a
    let gb := bondiGamBar D r a
    let s0 := uB D r u₀
    let s1 := uB D r u₁
    let rad := fun s label => generatorRadius hd hDp hv hu s label
    let K := mgH2TruncationFamily s0 s1 r₁ (generatorEndTime D r u₀ a)
    let E2 := mgH2SupEnergySq U w gb s0 rad K
    let E := Real.sqrt E2
    (∫ s in s0..s1, ∫ y in (0 : ℝ)..rad s r₁,
      y ^ (1 + ρ) * (2 * |nullDerivative U gb w (s,y)| + |partialV U w (s,y)|)) ≤
      (7 / 2 : ℝ) * r (u₀,a) ^ (2 + ρ) * E := by
  dsimp only
  let U := bondiImage D r a
  let w := bondiW D r φ a
  let gb := bondiGamBar D r a
  let E2 := mgH2SupEnergySq U w gb (uB D r u₀)
    (fun s label => generatorRadius hd hDp hv hu s label)
    (mgH2TruncationFamily (uB D r u₀) (uB D r u₁) r₁ (generatorEndTime D r u₀ a))
  let E := Real.sqrt E2
  have hEn := (mgH2_slice_le_supEnergy_model hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v).1
  have hEsq : E ^ 2 = E2 := Real.sq_sqrt hEn
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hh := Mgh2292.fullBondi_partials_continuousOn hΛ hd ha hDp hv
  have hnw := hh.2.2.1
  have hwr := hh.2.1
  have hbN := mgH2_bulk_nw_model hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v
  have hbV := mgH2_bulk_wr_model hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v
  have hn := mgH2_bulk_cross_energy_of_inputs hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v hρ hnw
    (L := 1) (E := E) (by norm_num) hE (by simpa only [one_mul,hEsq] using hbN)
  have hvcross := mgH2_bulk_cross_energy_of_inputs hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v hρ hwr
    (L := 2) (E := E) (by norm_num) hE (by simpa only [hEsq] using hbV)
  simp only [Real.sqrt_one,one_mul] at hn
  let N := fun q : ℝ × ℝ => q.2 ^ (1 + ρ) * |nullDerivative U gb w q|
  let V := fun q : ℝ × ℝ => q.2 ^ (1 + ρ) * |partialV U w q|
  have hp : ContinuousOn (fun q : ℝ × ℝ => q.2 ^ (1 + ρ)) U :=
    continuousOn_snd.rpow_const (fun _ _ => Or.inr (by linarith))
  have hlin := mgH1Imp_weighted_bulk_linear hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
    (ρ := 0) (by norm_num) (hp.mul hnw.abs) (hp.mul hwr.abs) 2 1
  simp only [neg_zero,Real.rpow_zero,one_mul] at hlin
  have heq := mgH1Imp_iterated_congr hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
    (F := fun q => q.2 ^ (1 + ρ) * (2 * |nullDerivative U gb w q| + |partialV U w q|))
    (G := fun q => 2 * N q + V q) (fun q _ _ => by dsimp only [N,V]; ring)
  change (∫ s in (uB D r u₀)..(uB D r u₁),
      ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, 2 * N (s,y) + V (s,y)) =
      2 * (∫ s in (uB D r u₀)..(uB D r u₁),
        ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, N (s,y)) +
      (∫ s in (uB D r u₀)..(uB D r u₁),
        ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, V (s,y)) at hlin
  rw [heq,hlin]
  have hs : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  have hp0 : 0 ≤ r (u₀,a) ^ (2 + ρ) * E := mul_nonneg (Real.rpow_nonneg (hr₁.1.le.trans hr₁.2) _) hE
  have hv' : (∫ s in (uB D r u₀)..(uB D r u₁),
      ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, y ^ (1 + ρ) * |partialV U w (s,y)|) ≤
      (3 / 2 : ℝ) * (r (u₀,a) ^ (2 + ρ) * E) :=
    hvcross.trans (by nlinarith only [mul_le_mul_of_nonneg_right hs hp0])
  dsimp only [N,V]
  nlinarith only [hn,hv']

end CriticalCollapse.Mgi284
