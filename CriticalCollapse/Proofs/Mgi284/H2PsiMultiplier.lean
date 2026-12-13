module

public import CriticalCollapse.Proofs.Mgi284.H2PsiBulk
public import CriticalCollapse.Proofs.Mgi284.H2PsiCross
public import CriticalCollapse.Proofs.Mgi284.H2Multiplier

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2#coeff-kappa`, MASS-GAP L514: the psi part's weighted
bulk multiplier has the source constant 3.5, from inherited IMP and actual BB. -/
theorem mgH2_psi_multiplier_of_inputs {k : ℕ} {Λ R A At : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) (hA : 0 < A) (hAt : 0 < At)
    (hibulk : IntegrableOn (fun q : ℝ × ℝ => q.2 ^ (-(1 / 100 : ℝ)) *
      (partialV (bondiImage D r a) (bondiPsi D r φ a) q ^ 2 / q.2 +
        bondiPsi D r φ a q ^ 2 / q.2 ^ 3)) (bondiDomain D r u₀ a) volume)
    (hebulk : sSup ((fun t => ∫ y in (0 : ℝ)..r (t,a), y ^ (-(1 / 100 : ℝ)) *
      partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r t,y) ^ 2) '' Ico u₀ a) +
      (∫ q in bondiDomain D r u₀ a, q.2 ^ (-(1 / 100 : ℝ)) *
        (partialV (bondiImage D r a) (bondiPsi D r φ a) q ^ 2 / q.2 +
          bondiPsi D r φ a q ^ 2 / q.2 ^ 3)) ≤ (A ^ 2 + At ^ 2) / 50)
    {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a)))
    {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
    (h1v : u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩) :
    let ρ : ℝ := 1 / 100
    let U := bondiImage D r a
    let X := bondiX D r φ a
    let w := bondiW D r φ a
    let gb := bondiGamBar D r a
    let s0 := uB D r u₀
    let s1 := uB D r u₁
    let rad := fun s label => generatorRadius hd hDp hv hu s label
    let E := Real.sqrt (mgH2SupEnergySq U w gb s0 rad
      (mgH2TruncationFamily s0 s1 r₁ (generatorEndTime D r u₀ a)))
    (∫ s in s0..s1, ∫ y in (0 : ℝ)..rad s r₁,
      y ^ (2 + ρ / 2) * |(3 / 2 : ℝ) * X (s,y) + y * partialV U X (s,y)| *
        (2 * |nullDerivative U gb w (s,y)| + |partialV U w (s,y)|)) ≤
      (7 / 2 : ℝ) * (A + At) * r (u₀,a) ^ (2 + ρ) * E := by
  dsimp only
  let ρ : ℝ := 1 / 100
  let U := bondiImage D r a
  let X := bondiX D r φ a
  let w := bondiW D r φ a
  let gb := bondiGamBar D r a
  let E2 := mgH2SupEnergySq U w gb (uB D r u₀)
    (fun s label => generatorRadius hd hDp hv hu s label)
    (mgH2TruncationFamily (uB D r u₀) (uB D r u₁) r₁ (generatorEndTime D r u₀ a))
  let E := Real.sqrt E2
  let J := fun q : ℝ × ℝ => (3 / 2 : ℝ) * X q + q.2 * partialV U X q
  let H := fun q : ℝ × ℝ => q.2 ^ (2 + ρ / 2) * |J q|
  let N := fun q => H q * |nullDerivative U gb w q|
  let V := fun q => H q * |partialV U w q|
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hXc := (Mgh2292.fullBondi_w_X_C1 hΛ hd ha hDp hv).2.continuousOn
  have hXrc := bondiX_partialV_continuousOn (φ := φ) hΛ hd ha hDp hv
  have hJc : ContinuousOn J U := (continuousOn_const.mul hXc).add (continuousOn_snd.mul hXrc)
  have hHc : ContinuousOn H U :=
    (continuousOn_snd.rpow_const (fun _ _ => Or.inr (by norm_num [ρ]))).mul hJc.abs
  have hh := Mgh2292.fullBondi_partials_continuousOn hΛ hd ha hDp hv
  have hnw := hh.2.2.1
  have hwr := hh.2.1
  have hEn := (mgH2_slice_le_supEnergy_model hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v).1
  have hEsq : E ^ 2 = E2 := Real.sq_sqrt hEn
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hB : 0 ≤ A + At := by linarith
  have hρ : 0 ≤ ρ := by norm_num [ρ]
  have hρ1 : ρ < 1 := by norm_num [ρ]
  have hbulk := mgH2_psi_bulk_of_inputs hΛ hd hρ₀ hm hDp hv ha2 hu hA hAt hibulk hebulk hr₁ h01 h1a h1v
  have hbN := mgH2_bulk_nw_model hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v
  have hbV := mgH2_bulk_wr_model hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v
  have hn := mgH2_psi_cross_energy hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v hρ hρ1
    hJc hnw hB (by norm_num : (0 : ℝ) ≤ 1) hE hbulk (by simpa only [one_mul,hEsq] using hbN)
  have hv' := mgH2_psi_cross_energy hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v hρ hρ1
    hJc hwr hB (by norm_num : (0 : ℝ) ≤ 2) hE hbulk (by simpa only [hEsq] using hbV)
  simp only [Real.sqrt_one,mul_one] at hn
  have hlin := mgH1Imp_weighted_bulk_linear hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
    (ρ := 0) (by norm_num) (hHc.mul hnw.abs) (hHc.mul hwr.abs) 2 1
  simp only [neg_zero,Real.rpow_zero,one_mul] at hlin
  have heq := mgH1Imp_iterated_congr hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
    (F := fun q => H q * (2 * |nullDerivative U gb w q| + |partialV U w q|))
    (G := fun q => 2 * N q + V q) (fun _ _ _ => by dsimp only [N,V]; ring)
  change (∫ s in (uB D r u₀)..(uB D r u₁),
      ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, 2 * N (s,y) + V (s,y)) =
      2 * (∫ s in (uB D r u₀)..(uB D r u₁),
        ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, N (s,y)) +
      (∫ s in (uB D r u₀)..(uB D r u₁),
        ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, V (s,y)) at hlin
  change (∫ s in (uB D r u₀)..(uB D r u₁),
    ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁,
      H (s,y) * (2 * |nullDerivative U gb w (s,y)| + |partialV U w (s,y)|)) ≤ _
  rw [heq,hlin]
  have hs : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  have hp0 : 0 ≤ (A + At) * r (u₀,a) ^ (2 + ρ) * E :=
    mul_nonneg (mul_nonneg hB (Real.rpow_nonneg (hr₁.1.le.trans hr₁.2) _)) hE
  have hvs := mul_le_mul_of_nonneg_right hs hp0
  change (∫ s in (uB D r u₀)..(uB D r u₁),
    ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, N (s,y)) ≤ _ at hn
  change (∫ s in (uB D r u₀)..(uB D r u₁),
    ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, V (s,y)) ≤ _ at hv'
  change _ ≤ (7 / 2 : ℝ) * (A + At) * r (u₀,a) ^ (2 + ρ) * E
  have hvbound : (∫ s in (uB D r u₀)..(uB D r u₁),
      ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, V (s,y)) ≤
        (3 / 2 : ℝ) * ((A + At) * r (u₀,a) ^ (2 + ρ) * E) := by
    refine hv'.trans ?_
    (convert hvs using 1; ring)
  have hsum := add_le_add (mul_le_mul_of_nonneg_left hn (by norm_num : (0 : ℝ) ≤ 2)) hvbound
  (convert hsum using 1; ring)

end CriticalCollapse.Mgi284
