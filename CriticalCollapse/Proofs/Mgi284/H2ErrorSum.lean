module

public import CriticalCollapse.Proofs.Mgi284.H2Error1
public import CriticalCollapse.Proofs.Mgi284.H2Error2
public import CriticalCollapse.Proofs.Mgi284.H2Error3
public import CriticalCollapse.Proofs.Mgi284.H2Error4
public import CriticalCollapse.Proofs.Mgi284.H2Absolute
public import CriticalCollapse.Proofs.Mgi284.H2KappaAlgebra

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2#coeff-kappa`, MASS-GAP L509–516: the four actual
integrated errors satisfy the complete source kappa sum and smallness bound. -/
theorem mgH2_error_sum_of_inputs {k : ℕ} {Λ R A At : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) (hA : 0 < A) (hAt : 0 < At)
    (himp : ∀ q ∈ bondiDomain D r u₀ a,
      |q.2 ^ (1 - (1 / 100 : ℝ) / 2) * bondiX D r φ a q| ≤ (A + At) / 30 ∧
        (A + At) / 30 ≤ A + At)
    (hibulk : IntegrableOn (fun q : ℝ × ℝ => q.2 ^ (-(1 / 100 : ℝ)) *
      (partialV (bondiImage D r a) (bondiPsi D r φ a) q ^ 2 / q.2 +
        bondiPsi D r φ a q ^ 2 / q.2 ^ 3)) (bondiDomain D r u₀ a) volume)
    (hebulk : sSup ((fun t => ∫ y in (0 : ℝ)..r (t,a), y ^ (-(1 / 100 : ℝ)) *
      partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r t,y) ^ 2) '' Ico u₀ a) +
      (∫ q in bondiDomain D r u₀ a, q.2 ^ (-(1 / 100 : ℝ)) *
        (partialV (bondiImage D r a) (bondiPsi D r φ a) q ^ 2 / q.2 +
          bondiPsi D r φ a q ^ 2 / q.2 ^ 3)) ≤ (A ^ 2 + At ^ 2) / 50)
    (hS1 : r (u₀,a) ≤ (1 - Elem.dataMass Λ R φd ρ₀) ^ 3 / (2000 * (1 + |Λ|)))
    (hS2 : (|Λ| / (1 - Elem.dataMass Λ R φd ρ₀) * (A + At + 1) ^ 2 /
      Real.sqrt (1 / 100 : ℝ)) * r (u₀,a) ≤ 1 / 2000)
    {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a)))
    {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
    (h1v : u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩) :
    let ρ : ℝ := 1 / 100
    let δ := 1 - Elem.dataMass Λ R φd ρ₀
    let U := bondiImage D r a
    let X := bondiX D r φ a
    let w := bondiW D r φ a
    let gb := bondiGamBar D r a
    let s0 := uB D r u₀
    let s1 := uB D r u₁
    let rad := fun s label => generatorRadius hd hDp hv hu s label
    let E := Real.sqrt (mgH2SupEnergySq U w gb s0 rad
      (mgH2TruncationFamily s0 s1 r₁ (generatorEndTime D r u₀ a)))
    let W := |Λ| / δ * (A + At + 1) ^ 2 / Real.sqrt ρ
    let nw := nullDerivative U gb w
    let e1 := fun q : ℝ × ℝ => q.2 * partialU U gb q * partialV U X q * (2 * nw q + partialV U w q)
    let e2 := fun q : ℝ × ℝ => (1 / 2 : ℝ) * q.2 * partialV U gb q * partialV U w q ^ 2
    let e3 := fun q : ℝ × ℝ => (gb q - 1) * nw q * partialV U w q
    let e4 := fun q : ℝ × ℝ => X q * (partialU U gb q + q.2 * partialU U (partialV U gb) q) * (2 * nw q + partialV U w q)
    let I := fun f : ℝ × ℝ → ℝ => ∫ s in s0..s1, ∫ y in (0 : ℝ)..rad s r₁, f (s,y)
    |I e1| + |I e2| + |I e3| + |I e4| ≤ 42 * W * r (u₀,a) ^ 2 * E ^ 2 ∧
      42 * W * r (u₀,a) ^ 2 * E ^ 2 ≤ (21 / 1000000 : ℝ) * E ^ 2 := by
  dsimp only
  let ρ : ℝ := 1 / 100
  let δ := 1 - Elem.dataMass Λ R φd ρ₀
  let U := bondiImage D r a
  let X := bondiX D r φ a
  let w := bondiW D r φ a
  let gb := bondiGamBar D r a
  let rs := r (u₀,a)
  let E2 := mgH2SupEnergySq U w gb (uB D r u₀)
    (fun s label => generatorRadius hd hDp hv hu s label)
    (mgH2TruncationFamily (uB D r u₀) (uB D r u₁) r₁ (generatorEndTime D r u₀ a))
  let E := Real.sqrt E2
  let W := |Λ| / δ * (A + At + 1) ^ 2 / Real.sqrt ρ
  let nw := nullDerivative U gb w
  let e1 := fun q : ℝ × ℝ => q.2 * partialU U gb q * partialV U X q * (2 * nw q + partialV U w q)
  let e2 := fun q : ℝ × ℝ => (1 / 2 : ℝ) * q.2 * partialV U gb q * partialV U w q ^ 2
  let e3 := fun q : ℝ × ℝ => (gb q - 1) * nw q * partialV U w q
  let e4 := fun q : ℝ × ℝ => X q * (partialU U gb q + q.2 * partialU U (partialV U gb) q) * (2 * nw q + partialV U w q)
  let I := fun f : ℝ × ℝ → ℝ => ∫ s in (uB D r u₀)..(uB D r u₁),
    ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, f (s,y)
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hreg := mgReg_regularRegion hΛ hd hρ₀ hm
  have hδ : 0 < δ := hreg.1
  have hrs : 0 < rs := hr₁.1.trans_le hr₁.2
  have hrs1 := (Ms237.shrink1_numerics hδ hreg.2.1 hrs.le hS1).1
  have hW : 0 ≤ W := by dsimp only [W,ρ]; positivity
  have hB : 0 ≤ A + At := by linarith
  have hKW : |Λ| / δ ≤ W := by
    apply (le_div_iff₀ (by norm_num [ρ] : 0 < Real.sqrt ρ)).mpr
    have hs : Real.sqrt ρ ≤ 1 := by norm_num [ρ]
    have hK : 0 ≤ |Λ| / δ := div_nonneg (abs_nonneg Λ) hδ.le
    have h1 := mul_le_mul_of_nonneg_left hs hK
    have h2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (A + At + 1) ^ 2 by nlinarith only [hB]) hK
    exact h1.trans (by simpa only [mul_one] using h2)
  have hEn := (mgH2_slice_le_supEnergy_model hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v).1
  have hEsq : E ^ 2 = E2 := Real.sq_sqrt hEn
  have hh := Mgh2292.fullBondi_partials_continuousOn hΛ hd ha hDp hv
  have hXc := (Mgh2292.fullBondi_w_X_C1 hΛ hd ha hDp hv).2.continuousOn
  have hXrc := bondiX_partialV_continuousOn (φ := φ) hΛ hd ha hDp hv
  have hTc : ContinuousOn (fun q => 2 * nw q + partialV U w q) U :=
    (continuousOn_const.mul hh.2.2.1).add hh.2.1
  have hc1 : ContinuousOn e1 U := ((continuousOn_snd.mul hh.2.2.2.2.1).mul hXrc).mul hTc
  have hc2 : ContinuousOn e2 U := ((continuousOn_const.mul continuousOn_snd).mul hh.2.2.2.2.2.1).mul (hh.2.1.pow 2)
  have hc3 : ContinuousOn e3 U := (((Mgh2292.fullBondi_gb_C2 hΛ hd ha hDp hv).continuousOn.sub
    continuousOn_const).mul hh.2.2.1).mul hh.2.1
  have hc4 : ContinuousOn e4 U := (hXc.mul (hh.2.2.2.2.1.add
    (continuousOn_snd.mul hh.2.2.2.2.2.2.1))).mul hTc
  have abs1 := mgH2_iterated_abs hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v hc1
  have abs2 := mgH2_iterated_abs hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v hc2
  have abs3 := mgH2_iterated_abs hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v hc3
  have abs4 := mgH2_iterated_abs hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v hc4
  have hb1 := mgH2_error1_model_of_inputs hΛ hd hρ₀ hm hDp hv ha2 hu hA hAt himp hibulk hebulk hr₁ h01 h1a h1v
  have hb2 := mgH2_error2_model hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v
  have hb3 := mgH2_error3_model hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v
  have hb4 := mgH2_error4_model_of_inputs hΛ hd hρ₀ hm hDp hv ha2 hu hA hAt himp hr₁ h01 h1a h1v
  have hs2 := mul_le_mul_of_nonneg_right hKW (show 0 ≤ 2 * rs ^ 2 * E2 by positivity)
  have hs3 := mul_le_mul_of_nonneg_right hKW (show 0 ≤ Real.sqrt 2 * rs ^ 2 * E2 by positivity)
  have he2 : |I e2| ≤ 2 * rs * (W * rs) * E ^ 2 := by
    have hh := abs2.trans hb2
    change |I e2| ≤ 2 * (|Λ| / δ) * rs ^ 2 * E2 at hh
    rw [← hEsq] at hh hs2
    refine hh.trans ?_
    convert hs2 using 1 <;> ring
  have he3 : |I e3| ≤ Real.sqrt 2 * rs * (W * rs) * E ^ 2 := by
    have hh := abs3.trans hb3
    change |I e3| ≤ Real.sqrt 2 * (|Λ| / δ) * rs ^ 2 * E2 at hh
    rw [← hEsq] at hh hs3
    refine hh.trans ?_
    convert hs3 using 1 <;> ring
  exact ⟨mgH2_kappa_sum (by norm_num [ρ]) hrs.le (by linarith) hW
      (abs1.trans hb1) he2 he3 (abs4.trans hb4),
    mgH2_kappa_small hrs.le hrs1 hW hS2⟩

end CriticalCollapse.Mgi284
