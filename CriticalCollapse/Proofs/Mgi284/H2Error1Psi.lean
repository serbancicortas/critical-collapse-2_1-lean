module

public import CriticalCollapse.Proofs.Mgi284.H2PsiMultiplier
public import CriticalCollapse.Proofs.Mgi284.H2CoefficientModel

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2#coeff-kappa`, MASS-GAP L514: the derivative-of-psi
contribution to the first absolute error has the exact source constant 7. -/
theorem mgH2_error1_psi_model_of_inputs {k : ℕ} {Λ R A At : ℝ} {φd : ℝ → ℝ}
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
    (∫ s in s0..s1, ∫ y in (0 : ℝ)..rad s r₁,
      |((3 / 2 : ℝ) * X (s,y) + y * partialV U X (s,y)) * partialU U gb (s,y) *
        (2 * nullDerivative U gb w (s,y) + partialV U w (s,y))|) ≤
      7 * r (u₀,a) ^ (1 + ρ) * (W * r (u₀,a)) * E ^ 2 := by
  dsimp only
  let ρ : ℝ := 1 / 100
  let δ := 1 - Elem.dataMass Λ R φd ρ₀
  let U := bondiImage D r a
  let X := bondiX D r φ a
  let w := bondiW D r φ a
  let gb := bondiGamBar D r a
  let rad := fun s label => generatorRadius hd hDp hv hu s label
  let s0 := uB D r u₀
  let s1 := uB D r u₁
  let E := Real.sqrt (mgH2SupEnergySq U w gb s0 rad
    (mgH2TruncationFamily s0 s1 r₁ (generatorEndTime D r u₀ a)))
  let c1 := 4 * (A + At) / (δ * Real.sqrt ρ)
  let W := |Λ| / δ * (A + At) ^ 2 / Real.sqrt ρ
  let C := |Λ| * c1 / 2 * E
  let J := fun q : ℝ × ℝ => (3 / 2 : ℝ) * X q + q.2 * partialV U X q
  let M := fun q : ℝ × ℝ => 2 * |nullDerivative U gb w q| + |partialV U w q|
  let F := fun q : ℝ × ℝ => |J q * partialU U gb q * (2 * nullDerivative U gb w q + partialV U w q)|
  let H := fun q : ℝ × ℝ => q.2 ^ (2 + ρ / 2) * |J q| * M q
  let G := fun q => C * H q
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hδ : 0 < δ := (mgReg_regularRegion hΛ hd hρ₀ hm).1
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hB : 0 ≤ A + At := by linarith
  have hC : 0 ≤ C := by dsimp only [C,c1,ρ]; positivity
  have hh := Mgh2292.fullBondi_partials_continuousOn hΛ hd ha hDp hv
  have hXc := (Mgh2292.fullBondi_w_X_C1 hΛ hd ha hDp hv).2.continuousOn
  have hXrc := bondiX_partialV_continuousOn (φ := φ) hΛ hd ha hDp hv
  have hJc : ContinuousOn J U := (continuousOn_const.mul hXc).add (continuousOn_snd.mul hXrc)
  have hMc : ContinuousOn M U := (continuousOn_const.mul hh.2.2.1.abs).add hh.2.1.abs
  have hFc : ContinuousOn F U := ((hJc.mul hh.2.2.2.2.1).mul
    ((continuousOn_const.mul hh.2.2.1).add hh.2.1)).abs
  have hHc : ContinuousOn H U :=
    ((continuousOn_snd.rpow_const (fun _ _ => Or.inr (by norm_num [ρ]))).mul hJc.abs).mul hMc
  have hGc : ContinuousOn G U := continuousOn_const.mul hHc
  have hco := mgH2_coefficients_model_of_inputs hΛ hd hρ₀ hm hDp hv ha2 hu hA hAt himp hr₁ h01 h1a h1v
  have hcomp := mgH1Imp_weighted_double_mono hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
    (ρ := 0) (F := F) (G := G) (by norm_num) hFc
    (fun _ _ _ => by simp only [neg_zero,Real.rpow_zero,one_mul]) hGc
    (fun _ _ _ => by simp only [neg_zero,Real.rpow_zero,one_mul]) (fun t ht y hy => ?_)
  swap
  · have hc := (hco t ht y ⟨hy.1,hy.2.le⟩).2.2
    have hlast : |2 * nullDerivative U gb w (uB D r t,y) + partialV U w (uB D r t,y)| ≤ M (uB D r t,y) := by
      simpa only [M,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
        abs_add_le (2 * nullDerivative U gb w (uB D r t,y)) (partialV U w (uB D r t,y))
    have hm0 : 0 ≤ M (uB D r t,y) := by dsimp only [M]; positivity
    have hh := mul_le_mul hc hlast (abs_nonneg _) ((abs_nonneg _).trans hc)
    have hs := mul_le_mul_of_nonneg_left hh (abs_nonneg (J (uB D r t,y)))
    dsimp only [F,G,H,C]
    rw [abs_mul,abs_mul]
    dsimp only [U,gb,c1,δ,ρ,E,w] at hs ⊢
    convert hs using 1 <;> ring
  have hconst : (∫ s in s0..s1, ∫ y in (0 : ℝ)..rad s r₁, G (s,y)) =
      C * (∫ s in s0..s1, ∫ y in (0 : ℝ)..rad s r₁, H (s,y)) := by
    simp only [G,intervalIntegral.integral_const_mul]
  rw [hconst] at hcomp
  have hb := mul_le_mul_of_nonneg_left
    (mgH2_psi_multiplier_of_inputs hΛ hd hρ₀ hm hDp hv ha2 hu hA hAt hibulk hebulk hr₁ h01 h1a h1v) hC
  have hrs : 0 < r (u₀,a) := hr₁.1.trans_le hr₁.2
  have hp : r (u₀,a) ^ (2 + ρ) = r (u₀,a) ^ (1 + ρ) * r (u₀,a) := by
    rw [← Real.rpow_add_one' hrs.le (by norm_num [ρ])]; congr 1; ring
  have hWlarge : W ≤ |Λ| / δ * (A + At + 1) ^ 2 / Real.sqrt ρ := by
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hB]) (div_nonneg (abs_nonneg Λ) hδ.le)
  have hscale := mul_le_mul_of_nonneg_right hWlarge
    (show 0 ≤ 7 * r (u₀,a) ^ (1 + ρ) * r (u₀,a) * E ^ 2 by positivity)
  refine hcomp.trans (hb.trans ?_)
  convert hscale using 1
  · change C * ((7 / 2 : ℝ) * (A + At) * r (u₀,a) ^ (2 + ρ) * E) =
      W * (7 * r (u₀,a) ^ (1 + ρ) * r (u₀,a) * E ^ 2)
    rw [hp]; dsimp only [C,c1,W]; ring
  · dsimp only [ρ,δ,E,U,w,gb,s0,s1,rad]; ring

end CriticalCollapse.Mgi284
