module

public import CriticalCollapse.Proofs.Mgi284.H2Bulk
public import CriticalCollapse.Proofs.Mgi284.H2FluxBulk
public import CriticalCollapse.Proofs.Mgi284.WeightedCalculus

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2#coeff-kappa`, MASS-GAP L510: integral of the absolute
third source error is at most √2(|Λ|/δ)r*²E², by the exact weighted Young inequality. -/
theorem mgH2_error3_model {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a)))
    {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
    (h1v : u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩) :
    let U := bondiImage D r a
    let w := bondiW D r φ a
    let gb := bondiGamBar D r a
    let s0 := uB D r u₀
    let s1 := uB D r u₁
    let rad := fun s label => generatorRadius hd hDp hv hu s label
    let K := mgH2TruncationFamily s0 s1 r₁ (generatorEndTime D r u₀ a)
    let E2 := mgH2SupEnergySq U w gb s0 rad K
    (∫ s in s0..s1, ∫ y in (0 : ℝ)..rad s r₁,
      |(gb (s,y) - 1) * nullDerivative U gb w (s,y) * partialV U w (s,y)|) ≤
      Real.sqrt 2 * (|Λ| / (1 - Elem.dataMass Λ R φd ρ₀)) * r (u₀,a) ^ 2 * E2 := by
  dsimp only
  let U := bondiImage D r a
  let w := bondiW D r φ a
  let gb := bondiGamBar D r a
  let rs := r (u₀,a)
  let δ := 1 - Elem.dataMass Λ R φd ρ₀
  let C := |Λ| / δ * rs
  let N := fun q : ℝ × ℝ => q.2 * nullDerivative U gb w q ^ 2
  let V := fun q : ℝ × ℝ => q.2 * partialV U w q ^ 2
  let F := fun q : ℝ × ℝ => |(gb q - 1) * nullDerivative U gb w q * partialV U w q|
  let G := fun q : ℝ × ℝ => C * (Real.sqrt 2 / 2 * N q + Real.sqrt 2 / 4 * V q)
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hδ : 0 < δ := (mgReg_regularRegion hΛ hd hρ₀ hm).1
  have hrs : 0 < rs := hr₁.1.trans_le hr₁.2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hh := Mgh2292.fullBondi_partials_continuousOn hΛ hd ha hDp hv
  have hwr := hh.2.1
  have hnw := hh.2.2.1
  have hgb := (Mgh2292.fullBondi_gb_C2 hΛ hd ha hDp hv).continuousOn
  have hNc : ContinuousOn N U := continuousOn_snd.mul (hnw.pow 2)
  have hVc : ContinuousOn V U := continuousOn_snd.mul (hwr.pow 2)
  have hFc : ContinuousOn F U := (((hgb.sub continuousOn_const).mul hnw).mul hwr).abs
  have hGc : ContinuousOn G U := continuousOn_const.mul
    ((continuousOn_const.mul hNc).add (continuousOn_const.mul hVc))
  have hR := generatorRadius_slice_facts hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hcomp := mgH1Imp_weighted_double_mono hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
    (ρ := 0) (F := F) (G := G) (by norm_num) hFc
    (fun _ _ _ => by simp only [neg_zero,Real.rpow_zero,one_mul]) hGc
    (fun _ _ _ => by simp only [neg_zero,Real.rpow_zero,one_mul]) (fun t ht y hy => ?_)
  swap
  · have htI : t ∈ Ico u₀ a := ⟨ht.1,ht.2.trans_lt h1a⟩
    obtain ⟨v,hvI,hp,he⟩ := section_mem hΛ hd hDp hv hu htI
      ⟨hy.1.le,hy.2.le.trans (hR.1 t ht).2.2.2⟩
    have hg := mgGeom_noC3 hΛ hρ₀ hm hd ha hDp hv (t,v) hp (hvI.2.trans ha2)
    rw [he] at hg
    have hgb0 : 0 ≤ gb (uB D r t,y) - 1 := by linarith only [hg.2.1.1]
    have hgbb : gb (uB D r t,y) - 1 ≤ (|Λ| / δ) * y ^ 2 := by
      have hh : gb (uB D r t,y) ≤ 1 + (|Λ| / δ) * y ^ 2 := by
        convert hg.2.1.2 using 1; dsimp only [δ]; ring
      linarith only [hh]
    have hyr : y ≤ rs := (hy.2.le.trans (hR.1 t ht).2.2.1).trans hr₁.2
    let n := nullDerivative U gb w (uB D r t,y)
    let v := partialV U w (uB D r t,y)
    have hyoung : |n| * |v| ≤ Real.sqrt 2 / 2 * n ^ 2 + Real.sqrt 2 / 4 * v ^ 2 := by
      have hsq := sq_nonneg (Real.sqrt 2 * |n| - |v|)
      rw [sub_sq,mul_pow,hs2,sq_abs,sq_abs] at hsq
      have hh := mul_nonneg hs0.le hsq
      have he : Real.sqrt 2 * (2 * n ^ 2 - 2 * (Real.sqrt 2 * |n|) * |v| + v ^ 2) =
          2 * Real.sqrt 2 * n ^ 2 - 4 * |n| * |v| + Real.sqrt 2 * v ^ 2 := by
        ring_nf
        rw [hs2]
        ring
      rw [he] at hh
      nlinarith only [hh]
    have hgbb' : gb (uB D r t,y) - 1 ≤ C * y := by
      have hh := mul_le_mul_of_nonneg_left hyr (show 0 ≤ (|Λ| / δ) * y from mul_nonneg (div_nonneg (abs_nonneg Λ) hδ.le) hy.1.le)
      dsimp only [C]
      nlinarith only [hgbb,hh]
    dsimp only [F,G,N,V]
    rw [abs_mul,abs_mul,abs_of_nonneg hgb0]
    have h1 := mul_le_mul_of_nonneg_right hgbb' (mul_nonneg (abs_nonneg n) (abs_nonneg v))
    have h2 := mul_le_mul_of_nonneg_left hyoung (mul_nonneg hC hy.1.le)
    dsimp only [n,v] at h1 h2
    nlinarith only [h1,h2]
  have hlin := mgH1Imp_weighted_bulk_linear hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
    (ρ := 0) (by norm_num) hNc hVc (Real.sqrt 2 / 2) (Real.sqrt 2 / 4)
  simp only [neg_zero,Real.rpow_zero,one_mul] at hlin
  have hconst : (∫ s in (uB D r u₀)..(uB D r u₁),
      ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, G (s,y)) =
      C * (Real.sqrt 2 / 2 * (∫ s in (uB D r u₀)..(uB D r u₁),
        ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, N (s,y)) +
      Real.sqrt 2 / 4 * (∫ s in (uB D r u₀)..(uB D r u₁),
        ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, V (s,y))) := by
    simp only [G,intervalIntegral.integral_const_mul]
    rw [hlin]
  rw [hconst] at hcomp
  have hN := mgH2_bulk_nw_model hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v
  have hV := mgH2_bulk_wr_model hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v
  have hn := mul_le_mul_of_nonneg_left hN (show 0 ≤ Real.sqrt 2 / 2 by positivity)
  have hv := mul_le_mul_of_nonneg_left hV (show 0 ≤ Real.sqrt 2 / 4 by positivity)
  have hh := mul_le_mul_of_nonneg_left (add_le_add hn hv) hC
  refine hcomp.trans ?_
  convert hh using 1; dsimp only [C,rs,δ]; ring

end CriticalCollapse.Mgi284
