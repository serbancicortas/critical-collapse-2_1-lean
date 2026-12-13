module

public import CriticalCollapse.Proofs.Mgi284.H2Bulk
public import CriticalCollapse.Proofs.Mgi284.WeightedCalculus

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2#coeff-kappa`, MASS-GAP L509: integral of the absolute
second source error is at most 2(|Λ|/δ)r*²E², before replacing |Λ|/δ by W. -/
theorem mgH2_error2_model {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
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
      |(1 / 2 : ℝ) * y * partialV U gb (s,y) * partialV U w (s,y) ^ 2|) ≤
      2 * (|Λ| / (1 - Elem.dataMass Λ R φd ρ₀)) * r (u₀,a) ^ 2 * E2 := by
  dsimp only
  let U := bondiImage D r a
  let w := bondiW D r φ a
  let gb := bondiGamBar D r a
  let rs := r (u₀,a)
  let δ := 1 - Elem.dataMass Λ R φd ρ₀
  let C := |Λ| / δ * rs
  let F := fun q : ℝ × ℝ => |(1 / 2 : ℝ) * q.2 * partialV U gb q * partialV U w q ^ 2|
  let G := fun q : ℝ × ℝ => C * (q.2 * partialV U w q ^ 2)
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hδ : 0 < δ := (mgReg_regularRegion hΛ hd hρ₀ hm).1
  have hrs : 0 < rs := hr₁.1.trans_le hr₁.2
  have hh := Mgh2292.fullBondi_partials_continuousOn hΛ hd ha hDp hv
  have hgr := hh.2.2.2.2.2.1
  have hwr := hh.2.1
  have hFc : ContinuousOn F U := (((continuousOn_const.mul continuousOn_snd).mul hgr).mul (hwr.pow 2)).abs
  have hGc : ContinuousOn G U := continuousOn_const.mul (continuousOn_snd.mul (hwr.pow 2))
  have hR := generatorRadius_slice_facts hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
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
    have hgr0 : 0 ≤ partialV U gb (uB D r t,y) := hg.2.2.2.1.1
    have hgre := hg.2.2.2.1.2.1
    have hgam := hg.2.2.1.2
    have hgrb : partialV U gb (uB D r t,y) ≤ 2 * (|Λ| / δ) * y := by
      rw [hgre]
      have hc := mul_le_mul_of_nonneg_left hgam (mul_nonneg (abs_nonneg Λ) hy.1.le)
      dsimp only [δ]
      convert hc using 1; ring
    have hyr : y ≤ rs := (hy.2.le.trans (hR.1 t ht).2.2.1).trans hr₁.2
    have hy0 : 0 ≤ y := hy.1.le
    have hcoef : 0 ≤ |Λ| / δ := div_nonneg (abs_nonneg Λ) hδ.le
    dsimp only [F,G]
    rw [abs_of_nonneg (by positivity)]
    have hh := mul_le_mul_of_nonneg_left hgrb (show 0 ≤ (1 / 2 : ℝ) * y * partialV U w (uB D r t,y) ^ 2 by positivity)
    have hh2 := mul_le_mul_of_nonneg_left hyr (show 0 ≤ (|Λ| / δ) * y * partialV U w (uB D r t,y) ^ 2 by positivity)
    dsimp only [C]
    nlinarith only [hh,hh2]
  have hconst : (∫ s in (uB D r u₀)..(uB D r u₁),
      ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, G (s,y)) =
      C * (∫ s in (uB D r u₀)..(uB D r u₁),
      ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, y * partialV U w (s,y) ^ 2) := by
    simp only [G,intervalIntegral.integral_const_mul]
  rw [hconst] at hcomp
  have hb := mul_le_mul_of_nonneg_left
    (mgH2_bulk_wr_model hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v)
    (show 0 ≤ C by dsimp only [C]; positivity)
  exact hcomp.trans (by convert hb using 1; ring)

end CriticalCollapse.Mgi284
