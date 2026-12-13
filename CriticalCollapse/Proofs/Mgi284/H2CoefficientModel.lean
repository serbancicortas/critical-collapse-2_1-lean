module

public import CriticalCollapse.Proofs.Mgi284.H2SliceEnergy
public import CriticalCollapse.Proofs.Mgi284.H2GammaBarBound

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2#coeff-kappa`, coefficient
clauses: the three actual model coefficients are bounded by the exact source
c₁ and the actual finite source sup-energy. The sole predecessor input is the
pointwise clause of MG-H1-IMP on the inherited cone, stated verbatim. -/
theorem mgH2_coefficients_model_of_inputs {k : ℕ} {Λ R A At : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) (hA : 0 < A) (hAt : 0 < At)
    (himp : ∀ q ∈ bondiDomain D r u₀ a,
      |q.2 ^ (1 - (1 / 100 : ℝ) / 2) * bondiX D r φ a q| ≤ (A + At) / 30 ∧
        (A + At) / 30 ≤ A + At)
    {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a)))
    {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
    (h1v : u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩) :
    let ρ : ℝ := 1 / 100
    let δ := 1 - Elem.dataMass Λ R φd ρ₀
    let U := bondiImage D r a
    let w := bondiW D r φ a
    let gb := bondiGamBar D r a
    let gam := bondiGam D Ω r a
    let rad := fun s label => generatorRadius hd hDp hv hu s label
    let s0 := uB D r u₀
    let s1 := uB D r u₁
    let K := mgH2TruncationFamily s0 s1 r₁ (generatorEndTime D r u₀ a)
    let E := Real.sqrt (mgH2SupEnergySq U w gb s0 rad K)
    let c1 := 4 * (A + At) / (δ * Real.sqrt ρ)
    ∀ t ∈ Icc u₀ u₁, ∀ b ∈ Ioc 0 (rad (uB D r t) r₁),
      |partialU U gam (uB D r t,b)| ≤ c1 * b ^ (ρ / 2) * E ∧
      |partialU U (partialV U gb) (uB D r t,b)| ≤ |Λ| * c1 * b ^ (1 + ρ / 2) * E ∧
      |partialU U gb (uB D r t,b)| ≤ |Λ| * c1 / 2 * b ^ (2 + ρ / 2) * E := by
  dsimp only
  let ρ : ℝ := 1 / 100
  let δ := 1 - Elem.dataMass Λ R φd ρ₀
  let U := bondiImage D r a
  let w := bondiW D r φ a
  let X := bondiX D r φ a
  let gb := bondiGamBar D r a
  let gam := bondiGam D Ω r a
  let rad := fun s label => generatorRadius hd hDp hv hu s label
  let s0 := uB D r u₀
  let s1 := uB D r u₁
  let K := mgH2TruncationFamily s0 s1 r₁ (generatorEndTime D r u₀ a)
  let E2 := mgH2SupEnergySq U w gb s0 rad K
  let E := Real.sqrt E2
  let c1 := 4 * (A + At) / (δ * Real.sqrt ρ)
  have hδ : 0 < δ := (mgReg_regularRegion hΛ hd hρ₀ hm).1
  have ha : 0 < a := hu.1.trans_lt hu.2
  have henergy := mgH2_slice_le_supEnergy_model hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v
  have hEsq : E ^ 2 = E2 := Real.sq_sqrt henergy.1
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hc1 : 0 ≤ c1 := by dsimp only [c1,ρ]; positivity
  have hR := generatorRadius_slice_facts hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
  have hmono := uB_strictMono hd hDp hΛ ha.le
  intro t ht b hb
  let s := uB D r t
  have hs : s ∈ Icc s0 s1 := ⟨hmono.monotoneOn ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans ht.1,(ht.2.trans_lt h1a).le⟩ ht.1,
    hmono.monotoneOn ⟨hu.1.trans ht.1,(ht.2.trans_lt h1a).le⟩ ⟨hu.1.trans h01,h1a.le⟩ ht.2⟩
  have htI : t ∈ Ico 0 a := ⟨hu.1.trans ht.1,ht.2.trans_lt h1a⟩
  have hba : b ≤ r (t,a) := hb.2.trans (hR.1 t ht).2.2.2
  have hsec : MapsTo (fun y : ℝ => (s,y)) (Icc 0 b) U := by
    intro y hy
    obtain ⟨v,_,hp,he⟩ := section_mem hΛ hd hDp hv hu ⟨ht.1,htI.2⟩ ⟨hy.1,hy.2.trans hba⟩
    exact ⟨(t,v),hp,he⟩
  have hpt : ∀ y ∈ Ioc 0 b, |X (s,y)| ≤ (A + At) * y ^ (-1 + ρ / 2) := by
    intro y hy
    obtain ⟨v,_,hp,he⟩ := section_mem hΛ hd hDp hv hu ⟨ht.1,htI.2⟩ ⟨hy.1.le,hy.2.trans hba⟩
    have hp' := mem_deltaP_iff.mp hp
    have hdom : (s,y) ∈ bondiDomain D r u₀ a :=
      ⟨(t,v),⟨ht.1,hp'.2.1,hp'.2.2.1,htI.2⟩,he⟩
    have hh := (himp (s,y) hdom).1.trans (himp (s,y) hdom).2
    change |y ^ (1 - ρ / 2) * X (s,y)| ≤ A + At at hh
    rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos hy.1 (1 - ρ / 2))] at hh
    have hp : y ^ (-1 + ρ / 2) * y ^ (1 - ρ / 2) = 1 := by
      rw [← Real.rpow_add hy.1]
      norm_num
    calc |X (s,y)| = y ^ (-1 + ρ / 2) * (y ^ (1 - ρ / 2) * |X (s,y)|) := by rw [← mul_assoc,hp,one_mul]
         _ ≤ y ^ (-1 + ρ / 2) * (A + At) := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hy.1.le _)
         _ = _ := by ring
  have hXc := (Mgh2292.fullBondi_w_X_C1 hΛ hd ha hDp hv).2.continuousOn.comp
    (continuousOn_const.prodMk continuousOn_id) hsec
  have hwrc := (Mgh2292.fullBondi_partials_continuousOn hΛ hd ha hDp hv).2.1.comp
    (continuousOn_const.prodMk continuousOn_id) hsec
  have hcoeff : ∀ c ∈ Ioc 0 b, |partialU U gam (s,c)| ≤ c1 * c ^ (ρ / 2) * E := by
    intro c hc
    have hcb : Icc 0 c ⊆ Icc 0 b := Icc_subset_Icc_right hc.2
    obtain ⟨v,hvI,hp,he⟩ := section_mem hΛ hd hDp hv hu ⟨ht.1,htI.2⟩ ⟨hc.1.le,hc.2.trans hba⟩
    have hg := mgGeom_noC3 hΛ hρ₀ hm hd ha hDp hv (t,v) hp (hvI.2.trans ha2)
    rw [he] at hg
    have hEn : (∫ y in (0 : ℝ)..c, y * partialV U w (s,y) ^ 2) ≤ E ^ 2 := by
      rw [hEsq]
      exact henergy.2 s hs c ⟨hc.1.le,hc.2.trans hb.2⟩
    rw [mgH2_gamma_time_primitive hΛ hd ha hDp hv htI ⟨hc.1,hc.2.trans hba⟩]
    exact mgH2_coefficient_radial hc.1 (by norm_num [ρ]) (by linarith) hE hδ
      (le_trans (by norm_num) hg.2.2.1.1) hg.2.2.1.2 (hXc.mono hcb) (hwrc.mono hcb)
      (fun y hy => hpt y ⟨hy.1,hy.2.trans hc.2⟩) hEn
  refine ⟨hcoeff b ⟨hb.1,le_rfl⟩,?_,?_⟩
  · rw [(mgH2_gammaBar_mixed hΛ hd ha hDp hv _ (hsec ⟨hb.1.le,le_rfl⟩)).1,
      abs_mul,abs_mul,abs_abs,abs_of_pos hb.1]
    have hh := mul_le_mul_of_nonneg_left (hcoeff b ⟨hb.1,le_rfl⟩) (mul_nonneg (abs_nonneg Λ) hb.1.le)
    have hp : b ^ (1 + ρ / 2) = b * b ^ (ρ / 2) := by rw [Real.rpow_add hb.1,Real.rpow_one]
    rw [hp]
    convert hh using 1; ring
  · have hU := Mgh2292.bondiImage_uniqueDiffOn_full hΛ hd ha hDp hv
    have hgc := (DoubleNull.contDiffOn_partialU (n := 1) (mgH2_full_gamma_C2 hΛ hd ha hDp hv) hU).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) hsec
    rw [mgH2_gammaBar_time_primitive hΛ hd ha hDp hv htI ⟨hb.1,hba⟩]
    exact mgH2_gammaBar_radial_bound hb.1 (by norm_num [ρ]) (abs_nonneg Λ) hc1 hE hgc hcoeff

end CriticalCollapse.Mgi284
