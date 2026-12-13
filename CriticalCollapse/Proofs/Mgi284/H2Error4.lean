module

public import CriticalCollapse.Proofs.Mgi284.H2Multiplier
public import CriticalCollapse.Proofs.Mgi284.H2CoefficientModel

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2#coeff-kappa`, MASS-GAP L511: fourth absolute error
with exact constant 21, conditional only on the verbatim pointwise IMP predecessor. -/
theorem mgH2_error4_model_of_inputs {k : ℕ} {Λ R A At : ℝ} {φd : ℝ → ℝ}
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
    let X := bondiX D r φ a
    let rad := fun s label => generatorRadius hd hDp hv hu s label
    let s0 := uB D r u₀
    let s1 := uB D r u₁
    let K := mgH2TruncationFamily s0 s1 r₁ (generatorEndTime D r u₀ a)
    let E := Real.sqrt (mgH2SupEnergySq U w gb s0 rad K)
    let W := |Λ| / δ * (A + At + 1) ^ 2 / Real.sqrt ρ
    (∫ s in s0..s1, ∫ y in (0 : ℝ)..rad s r₁,
      |X (s,y) * (partialU U gb (s,y) + y * partialU U (partialV U gb) (s,y)) *
        (2 * nullDerivative U gb w (s,y) + partialV U w (s,y))|) ≤
      21 * r (u₀,a) ^ (1 + ρ) * (W * r (u₀,a)) * E ^ 2 := by
  dsimp only
  let ρ : ℝ := 1 / 100
  let δ := 1 - Elem.dataMass Λ R φd ρ₀
  let U := bondiImage D r a
  let w := bondiW D r φ a
  let X := bondiX D r φ a
  let gb := bondiGamBar D r a
  let rad := fun s label => generatorRadius hd hDp hv hu s label
  let s0 := uB D r u₀
  let s1 := uB D r u₁
  let E := Real.sqrt (mgH2SupEnergySq U w gb s0 rad
    (mgH2TruncationFamily s0 s1 r₁ (generatorEndTime D r u₀ a)))
  let W := |Λ| / δ * (A + At) ^ 2 / Real.sqrt ρ
  let c1 := 4 * (A + At) / (δ * Real.sqrt ρ)
  let M := fun q : ℝ × ℝ => 2 * |nullDerivative U gb w q| + |partialV U w q|
  let F := fun q : ℝ × ℝ => |X q * (partialU U gb q + q.2 * partialU U (partialV U gb) q) *
    (2 * nullDerivative U gb w q + partialV U w q)|
  let G := fun q : ℝ × ℝ => (6 * W * E) * (q.2 ^ (1 + ρ) * M q)
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hδ : 0 < δ := (mgReg_regularRegion hΛ hd hρ₀ hm).1
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hB : 0 ≤ A + At := by linarith
  have hW : 0 ≤ W := by dsimp only [W,ρ]; positivity
  have hρ : 0 ≤ ρ := by norm_num [ρ]
  have hh := Mgh2292.fullBondi_partials_continuousOn hΛ hd ha hDp hv
  have hX := (Mgh2292.fullBondi_w_X_C1 hΛ hd ha hDp hv).2.continuousOn
  have hwr := hh.2.1
  have hnw := hh.2.2.1
  have hgu := hh.2.2.2.2.1
  have hgur := hh.2.2.2.2.2.2.1
  have hFc : ContinuousOn F U := ((hX.mul (hgu.add (continuousOn_snd.mul hgur))).mul
    ((continuousOn_const.mul hnw).add hwr)).abs
  have hGc : ContinuousOn G U := continuousOn_const.mul
    ((continuousOn_snd.rpow_const (fun _ _ => Or.inr (by linarith))).mul
      ((continuousOn_const.mul hnw.abs).add hwr.abs))
  have hco := mgH2_coefficients_model_of_inputs hΛ hd hρ₀ hm hDp hv ha2 hu hA hAt himp hr₁ h01 h1a h1v
  have hR := generatorRadius_slice_facts hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
  have hcomp := mgH1Imp_weighted_double_mono hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
    (ρ := 0) (F := F) (G := G) (by norm_num) hFc
    (fun _ _ _ => by simp only [neg_zero,Real.rpow_zero,one_mul]) hGc
    (fun _ _ _ => by simp only [neg_zero,Real.rpow_zero,one_mul]) (fun t ht y hy => ?_)
  swap
  · have hy0 : 0 ≤ y := hy.1.le
    have htI : t ∈ Ico u₀ a := ⟨ht.1,ht.2.trans_lt h1a⟩
    obtain ⟨v,_,hp,he⟩ := section_mem hΛ hd hDp hv hu htI
      ⟨hy.1.le,hy.2.le.trans (hR.1 t ht).2.2.2⟩
    have hp' := mem_deltaP_iff.mp hp
    have hdom : (uB D r t,y) ∈ bondiDomain D r u₀ a :=
      ⟨(t,v),⟨ht.1,hp'.2.1,hp'.2.2.1,htI.2⟩,he⟩
    have hXp : |X (uB D r t,y)| ≤ (A + At) * y ^ (-1 + ρ / 2) := by
      have hx := (himp _ hdom).1.trans (himp _ hdom).2
      change |y ^ (1 - ρ / 2) * X (uB D r t,y)| ≤ A + At at hx
      rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos hy.1 _)] at hx
      have hp : y ^ (-1 + ρ / 2) * y ^ (1 - ρ / 2) = 1 := by
        rw [← Real.rpow_add hy.1]; norm_num
      have hh := mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hy.1.le (-1 + ρ / 2))
      rw [← mul_assoc,hp,one_mul] at hh
      nlinarith only [hh]
    have hc := hco t ht y ⟨hy.1,hy.2.le⟩
    have hsum : |partialU U gb (uB D r t,y) + y * partialU U (partialV U gb) (uB D r t,y)| ≤
        (3 / 2 : ℝ) * |Λ| * c1 * y ^ (2 + ρ / 2) * E := by
      have hyy : y * y ^ (1 + ρ / 2) = y ^ (2 + ρ / 2) := by
        calc y * y ^ (1 + ρ / 2) = y ^ (1 : ℝ) * y ^ (1 + ρ / 2) := by rw [Real.rpow_one]
             _ = y ^ ((1 : ℝ) + (1 + ρ / 2)) := (Real.rpow_add hy.1 _ _).symm
             _ = _ := by congr 1; ring
      have hga : |y * partialU U (partialV U gb) (uB D r t,y)| ≤
          y * (|Λ| * c1 * y ^ (1 + ρ / 2) * E) := by
        rw [abs_mul,abs_of_pos hy.1]
        exact mul_le_mul_of_nonneg_left hc.2.1 hy.1.le
      have hi := (abs_add_le (partialU U gb (uB D r t,y))
        (y * partialU U (partialV U gb) (uB D r t,y))).trans (add_le_add hc.2.2 hga)
      have hscale : y * (|Λ| * c1 * y ^ (1 + ρ / 2) * E) = |Λ| * c1 * y ^ (2 + ρ / 2) * E := by
        rw [← hyy]; ring
      rw [hscale] at hi
      convert hi using 1; ring
    have hfirst := mul_le_mul hXp hsum (abs_nonneg _) (by positivity)
    have hp : y ^ (-1 + ρ / 2) * y ^ (2 + ρ / 2) = y ^ (1 + ρ) := by
      rw [← Real.rpow_add hy.1]; congr 1; ring
    have heq : (A + At) * y ^ (-1 + ρ / 2) * ((3 / 2 : ℝ) * |Λ| * c1 * y ^ (2 + ρ / 2) * E) =
        6 * W * y ^ (1 + ρ) * E := by
      rw [← hp]
      dsimp only [c1,W]
      ring
    rw [heq] at hfirst
    have hlast : |2 * nullDerivative U gb w (uB D r t,y) + partialV U w (uB D r t,y)| ≤ M (uB D r t,y) := by
      simpa only [M,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
        abs_add_le (2 * nullDerivative U gb w (uB D r t,y)) (partialV U w (uB D r t,y))
    have hm0 : 0 ≤ M (uB D r t,y) := by dsimp only [M]; positivity
    dsimp only [F,G]
    rw [abs_mul,abs_mul]
    have hh := mul_le_mul hfirst hlast (abs_nonneg _) (by positivity)
    nlinarith only [hh]
  have hconst : (∫ s in s0..s1, ∫ y in (0 : ℝ)..rad s r₁, G (s,y)) =
      (6 * W * E) * (∫ s in s0..s1, ∫ y in (0 : ℝ)..rad s r₁, y ^ (1 + ρ) * M (s,y)) := by
    simp only [G,intervalIntegral.integral_const_mul]
  rw [hconst] at hcomp
  have hb := mul_le_mul_of_nonneg_left
    (mgH2_bulk_multiplier_model hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v hρ)
    (show 0 ≤ 6 * W * E by positivity)
  have hrs : 0 < r (u₀,a) := hr₁.1.trans_le hr₁.2
  have hp : r (u₀,a) ^ (2 + ρ) = r (u₀,a) ^ (1 + ρ) * r (u₀,a) := by
    rw [← Real.rpow_add_one' hrs.le (by linarith)]; congr 1; ring
  have hWlarge : W ≤ |Λ| / δ * (A + At + 1) ^ 2 / Real.sqrt ρ := by
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hB]) (div_nonneg (abs_nonneg Λ) hδ.le)
  have hscale := mul_le_mul_of_nonneg_right hWlarge
    (show 0 ≤ 21 * r (u₀,a) ^ (1 + ρ) * r (u₀,a) * E ^ 2 by positivity)
  refine hcomp.trans (hb.trans ?_)
  convert hscale using 1
  · change 6 * W * E * ((7 / 2 : ℝ) * r (u₀,a) ^ (2 + ρ) * E) =
      W * (21 * r (u₀,a) ^ (1 + ρ) * r (u₀,a) * E ^ 2)
    rw [hp]
    ring
  · dsimp only [ρ,δ,E,U,w,gb,s0,s1,rad]
    ring

end CriticalCollapse.Mgi284
