module

public import CriticalCollapse.Proofs.Mgi284.WeightedRadial
public import CriticalCollapse.Proofs.Mgv242.QuarticBulk
public import CriticalCollapse.Proofs.Mgp282.FullBondiRegularity

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282

/-- Graph node `MG-H1-IMP#weighted-energy`:
the weighted quartic bulk on each full radial slice is controlled by MG-H1-ENERGY,
using precisely the pointwise conclusion of MG-H1 on the original cone domain. -/
theorem mgH1Imp_quarticBulk_slice {k : ℕ} {Λ R ρ A : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    {u₀ t : ℝ} (hu : u₀ ∈ Ico 0 a) (ht : t ∈ Ico u₀ a)
    (hH1 : ∀ q ∈ bondiDomain D r u₀ a, |q.2 * bondiX D r φ a q| ≤ (34 / 1000 : ℝ) * A) :
    let δ := 1 - Elem.dataMass Λ R φd ρ₀
    (∫ y in (0 : ℝ)..r (t,a), (1 + ρ) * y ^ (-ρ) *
      (|Λ| * bondiGam D Ω r a (uB D r t,y) * bondiPsi D r φ a (uB D r t,y) ^ 4 / (4 * y ^ 2))) ≤
    (1 + ρ) * (3 / 2500 : ℝ) * |Λ| * A ^ 2 * r (u₀,a) ^ (1 - ρ) / (2 * δ ^ 2) := by
  dsimp only
  have ha : 0 < a := hu.1.trans_lt hu.2
  let δ := 1 - Elem.dataMass Λ R φd ρ₀
  let rs := r (u₀,a)
  let b := r (t,a)
  let s := uB D r t
  let X := fun y => bondiX D r φ a (s,y)
  let g := fun y => bondiGam D Ω r a (s,y)
  let ps := fun y => bondiPsi D r φ a (s,y)
  let K := (1 + ρ) * (3 / 2500 : ℝ) * |Λ| * A ^ 2 * rs ^ (1 - ρ) / (2 * δ)
  have hδ : 0 < δ := (mgReg_regularRegion hΛ hd hρ₀ hm).1
  have hb0 : 0 ≤ b := slice_radius_nonneg hd hΛ hDp hv hu ⟨ht.1,ht.2.le⟩ ht.2 ⟨ht.2.le,le_rfl⟩
  have hbrs : b ≤ rs := radius_decreasing hd hΛ hDp hv hu hρ₀ hm ha2 ht ht.2.le le_rfl
  have hrs : 0 ≤ rs := hb0.trans hbrs
  have hsec : ∀ y ∈ Icc 0 b, (s,y) ∈ bondiImage D r a := by
    intro y hy
    obtain ⟨v, _, hp, he⟩ := section_mem hΛ hd hDp hv hu ht hy
    exact ⟨(t,v),hp,he⟩
  have hXc : ContinuousOn X (Icc 0 b) :=
    (show ContinuousOn (bondiX D r φ a) (bondiImage D r a) from fun q hq =>
      (bondiX_differentiableWithinAt (φ := φ) hΛ hd ha hDp hv hq).continuousWithinAt).comp
      (continuousOn_const.prodMk continuousOn_id) hsec
  have hgc : ContinuousOn g (Icc 0 b) :=
    (fullBondi_geometric_regularity hΛ hd ha hDp hv).2.1.continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) hsec
  have hKi : IntervalIntegrable (fun y => K * (y * X y ^ 2)) volume 0 b :=
    (continuousOn_const.mul (continuousOn_id.mul (hXc.pow 2))).intervalIntegrable_of_Icc hb0
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hfi : IntervalIntegrable (fun y => (1 + ρ) * y ^ (-ρ) * (|Λ| * g y * ps y ^ 4 / (4 * y ^ 2))) volume 0 b := by
    have hext : ContinuousOn (fun y => (1 + ρ) * |Λ| * g y * y ^ 4 * X y ^ 4 / 4) (Icc 0 b) :=
      (((continuousOn_const.mul hgc).mul (continuousOn_id.pow 4)).mul (hXc.pow 4)).div_const 4
    apply (weightedRadial_integrable hb0 hρ1 hext).congr_uIoo
    intro y hy
    rw [uIoo_of_le hb0] at hy
    have he := bondiPsi_sq (D := D) (r := r) (φ := φ) (a := a) (q := (s,y)) hy.1.le
    have he4 : ps y ^ 4 = (y ^ 3 * X y ^ 2) ^ 2 := by
      change bondiPsi D r φ a (s,y) ^ 4 = _
      rw [show bondiPsi D r φ a (s,y) ^ 4 = (bondiPsi D r φ a (s,y) ^ 2) ^ 2 by ring, he]
    change y ^ (-ρ) * ((1 + ρ) * |Λ| * g y * y ^ 4 * X y ^ 4 / 4) =
      (1 + ρ) * y ^ (-ρ) * (|Λ| * g y * ps y ^ 4 / (4 * y ^ 2))
    rw [he4]
    field_simp [hy.1.ne']
  have hpt : ∀ y ∈ Icc 0 b, (1 + ρ) * y ^ (-ρ) * (|Λ| * g y * ps y ^ 4 / (4 * y ^ 2)) ≤ K * (y * X y ^ 2) := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with hy0 | hy0
    · subst y; simp
    obtain ⟨v, hvI, hp, he⟩ := section_mem hΛ hd hDp hv hu ht hy
    have hqD : (s,y) ∈ bondiDomain D r u₀ a :=
      ⟨(t,v), ⟨ht.1,hvI.1,hvI.2,ht.2⟩,he⟩
    have hz := pow_le_pow_left₀ (abs_nonneg _) (hH1 (s,y) hqD) 2
    rw [sq_abs] at hz
    have hZ : (y * X y) ^ 2 ≤ (3 / 2500 : ℝ) * A ^ 2 := by nlinarith [sq_nonneg A]
    have hh := mgGeom_noC3 hΛ hρ₀ hm hd ha hDp hv (t,v) hp (hvI.2.trans ha2)
    rw [he] at hh
    have hγ : g y ≤ 2 / δ := hh.2.2.1.2
    have hγ0 : 0 ≤ g y := le_trans (by norm_num) hh.2.2.1.1
    have hpow : y ^ (1 - ρ) ≤ rs ^ (1 - ρ) :=
      Real.rpow_le_rpow hy0.le (hy.2.trans hbrs) (by linarith)
    have hpw : y ^ (1 - ρ) = y ^ (-ρ) * y := by
      rw [show (1 - ρ : ℝ) = -ρ + 1 by ring, Real.rpow_add hy0, Real.rpow_one]
    have he2 : ps y ^ 2 = y ^ 3 * X y ^ 2 := bondiPsi_sq hy0.le
    have he4 : ps y ^ 4 = (y ^ 3 * X y ^ 2) ^ 2 := by rw [← he2]; ring
    have hxy : 0 ≤ y * X y ^ 2 := by positivity
    have hc : (1 + ρ) * |Λ| * g y / 4 ≤ (1 + ρ) * |Λ| * (2 / δ) / 4 := by gcongr
    have hcZ := mul_le_mul hc hZ (sq_nonneg _) (by positivity : 0 ≤ (1 + ρ) * |Λ| * (2 / δ) / 4)
    have hcR := mul_le_mul hcZ hpow (Real.rpow_nonneg hy0.le _)
      (by positivity : 0 ≤ ((1 + ρ) * |Λ| * (2 / δ) / 4) * ((3 / 2500 : ℝ) * A ^ 2))
    calc
      _ = ((1 + ρ) * |Λ| * g y / 4) * (y * X y) ^ 2 * y ^ (1 - ρ) * (y * X y ^ 2) := by
        rw [he4,hpw]; field_simp [hy0.ne']
      _ ≤ (((1 + ρ) * |Λ| * (2 / δ) / 4) * ((3 / 2500 : ℝ) * A ^ 2)) * rs ^ (1 - ρ) * (y * X y ^ 2) :=
        mul_le_mul_of_nonneg_right hcR hxy
      _ = K * (y * X y ^ 2) := by dsimp only [K]; ring
  have hE := mgH1Energy_noC3 hΛ hρ₀ hm hd ha hDp hv (t,a)
    (mem_deltaP_iff.mpr ⟨hu.1.trans ht.1,ht.2.le,le_rfl,ht.2⟩) ha2
  have hE' : (∫ y in 0..b, y * X y ^ 2) ≤ 1 / δ := hE.1.trans hE.2
  have hI := intervalIntegral.integral_mono_on hb0 hfi hKi hpt
  rw [intervalIntegral.integral_const_mul] at hI
  have hh := hI.trans (mul_le_mul_of_nonneg_left hE' hK)
  convert hh using 1
  dsimp only [K,δ,rs,b,s,X,g,ps]
  field_simp

end CriticalCollapse.Mgi284
