module

public import CriticalCollapse.Proofs.Mgv242.QuarticPoint
public import CriticalCollapse.Proofs.Mgv242.H1EnergyNoC3

@[expose] public section
namespace CriticalCollapse.Mgv242
open Set Filter Topology Mgd230 MeasureTheory Mg155 Cont180

section
variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0) {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
  (hd : IsDevelopment k Λ R φd D Ω r φ)
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
  {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a)
include hΛ hd hDp hv hu

/-- The radial section `{u_B(t)} × [0, r(t,a)]` of the Bondi domain consists of Bondi points
`Φ(t,v)`, `t ≤ v ≤ a`. -/
lemma section_mem {t : ℝ} (ht : t ∈ Ico u₀ a) {y : ℝ} (hy : y ∈ Icc 0 (r (t,a))) :
    ∃ v ∈ Icc t a, (t,v) ∈ deltaP a ∧ chartMap (uB D r) r (t,v) = (uB D r t, y) := by
  have hz : r (t,t) = 0 :=
    (hd.2.2.2.2.2.2.1 _ (hDp (mem_deltaP_iff.mpr
      ⟨hu.1.trans ht.1, le_rfl, ht.2.le, ht.2⟩))).2.mpr rfl
  have hcont := radius_slice_continuous hd hDp ⟨hu.1.trans ht.1, ht.2⟩
  obtain ⟨v, hv', hvy⟩ := intermediate_value_Icc ht.2.le hcont (by rw [hz]; exact hy)
  exact ⟨v, hv', mem_deltaP_iff.mpr ⟨hu.1.trans ht.1, hv'.1, hv'.2, ht.2⟩,
    Prod.ext rfl hvy⟩

end

section
variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0) {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
  (hd : IsDevelopment k Λ R φd D Ω r φ)
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
  {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {u₁ : ℝ} (h1a : u₁ < a) {A : ℝ}
  (hboot : ∀ q ∈ truncatedDomain D r u₀ u₁ a, |q.2 * bondiX D r φ a q| ≤ A)
include hΛ hρ₀ hm hd hDp hv ha2 hu h1a hboot

/-- One radial slice of the quartic bulk bound (MASS-GAP L410, Step 6): under the bootstrap
`|rX| ≤ A` on `𝒟_{u₁,r_*}`, with `K = |Λ|A²r_*/(2δ)`,
`∫₀^{R(s)} |Λ|γψ⁴/(4r²) dr ≤ K ∫₀^{R(s)} rX² dr ≤ K/δ` (MG-H1-ENERGY). -/
lemma quartic_bulk_slice {t : ℝ} (ht : t ∈ Icc u₀ u₁) :
    ∫ y in (0 : ℝ)..r (t,a), |Λ| * bondiGam D Ω r a (uB D r t, y) *
        bondiPsi D r φ a (uB D r t, y) ^ 4 / (4 * y ^ 2) ≤
      |Λ| * A ^ 2 * r (u₀,a) / (2 * (1 - Elem.dataMass Λ R φd ρ₀)) *
        (1 / (1 - Elem.dataMass Λ R φd ρ₀)) := by
  have ha : 0 < a := hu.1.trans_lt hu.2
  have htI : t ∈ Ico u₀ a := ⟨ht.1, ht.2.trans_lt h1a⟩
  set δ := 1 - Elem.dataMass Λ R φd ρ₀ with hδdef
  have hδ : 0 < δ := (Mg155.mgReg_regularRegion hΛ hd hρ₀ hm).1
  have hρ0 : 0 ≤ r (t,a) :=
    slice_radius_nonneg hd hΛ hDp hv hu ⟨ht.1, htI.2.le⟩ htI.2 ⟨htI.2.le, le_rfl⟩
  have hρle : r (t,a) ≤ r (u₀,a) :=
    radius_decreasing hd hΛ hDp hv hu hρ₀ hm ha2 htI htI.2.le le_rfl
  have hrs0 : 0 ≤ r (u₀,a) := hρ0.trans hρle
  set K := |Λ| * A ^ 2 * r (u₀,a) / (2 * δ) with hK
  have hΛa := abs_nonneg Λ
  have hK0 : 0 ≤ K := by positivity
  have hXc : ContinuousOn (bondiX D r φ a) (bondiImage D r a) := fun q hq =>
    (bondiX_differentiableWithinAt hΛ hd ha hDp hv hq).continuousWithinAt
  -- points of the section
  have hsec : ∀ y ∈ Icc 0 (r (t,a)), (uB D r t, y) ∈ bondiImage D r a := by
    intro y hy
    obtain ⟨v, -, hp, he⟩ := section_mem hΛ hd hDp hv hu htI hy
    exact ⟨(t,v), hp, he⟩
  have hgint : IntervalIntegrable (fun y => K * (y * bondiX D r φ a (uB D r t, y) ^ 2))
      volume 0 (r (t,a)) := by
    have hXl : ContinuousOn (fun y => bondiX D r φ a (uB D r t, y)) (Icc 0 (r (t,a))) :=
      hXc.comp (continuousOn_const.prodMk continuousOn_id) hsec
    refine (ContinuousOn.intervalIntegrable ?_)
    rw [uIcc_of_le hρ0]
    exact continuousOn_const.mul (continuousOn_id.mul (hXl.pow 2))
  have hpt : ∀ y ∈ Icc 0 (r (t,a)),
      |Λ| * bondiGam D Ω r a (uB D r t, y) * bondiPsi D r φ a (uB D r t, y) ^ 4 / (4 * y ^ 2) ≤
        K * (y * bondiX D r φ a (uB D r t, y) ^ 2) := by
    intro y hy
    rcases hy.1.eq_or_lt with rfl | hy0
    · simp
    obtain ⟨v, hvI, hp, he⟩ := section_mem hΛ hd hDp hv hu htI hy
    have hq : (uB D r t, y) ∈ truncatedDomain D r u₀ u₁ a :=
      ⟨(t,v), ⟨ht.1, ht.2, hvI.1, hvI.2⟩, he⟩
    have hb := hboot _ hq
    simp only at hb
    have hg := mgGeom_noC3 hΛ hρ₀ hm hd ha hDp hv (t,v) hp
      ((mem_deltaP_iff.1 hp).2.2.1.trans ha2)
    have hq' : chartMap (uB D r) r (t,v) = (uB D r t, y) := he
    rw [hq'] at hg
    have hγ : bondiGam D Ω r a (uB D r t, y) ≤ 2 / δ := hg.2.2.1.2
    have hγ0 : 0 ≤ bondiGam D Ω r a (uB D r t, y) := by linarith [hg.2.2.1.1]
    have hψ := bondiPsi_sq (D := D) (r := r) (φ := φ) (a := a) (q := (uB D r t, y)) hy0.le
    simp only at hψ
    set X := bondiX D r φ a (uB D r t, y)
    set ψ := bondiPsi D r φ a (uB D r t, y)
    set γ := bondiGam D Ω r a (uB D r t, y)
    have hyle : y ≤ r (u₀,a) := hy.2.trans hρle
    have hZ : (y * X) ^ 2 ≤ A ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hb 2
      rwa [sq_abs] at this
    have h4 : ψ ^ 4 = (y ^ 3 * X ^ 2) ^ 2 := by rw [← hψ]; ring
    rw [h4]
    have e1 : |Λ| * γ * (y ^ 3 * X ^ 2) ^ 2 / (4 * y ^ 2) = |Λ| * γ / 4 * (y ^ 2 * X ^ 2) ^ 2 := by
      field_simp
    rw [e1]
    have hyX : 0 ≤ y * X ^ 2 := by positivity
    have h2 : (y ^ 2 * X ^ 2) = (y * X) ^ 2 := by ring
    have hA : (y ^ 2 * X ^ 2) ^ 2 ≤ A ^ 2 * (y * (y * X ^ 2)) := by
      rw [h2, sq]
      calc (y * X) ^ 2 * (y * X) ^ 2 ≤ A ^ 2 * (y * X) ^ 2 :=
            mul_le_mul_of_nonneg_right hZ (sq_nonneg _)
        _ = A ^ 2 * (y * (y * X ^ 2)) := by ring
    have hB : y * (y * X ^ 2) ≤ r (u₀,a) * (y * X ^ 2) :=
      mul_le_mul_of_nonneg_right hyle hyX
    have hC : 0 ≤ |Λ| * γ / 4 := by positivity
    calc |Λ| * γ / 4 * (y ^ 2 * X ^ 2) ^ 2
        ≤ |Λ| * (2 / δ) / 4 * (A ^ 2 * (y * (y * X ^ 2))) := by
          refine mul_le_mul (by gcongr) hA (sq_nonneg _) (by positivity)
      _ ≤ |Λ| * (2 / δ) / 4 * (A ^ 2 * (r (u₀,a) * (y * X ^ 2))) := by
          gcongr
      _ = K * (y * X ^ 2) := by rw [hK]; field_simp; ring
  -- integrate
  have hE := mgH1Energy_noC3 hΛ hρ₀ hm hd ha hDp hv (t,a) (mem_deltaP_iff.mpr
    ⟨hu.1.trans ht.1, htI.2.le, le_rfl, htI.2⟩) (by simpa using ha2)
  simp only at hE
  have hE1 : ∫ y in (0 : ℝ)..r (t,a), y * bondiX D r φ a (uB D r t, y) ^ 2 ≤ 1 / δ :=
    hE.1.trans hE.2
  by_cases hint : IntervalIntegrable (fun y => |Λ| * bondiGam D Ω r a (uB D r t, y) *
      bondiPsi D r φ a (uB D r t, y) ^ 4 / (4 * y ^ 2)) volume 0 (r (t,a))
  · refine (intervalIntegral.integral_mono_on hρ0 hint hgint hpt).trans ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hE1 hK0
  · rw [intervalIntegral.integral_undef hint]
    positivity

end
end CriticalCollapse.Mgv242
