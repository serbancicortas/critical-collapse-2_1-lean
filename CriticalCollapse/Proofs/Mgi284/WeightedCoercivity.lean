module

public import CriticalCollapse.Proofs.Mgi284.WeightedSlice
public import CriticalCollapse.Proofs.Mgi284.WeightedMeasure

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H1-IMP#weighted-energy`:
the full integrated weighted Hardy/IBP lower bound on each source generator truncation.
The densities are the source Pρ,Qρ,Gmρ and cross term, written as r⁻ρ times
their unweighted forms. The final slice energy can be added to both sides. -/
theorem mgH1Imp_coercivity_integrated {k : ℕ} {Λ R ρ : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a)))
    {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
    (h1v : u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le, hr₁.2⟩) :
    let U := bondiImage D r a
    let gb := bondiGamBar D r a
    let ps := bondiPsi D r φ a
    let P := fun q : ℝ × ℝ => q.2 ^ (-ρ) * (gb q * partialV U ps q ^ 2 / q.2)
    let Q := fun q : ℝ × ℝ => q.2 ^ (-ρ) * (gb q * ps q ^ 2 / q.2 ^ 3)
    let Gm := fun q : ℝ × ℝ => q.2 ^ (-ρ) * (partialV U gb q * ps q ^ 2 / q.2 ^ 2)
    let T := fun q : ℝ × ℝ => q.2 ^ (-ρ) * (3 * gb q / (8 * q.2 ^ 2) * partialV U (fun z => ps z ^ 2) q)
    let R₁ := fun s => generatorRadius hd hDp hv hu s r₁
    (∫ s in (uB D r u₀)..(uB D r u₁), ∫ y in 0..R₁ s, ((1 - ρ / 2) * P (s,y) - T (s,y))) ≥
      (1 - ρ / 2 - (7 + 3 * ρ) / (8 * (1 + ρ))) *
        (∫ s in (uB D r u₀)..(uB D r u₁), ∫ y in 0..R₁ s, P (s,y)) +
      1 / 8 * (∫ s in (uB D r u₀)..(uB D r u₁), ∫ y in 0..R₁ s, Q (s,y)) -
      1 / 2 * (∫ s in (uB D r u₀)..(uB D r u₁), ∫ y in 0..R₁ s, Gm (s,y)) := by
  dsimp only
  set U := bondiImage D r a
  set gb := bondiGamBar D r a
  set X := bondiX D r φ a
  set ps := bondiPsi D r φ a
  set P : ℝ × ℝ → ℝ := fun q => q.2 ^ (-ρ) * (gb q * partialV U ps q ^ 2 / q.2)
  set Q : ℝ × ℝ → ℝ := fun q => q.2 ^ (-ρ) * (gb q * ps q ^ 2 / q.2 ^ 3)
  set Gm : ℝ × ℝ → ℝ := fun q => q.2 ^ (-ρ) * (partialV U gb q * ps q ^ 2 / q.2 ^ 2)
  set T : ℝ × ℝ → ℝ := fun q => q.2 ^ (-ρ) * (3 * gb q / (8 * q.2 ^ 2) * partialV U (fun z => ps z ^ 2) q)
  set R₁ := fun s => generatorRadius hd hDp hv hu s r₁
  set s0 := uB D r u₀
  set s1 := uB D r u₁
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hm' := uB_strictMono hd hDp hΛ ha.le
  have hs01 : s0 ≤ s1 := hm'.monotoneOn ⟨hu.1, hu.2.le⟩ ⟨hu.1.trans h01, h1a.le⟩ h01
  -- Continuous extensions of P, Q, Gm, T on all of `U = bondiImage D r a`
  have hgeo := fullBondi_geometric_regularity hΛ hd ha hDp hv
  have hgc : ContinuousOn gb U := hgeo.1.continuousOn
  have hgrc : ContinuousOn (partialV U gb) U := hgeo.2.2
  have hXc : ContinuousOn X U := fun q hq =>
    (bondiX_differentiableWithinAt hΛ hd ha hDp hv hq).continuousWithinAt
  have hXrc : ContinuousOn (partialV U X) U :=
    bondiX_partialV_continuousOn (φ := φ) hΛ hd ha hDp hv
  set Pext : ℝ × ℝ → ℝ := fun q => gb q * (3 / 2 * X q + q.2 * partialV U X q) ^ 2
  set Qext : ℝ × ℝ → ℝ := fun q => gb q * X q ^ 2
  set Gmext : ℝ × ℝ → ℝ := fun q => partialV U gb q * q.2 * X q ^ 2
  set Text : ℝ × ℝ → ℝ := fun q =>
    9 / 8 * gb q * X q ^ 2 + 3 / 4 * gb q * q.2 * X q * partialV U X q
  have hPc : ContinuousOn Pext U :=
    hgc.mul (((continuousOn_const.mul hXc).add (continuousOn_snd.mul hXrc)).pow 2)
  have hQc : ContinuousOn Qext U := hgc.mul (hXc.pow 2)
  have hGmc : ContinuousOn Gmext U := (hgrc.mul continuousOn_snd).mul (hXc.pow 2)
  have hTc : ContinuousOn Text U :=
    ((continuousOn_const.mul hgc).mul (hXc.pow 2)).add
      ((((continuousOn_const.mul hgc).mul continuousOn_snd).mul hXc).mul hXrc)
  have hPeq : ∀ q ∈ U, 0 < q.2 → P q = q.2 ^ (-ρ) * Pext q := by
    intro q hq hq0
    dsimp only [P, Pext]
    rw [mul_div_assoc, psi_deriv_sq_div hΛ hd hDp hv hq hq0]
  have hQeq : ∀ q ∈ U, 0 < q.2 → Q q = q.2 ^ (-ρ) * Qext q := by
    intro q hq hq0
    dsimp only [Q, Qext]
    rw [bondiPsi_sq (D := D) (r := r) (φ := φ) (a := a) hq0.le]
    field_simp [hq0.ne']
    rfl
  have hGmeq : ∀ q ∈ U, 0 < q.2 → Gm q = q.2 ^ (-ρ) * Gmext q := by
    intro q hq hq0
    dsimp only [Gm, Gmext]
    rw [bondiPsi_sq (D := D) (r := r) (φ := φ) (a := a) hq0.le]
    field_simp [hq0.ne']
    rfl
  have hTeq : ∀ q ∈ U, 0 < q.2 → T q = q.2 ^ (-ρ) * Text q := by
    intro q hq hq0
    dsimp only [T, Text]
    have hd2 := (mgH1Transport_density_two hΛ hd ha hDp hv).1 q hq hq0
    calc
      _ = q.2 ^ (-ρ) * (3 / 8 * gb q * (partialV U (fun z => ps z ^ 2) q / q.2 ^ 2)) := by ring
      _ = _ := by rw [hd2]; ring
  have hPi : IntervalIntegrable (fun s => ∫ y in 0..R₁ s, P (s, y)) volume s0 s1 :=
    weighted_slice_integral_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v hρ1 hPc hPeq
  have hQi : IntervalIntegrable (fun s => ∫ y in 0..R₁ s, Q (s, y)) volume s0 s1 :=
    weighted_slice_integral_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v hρ1 hQc hQeq
  have hGmi : IntervalIntegrable (fun s => ∫ y in 0..R₁ s, Gm (s, y)) volume s0 s1 :=
    weighted_slice_integral_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v hρ1 hGmc hGmeq
  have hTi : IntervalIntegrable (fun s => ∫ y in 0..R₁ s, T (s, y)) volume s0 s1 :=
    weighted_slice_integral_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v hρ1 hTc hTeq
  have hsub_eq : (∫ s in s0..s1, ∫ y in 0..R₁ s, ((1 - ρ / 2) * P (s,y) - T (s,y))) =
      (1 - ρ / 2) * (∫ s in s0..s1, ∫ y in 0..R₁ s, P (s,y)) -
        ∫ s in s0..s1, ∫ y in 0..R₁ s, T (s,y) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hPi.const_mul _) hTi]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hs01] at hs
    obtain ⟨t, ht, rfl⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    have hPs := weighted_fixed_slice_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v hρ1 hPc hPeq ht
    have hTs := weighted_fixed_slice_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v hρ1 hTc hTeq ht
    change (∫ y in 0..R₁ (uB D r t), (1 - ρ / 2) * P (uB D r t,y) - T (uB D r t,y)) =
      (1 - ρ / 2) * (∫ y in 0..R₁ (uB D r t), P (uB D r t,y)) - ∫ y in 0..R₁ (uB D r t), T (uB D r t,y)
    rw [intervalIntegral.integral_sub (hPs.const_mul _) hTs, intervalIntegral.integral_const_mul]
  let α := 1 - ρ / 2 - (7 + 3 * ρ) / (8 * (1 + ρ))
  have hmono := intervalIntegral.integral_mono_on hs01
    ((((hPi.const_mul α).add (hQi.const_mul (1 / 8 : ℝ)))).sub (hGmi.const_mul (1 / 2 : ℝ)))
    ((hPi.const_mul (1 - ρ / 2)).sub hTi) (fun s hs => ?_)
  swap
  · obtain ⟨t, ht, rfl⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    have htI : t ∈ Ico 0 a := ⟨hu.1.trans ht.1, ht.2.trans_lt h1a⟩
    have hval := (generatorRadius_slice_facts hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v).1 t ht
    have hb : R₁ (uB D r t) ∈ Icc 0 (r (t,a)) := ⟨hval.2.1, hval.2.2.2⟩
    have hs := (mgH1Imp_hardyIbp_slice_nonneg hΛ hd hρ₀ hm ha ha2 hDp hv hρ hρ1 htI hb).2.2
    dsimp only [α] at hs ⊢
    linarith only [hs]
  rw [intervalIntegral.integral_sub ((hPi.const_mul α).add (hQi.const_mul _)) (hGmi.const_mul _),
    intervalIntegral.integral_add (hPi.const_mul α) (hQi.const_mul _),
    intervalIntegral.integral_sub (hPi.const_mul _) hTi,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  rw [hsub_eq]
  exact hmono

end CriticalCollapse.Mgi284
