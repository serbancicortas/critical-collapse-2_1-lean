module

public import CriticalCollapse.Proofs.Mgi284.WeightedRadial
public import CriticalCollapse.Proofs.Mgv242.QuarticIntegrated
public import CriticalCollapse.Proofs.Mgp282.FullBondiRegularity

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282

/-- Graph node `MG-H1-IMP#weighted-energy`:
the weighted quartic boundary on each full radial slice is bounded by
(2|Λ|r*²/δ²) times the weighted radial derivative bulk. This reuses the
landed MG-H1 boundary Cauchy–Schwarz estimate and proves the weight comparison. -/
theorem mgH1Imp_quarticBoundary_slice {k : ℕ} {Λ R ρ : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) {u₀ t : ℝ} (hu : u₀ ∈ Ico 0 a) (ht : t ∈ Ico u₀ a) :
    let δ := 1 - Elem.dataMass Λ R φd ρ₀
    let U := bondiImage D r a
    let ps := bondiPsi D r φ a
    let s := uB D r t
    let b := r (t,a)
    b ^ (-ρ) * (|Λ| * bondiGam D Ω r a (s,b) * ps (s,b) ^ 4 / (4 * b)) ≤
      2 * |Λ| * r (u₀,a) ^ 2 / δ ^ 2 *
        (∫ y in 0..b, y ^ (-ρ) * (partialV U ps (s,y) ^ 2 / y)) := by
  dsimp only
  let U := bondiImage D r a
  let ps := bondiPsi D r φ a
  let X := bondiX D r φ a
  let s := uB D r t
  let b := r (t,a)
  let rs := r (u₀,a)
  let δ := 1 - Elem.dataMass Λ R φd ρ₀
  let C := 2 * |Λ| / δ ^ 2
  have ha : 0 < a := hu.1.trans_lt hu.2
  have htI : t ∈ Ico 0 a := ⟨hu.1.trans ht.1,ht.2⟩
  have hb0 : 0 < b := by
    have hz : r (t,t) = 0 := (hd.2.2.2.2.2.2.1 _ (hDp
      (mem_deltaP_iff.mpr ⟨htI.1,le_rfl,ht.2.le,ht.2⟩))).2.mpr rfl
    have hh := radius_slice_strictMono hd hDp hv htI ⟨le_rfl,ht.2.le⟩ ⟨ht.2.le,le_rfl⟩ ht.2
    simpa only [hz] using hh
  have hbrs : b ≤ rs := radius_decreasing hd hΛ hDp hv hu hρ₀ hm ha2 ht ht.2.le le_rfl
  have hsec : MapsTo (fun y : ℝ => (s,y)) (Icc 0 b) U := by
    intro y hy
    obtain ⟨v, _, hp, he⟩ := section_mem hΛ hd hDp hv hu ht hy
    exact ⟨(t,v),hp,he⟩
  have hXd : ContinuousOn X U := fun q hq =>
    (bondiX_differentiableWithinAt (φ := φ) hΛ hd ha hDp hv hq).continuousWithinAt
  have hXrd := bondiX_partialV_continuousOn (φ := φ) hΛ hd ha hDp hv
  have hHc : ContinuousOn (fun y => (3 / 2 * X (s,y) + y * partialV U X (s,y)) ^ 2) (Icc 0 b) :=
    ((continuousOn_const.mul (hXd.comp (continuousOn_const.prodMk continuousOn_id) hsec)).add
      (continuousOn_id.mul (hXrd.comp (continuousOn_const.prodMk continuousOn_id) hsec))).pow 2
  have hPi : IntervalIntegrable (fun y => y ^ (-ρ) * (partialV U ps (s,y) ^ 2 / y)) volume 0 b := by
    apply (weightedRadial_integrable hb0.le hρ1 hHc).congr_uIoo
    intro y hy
    rw [uIoo_of_le hb0.le] at hy
    change y ^ (-ρ) * (3 / 2 * X (s,y) + y * partialV U X (s,y)) ^ 2 =
      y ^ (-ρ) * (partialV U ps (s,y) ^ 2 / y)
    rw [psi_deriv_sq_div (φ := φ) hΛ hd hDp hv (hsec ⟨hy.1.le,hy.2.le⟩) hy.1]
  have hpsrc : ContinuousOn (fun y => partialV U ps (s,y)) (Icc 0 b) :=
    (bondiPsi_partialV_continuousOn (φ := φ) hΛ hd ha hDp hv).comp
      (continuousOn_const.prodMk continuousOn_id) hsec
  have hFi : IntervalIntegrable (fun y => b ^ (-ρ) * (y * partialV U ps (s,y) ^ 2)) volume 0 b :=
    (continuousOn_const.mul (continuousOn_id.mul (hpsrc.pow 2))).intervalIntegrable_of_Icc hb0.le
  have hpt : ∀ y ∈ Icc 0 b, b ^ (-ρ) * (y * partialV U ps (s,y) ^ 2) ≤
      rs ^ 2 * (y ^ (-ρ) * (partialV U ps (s,y) ^ 2 / y)) := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with hy0 | hy0
    · subst y; simp
    have hw := Real.rpow_le_rpow_of_nonpos hy0 hy.2 (by linarith : -ρ ≤ 0)
    have hysq : y ^ 2 ≤ rs ^ 2 := by nlinarith [hy.2]
    have hwpos := Real.rpow_nonneg hy0.le (-ρ)
    have hcoef' : b ^ (-ρ) * y ≤ rs ^ 2 * y ^ (-ρ) / y := by
      apply (le_div_iff₀ hy0).mpr
      calc b ^ (-ρ) * y * y ≤ y ^ (-ρ) * y ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hw (sq_nonneg y)]
        _ ≤ rs ^ 2 * y ^ (-ρ) := by nlinarith [mul_le_mul_of_nonneg_left hysq hwpos]
    convert mul_le_mul_of_nonneg_right hcoef' (sq_nonneg (partialV U ps (s,y))) using 1 <;> ring
  have hI := intervalIntegral.integral_mono_on hb0.le hFi (hPi.const_mul (rs ^ 2)) hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hI
  have hB := (quartic_boundary_slice (u₁ := t) hΛ hρ₀ hm hd hDp hv ha2 hu ht.2 ⟨ht.1,le_rfl⟩).1
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hbnd := mul_le_mul_of_nonneg_left hB (Real.rpow_nonneg hb0.le (-ρ))
  change b ^ (-ρ) * (|Λ| * bondiGam D Ω r a (s,b) * ps (s,b) ^ 4 / (4 * b)) ≤
    b ^ (-ρ) * (C * (∫ y in 0..b, y * partialV U ps (s,y) ^ 2)) at hbnd
  change b ^ (-ρ) * (|Λ| * bondiGam D Ω r a (s,b) * ps (s,b) ^ 4 / (4 * b)) ≤
    (2 * |Λ| * rs ^ 2 / δ ^ 2) * (∫ y in 0..b, y ^ (-ρ) * (partialV U ps (s,y) ^ 2 / y))
  calc
    _ ≤ b ^ (-ρ) * (C * (∫ y in 0..b, y * partialV U ps (s,y) ^ 2)) := hbnd
    _ = C * (b ^ (-ρ) * (∫ y in 0..b, y * partialV U ps (s,y) ^ 2)) := by ring
    _ ≤ C * (rs ^ 2 * (∫ y in 0..b, y ^ (-ρ) * (partialV U ps (s,y) ^ 2 / y))) :=
      mul_le_mul_of_nonneg_left hI hC
    _ = _ := by dsimp only [C]; ring

/-- Graph node `MG-H1-IMP#weighted-energy`:
the weighted quartic boundary density is continuous at the centre, where its
polynomial form is |Λ|γ r^(5−ρ) X⁴/4. -/
theorem mgH1Imp_quarticBoundary_continuousOn {k : ℕ} {Λ R ρ : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (ha : 0 < a) (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
    (hρ : ρ < 1) :
    ContinuousOn (fun q => q.2 ^ (-ρ) * (|Λ| * bondiGam D Ω r a q * bondiPsi D r φ a q ^ 4 / (4 * q.2)))
      (bondiImage D r a) := by
  let U := bondiImage D r a
  let X := bondiX D r φ a
  let gam := bondiGam D Ω r a
  let ps := bondiPsi D r φ a
  have hXc : ContinuousOn X U := fun q hq =>
    (bondiX_differentiableWithinAt (φ := φ) hΛ hd ha hDp hv hq).continuousWithinAt
  have hgc := (fullBondi_geometric_regularity hΛ hd ha hDp hv).2.1.continuousOn
  have hc : ContinuousOn (fun q : ℝ × ℝ => |Λ| * gam q * q.2 ^ (5 - ρ) * X q ^ 4 / 4) U :=
    (((continuousOn_const.mul hgc).mul (continuousOn_snd.rpow_const (fun _ _ => Or.inr (by linarith)))).mul
      (hXc.pow 4)).div_const 4
  apply hc.congr
  intro q hq
  change q.2 ^ (-ρ) * (|Λ| * gam q * ps q ^ 4 / (4 * q.2)) =
    |Λ| * gam q * q.2 ^ (5 - ρ) * X q ^ 4 / 4
  have hq0 : 0 ≤ q.2 := by
    obtain ⟨p,hp,rfl⟩ := hq
    exact (hd.2.2.2.2.2.2.1 p (hDp hp)).1
  rcases eq_or_lt_of_le hq0 with hz | hp
  · rw [hz.symm, Real.zero_rpow (by linarith : (5 - ρ : ℝ) ≠ 0)]
    simp
  · have hs := bondiPsi_sq (D := D) (r := r) (φ := φ) (a := a) hp.le
    have hs4 : ps q ^ 4 = (q.2 ^ 3 * X q ^ 2) ^ 2 := by rw [← hs]; ring
    have hpow : q.2 ^ (5 - ρ) = q.2 ^ 5 * q.2 ^ (-ρ) := by
      rw [sub_eq_add_neg, Real.rpow_add hp]
      exact congrArg (fun z : ℝ => z * q.2 ^ (-ρ)) (Real.rpow_natCast q.2 5)
    rw [hs4,hpow]
    field_simp [hp.ne']

end CriticalCollapse.Mgi284
