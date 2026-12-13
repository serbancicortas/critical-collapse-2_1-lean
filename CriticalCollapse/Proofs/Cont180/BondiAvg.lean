module

public import CriticalCollapse.Proofs.Cont180.BondiEq6

@[expose] public section

namespace CriticalCollapse.Cont180

open Set Mg155 MeasureTheory

section Avg

variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (ha : 0 < a)
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
include hΛ h ha hDp hv

omit hΛ ha hv in
/-- Radial sections of the Bondi domain: if `(u,r) ∈ Φ(Δ_p)` then `(u,s) ∈ Φ(Δ_p)` for `0 ≤ s ≤ r`. -/
lemma radial_section {p : ℝ × ℝ} (hp : p ∈ deltaP a) {s : ℝ} (hs : s ∈ Icc 0 (r p)) :
    ((uB D r p.1, s) : ℝ × ℝ) ∈ bondiImage D r a := by
  have hsolD := h.2.2.2.2.2.1
  have hpm := mem_deltaP_iff.1 hp
  have hmemS : ∀ v ∈ Icc p.1 p.2, (p.1, v) ∈ deltaP a := fun v hv' =>
    mem_deltaP_iff.2 ⟨hpm.1, hv'.1, hv'.2.trans hpm.2.2.1, hpm.2.2.2⟩
  have hk : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (show k ≠ 0 by have := hsolD.1; omega)
  have hrc : ContinuousOn r D := (hsolD.2.2.2.1.continuousOn)
  have hg : ContinuousOn (fun v => r (p.1, v)) (Icc p.1 p.2) :=
    hrc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun v hv' => hDp (hmemS v hv'))
  have h0 : r (p.1, p.1) = 0 :=
    ((h.2.2.2.2.2.2.1 (p.1, p.1) (hDp (hmemS p.1 ⟨le_rfl, hpm.2.1⟩))).2).mpr rfl
  have hivt := intermediate_value_Icc hpm.2.1 hg
  have hs' : s ∈ Icc (r (p.1, p.1)) (r (p.1, p.2)) := by
    rw [h0]; exact hs
  obtain ⟨v, hv', hvs⟩ := hivt hs'
  exact ⟨(p.1, v), hmemS v hv', Prod.ext rfl hvs⟩

/-- (B1-out), averaged form: `Y = ½ avg_r(γ̄ X)` with
`avg_r f := (2√r)⁻¹ ∫_0^r f s^{-1/2} ds`, along the radial section of the Bondi domain
(for `r > 0`). -/
lemma clause_avg : ∀ q ∈ bondiImage D r a, 0 < q.2 →
    bondiY D r φ a q = 1 / 2 * ((2 * Real.sqrt q.2)⁻¹ *
      ∫ s in (0 : ℝ)..q.2,
        bondiGamBar D r a (q.1, s) * bondiX D r φ a (q.1, s) * (Real.sqrt s)⁻¹) := by
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h ha hDp hv
  rintro _ ⟨p, hp, rfl⟩ hρ
  have hρ' : 0 < r p := hρ
  show bondiY D r φ a (uB D r p.1, r p) = 1 / 2 * ((2 * Real.sqrt (r p))⁻¹ *
      ∫ s in (0 : ℝ)..r p, bondiGamBar D r a (uB D r p.1, s) *
        bondiX D r φ a (uB D r p.1, s) * (Real.sqrt s)⁻¹)
  set Ψ := Function.invFunOn (chartMap (uB D r) r) (deltaP a) with hΨdef
  set u := uB D r p.1 with hu
  have hsec : MapsTo (fun s : ℝ => ((u, s) : ℝ × ℝ)) (Icc 0 (r p)) (bondiImage D r a) :=
    fun s hs' => radial_section h hDp hp hs'
  have hmapsΨ : MapsTo Ψ (bondiImage D r a) (deltaP a) :=
    (surjOn_image (chartMap (uB D r) r) (deltaP a)).mapsTo_invFunOn
  have dY0 : ∀ q ∈ deltaP a, DifferentiableWithinAt ℝ
      (fun q => partialU (deltaP a) φ q / bondiC D r q) (deltaP a) q := fun q hq =>
    dwa_div (dn_dφu hs hq) (hcv q hq).1 (hcd q hq).2.ne'
  have dgbS : ∀ q ∈ deltaP a, DifferentiableWithinAt ℝ (bondiGammabarB D r) (deltaP a) q :=
    fun q hq => (dwa_div ((dn_dB hs hq).const_mul (-2)) (hcv q hq).1 (hcd q hq).2.ne').congr
      (fun q' hq' => gbD hΛ h ha hDp hv hq') (gbD hΛ h ha hDp hv hq)
  have dX0 : ∀ q ∈ deltaP a, DifferentiableWithinAt ℝ
      (fun q => partialV (deltaP a) φ q / partialV (deltaP a) r q) (deltaP a) q := fun q hq =>
    dn_dX0 hs hq (hAS q hq).2.2.ne'
  have hYeq := eqOn_pullback (F := bondiY D r φ a)
    (G := fun q => partialU (deltaP a) φ q / bondiC D r q) hinj
    (fun p' hp' => val_Y hΛ h ha hDp hv hp')
  have hXeq := eqOn_pullback (F := bondiX D r φ a)
    (G := fun q => partialV (deltaP a) φ q / partialV (deltaP a) r q) hinj
    (fun p' hp' => val_X hΛ h ha hDp hv hp')
  have hΨline : ContinuousOn (fun s : ℝ => Ψ (u, s)) (Icc 0 (r p)) :=
    hΨ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hsec
  have hmapsΨline : MapsTo (fun s : ℝ => Ψ (u, s)) (Icc 0 (r p)) (deltaP a) :=
    fun s hs' => hmapsΨ (hsec hs')
  have hYc : ContinuousOn (fun s : ℝ => bondiY D r φ a (u, s)) (Icc 0 (r p)) := by
    have h0 : ContinuousOn (fun q => partialU (deltaP a) φ q / bondiC D r q) (deltaP a) :=
      fun q hq => (dY0 q hq).continuousWithinAt
    exact (h0.comp hΨline hmapsΨline).congr (fun s hs' => hYeq (hsec hs'))
  have hfc : ContinuousOn (fun s : ℝ => bondiGamBar D r a (u, s) * bondiX D r φ a (u, s))
      (Icc 0 (r p)) := by
    have h1 : ContinuousOn (bondiGammabarB D r) (deltaP a) := fun q hq =>
      (dgbS q hq).continuousWithinAt
    have h2 : ContinuousOn (fun q => partialV (deltaP a) φ q / partialV (deltaP a) r q)
        (deltaP a) := fun q hq => (dX0 q hq).continuousWithinAt
    refine ((h1.comp hΨline hmapsΨline).mul (h2.comp hΨline hmapsΨline)).congr
      (fun s hs' => ?_)
    show bondiGammabarB D r (Ψ (u, s)) * bondiX D r φ a (u, s) = _
    rw [hXeq (hsec hs')]
    rfl
  have hderiv : ∀ s ∈ Ioo 0 (r p), HasDerivAt (fun s : ℝ => bondiY D r φ a (u, s))
      (partialV (bondiImage D r a) (bondiY D r φ a) (u, s)) s := by
    intro s hs'
    have hWm := hsec (Ioo_subset_Icc_self hs')
    have hdY : DifferentiableWithinAt ℝ (bondiY D r φ a) (bondiImage D r a) (u, s) := by
      have := (dY0 _ (hmapsΨ hWm)).comp (u, s) (hΨ _ hWm) hmapsΨ
      exact this.congr (fun q hq => hYeq hq) (hYeq hWm)
    have hline : HasDerivWithinAt (fun s : ℝ => ((u, s) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ))
        (Icc 0 (r p)) s :=
      ((hasDerivAt_const s u).prodMk (hasDerivAt_id s)).hasDerivWithinAt
    have hcomp := hdY.hasFDerivWithinAt.comp_hasDerivWithinAt s hline hsec
    exact hcomp.hasDerivAt (Icc_mem_nhds hs'.1 hs'.2)
  have hode : ∀ s ∈ Ioo 0 (r p), 2 * s * partialV (bondiImage D r a) (bondiY D r φ a) (u, s) +
      bondiY D r φ a (u, s) =
      bondiGamBar D r a (u, s) * bondiX D r φ a (u, s) / 2 := by
    intro s hs'
    have := clause_B1out hΛ h ha hDp hv (u, s) (hsec (Ioo_subset_Icc_self hs'))
    simp only at this
    rw [this]; ring
  have hz : ∀ s ∈ Ioo 0 (r p), HasDerivWithinAt
      (fun s : ℝ => Real.sqrt s * bondiY D r φ a (u, s))
      (bondiGamBar D r a (u, s) * bondiX D r φ a (u, s) * (Real.sqrt s)⁻¹ / 4) (Ioi s) s := by
    intro s hs'
    have hs0 : 0 < s := hs'.1
    have hd := (Real.hasDerivAt_sqrt hs0.ne').mul (hderiv s hs')
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    have ho := hode s hs'
    have ht : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
    have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs0.le
    generalize bondiY D r φ a (u, s) = Yv at *
    generalize partialV (bondiImage D r a) (bondiY D r φ a) (u, s) = Yd at *
    generalize bondiGamBar D r a (u, s) * bondiX D r φ a (u, s) = fv at *
    rw [← hsq] at ho
    field_simp
    linear_combination (4 : ℝ) * ho
  have hzc : ContinuousOn (fun s : ℝ => Real.sqrt s * bondiY D r φ a (u, s)) (Icc 0 (r p)) :=
    Real.continuous_sqrt.continuousOn.mul hYc
  have hrp : IntervalIntegrable (fun s : ℝ => (Real.sqrt s)⁻¹) MeasureTheory.volume 0 (r p) := by
    have h0 : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) MeasureTheory.volume 0 (r p) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    refine h0.congr ?_
    intro s hs'
    have hs0 : 0 ≤ s := by
      rw [Set.uIoc_of_le hρ'.le] at hs'; exact hs'.1.le
    show s ^ (-(1 / 2 : ℝ)) = (Real.sqrt s)⁻¹
    rw [Real.rpow_neg hs0, Real.sqrt_eq_rpow]
  have hint : IntervalIntegrable (fun s : ℝ =>
      bondiGamBar D r a (u, s) * bondiX D r φ a (u, s) * (Real.sqrt s)⁻¹ / 4)
      MeasureTheory.volume 0 (r p) := by
    have hfc' : ContinuousOn (fun s : ℝ => bondiGamBar D r a (u, s) * bondiX D r φ a (u, s))
        (Set.uIcc 0 (r p)) := by rwa [Set.uIcc_of_le hρ'.le]
    exact (hrp.continuousOn_mul hfc').div_const 4
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hρ'.le hzc hz hint
  rw [intervalIntegral.integral_div] at hFTC
  simp only [Real.sqrt_zero, zero_mul, sub_zero] at hFTC
  have ht : 0 < Real.sqrt (r p) := Real.sqrt_pos.2 hρ'
  generalize (∫ s in (0 : ℝ)..r p, bondiGamBar D r a (u, s) * bondiX D r φ a (u, s) *
    (Real.sqrt s)⁻¹) = I at *
  field_simp
  linarith

end Avg

end CriticalCollapse.Cont180
