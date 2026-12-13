module

public import CriticalCollapse.Proofs.MassGap194.Geom
public import CriticalCollapse.Proofs.MassGap192.EnergyCalculus

@[expose] public section

namespace CriticalCollapse.MassGap194

open Set Mg155 Cont180

/-- Graph node MG-H1-ENERGY (WCC2 l.1037-1039): in the
setting of MG-GEOM (`Λ < 0`, `φ_d ∈ C³`, `ρ₀ ∈ (0,R]`, `𝔪(φ_d,ρ₀) < 1`, `δ := 1 - 𝔪(φ_d,ρ₀)`,
Bondi chart `Φ = (u_B, r)` on `Δ_p ⊆ D` with `∂_v r > 0`), at every Bondi point
`(u,r) = Φ(p)`, `p ∈ Δ_p ∩ D_{ρ₀}`: `∫₀^r s X(u,s)² ds ≤ m(u,r)/δ ≤ 1/δ`, the integral along
the radial section `{u} × [0,r]` of the Bondi domain. -/
theorem mgH1Energy {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hφd : ContDiffOn ℝ 3 φd (Icc 0 R)) {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R)
    (hm : Elem.dataMass Λ R φd ρ₀ < 1) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    {a : ℝ} (ha : 0 < a) (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) :
    let δ := 1 - Elem.dataMass Λ R φd ρ₀
    ∀ p ∈ deltaP a, p.2 ≤ 2 * ρ₀ →
      let q := chartMap (uB D r) r p
      (∫ s in (0 : ℝ)..q.2, s * bondiX D r φ a (q.1, s) ^ 2) ≤ bondiMass Λ D Ω2 r a q / δ ∧
        bondiMass Λ D Ω2 r a q / δ ≤ 1 / δ := by
  intro δ p hp hp2 q
  obtain ⟨hδ, -, hreg⟩ := SmallA150.mgReg hΛ hφd hρ₀ hm h
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h ha hDp hv
  have hMC := mgBondiEq_mass_centre hΛ h hDp hv
  obtain ⟨u, v⟩ := p
  have hpm := mem_deltaP_iff.1 hp
  simp only at hpm hp2
  have hmemS : ∀ t ∈ Icc u v, ((u, t) : ℝ × ℝ) ∈ deltaP a := fun t ht =>
    mem_deltaP_iff.2 ⟨hpm.1, ht.1, ht.2.trans hpm.2.2.1, hpm.2.2.2⟩
  have huv : u ≤ v := hpm.2.1
  have hρu : r (u, u) = 0 :=
    ((h.2.2.2.2.2.2.1 (u, u) (hDp (hmemS u ⟨le_rfl, huv⟩))).2).mpr rfl
  set U := uB D r u with hU
  set ρ := r (u, v) with hρ
  have hq : q = (U, ρ) := rfl
  -- radial section points come from `{u} × [u,v]`
  have hrc : ContinuousOn (fun t => r (u, t)) (Icc u v) := fun t ht =>
    (dn_dr hs (hmemS t ht)).continuousWithinAt.comp
      ((continuous_const.prodMk continuous_id).continuousWithinAt) (fun t' ht' => hmemS t' ht')
  have hsec : ∀ s ∈ Icc 0 ρ, ∃ t ∈ Icc u v, chartMap (uB D r) r (u, t) = (U, s) := by
    intro s hs'
    have hs'' : s ∈ Icc (r (u, u)) (r (u, v)) := by rw [hρu]; exact hs'
    obtain ⟨t, ht, hts⟩ := intermediate_value_Icc huv hrc hs''
    exact ⟨t, ht, Prod.ext rfl hts⟩
  have hmapsB : MapsTo (fun s : ℝ => ((U, s) : ℝ × ℝ)) (Icc 0 ρ) (bondiImage D r a) := by
    intro s hs'
    obtain ⟨t, ht, e⟩ := hsec s hs'
    exact ⟨(u, t), hmemS t ht, e⟩
  have hρ0 : 0 ≤ ρ := by
    have hρd : ∀ t ∈ Icc u v, HasDerivWithinAt (fun s => r (u, s))
        (partialV (deltaP a) r (u, t)) (Icc u v) t :=
      fun t ht => line_deriv (dn_dr hs (hmemS t ht)) hmemS
    have := mono_Icc hρd (fun t ht => (hAS _ (hmemS t ht)).2.2.le) ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
    simpa [hρu] using this
  -- the inverse chart
  set Ψ := Function.invFunOn (chartMap (uB D r) r) (deltaP a) with hΨdef
  have hmapsΨ : MapsTo Ψ (bondiImage D r a) (deltaP a) :=
    (surjOn_image (chartMap (uB D r) r) (deltaP a)).mapsTo_invFunOn
  -- continuity of `X` along the section
  have hXeq : EqOn (bondiX D r φ a)
      (fun q' => partialV (deltaP a) φ (Ψ q') / partialV (deltaP a) r (Ψ q'))
      (bondiImage D r a) := by
    rintro _ ⟨p', hp', rfl⟩
    simp only [hΨdef, left_inv hΛ h ha hDp hv hp']
    exact val_X hΛ h ha hDp hv hp'
  have hXc0 : ContinuousOn (fun p' => partialV (deltaP a) φ p' / partialV (deltaP a) r p')
      (deltaP a) := fun p' hp' =>
    (dn_dφv hs hp').continuousWithinAt.div (dn_dA hs hp').continuousWithinAt
      (hAS p' hp').2.2.ne'
  have hXc : ContinuousOn (bondiX D r φ a) (bondiImage D r a) :=
    ((hXc0.comp hΨ.continuousOn hmapsΨ).congr hXeq)
  have hXline : ContinuousOn (fun s => bondiX D r φ a (U, s)) (Icc 0 ρ) :=
    hXc.comp (continuous_const.prodMk continuous_id).continuousOn hmapsB
  -- mass along the section
  have hmD : ∀ q' ∈ bondiImage D r a,
      DifferentiableWithinAt ℝ (bondiMass Λ D Ω2 r a) (bondiImage D r a) q' := by
    intro q' hq'
    have hp' := hmapsΨ hq'
    have dmD : DifferentiableWithinAt ℝ (hawkingMass Λ D Ω2 r) (deltaP a) (Ψ q') :=
      (dn_mass_diff hs hp').congr (fun x hx => mD hΛ h ha hDp hv hx) (mD hΛ h ha hDp hv hp')
    exact dmD.comp q' (hΨ q' hq') hmapsΨ
  have hmderiv : ∀ s ∈ Icc 0 ρ, HasDerivWithinAt (fun s => bondiMass Λ D Ω2 r a (U, s))
      (2 * s * (bondiGamBar D r a (U, s) / bondiGam D Ω2 r a (U, s)) *
        bondiX D r φ a (U, s) ^ 2) (Icc 0 ρ) s := by
    intro s hs'
    have := line_deriv (hmD _ (hmapsB hs')) hmapsB
    rwa [clause_B5 hΛ h ha hDp hv _ (hmapsB hs')] at this
  have hmval : ∀ s ∈ Icc 0 ρ, ∃ t ∈ Icc u v,
      bondiMass Λ D Ω2 r a (U, s) = hawkingMass Λ D Ω2 r (u, t) := by
    intro s hs'
    obtain ⟨t, ht, e⟩ := hsec s hs'
    refine ⟨t, ht, ?_⟩
    rw [← e]
    simp only [bondiMass, bondiPullback, left_inv hΛ h ha hDp hv (hmemS t ht)]
  have hgap : ∀ s ∈ Icc 0 ρ, bondiMass Λ D Ω2 r a (U, s) ≤ 1 - δ := by
    intro s hs'
    obtain ⟨t, ht, e⟩ := hmval s hs'
    rw [e]
    exact (hreg _ (hDp (hmemS t ht)) (ht.2.trans hp2)).2.2.2
  have hcentre : bondiMass Λ D Ω2 r a (U, 0) = 0 := by
    have e : chartMap (uB D r) r (u, u) = (U, 0) := Prod.ext rfl hρu
    rw [← e]
    simp only [bondiMass, bondiPullback, left_inv hΛ h ha hDp hv (hmemS u ⟨le_rfl, huv⟩)]
    rw [hMC.1 _ (hmemS u ⟨le_rfl, huv⟩), (hMC.2 u ⟨hpm.1, hpm.2.2.2⟩).1,
      (hMC.2 u ⟨hpm.1, hpm.2.2.2⟩).2, hρu]
    norm_num
  -- integrate `∂_r m ≥ δ r X²`
  have hint := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
    (φ := fun s => δ * (s * bondiX D r φ a (U, s) ^ 2)) hρ0
    (fun s hs' => (hmderiv s hs').continuousWithinAt)
    (fun s hs' => ((hmderiv s (Ioo_subset_Icc_self hs')).hasDerivAt
      (Icc_mem_nhds hs'.1 hs'.2)).hasDerivWithinAt)
    ((continuousOn_const.mul (continuousOn_id.mul (hXline.pow 2))).integrableOn_Icc)
    (fun s hs' => by
      have hs1 : s ∈ Icc 0 ρ := Ioo_subset_Icc_self hs'
      have := MassGap192.mgH1Energy_bondiDerivativeLowerBound (Λ := Λ) (δ := δ)
        (rad := s) (m := bondiMass Λ D Ω2 r a (U, s)) (gamBar := bondiGamBar D r a (U, s))
        (gam := bondiGam D Ω2 r a (U, s)) (x := bondiX D r φ a (U, s))
        (mdot := 2 * s * (bondiGamBar D r a (U, s) / bondiGam D Ω2 r a (U, s)) *
          bondiX D r φ a (U, s) ^ 2) hs1.1 (hgap s hs1)
        (clause_B6 hΛ h ha hDp hv _ (hmapsB hs1)) rfl
      simpa [mul_assoc] using this)
  rw [hcentre, sub_zero, intervalIntegral.integral_const_mul] at hint
  have hmq : bondiMass Λ D Ω2 r a q ≤ 1 - δ := hgap ρ ⟨hρ0, le_rfl⟩
  have hδle : δ ≤ 1 := by
    have := (hreg _ (hDp hp) hp2).2.2.1
    have h' := hgap 0 ⟨le_rfl, hρ0⟩
    rw [hcentre] at h'; linarith
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hδ]
    change (∫ s in (0 : ℝ)..ρ, s * bondiX D r φ a (U, s) ^ 2) * δ ≤
      bondiMass Λ D Ω2 r a (U, ρ)
    linarith
  · apply div_le_div_of_nonneg_right _ hδ.le
    have : 0 ≤ δ := hδ.le
    linarith
