module

public import CriticalCollapse.Proofs.MassGap194.GeomLine
public import CriticalCollapse.Proofs.SmallA150.MgReg

@[expose] public section

namespace CriticalCollapse.MassGap194

open Set Mg155 Cont180

/-- Graph node MG-GEOM (WCC2 l.994-1011): for `Λ < 0`,
`φ_d ∈ C³([0,R])`, `ρ₀ ∈ (0,R]` with `𝔪(φ_d,ρ₀) < 1`, `δ := 1 - 𝔪(φ_d,ρ₀)` (MG-REG), any
development and the Bondi chart `Φ = (u_B, r)` of MG-BONDI-GAUGE on `Δ_p ⊆ D` with `∂_v r > 0`:
at every Bondi point `q = Φ(p)`, `p ∈ Δ_p ∩ D_{ρ₀}` (`v ≤ 2ρ₀`),
`e^{2λ} ≤ (δ + |Λ| r²)⁻¹` (with `e^{2λ} = γ/(2γ̄)`, WCC2 l.911), `1 ≤ γ̄ ≤ 1 + |Λ| r²/δ`,
`2 ≤ γ ≤ 2/δ`, `0 ≤ ∂_r γ̄ = |Λ| r γ ≤ 2|Λ| r/δ` and `0 ≤ ∂_r² γ̄ = |Λ| γ (1 + r² X²)`;
all Bondi partials are taken within `Φ(Δ_p)` as in MG-BONDI-EQ. -/
theorem mgGeom {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hφd : ContDiffOn ℝ 3 φd (Icc 0 R)) {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R)
    (hm : Elem.dataMass Λ R φd ρ₀ < 1) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    {a : ℝ} (ha : 0 < a) (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) :
    let δ := 1 - Elem.dataMass Λ R φd ρ₀
    ∀ p ∈ deltaP a, p.2 ≤ 2 * ρ₀ →
      let q := chartMap (uB D r) r p
      bondiGam D Ω2 r a q / (2 * bondiGamBar D r a q) ≤ (δ + |Λ| * q.2 ^ 2)⁻¹ ∧
      (1 ≤ bondiGamBar D r a q ∧ bondiGamBar D r a q ≤ 1 + |Λ| * q.2 ^ 2 / δ) ∧
      (2 ≤ bondiGam D Ω2 r a q ∧ bondiGam D Ω2 r a q ≤ 2 / δ) ∧
      (0 ≤ partialV (bondiImage D r a) (bondiGamBar D r a) q ∧
        partialV (bondiImage D r a) (bondiGamBar D r a) q = |Λ| * q.2 * bondiGam D Ω2 r a q ∧
        |Λ| * q.2 * bondiGam D Ω2 r a q ≤ 2 * |Λ| * q.2 / δ) ∧
      (0 ≤ partialV (bondiImage D r a) (partialV (bondiImage D r a) (bondiGamBar D r a)) q ∧
        partialV (bondiImage D r a) (partialV (bondiImage D r a) (bondiGamBar D r a)) q =
          |Λ| * bondiGam D Ω2 r a q * (1 + q.2 ^ 2 * bondiX D r φ a q ^ 2)) := by
  intro δ p hp hp2 q
  obtain ⟨hδ, -, hreg⟩ := SmallA150.mgReg hΛ hφd hρ₀ hm h
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h ha hDp hv
  have hMC := mgBondiEq_mass_centre hΛ h hDp hv
  obtain ⟨u, v⟩ := p
  have hpm := mem_deltaP_iff.1 hp
  simp only at hpm hp2
  have hmemS : ∀ t ∈ Icc u v, ((u, t) : ℝ × ℝ) ∈ deltaP a := fun t ht =>
    mem_deltaP_iff.2 ⟨hpm.1, ht.1, ht.2.trans hpm.2.2.1, hpm.2.2.2⟩
  have hmaps : MapsTo (fun t : ℝ => ((u, t) : ℝ × ℝ)) (Icc u v) (deltaP a) := hmemS
  have huv : u ≤ v := hpm.2.1
  have hρu : r (u, u) = 0 :=
    ((h.2.2.2.2.2.2.1 (u, u) (hDp (hmemS u ⟨le_rfl, huv⟩))).2).mpr rfl
  have hρd : ∀ t ∈ Icc u v, HasDerivWithinAt (fun s => r (u, s))
      (partialV (deltaP a) r (u, t)) (Icc u v) t :=
    fun t ht => line_deriv (dn_dr hs (hmemS t ht)) hmaps
  have hρ'0 : ∀ t ∈ Icc u v, 0 ≤ partialV (deltaP a) r (u, t) :=
    fun t ht => (hAS _ (hmemS t ht)).2.2.le
  have hρ0 : ∀ t ∈ Icc u v, 0 ≤ r (u, t) := by
    intro t ht
    have := mono_Icc hρd hρ'0 ⟨le_rfl, huv⟩ ht ht.1
    simpa [hρu] using this
  have hcu := hMC.2 u ⟨hpm.1, hpm.2.2.2⟩
  have hR := geom_radial (Λ := Λ) (L := fun t => r (u, t) *
      bondiX D r φ a (chartMap (uB D r) r (u, t)) ^ 2 * partialV (deltaP a) r (u, t))
    (M := fun t => hawkingMass Λ D Ω2 r (u, t)) hδ huv hρd hρ0 hρ'0 hρu
    (fun t ht => by
      have hg := geom_dn hΛ h ha hDp hv (φ := φ) (hmemS t ht)
      have := line_deriv hg.1 hmaps
      rwa [hg.2.2.2.1] at this)
    (fun t ht => by
      have hg := geom_dn hΛ h ha hDp hv (φ := φ) (hmemS t ht)
      have := line_deriv (hg.2.1.log hg.2.2.1.ne') hmaps
      rwa [hg.2.2.2.2] at this)
    (fun t ht => by
      have := hρ0 t ht; have := hρ'0 t ht; positivity)
    (fun t ht => (geom_dn hΛ h ha hDp hv (φ := φ) (hmemS t ht)).2.2.1)
    (fun t ht => hMC.1 _ (hmemS t ht))
    (fun t ht => (hreg _ (hDp (hmemS t ht)) (ht.2.trans hp2)).2.2.2)
    hcu.1 hcu.2
  obtain ⟨h1, h2, h3⟩ := hR
  -- values at q
  have hmem : q ∈ bondiImage D r a := mem_image_of_mem _ hp
  have hgq : bondiGamBar D r a q = bondiGammabarB D r (u, v) := by
    simp only [q, bondiGamBar, bondiPullback, left_inv hΛ h ha hDp hv hp]
  have hGq : bondiGam D Ω2 r a q = bondiGammaB D Ω2 r (u, v) := by
    simp only [q, bondiGam, bondiPullback, left_inv hΛ h ha hDp hv hp]
  have hq2 : q.2 = r (u, v) := rfl
  have hdn := geom_dn hΛ h ha hDp hv (φ := φ) hp
  have hGpos := hdn.2.2.1
  have hB6 := hMC.1 _ hp
  have hgapp := hreg _ (hDp hp) hp2
  set g := bondiGammabarB D r (u, v) with hg_def
  set G := bondiGammaB D Ω2 r (u, v) with hG_def
  set ρ := r (u, v) with hρ_def
  have hρnn : 0 ≤ ρ := hρ0 v ⟨huv, le_rfl⟩
  have hΛa := abs_nonneg Λ
  have hden : 0 < δ + |Λ| * ρ ^ 2 := by positivity
  have hkey : G * (δ + |Λ| * ρ ^ 2) ≤ 2 * g := by
    have e : 2 * g = G * (1 - hawkingMass Λ D Ω2 r (u, v) + |Λ| * ρ ^ 2) := by
      rw [hB6]; field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith [hgapp.2.2.2]) hGpos.le
  have hgpos : 0 < g := by linarith
  have hGle : G ≤ 2 / δ := by
    rw [le_div_iff₀ hδ]
    have hg2 : g * δ ≤ δ + |Λ| * ρ ^ 2 := by
      have := mul_le_mul_of_nonneg_right h2 hδ.le
      have e : (1 + |Λ| * ρ ^ 2 / δ) * δ = δ + |Λ| * ρ ^ 2 := by
        have hδ0 : δ ≠ 0 := hδ.ne'
        field_simp
      linarith
    have : G * δ * (δ + |Λ| * ρ ^ 2) ≤ 2 * (δ + |Λ| * ρ ^ 2) := by nlinarith
    exact le_of_mul_le_mul_right this hden
  have hB3 := clause_B3 hΛ h ha hDp hv q hmem
  rw [hgq, hGq, hq2]
  rw [hq2] at hB3
  rw [hGq] at hB3
  refine ⟨?_, ⟨h1, h2⟩, ⟨h3, hGle⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ hden]
    exact hkey
  · rw [hB3]; positivity
  · exact hB3
  · have := mul_le_mul_of_nonneg_left hGle (mul_nonneg hΛa hρnn)
    calc |Λ| * ρ * G ≤ |Λ| * ρ * (2 / δ) := this
      _ = 2 * |Λ| * ρ / δ := by ring
  · -- second radial derivative
    set K : ℝ × ℝ → ℝ := fun p' => |Λ| * r p' * bondiGammaB D Ω2 r p' with hK
    have hEq : EqOn (partialV (bondiImage D r a) (bondiGamBar D r a))
        (bondiPullback D r a K) (bondiImage D r a) := by
      rintro _ ⟨p', hp', rfl⟩
      rw [clause_B3 hΛ h ha hDp hv _ (mem_image_of_mem _ hp')]
      simp only [K, bondiGam, bondiPullback, left_inv hΛ h ha hDp hv hp']
      rfl
    have dγD := hdn.2.1
    have dK : DifferentiableWithinAt ℝ K (deltaP a) (u, v) :=
      ((dn_dr hs hp).const_mul |Λ|).mul dγD
    have hpull := (pull_at hΛ h ha hDp hv hp dK).1
    have hlog : partialV (deltaP a) (fun q => Real.log (bondiGammaB D Ω2 r q)) (u, v) =
        G⁻¹ * partialV (deltaP a) (bondiGammaB D Ω2 r) (u, v) :=
      partialV_comp_real (hSU _ hp) (Real.hasDerivAt_log hGpos.ne') dγD
    have hdG : partialV (deltaP a) (bondiGammaB D Ω2 r) (u, v) =
        G * (ρ * bondiX D r φ a q ^ 2 * partialV (deltaP a) r (u, v)) := by
      rw [← hdn.2.2.2.2, hlog]; field_simp
    have hKv : partialV (deltaP a) K (u, v) =
        |Λ| * partialV (deltaP a) r (u, v) * G +
          |Λ| * ρ * (G * (ρ * bondiX D r φ a q ^ 2 * partialV (deltaP a) r (u, v))) := by
      rw [hK, DoubleNull.partialV_mul (hSU _ hp) ((dn_dr hs hp).const_mul |Λ|) dγD,
        GT03.partialV_const_mul |Λ| (hSU _ hp) (dn_dr hs hp), hdG]
    have hA := (hAS _ hp).2.2
    have hval : partialV (bondiImage D r a) (partialV (bondiImage D r a) (bondiGamBar D r a)) q =
        |Λ| * G * (1 + ρ ^ 2 * bondiX D r φ a q ^ 2) := by
      rw [Calc.partialV_congr hEq hmem]
      have e : chartMap (uB D r) r (u, v) = q := rfl
      rw [← e, hpull, hKv]
      field_simp
      ring
    refine ⟨?_, hval⟩
    rw [hval]; positivity

end CriticalCollapse.MassGap194
