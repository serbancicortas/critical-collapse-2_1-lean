module

public import CriticalCollapse.Proofs.PsiP199.ConeBounds
public import CriticalCollapse.Proofs.MassGap194.ConeModel

@[expose] public section

namespace CriticalCollapse.PsiP199

open Set Mg155 Cont180 MeasureTheory Filter Topology
open CriticalCollapse.MassGap194

/-- Graph node MG-PSIp#data-cone-initial (CONSTANT_SCOPE
`I_Ψ^C ≤ C(‖φ_d‖_{C³}, |Λ|, R)`): for `Λ < 0`, `φ_d ∈ C³([0,R])`, any development and the Bondi
chart on `Δ_p = Δ(0,a) ∖ {(a,a)} ⊆ D` (`∂_v r > 0`), on the data cone `C = {u_B = 0}`,
`0 < r < L := a/2` (`a = u*`), with `f := γ̄X` (`X = φ_d'`, (B1-out) `Y = ½ avg_r(γ̄X)`,
`w = Y + (γ̄/2)X`): `X(0,r) = φ_d'(r)`; `f ∈ C²([0,L])`; `w = ½ avg_r f + ½ f`;
`∂_r² avg_r f = ∫₀¹ t² f''(rt)(2√t)⁻¹ dt` and `|∂_r² avg_r f| ≤ C(‖φ_d‖_{C³}, |Λ|, R)`;
`|∂_rΨ(0,r)| ≤ C(‖φ_d‖_{C³}, |Λ|, R) √r` with `Ψ = r^{3/2} ∂_r w`; and, for `0 ≤ σ ≤ 1`,
`I_Ψ^C = ∫₀^{L} r^{-σ} (∂_rΨ)²(0,r) dr` is finite (the integrand is interval integrable) and
`I_Ψ^C ≤ dataConeInitialBound ‖φ_d‖_{C³} |Λ| R`, a function of exactly these three data. -/
theorem mgPsiPDataConeInitial {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hΛ : Λ < 0) (hφd : ContDiffOn ℝ 3 φd (Icc 0 R))
    (h : IsDevelopment k Λ R φd D Ω2 r φ) {a : ℝ} (ha : 0 < a) (hDp : deltaP a ⊆ D)
    (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) :
    let L := a / 2
    let f := fun s => bondiGamBar D r a (0, s) * bondiX D r φ a (0, s)
    let w := fun s => bondiW D r φ a (0, s)
    (∀ s ∈ Icc 0 L, bondiX D r φ a (0, s) = derivWithin φd (Icc 0 R) s) ∧
    ContDiffOn ℝ 2 f (Icc 0 L) ∧
    (∀ s ∈ Ioc 0 L, w s = 1 / 2 * MassGap192.radialAverage f s + 1 / 2 * f s) ∧
    (∀ s ∈ Ioo 0 L, deriv (deriv (MassGap192.radialAverage f)) s =
        ∫ t in (0 : ℝ)..1, t ^ 2 * derivWithin (derivWithin f (Icc 0 L)) (Icc 0 L) (s * t) *
          (2 * Real.sqrt t)⁻¹) ∧
    (∀ s ∈ Ioo 0 L, |deriv (deriv (MassGap192.radialAverage f)) s| ≤
        dataConeAvgBound (c3Norm R φd) |Λ| R) ∧
    (∀ s ∈ Ioo 0 L, |deriv (MassGap192.dataConePsi L w) s| ≤
        dataConePsiBound (c3Norm R φd) |Λ| R * Real.sqrt s) ∧
    (∀ σ ∈ Icc (0 : ℝ) 1, IntervalIntegrable
      (fun s => s ^ (-σ) * (deriv (MassGap192.dataConePsi L w) s) ^ 2) volume 0 L) ∧
    (∀ σ ∈ Icc (0 : ℝ) 1, ∫ s in (0 : ℝ)..L,
      s ^ (-σ) * (deriv (MassGap192.dataConePsi L w) s) ^ 2 ≤
        dataConeInitialBound (c3Norm R φd) |Λ| R) := by
  intro L f w
  obtain ⟨c1, c2, c3, c4, -, -, -⟩ := MassGap194.mgPsiPDataConeInitial hΛ hφd h ha hDp hv
  have hL : 0 < L := by simp only [L]; linarith
  have haR := a_le_two_R h ha hDp
  have hLR : L ≤ R := by simp only [L]; linarith
  have hR : 0 < R := h.1
  have hcv := fun s (hs : s ∈ Icc 0 L) => cone_values (φ := φ) hΛ h ha hDp hv hs
  have hfG : EqOn f (fun s => (1 + 2 * |Λ| * ∫ t in (0 : ℝ)..s, Elem.dataOmega2 R φd t * t) *
      derivWithin φd (Icc 0 R) s) (Icc 0 L) := fun s hs => by
    obtain ⟨-, hX, hgb⟩ := hcv s hs
    simp only [f, hX, hgb]
  obtain ⟨hb1, hb2⟩ := cone_f_bounds hR hL hLR (abs_nonneg Λ) hφd hfG
  obtain ⟨hav, hpsi⟩ := core_explicit hL hLR c2 hb1 hb2
  set w₀ : ℝ → ℝ := fun s => 1 / 2 * MassGap192.radialAverage f s + 1 / 2 * f s
  have hww : EqOn w w₀ (Ioo 0 L) := fun s hs => c3 s ⟨hs.1, hs.2.le⟩
  have hPsi : ∀ s ∈ Ioo 0 L, |deriv (MassGap192.dataConePsi L w) s| ≤
      dataConePsiBound (c3Norm R φd) |Λ| R * Real.sqrt s := fun s hs => by
    rw [deriv_dataConePsi_congr hww hs]
    exact hpsi s hs
  have hC2 : 0 ≤ dataConePsiBound (c3Norm R φd) |Λ| R ^ 2 := sq_nonneg _
  refine ⟨c1, c2, c3, c4, hav, hPsi, fun σ hσ => ?_, fun σ hσ => ?_⟩
  · exact (weighted_integral_bound hL (measurable_deriv _) hPsi hσ).1
  · refine ((weighted_integral_bound hL (measurable_deriv _) hPsi hσ).2).trans ?_
    unfold dataConeInitialBound
    exact mul_le_mul (mul_le_mul_of_nonneg_left (max_le_max le_rfl hLR) hC2) hLR hL.le
      (mul_nonneg hC2 (zero_le_one.trans (le_max_left 1 R)))

end CriticalCollapse.PsiP199
