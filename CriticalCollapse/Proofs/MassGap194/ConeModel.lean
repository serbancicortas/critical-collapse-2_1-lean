module

public import CriticalCollapse.Proofs.MassGap194.ConeTrace

@[expose] public section

namespace CriticalCollapse.MassGap194

open Set Mg155 Cont180 MeasureTheory Filter Topology

/-- `Ψ` only depends on `w` near interior points: if `w₁ = w₂` on `(0,L)` then the derivatives
of `r^{3/2} ∂_r w` agree there. -/
lemma deriv_dataConePsi_congr {L : ℝ} {w₁ w₂ : ℝ → ℝ} (hw : EqOn w₁ w₂ (Ioo 0 L)) {x : ℝ}
    (hx : x ∈ Ioo 0 L) :
    deriv (MassGap192.dataConePsi L w₁) x = deriv (MassGap192.dataConePsi L w₂) x := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  unfold MassGap192.dataConePsi
  have hn : Icc 0 L ∈ 𝓝 y := Icc_mem_nhds hy.1 hy.2
  have he : w₁ =ᶠ[𝓝 y] w₂ := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
    exact hw hz
  rw [derivWithin_of_mem_nhds hn, derivWithin_of_mem_nhds hn, he.deriv_eq]

/-- Graph node MG-PSIp#data-cone-initial: for `Λ < 0`,
`φ_d ∈ C³([0,R])`, any development and the Bondi chart on `Δ_p = Δ(0,a) ∖ {(a,a)} ⊆ D`
(`∂_v r > 0`), on the data cone `C = {u_B = 0}`, `0 < r < L := a/2` (`a = u*`), with
`f := γ̄X` (`X = φ_d'`, (B1-out) `Y = ½ avg_r(γ̄X)`, `w = Y + (γ̄/2)X`):
`X(0,r) = φ_d'(r)`; `f ∈ C²([0,L])`; `∂_r² avg_r f = ∫₀¹ t² f''(rt)(2√t)⁻¹ dt` and it is
bounded; `w(0,r) = ½ avg_r f + ½ f` and `∂_r Ψ(0,r) = O(√r)` with `Ψ = r^{3/2} ∂_r w`
(tangential derivatives of the cone traces); and
`I_Ψ^C = ∫₀^{L} r^{-σ} (∂_r Ψ)²(0,r) dr < ∞` for `0 ≤ σ ≤ 1`. -/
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
    (∃ C, ∀ s ∈ Ioo 0 L, |deriv (deriv (MassGap192.radialAverage f)) s| ≤ C) ∧
    (∃ C, ∀ s ∈ Ioo 0 L, |deriv (MassGap192.dataConePsi L w) s| ≤ C * Real.sqrt s) ∧
    (∀ σ ∈ Icc (0 : ℝ) 1, IntervalIntegrable
      (fun s => s ^ (-σ) * (deriv (MassGap192.dataConePsi L w) s) ^ 2) volume 0 L) := by
  intro L f w
  have hL : 0 < L := by simp only [L]; linarith
  have haR := a_le_two_R h ha hDp
  have hLR : L ≤ R := by simp only [L]; linarith
  have hR : 0 < R := h.1
  have hcv := fun s (hs : s ∈ Icc 0 L) => cone_values (φ := φ) hΛ h ha hDp hv hs
  -- `f = G φ_d'` on `[0,L]` with `G` a primitive of a `C¹` function
  set G : ℝ → ℝ := fun s => 1 + 2 * |Λ| * ∫ t in (0 : ℝ)..s, Ω2 (0, 2 * t) * t
  have hOm : ∀ t ∈ Icc 0 R, Elem.dataOmega2 R φd t = Ω2 (0, 2 * t) := fun t ht => by
    rw [Gt06b.gt06_coneOmegaFormula h ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      show 2 * t / 2 = t by ring]
    rfl
  have hfG : EqOn f (fun s => G s * derivWithin φd (Icc 0 R) s) (Icc 0 L) := by
    intro s hs
    obtain ⟨-, hX, hgb⟩ := hcv s hs
    simp only [f, G, hX, hgb]
    congr 3
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [uIcc_of_le hs.1] at ht
    simp only [hOm t ⟨ht.1, ht.2.trans (hs.2.trans hLR)⟩]
  have hOm3 := Gt06b.gt06_coneOmegaContDiffOnThree h hφd
  have hg1 : ContDiffOn ℝ 1 (fun t => Ω2 (0, 2 * t) * t) (Icc 0 L) := by
    have hcomp : ContDiffOn ℝ 3 ((fun v => Ω2 (0, v)) ∘ fun t : ℝ => 2 * t) (Icc 0 L) :=
      hOm3.comp (contDiff_const.mul contDiff_id).contDiffOn
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    exact (hcomp.of_le (by norm_num)).mul contDiffOn_id
  have hG2 : ContDiffOn ℝ 2 G (Icc 0 L) :=
    contDiffOn_const.add (contDiffOn_const.mul (primitive_contDiffOn_two hL hg1))
  have hφ2 : ContDiffOn ℝ 2 (derivWithin φd (Icc 0 R)) (Icc 0 L) :=
    (hφd.derivWithin (uniqueDiffOn_Icc hR) (by norm_num)).mono (Icc_subset_Icc le_rfl hLR)
  have hf2 : ContDiffOn ℝ 2 f (Icc 0 L) := (hG2.mul hφ2).congr hfG
  -- the cone trace of `w`
  have hw : ∀ s ∈ Ioc 0 L, w s = 1 / 2 * MassGap192.radialAverage f s + 1 / 2 * f s := by
    intro s hs
    have hsI : s ∈ Icc 0 L := ⟨hs.1.le, hs.2⟩
    have hmem := (hcv s hsI).1
    have havg := clause_avg hΛ h ha hDp hv _ hmem hs.1
    have hY : bondiW D r φ a (0, s) = bondiY D r φ a (0, s) +
        1 / 2 * bondiGamBar D r a (0, s) * bondiX D r φ a (0, s) := by
      simp only [bondiY]; ring
    simp only [w, hY, havg, f, MassGap192.radialAverage]
    ring
  obtain ⟨c1, c2, ⟨C, hC⟩, c4⟩ := mgPsiPDataConeInitial_core hL hf2
  set w₀ : ℝ → ℝ := fun s => 1 / 2 * MassGap192.radialAverage f s + 1 / 2 * f s
  have hww : EqOn w w₀ (Ioo 0 L) := fun s hs => hw s ⟨hs.1, hs.2.le⟩
  refine ⟨fun s hs => (hcv s hs).2.1, hf2, hw, c1, c2, ⟨C, fun s hs => ?_⟩, fun σ hσ => ?_⟩
  · rw [deriv_dataConePsi_congr hww hs]; exact hC s hs
  · have h4 := c4 σ hσ
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le] at h4 ⊢
    refine h4.congr_fun (fun s hs => ?_) measurableSet_Ioo
    simp only [deriv_dataConePsi_congr hww hs]

end CriticalCollapse.MassGap194
