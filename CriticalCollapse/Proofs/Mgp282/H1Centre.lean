module

public import CriticalCollapse.Proofs.Mgv242.QuarticIntegrated
public import CriticalCollapse.Proofs.Mgp282.Weights

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set Filter Topology Mg155 Cont180

/-- Graph node MG-H1#transport (MASS-GAP L381–383): the first radial
ψ jet is zero at the centre and tends to zero within the full Bondi domain.
This reuses the landed centre-inclusive source carrier, rather than extending
the off-centre Ψ carrier by a new regularity premise. -/
theorem mgH1Transport_centre {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {a : ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (ha : 0 < a)
    (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p)
    {q : ℝ × ℝ} (hq : q ∈ bondiImage D r a) (hr : q.2 = 0) :
    partialV (bondiImage D r a) (Mgv242.bondiPsi D r φ a) q = 0 ∧
      Tendsto (partialV (bondiImage D r a) (Mgv242.bondiPsi D r φ a))
        (𝓝[bondiImage D r a] q) (𝓝 0) := by
  have he := Mgv242.bondiPsi_partialV_eq (φ := φ) hΛ h ha hDp hv hq
  have hz : partialV (bondiImage D r a) (Mgv242.bondiPsi D r φ a) q = 0 := by
    rw [he, hr]
    norm_num
  refine ⟨hz, ?_⟩
  have hc := Mgv242.bondiPsi_partialV_continuousOn (φ := φ) hΛ h ha hDp hv q hq
  change Tendsto _ (𝓝[bondiImage D r a] q) (𝓝 (partialV (bondiImage D r a) (Mgv242.bondiPsi D r φ a) q)) at hc
  rwa [hz] at hc

/-- Graph node MG-H1#transport (MASS-GAP L383): the second apparently
singular density has a continuous polynomial extension to the centre,
`∂_r(ψ²)/r² = 3X² + 2rX∂_rX`. -/
theorem mgH1Transport_density_two {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {a : ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (ha : 0 < a)
    (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p) :
    let U := bondiImage D r a
    let X := bondiX D r φ a
    let ps := Mgv242.bondiPsi D r φ a
    (∀ q ∈ U, 0 < q.2 → partialV U (fun t => ps t ^ 2) q / q.2 ^ 2 =
      3 * X q ^ 2 + 2 * q.2 * X q * partialV U X q) ∧
    ContinuousOn (fun q => 3 * X q ^ 2 + 2 * q.2 * X q * partialV U X q) U := by
  dsimp only
  let U := bondiImage D r a
  let X := bondiX D r φ a
  let ps := Mgv242.bondiPsi D r φ a
  refine ⟨?_, ?_⟩
  · intro q hq hr
    obtain ⟨p, hp, rfl⟩ := hq
    have hu := Mgv242.bondiImage_uniqueDiffWithinAt hΛ h ha hDp hv hp
    have hd := Mgv242.bondiPsi_differentiableWithinAt (φ := φ) hΛ h ha hDp hv (mem_image_of_mem _ hp)
    rw [DoubleNull.partialV_sq hu hd,
      Mgv242.bondiPsi_partialV_eq (φ := φ) hΛ h ha hDp hv (mem_image_of_mem _ hp)]
    unfold Mgv242.bondiPsi
    rw [power_threeHalves hr, ← Real.sqrt_eq_rpow]
    have hs := Real.sq_sqrt hr.le
    have hr0 := hr.ne'
    field_simp
    rw [hs]
  · have hXc : ContinuousOn X U := fun q hq =>
      (Mgv242.bondiX_differentiableWithinAt (φ := φ) hΛ h ha hDp hv hq).continuousWithinAt
    have hXr := Mgv242.bondiX_partialV_continuousOn (φ := φ) hΛ h ha hDp hv
    exact (continuousOn_const.mul (hXc.pow 2)).add
      (((continuousOn_const.mul continuous_snd.continuousOn).mul hXc).mul hXr)

end CriticalCollapse.Mgp282
