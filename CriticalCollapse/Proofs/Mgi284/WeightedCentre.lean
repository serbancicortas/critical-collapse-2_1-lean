module

public import CriticalCollapse.Proofs.Mgp282.H1Centre

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology Mg155 Cont180 Mgv242 Mgp282

/-- Graph node `MG-H1-IMP#weighted-energy`:
the weighted transported energy r⁻ρ(∂rψ)² has a continuous centre-inclusive
extension given by r^(1-ρ)(3X/2+r∂rX)², and the existing carrier already agrees
with that extension. This supplies the vanishing endpoint energy for ρ<1. -/
theorem mgH1Imp_weightedJet_continuousOn {k : ℕ} {Λ R ρ : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (ha : 0 < a) (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
    (hρ : ρ < 1) :
    let U := bondiImage D r a
    let ps := bondiPsi D r φ a
    ContinuousOn (fun q => q.2 ^ (-ρ) * partialV U ps q ^ 2) U := by
  dsimp only
  let U := bondiImage D r a
  let X := bondiX D r φ a
  let ps := bondiPsi D r φ a
  have hXc : ContinuousOn X U := fun q hq =>
    (bondiX_differentiableWithinAt (φ := φ) hΛ hd ha hDp hv hq).continuousWithinAt
  have hXrc : ContinuousOn (partialV U X) U := bondiX_partialV_continuousOn (φ := φ) hΛ hd ha hDp hv
  have hc : ContinuousOn (fun q : ℝ × ℝ => q.2 ^ (1 - ρ) *
      (3 / 2 * X q + q.2 * partialV U X q) ^ 2) U :=
    (continuousOn_snd.rpow_const (fun _ _ => Or.inr (by linarith))).mul
      (((continuousOn_const.mul hXc).add (continuousOn_snd.mul hXrc)).pow 2)
  apply hc.congr
  intro q hq
  change q.2 ^ (-ρ) * partialV U ps q ^ 2 = q.2 ^ (1 - ρ) * (3 / 2 * X q + q.2 * partialV U X q) ^ 2
  have hq0 : 0 ≤ q.2 := by
    obtain ⟨p, hp, rfl⟩ := hq
    exact (hd.2.2.2.2.2.2.1 p (hDp hp)).1
  rcases eq_or_lt_of_le hq0 with he0 | hepos
  · have hz := (mgH1Transport_centre hΛ hd ha hDp hv hq he0.symm).1
    rw [hz, he0.symm, Real.zero_rpow (by linarith : (1 - ρ : ℝ) ≠ 0)]
    ring
  · have he := psi_deriv_sq_div (φ := φ) hΛ hd hDp hv hq hepos
    have he' := (div_eq_iff hepos.ne').mp he
    have hp : q.2 ^ (1 - ρ) = q.2 ^ (-ρ) * q.2 := by
      rw [show (1 - ρ : ℝ) = -ρ + 1 by ring, Real.rpow_add hepos, Real.rpow_one]
    rw [he', hp]
    ring

/-- Graph node `MG-H1-IMP#weighted-energy`:
the weighted transported energy equals zero at the centre and tends to zero
within the full source Bondi domain; no global smoothness is assumed. -/
theorem mgH1Imp_weightedJet_centre {k : ℕ} {Λ R ρ : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (ha : 0 < a) (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
    (hρ : ρ < 1) {q : ℝ × ℝ} (hq : q ∈ bondiImage D r a) (hr : q.2 = 0) :
    let U := bondiImage D r a
    let ps := bondiPsi D r φ a
    q.2 ^ (-ρ) * partialV U ps q ^ 2 = 0 ∧
    Tendsto (fun p => p.2 ^ (-ρ) * partialV U ps p ^ 2) (𝓝[U] q) (𝓝 0) := by
  dsimp only
  have hz : q.2 ^ (-ρ) * partialV (bondiImage D r a) (bondiPsi D r φ a) q ^ 2 = 0 := by
    rw [(mgH1Transport_centre hΛ hd ha hDp hv hq hr).1]
    ring
  refine ⟨hz, ?_⟩
  have hc := mgH1Imp_weightedJet_continuousOn (ρ := ρ) hΛ hd ha hDp hv hρ q hq
  change Tendsto _ (𝓝[bondiImage D r a] q) (𝓝 _) at hc
  simpa only [hz] using hc

end CriticalCollapse.Mgi284
