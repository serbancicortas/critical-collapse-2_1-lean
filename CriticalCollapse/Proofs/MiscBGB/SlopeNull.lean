module

public import CriticalCollapse.Proofs.MiscBGB.SlopeWave
public import CriticalCollapse.Proofs.MiscBGB.SharpScalar

@[expose] public section

namespace CriticalCollapse.MiscBGB

open Set Gt36 BdBondi

/-- S2-SLOPE-E direct radial-null row (BDFAM-CLOSE section 2.2):
derive the U^-8 outgoing slope from primitive radius and scalar bounds.
Both mixed scalar bounds are proved from the solution equations here. -/
theorem radial_null_slope_of_jets {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    {Lambda U M : ℝ} (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    (hi : D ⊆ closure (interior D)) {p : ℝ × ℝ} (hp : p ∈ D)
    (hU : 0 < U) (hU1 : U ≤ 1) (hM : 1 ≤ M)
    (hr : M⁻¹ * U ≤ r p) (hru : |partialU D r p| ≤ M)
    (hrv : |partialV D r p| ≤ M)
    (hruv : |partialV D (partialU D r) p| ≤ M)
    (hrvv : |partialV D (partialV D r) p| ≤ M)
    (hpu : |partialU D phi p| ≤ M * U ^ (-1 : ℝ))
    (hpv : |partialV D phi p| ≤ M * U ^ (-1 / 2 : ℝ))
    (hpvv : |partialV D (partialV D phi) p| ≤ M * U ^ (-1 / 2 : ℝ))
    (hiv : |(partialV D r p)⁻¹| ≤ M * U ^ (-3 : ℝ))
    (hv : partialV D r p ≠ 0) :
    |partialV D (radial D r (partialU D phi)) p| ≤
      (3 * M ^ 6 + M ^ 6) * U ^ (-8 : ℝ) := by
  have hr0 : 0 < r p := (by positivity : 0 < M⁻¹ * U).trans_le hr
  have he : 2 * r p * partialV D (partialU D phi) p =
      -(partialU D r p * partialV D phi p + partialV D r p * partialU D phi p) := by
    rw [bdBondi_nullPhi_w hs hp (hi hp) hr0.ne']
    field_simp
  obtain ⟨hX, hY⟩ := null_mixed_bounds hU hU1 hM hr hru hrv hruv hrvv hpu hpv hpvv
    he (outgoing_null_wave_two hs hi hp)
  have ht1 : |partialV D (partialV D (partialU D phi)) p * (partialV D r p)⁻¹| ≤
      (3 * M ^ 6) * U ^ (-6 : ℝ) := by
    convert weighted_mul hU hY hiv using 1 <;> ring_nf
  have ht2 : |partialV D (partialU D phi) p * partialV D (partialV D r) p *
      (partialV D r p)⁻¹ ^ 2| ≤ M ^ 6 * U ^ (-8 : ℝ) := by
    have hr2 : |partialV D (partialV D r) p| ≤ M * U ^ (0 : ℝ) := by simpa using hrvv
    convert weighted_mul hU (weighted_mul hU hX hr2) (weighted_pow hU hiv 2) using 1 <;> ring_nf
  rw [outgoing_radial_null hs.2.1 (hs.2.2.2.1.of_le (by norm_num)) hs.2.2.2.2.1 hp hv]
  exact weighted_sub (weighted_weaken hU hU1 (by positivity) (by norm_num) ht1) ht2

end CriticalCollapse.MiscBGB
