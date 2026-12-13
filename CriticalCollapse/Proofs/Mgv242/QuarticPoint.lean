module

public import CriticalCollapse.Proofs.Mgv242.Psi

@[expose] public section
namespace CriticalCollapse.Mgv242
open Set Filter Topology Mgd230 MeasureTheory Mg155 Cont180

lemma bondiPsi_sq {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ} {a : ℝ} {q : ℝ × ℝ} (hq : 0 ≤ q.2) :
    bondiPsi D r φ a q ^ 2 = q.2 ^ 3 * bondiX D r φ a q ^ 2 := by
  unfold bondiPsi
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hq]
  norm_num

section
variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0) {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
  (hd : IsDevelopment k Λ R φd D Ω r φ) (ha : 0 < a)
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
include hΛ hρ₀ hm hd ha hDp hv ha2

/-- Graph node MG-H1#quartic (MASS-GAP L400-402, Step 4), pointwise identity: at every Bondi
point with `r > 0`, `ψ ∂_rψ (∂_r²γ̄ - ∂_rγ̄/r) = (|Λ|γ/(4r)) ∂_r(ψ⁴)`. -/
lemma quartic_identity {q : ℝ × ℝ} (hq : q ∈ bondiImage D r a) (hq0 : 0 < q.2) :
    bondiPsi D r φ a q *
        partialV (bondiImage D r a) (bondiPsi D r φ a) q *
        (partialV (bondiImage D r a) (partialV (bondiImage D r a) (bondiGamBar D r a)) q -
          partialV (bondiImage D r a) (bondiGamBar D r a) q / q.2) =
      |Λ| * bondiGam D Ω r a q / (4 * q.2) *
        partialV (bondiImage D r a) (fun q' => bondiPsi D r φ a q' ^ 4) q := by
  obtain ⟨p, hp, rfl⟩ := hq
  have hg := mgGeom_noC3 hΛ hρ₀ hm hd ha hDp hv p hp ((Mg155.mem_deltaP_iff.1 hp).2.2.1.trans ha2)
  have hB3 := hg.2.2.2.1.2.1
  have hB32 := hg.2.2.2.2.2
  have hUD := bondiImage_uniqueDiffWithinAt hΛ hd ha hDp hv hp
  have hψd := bondiPsi_differentiableWithinAt (φ := φ) hΛ hd ha hDp hv (mem_image_of_mem _ hp)
  have hpow := partialV_comp_real (h := fun x : ℝ => x ^ 4) (h' := 4 * bondiPsi D r φ a
    (chartMap (uB D r) r p) ^ 3) hUD (hasDerivAt_pow 4 _) hψd
  have e2 : (chartMap (uB D r) r p).2 = r p := rfl
  rw [hpow, hB3, hB32]
  have hs := bondiPsi_sq (D := D) (r := r) (φ := φ) (a := a) (q := chartMap (uB D r) r p)
    hq0.le
  set ρ := (chartMap (uB D r) r p).2
  set ψ := bondiPsi D r φ a (chartMap (uB D r) r p)
  set γ := bondiGam D Ω r a (chartMap (uB D r) r p)
  set X := bondiX D r φ a (chartMap (uB D r) r p)
  set dψ := partialV (bondiImage D r a) (bondiPsi D r φ a) (chartMap (uB D r) r p)
  have hρ0 : ρ ≠ 0 := hq0.ne'
  have : ψ ^ 3 = ψ * (ρ ^ 3 * X ^ 2) := by rw [← hs]; ring
  rw [this]
  field_simp
  ring

/-- The pointwise geometric error bounds of MG-H1#quartic (MASS-GAP L408-409, Step 6): for a Bondi
point with `0 < r ≤ r_*` (`δ := 1 - 𝔪(φ_d,ρ₀)`), `(3/2)∂_rγ̄ (∂_rψ)² ≤ (3|Λ|r_*²/δ)(∂_rψ)²/r`
and `(1/2)Gm ≤ (|Λ|r_*²/δ) ψ²/r³` with `Gm = ∂_rγ̄ ψ²/r²`. -/
lemma quartic_geometric {q : ℝ × ℝ} (hq : q ∈ bondiImage D r a) (hq0 : 0 < q.2)
    {rs : ℝ} (hrs : q.2 ≤ rs) (dψ : ℝ) :
    3 / 2 * partialV (bondiImage D r a) (bondiGamBar D r a) q * dψ ^ 2 ≤
      3 * |Λ| * rs ^ 2 / (1 - Elem.dataMass Λ R φd ρ₀) * dψ ^ 2 / q.2 ∧
    1 / 2 * (partialV (bondiImage D r a) (bondiGamBar D r a) q *
        bondiPsi D r φ a q ^ 2 / q.2 ^ 2) ≤
      |Λ| * rs ^ 2 / (1 - Elem.dataMass Λ R φd ρ₀) * bondiPsi D r φ a q ^ 2 / q.2 ^ 3 := by
  obtain ⟨p, hp, rfl⟩ := hq
  have hg := mgGeom_noC3 hΛ hρ₀ hm hd ha hDp hv p hp ((Mg155.mem_deltaP_iff.1 hp).2.2.1.trans ha2)
  have hge := hg.2.2.2.1
  have hδ : 0 < 1 - Elem.dataMass Λ R φd ρ₀ := (Mg155.mgReg_regularRegion hΛ hd hρ₀ hm).1
  set δ := 1 - Elem.dataMass Λ R φd ρ₀
  set ρ := (chartMap (uB D r) r p).2 with hρ
  have hle : partialV (bondiImage D r a) (bondiGamBar D r a) (chartMap (uB D r) r p) ≤
      2 * |Λ| * ρ / δ := by
    have := hge.2.2
    rw [← hge.2.1] at this
    exact this
  have hΛa := abs_nonneg Λ
  have hrs0 : 0 < rs := hq0.trans_le hrs
  have h1 : 2 * |Λ| * ρ / δ ≤ 2 * |Λ| * rs ^ 2 / (δ * ρ) := by
    rw [div_le_div_iff₀ hδ (by positivity)]
    have hsq : ρ ^ 2 ≤ rs ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsq (mul_nonneg hΛa hδ.le)]
  have hc := hle.trans h1
  constructor
  · have hb : 3 / 2 * partialV (bondiImage D r a) (bondiGamBar D r a) (chartMap (uB D r) r p) *
        dψ ^ 2 ≤ 3 / 2 * (2 * |Λ| * rs ^ 2 / (δ * ρ)) * dψ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) (sq_nonneg _)
    refine hb.trans (le_of_eq ?_)
    ring
  · have hb : 1 / 2 * (partialV (bondiImage D r a) (bondiGamBar D r a) (chartMap (uB D r) r p) *
          bondiPsi D r φ a (chartMap (uB D r) r p) ^ 2 / ρ ^ 2) ≤
        1 / 2 * (2 * |Λ| * rs ^ 2 / (δ * ρ) *
          bondiPsi D r φ a (chartMap (uB D r) r p) ^ 2 / ρ ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    refine hb.trans (le_of_eq ?_)
    ring

end
end CriticalCollapse.Mgv242
