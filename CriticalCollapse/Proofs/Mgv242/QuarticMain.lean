module

public import CriticalCollapse.Proofs.Mgv242.QuarticBulk
public import CriticalCollapse.Proofs.Mgv242.Main

@[expose] public section
namespace CriticalCollapse.Mgv242
open Set Filter Topology Mgd230 MeasureTheory Mg155 Cont180

section
variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0) {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
  (hd : IsDevelopment k Λ R φd D Ω r φ)
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
  {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a) {A : ℝ}
  (hboot : ∀ q ∈ truncatedDomain D r u₀ u₁ a, |q.2 * bondiX D r φ a q| ≤ A)
include hΛ hρ₀ hm hd hDp hv ha2 hu h01 h1a hboot

lemma sliceInverse_outer : sliceInverse r u₀ a (r (u₀,a)) = a := by
  have hs := sliceInverse_spec hd hDp hv hu (x := r (u₀,a))
    ⟨(hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨hu.2.le, le_rfl⟩)).1, le_rfl⟩
  exact (radius_slice_strictMono hd hDp hv hu).injOn hs.1 ⟨hu.2.le, le_rfl⟩ hs.2

/-- Quartic bulk bound (MASS-GAP L410, Step 6) in the `du dr` form of the volume integral
`∬_{𝒟_{u₁,r_*}} E dVol = ∫_{u₀}^{u₁}∫₀^{r(χ_{u₀,r_*}(u))} E(u,r) dr du`:
`∬ |Λ|γψ⁴/(4r²) dVol ≤ |Λ|A²r_*²/δ²`. -/
lemma quartic_bulk :
    ∫ s in (uB D r u₀)..(uB D r u₁),
        ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s (r (u₀,a)),
          |Λ| * bondiGam D Ω r a (s, y) * bondiPsi D r φ a (s, y) ^ 4 / (4 * y ^ 2) ≤
      |Λ| * A ^ 2 * r (u₀,a) ^ 2 / (1 - Elem.dataMass Λ R φd ρ₀) ^ 2 := by
  have ha : 0 ≤ a := hu.1.trans hu.2.le
  have hm' := uB_strictMono hd hDp hΛ ha
  set δ := 1 - Elem.dataMass Λ R φd ρ₀ with hδdef
  have hδ : 0 < δ := (Mg155.mgReg_regularRegion hΛ hd hρ₀ hm).1
  have hrs0 : 0 ≤ r (u₀,a) :=
    (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨hu.2.le, le_rfl⟩)).1
  have hΛa := abs_nonneg Λ
  set s0 := uB D r u₀ with hs0
  set s1 := uB D r u₁ with hs1
  have hs01 : s0 ≤ s1 := hm'.monotoneOn ⟨hu.1, hu.2.le⟩ ⟨hu.1.trans h01, h1a.le⟩ h01
  set C := |Λ| * A ^ 2 * r (u₀,a) / (2 * δ) * (1 / δ) with hC
  have hC0 : 0 ≤ C := by positivity
  have hG : ∀ s ∈ Icc s0 s1,
      ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s (r (u₀,a)),
          |Λ| * bondiGam D Ω r a (s, y) * bondiPsi D r φ a (s, y) ^ 4 / (4 * y ^ 2) ≤ C := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    have htI : t ∈ Ico u₀ a := ⟨ht.1, ht.2.trans_lt h1a⟩
    have hx : r (u₀,a) ∈ Icc (r (u₀,t)) (r (u₀,a)) :=
      ⟨(slice_radius_lt hd hΛ hDp hv hu htI).le, le_rfl⟩
    rw [generatorRadius_eq' hd hΛ hDp hv hu rfl htI hx,
      sliceInverse_outer hΛ hρ₀ hm hd hDp hv ha2 hu h01 h1a hboot]
    exact quartic_bulk_slice hΛ hρ₀ hm hd hDp hv ha2 hu h1a hboot ht
  have hwidth : s1 - s0 ≤ 2 * r (u₀,a) := by
    have := mgDomain_timeWidth hd hΛ hDp hu
    have h1 : s1 ≤ uB D r a := hm'.monotoneOn ⟨hu.1.trans h01, h1a.le⟩ ⟨ha, le_rfl⟩ h1a.le
    linarith
  by_cases hint : IntervalIntegrable (fun s => ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s (r (u₀,a)),
          |Λ| * bondiGam D Ω r a (s, y) * bondiPsi D r φ a (s, y) ^ 4 / (4 * y ^ 2))
      volume s0 s1
  · have := intervalIntegral.integral_mono_on hs01 hint
      (intervalIntegrable_const (c := C)) hG
    refine this.trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    calc (s1 - s0) * C ≤ (2 * r (u₀,a)) * C := mul_le_mul_of_nonneg_right hwidth hC0
      _ = |Λ| * A ^ 2 * r (u₀,a) ^ 2 / δ ^ 2 := by rw [hC]; field_simp
  · rw [intervalIntegral.integral_undef hint]
    positivity

end
end CriticalCollapse.Mgv242
