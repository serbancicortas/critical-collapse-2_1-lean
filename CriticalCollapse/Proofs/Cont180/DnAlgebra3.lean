module

public import CriticalCollapse.Proofs.Cont180.DnAlgebra2

@[expose] public section

namespace CriticalCollapse.Cont180

open Set

section DN3

variable {k : ℕ} {Λ : ℝ} {S : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}

lemma partialU_add_const {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {D : Set (ℝ × ℝ)} (c : ℝ) :
    partialU D (fun q => F q + c) p = partialU D F p := by
  simp [partialU, fderivWithin_add_const]

lemma partialV_add_const {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {D : Set (ℝ × ℝ)} (c : ℝ) :
    partialV D (fun q => F q + c) p = partialV D F p := by
  simp [partialV, fderivWithin_add_const]

/-- (B5) in double-null form: `∂_v m = -4 Ω⁻² r ∂_u r (∂_vφ)²` (here `Ω2⁻¹` for `Ω⁻²`). -/
lemma dn_mass_v (hs : IsDoubleNullSolution k Λ S Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ S)
    (hpi : p ∈ closure (interior S)) :
    partialV S (hawkingMass Λ S Ω2 r) p =
      -4 * (Ω2 p)⁻¹ * r p * partialU S r p * partialV S φ p ^ 2 := by
  have hU := hs.2.1 p hp
  have hΩ := hs.2.2.2.2.2.1 p hp
  have dΩ := dn_dΩ hs hp
  have dA := dn_dA hs hp
  have dB := dn_dB hs hp
  have dr := dn_dr hs hp
  have e : hawkingMass Λ S Ω2 r =
      fun q => (4 * (((Ω2 q)⁻¹ * partialV S r q) * partialU S r q) + (-Λ) * (r q) ^ 2) + 1 := by
    funext q; unfold hawkingMass; ring
  have dP : DifferentiableWithinAt ℝ (fun q => (Ω2 q)⁻¹ * partialV S r q) S p :=
    (dwa_inv dΩ hΩ.ne').mul dA
  have E5 := (hs.2.2.2.2.2.2 p hp).2.2.2.2
  have d1 : DifferentiableWithinAt ℝ
      (fun q => ((Ω2 q)⁻¹ * partialV S r q) * partialU S r q) S p := dP.mul dB
  have d2 : DifferentiableWithinAt ℝ
      (fun q => 4 * (((Ω2 q)⁻¹ * partialV S r q) * partialU S r q)) S p := d1.const_mul 4
  have d4 : DifferentiableWithinAt ℝ (fun q => r q ^ 2) S p := dr.pow 2
  have d3 : DifferentiableWithinAt ℝ (fun q => (-Λ) * r q ^ 2) S p := d4.const_mul _
  rw [e, partialV_add_const, DoubleNull.partialV_add hU d2 d3,
    GT03.partialV_const_mul 4 hU d1, DoubleNull.partialV_mul hU dP dB, E5,
    GT03.partialV_const_mul (-Λ) hU d4, DoubleNull.partialV_sq hU dr,
    dn_r_comm hs hp hpi]
  have hΩ0 := hΩ.ne'
  field_simp
  ring

/-- (B4) in double-null form: `∂_u m = -4 Ω⁻² r ∂_v r (∂_uφ)²`. -/
lemma dn_mass_u (hs : IsDoubleNullSolution k Λ S Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ S) :
    partialU S (hawkingMass Λ S Ω2 r) p =
      -4 * (Ω2 p)⁻¹ * r p * partialV S r p * partialU S φ p ^ 2 := by
  have hU := hs.2.1 p hp
  have hΩ := hs.2.2.2.2.2.1 p hp
  have dΩ := dn_dΩ hs hp
  have dA := dn_dA hs hp
  have dB := dn_dB hs hp
  have dr := dn_dr hs hp
  have e : hawkingMass Λ S Ω2 r =
      fun q => (4 * (((Ω2 q)⁻¹ * partialU S r q) * partialV S r q) + (-Λ) * (r q) ^ 2) + 1 := by
    funext q; unfold hawkingMass; ring
  have dP : DifferentiableWithinAt ℝ (fun q => (Ω2 q)⁻¹ * partialU S r q) S p :=
    (dwa_inv dΩ hΩ.ne').mul dB
  have E4 := (hs.2.2.2.2.2.2 p hp).2.2.2.1
  have E2 := (hs.2.2.2.2.2.2 p hp).2.1
  have d1 : DifferentiableWithinAt ℝ
      (fun q => ((Ω2 q)⁻¹ * partialU S r q) * partialV S r q) S p := dP.mul dA
  have d2 : DifferentiableWithinAt ℝ
      (fun q => 4 * (((Ω2 q)⁻¹ * partialU S r q) * partialV S r q)) S p := d1.const_mul 4
  have d4 : DifferentiableWithinAt ℝ (fun q => r q ^ 2) S p := dr.pow 2
  have d3 : DifferentiableWithinAt ℝ (fun q => (-Λ) * r q ^ 2) S p := d4.const_mul _
  rw [e, partialU_add_const, DoubleNull.partialU_add hU d2 d3,
    GT03.partialU_const_mul 4 hU d1, DoubleNull.partialU_mul hU dP dA, E4,
    GT03.partialU_const_mul (-Λ) hU d4, DoubleNull.partialU_sq hU dr]
  have hΩ0 := hΩ.ne'
  have hAu : partialU S (partialV S r) p = Λ * Ω2 p * r p / 2 := by linarith
  rw [hAu]
  field_simp
  ring

end DN3

end CriticalCollapse.Cont180
