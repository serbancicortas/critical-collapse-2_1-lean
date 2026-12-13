module

public import CriticalCollapse.Proofs.Mgp282.GeometryMixed
public import CriticalCollapse.Proofs.Mgp282.StepBCalculus

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set BondiS210 Mg155 Cont180 Mixed204

/-- Graph node MG-PSI-REG#stepCD (MASS-GAP L623), also the geometric
coefficient of MG-PSI0-ID: differentiating (B3) and using (B2) gives the
potential identity on every positive past set, with no shrinking estimate. -/
lemma gammaBar_potential {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let U := bondiImage D r (P \ centerLine)
    let gb := bondiGamBar D r (P \ centerLine)
    let gam := bondiGam D Ω2 r (P \ centerLine)
    let X := bondiX D r φ (P \ centerLine)
    ∀ q ∈ U, partialV U gb q / q.2 - partialV U (partialV U gb) q =
      -|Λ| * gam q * q.2 ^ 2 * X q ^ 2 := by
  dsimp only
  let U := bondiImage D r (P \ centerLine)
  let gb := bondiGamBar D r (P \ centerLine)
  let gam := bondiGam D Ω2 r (P \ centerLine)
  let X := bondiX D r φ (P \ centerLine)
  have hu := bondiImage_uniqueDiffOn hΛ h hSU hP hpast hv
  have hgeo := mgPsiRegStepA_geometry hΛ h hP hpast hv hSU
  have dg := hgeo.2.differentiableOn (by norm_num)
  have hgam0 : ∀ q ∈ U, gam q ≠ 0 := by
    rintro _ ⟨p, hp, rfl⟩
    change bondiGam D Ω2 r (P \ centerLine) (chartMap (uB D r) r p) ≠ 0
    rw [val_gam hΛ h hSU hP hpast hv hp]
    have hctx := bondi_ctx hΛ h hSU hP hpast hv
    exact div_ne_zero (hctx.2.1.2.2.2.2.2.1 p hp).ne'
      (mul_ne_zero (hctx.2.2.2.2.1 p hp).2.ne' (hctx.2.2.2.2.2.2 p hp).2.2.ne')
  have hgamR : ∀ q ∈ U, partialV U gam q = gam q * q.2 * X q ^ 2 := by
    intro q hq
    have hb := clause_B2 hΛ h hSU hP hpast hv q hq
    rw [partialV_log' (hu q hq) (dg q hq) (hgam0 q hq)] at hb
    have h0 := hgam0 q hq
    change partialV U gam q / gam q = q.2 * X q ^ 2 at hb
    have hb2 := (div_eq_iff h0).mp hb
    nlinarith only [hb2]
  have hB3 : EqOn (partialV U gb) (fun q => |Λ| * (q.2 * gam q)) U := by
    intro q hq
    have hb := clause_B3 hΛ h hSU hP hpast hv q hq
    change partialV U gb q = _ at hb
    rw [hb]
    ring
  intro q hq
  have hrr : partialV U (partialV U gb) q = |Λ| * (gam q + q.2 * partialV U gam q) := by
    rw [Calc.partialV_congr hB3 hq,
      partialV_const_mul' (f := fun p => p.2 * gam p) (hu q hq) (differentiableWithinAt_snd.mul (dg q hq)),
      DoubleNull.partialV_mul (hu q hq) differentiableWithinAt_snd (dg q hq), radial_partialV (hu q hq)]
    ring
  have hr0 : q.2 ≠ 0 := by
    obtain ⟨p, hp, he⟩ := hq
    have hz := h.2.2.2.2.2.2.1 p (hP hp.1)
    rw [← he]
    exact fun h0 => hp.2 (hz.2.mp h0)
  rw [hrr, hgamR q hq, hB3 hq]
  field_simp
  ring

end CriticalCollapse.Mgp282
