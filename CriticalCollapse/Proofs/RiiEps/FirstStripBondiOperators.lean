module

public import CriticalCollapse.Proofs.RiiEps.ModelBondi
public import CriticalCollapse.Proofs.RiiEps.RadialOperatorJets

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set Gt36 BdBondi

/-- RIIE1-BD (RIIE1-CLOSE §6.2), the polynomials for the Bondi
derivatives used by the six paired estimates. The frozen derivatives
are taken in the physical double-null domain. -/
theorem first_strip_bondi_operator_identities
    {L : ℝ} {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 L D O r phi)
    (hclosed : D ⊆ closure (interior D))
    (hrv : ∀ p ∈ D, 0 < partialV D r p)
    {p : ℝ × ℝ} (hp : p ∈ D) (hr : r p ≠ 0) :
    let R := radial D r
    let G := bondiGamma D O r
    let b := bondiGammabar D r
    let N := partialU D phi
    let P := R phi
    let Q := R P
    R G p = G p*r p*P p^2 ∧
    R (R G) p = G p*(r p^2*P p^4+P p^2+2*r p*P p*Q p) ∧
    R b p = -L*G p*r p ∧
    R (R b) p = -L*(G p+G p*r p^2*P p^2) ∧
    R N p = b p*P p*(r p)⁻¹/4-N p*(r p)⁻¹/2 := by
  intro R G b N P Q
  have hD := hsol.2.1
  have hregR : ContDiffOn ℝ 4 r D := hsol.2.2.2.1
  have hregG : ContDiffOn ℝ 3 G D := hsol.2.2.1.div
    (Calc.contDiffOn_partialV hD hregR) (fun z hz => (hrv z hz).ne')
  have hregP : ContDiffOn ℝ 2 P D := radial_operator_contDiffOn hD
    (hregR.of_le (by norm_num)) hsol.2.2.2.2.1 (fun z hz => (hrv z hz).ne')
  have hG1 (z : ℝ × ℝ) (hz : z ∈ D) : R G z = G z*r z*P z^2 := by
    have hG0 : 0 < G z := div_pos (hsol.2.2.2.2.2.1 z hz) (hrv z hz)
    have hx := bdBondi_logGamma hsol hz (hrv z hz).ne'
    unfold radial at hx
    rw [model_partialV_log (hD z hz) (hregG.differentiableOn (by norm_num) z hz) hG0.ne'] at hx
    change partialV D G z/G z/partialV D r z = r z*P z^2 at hx
    change partialV D G z/partialV D r z = G z*r z*P z^2
    field_simp [hG0.ne',(hrv z hz).ne'] at hx ⊢
    linear_combination hx
  have dG := hregG.differentiableOn (by norm_num) p hp
  have dP := hregP.differentiableOn (by norm_num) p hp
  have dr := hregR.differentiableOn (by norm_num) p hp
  have hrr : R r p = 1 := div_self (hrv p hp).ne'
  have hG2 : R (R G) p = G p*(r p^2*P p^4+P p^2+2*r p*P p*Q p) := by
    change radial D r (R G) p = _
    rw [radial_congr (f := R G) (g := fun z => G z*r z*(P z*P z))
      (fun z hz => by simpa only [pow_two] using hG1 z hz) hp,
      radial_mul (r := r) (f := fun z => G z*r z) (g := fun z => P z*P z)
        (hD p hp) (dG.mul dr) (dP.mul dP),
      radial_mul (r := r) (f := G) (g := r) (hD p hp) dG dr,
      radial_mul (r := r) (f := P) (g := P) (hD p hp) dP dP]
    change (R G p*r p+G p*R r p)*(P p*P p)+
      G p*r p*(Q p*P p+P p*Q p) = _
    rw [hG1 p hp,hrr]
    ring
  have hb2 := bdBondi_gammabar_radial_two hsol hclosed (fun z hz => (hrv z hz).ne') hp
  change R (R b) p = -L*(G p+r p*R G p) at hb2
  rw [hG1 p hp] at hb2
  have hN1 : R N p = b p*P p*(r p)⁻¹/4-N p*(r p)⁻¹/2 := by
    change partialV D (partialU D phi) p / partialV D r p =
      (-2*partialU D r p)*(partialV D phi p/partialV D r p)*(r p)⁻¹/4 -
        partialU D phi p*(r p)⁻¹/2
    rw [bdBondi_nullPhi_w hsol hp (hclosed hp) hr]
    field_simp [hr,(hrv p hp).ne']
    ring
  refine ⟨hG1 p hp,hG2,bdBondi_gammabar_radial hsol hp (hclosed hp),?_,hN1⟩
  rw [hb2]
  ring

end CriticalCollapse.RiiEps
