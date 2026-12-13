module

public import CriticalCollapse.Proofs.Prio14.BondiRestriction
public import CriticalCollapse.Proofs.RiiEps.FirstStripBondiOperators

@[expose] public section

namespace CriticalCollapse.Cond.BondiDifference

open Set Gt36 BdBondi MiscBGB

set_option autoImplicit false

/-- The Bondi polynomial identities at strip points in the ambient solution domain. -/
theorem ambientOperators {Λ : ℝ} {S D : Set (ℝ × ℝ)} {O r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ D O r φ) (hsub : S ⊆ D) (hS : UniqueDiffOn ℝ S)
    (hcl : S ⊆ closure (interior S)) (hv : ∀ p ∈ S, 0 < partialV D r p)
    {p : ℝ × ℝ} (hp : p ∈ S) (hr : r p ≠ 0) :
    let R := radial D r
    let G := bondiGamma D O r
    let b := bondiGammabar D r
    let N := partialU D φ
    let P := R φ
    let Q := R P
    R G p = G p*r p*P p^2 ∧
    R (R G) p = G p*(r p^2*P p^4+P p^2+2*r p*P p*Q p) ∧
    R b p = -Λ*G p*r p ∧
    R (R b) p = -Λ*(G p+G p*r p^2*P p^2) ∧
    R N p = b p*P p*(r p)⁻¹/4-N p*(r p)⁻¹/2 := by
  intro R G b N P Q
  have hRestr := Model2.isDoubleNullSolution_mono hs hsub hS
  have hV (z) (hz : z ∈ S) : partialV S r z = partialV D r z :=
    Model2.partialV_subset hsub hS hz (hs.2.2.2.1.differentiableOn (by norm_num) z (hsub hz))
  have hU : partialU S φ p = N p :=
    Model2.partialU_subset hsub hS hp (hs.2.2.2.2.1.differentiableOn (by norm_num) p (hsub hp))
  obtain ⟨hbar,hfamilies⟩ := Prio14.s2_bondiFamilies_restrict hs hsub hS
    (fun z hz => hV z hz ▸ (hv z hz).ne')
  have hfamily (q : KFamily) := (hfamilies q).1 hp
  have hγ : bondiGamma S O r p = G p := by simp only [G,bondiGamma,hV p hp]
  have hx : radial S r φ p = P p := hfamily (.scalar 0)
  have hy : radial S r (radial S r φ) p = Q p := hfamily (.scalar 1)
  obtain ⟨h1,h2,h3,h4,h5⟩ := RiiEps.first_strip_bondi_operator_identities hRestr hcl
    (fun z hz => (hV z hz).symm ▸ hv z hz) hp hr
  have hγ1 : radial S r (bondiGamma S O r) p = R G p := hfamily (.gamma 1)
  have hγ2 : radial S r (radial S r (bondiGamma S O r)) p = R (R G) p := hfamily (.gamma 2)
  have hb1 : radial S r (bondiGammabar S r) p = R b p := hfamily (.gammabar 0)
  have hb2 : radial S r (radial S r (bondiGammabar S r)) p = R (R b) p := hfamily (.gammabar 1)
  have hN1 : radial S r (partialU S φ) p = R N p := hfamily .radialNull
  exact ⟨hγ1.symm.trans (by simpa only [hγ,hx] using h1),
    hγ2.symm.trans (by simpa only [hγ,hx,hy] using h2),
    hb1.symm.trans (by simpa only [hγ] using h3),
    hb2.symm.trans (by simpa only [hγ,hx] using h4),
    hN1.symm.trans (by simpa only [hbar hp,hx,hU] using h5)⟩

end CriticalCollapse.Cond.BondiDifference
