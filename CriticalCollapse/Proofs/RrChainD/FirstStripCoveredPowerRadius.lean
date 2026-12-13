module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripPowerTransfer
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set NCData Elem EpsChainB RrChainC

/-- RR-64-B1 (RR64B-CLOSE §§3.3–3.4). The strong physical radius
rows on a covered past supply the coefficients for the A1 and A2
energy improvement in the real power chart. The two within-domain
derivatives are transferred from the same ambient radius. -/
theorem rr64b1_coveredPowerRadiusRows {c Λ eps uIn L Cr : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hd : cEps c eps ≠ 0)
    (ha : (cEps c eps)^2 < 1) {X T D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hXT : X ⊆ T) (hTS : T ⊆ firstStrip c Λ uIn eps) (hTD : T ⊆ D)
    (hT : UniqueDiffOn ℝ T) (hr : DifferentiableOn ℝ r D) :
    let d := cEps c eps
    let a := d^2
    let b := 1-a
    let m := 1/(2*b)
    let β := 2-alphaC d
    let P := (fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)) '' T
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
    let rw := r ∘ w
    (∀ p ∈ X, |p.1|/4 ≤ r p ∧ |r p-|p.1|/2| ≤ L*|p.1|^(a+2) ∧
      |partialU D r p+1/2| ≤ L*|p.1|^2 ∧
      (∃ e : ℝ, |e| ≤ Cr*|p.1|^β ∧ partialV D r p = dvRA d Λ p*(1+e))) →
    ∀ q ∈ (fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)) '' X,
      let da := 2*m*|q.2|^(2*m-1)*dvRA d Λ (w q)
      |q.1|/4 ≤ rw q ∧ |rw q-|q.1|/2| ≤ L*|q.1|^(a+2) ∧
      |partialU P rw q+1/2| ≤ L*|q.1|^2 ∧
      |partialV P rw q-da| ≤ Cr*da*|q.1|^β := by
  intro d a b m β P w rw hRows q hq
  have hb : 0 < b := sub_pos.mpr ha
  have hNeg (p : ℝ × ℝ) (hp : p ∈ T) : p.2 < 0 :=
    firstStrip_negativeOutgoing hΛ he hd p (hTS hp)
  obtain ⟨p,hpX,rfl⟩ := hq
  have hp := hXT hpX
  let q := (p.1,negativePowerChart b p.2)
  have hw : w q = p := by
    simp only [w,q,negativePowerChart_inverse hb.ne' (hNeg p hp),Prod.eta]
  have hder := hr p (hTD hp)
  obtain ⟨hU,hV⟩ := negativePowerChart_partials hb hNeg hT hp (hder.mono hTD)
  have hJac : (b*(-p.2)^(b-1))⁻¹ = 2*m*|q.2|^(2*m-1) := by
    have hAbs : |q.2| = |p.2|^b := by
      dsimp only [q,negativePowerChart]
      rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (neg_pos.mpr (hNeg p hp)).le _),
        abs_of_neg (hNeg p hp)]
    have heq : b*(2*m-1) = a := by
      dsimp only [m]
      field_simp [hb.ne']
      dsimp [b]
      ring
    rw [hAbs,← Real.rpow_mul (abs_nonneg _),heq,← abs_of_neg (hNeg p hp)]
    have H := firstStripPower_reciprocalJacobian (c := c) (eps := eps) (v := p.2) ha
    dsimp only at H
    rw [firstStripPower_exponent ha] at H
    exact H.symm
  rw [Model2.partialU_subset hTD hT hp hder] at hU
  rw [Model2.partialV_subset hTD hT hp hder,hJac] at hV
  obtain ⟨hlo,hsize,hu,e,he',hv⟩ := hRows p hpX
  let da := 2*m*|q.2|^(2*m-1)*dvRA d Λ (w q)
  change |p.1|/4 ≤ rw q ∧ |rw q-|p.1|/2| ≤ L*|p.1|^(a+2) ∧
    |partialU P rw q+1/2| ≤ L*|p.1|^2 ∧
    |partialV P rw q-da| ≤ Cr*da*|p.1|^β
  have hrw : rw q = r p := congrArg r hw
  refine ⟨hrw.symm ▸ hlo,hrw.symm ▸ hsize,hU.symm ▸ hu,?_⟩
  have hDa : 0 ≤ da := mul_nonneg (by dsimp [m]; positivity) (by unfold dvRA; positivity)
  have hVeq : partialV P rw q = da*(1+e) := by
    rw [hV,hv]
    simp only [da,hw,mul_assoc]
  rw [hVeq,show da*(1+e)-da = da*e by ring,abs_mul,abs_of_nonneg hDa]
  simpa only [mul_assoc,mul_left_comm da Cr] using mul_le_mul_of_nonneg_left he' hDa

end CriticalCollapse.RrChainD
