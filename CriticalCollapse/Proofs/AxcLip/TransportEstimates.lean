module

public import CriticalCollapse.Proofs.AxcLip.FieldLinearity

@[expose] public section

namespace CriticalCollapse.AxcLip

open Set AxcK3Verified

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 4, L.318-L.319):
the affine reduced transports satisfy the source's two Lipschitz estimates.
This is an intermediate operator lemma: its edge bounds are supplied by
`edgeField_radius_norm_le` for the source edge terms, and its geometric
difference bounds by the reconstruction lemmas. -/
theorem reduced_transport_difference {η a b m γ E PiBound PiQ d : ℝ}
    (R S : Radius η a b (1 / 50)) (hm : 0 < m) (hma : m ≤ a) (hmb : m ≤ b)
    (hγ : 1 ≤ γ) (hab : a / b ≤ γ) (hba : b / a ≤ γ) (hd : 0 ≤ d)
    (hΔr : ∀ z ∈ quadrant η, |R.r z - S.r z| ≤ z.1 * z.2 * d)
    (hΔA : ∀ z ∈ quadrant η, |radiusA η R.r z - radiusA η S.r z| ≤ z.1 * d)
    (hΔB : ∀ z ∈ quadrant η, |radiusB η R.r z - radiusB η S.r z| ≤ z.2 * d)
    (f g ePR ePS eQR eQS : Field η) (hg : ‖g‖ ≤ PiBound)
    (heP : ‖ePR - ePS‖ ≤ E * η * d / m)
    (heQ : ‖eQR - eQS‖ ≤ E * η * d / m)
    (hQ : ‖eQS + qField S g‖ ≤ PiQ) :
    ‖(eQR + qField R f) - (eQS + qField S g)‖ ≤
      2 * γ * ‖f - g‖ + (E + 6 * γ * PiBound) * η * d / m ∧
    ‖(ePR + pField R (eQR + qField R f)) -
        (ePS + pField S (eQS + qField S g))‖ ≤
      (2 / 3) * ‖f - g‖ +
        (E + 2 * γ * (E + 6 * γ * PiBound) + 6 * γ * PiQ) * η * d / m := by
  let δ := η * d / m
  let Q := eQR + qField R f
  let Q' := eQS + qField S g
  let res := Q - Q' - qField R (f - g)
  have hη : 0 ≤ η := R.eta_pos.le
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hγ0 : 0 ≤ γ := by linarith
  have hP : 0 ≤ PiBound := (norm_nonneg g).trans hg
  have hPiQ : 0 ≤ PiQ := (norm_nonneg Q').trans hQ
  have hqRad : ‖qField R g - qField S g‖ ≤ 6 * γ * PiBound * δ := by
    have h := qField_radius_norm_le R S hm hmb hγ hab hd hΔr hΔA g
    have heq : 6 * γ * ‖g‖ * η * d / m = (6 * γ * δ) * ‖g‖ := by dsimp [δ]; ring
    rw [heq] at h
    exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 6 * γ * δ)])
  have hpRad : ‖pField R Q' - pField S Q'‖ ≤ 6 * γ * PiQ * δ := by
    have h := pField_radius_norm_le R S hm hma hγ hba hd hΔr hΔB Q'
    have heq : 6 * γ * ‖Q'‖ * η * d / m = (6 * γ * δ) * ‖Q'‖ := by dsimp [δ]; ring
    rw [heq] at h
    exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ 6 * γ * δ)])
  have hresEq : res = (eQR - eQS) + (qField R g - qField S g) := by
    dsimp [res, Q, Q']
    rw [qField_sub]
    abel
  have hres : ‖res‖ ≤ (E + 6 * γ * PiBound) * δ := by
    rw [hresEq]
    have h := norm_add_le (eQR - eQS) (qField R g - qField S g)
    have heq : E * η * d / m = E * δ := by dsimp [δ]; ring
    rw [heq] at heQ
    nlinarith
  have hq : ‖Q - Q'‖ ≤ 2 * γ * ‖f - g‖ + (E + 6 * γ * PiBound) * δ := by
    have heq : Q - Q' = qField R (f - g) + res := by dsimp [res]; abel
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (qField_norm_le R hγ0 hab _) hres)
  have hpRes : ‖pField R res‖ ≤ 2 * γ * ((E + 6 * γ * PiBound) * δ) :=
    (pField_norm_le R hγ0 hba res).trans
      (mul_le_mul_of_nonneg_left hres (by positivity))
  have hPsplit : (ePR + pField R Q) - (ePS + pField S Q') =
      (ePR - ePS) + pField R (qField R (f - g)) + pField R res +
        (pField R Q' - pField S Q') := by
    dsimp [res]
    rw [pField_sub, pField_sub]
    abel
  have hp : ‖(ePR + pField R Q) - (ePS + pField S Q')‖ ≤
      (2 / 3) * ‖f - g‖ + (E + 2 * γ * (E + 6 * γ * PiBound) + 6 * γ * PiQ) * δ := by
    rw [hPsplit]
    have h1 := norm_add_le ((ePR - ePS) + pField R (qField R (f - g)) + pField R res)
      (pField R Q' - pField S Q')
    have h2 := norm_add_le ((ePR - ePS) + pField R (qField R (f - g))) (pField R res)
    have h3 := norm_add_le (ePR - ePS) (pField R (qField R (f - g)))
    have h4 := pField_qField_norm_le R (f - g)
    have heq : E * η * d / m = E * δ := by dsimp [δ]; ring
    rw [heq] at heP
    nlinarith
  constructor
  · simpa only [Q, Q', δ, mul_div_assoc, mul_assoc] using hq
  · simpa only [Q, Q', δ, mul_div_assoc, mul_assoc] using hp

end CriticalCollapse.AxcLip
