module

public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripGeometry
public import CriticalCollapse.Proofs.RiiOwnerB.LapseTransport

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR-64-B1 (B1-Omega-u), RR64B-CLOSE section 4.3: propagate the incoming
logarithmic lapse derivative from the matching curve on the complete
closed real-power strip. The frozen primitive lapse equation supplies
the integral identity, including at the boundary and across any incoming
seam. Numerical scalar and curve rows remain analytic component inputs;
no existence or complete predecessor conclusion is asserted here. -/
theorem realFirstStrip_incomingLapse_bound
    {a β Λ uIn uE K C P Q T : ℝ} {O R Φ : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (huIn : -1 ≤ uIn) (hu : uIn < uE) (huE : uE < 0)
    (hK : 0 < K) (hC : 0 ≤ C) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hsol : IsDoubleNullSolution 2 Λ
      {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ uE ∧
        -(K*|q.1|^β) ≤ q.2 ∧ q.2 ≤ -(K*|uE|^β)} O R Φ)
    (hO : ∀ q ∈ {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ uE ∧
        -(K*|z.1|^β) ≤ z.2 ∧ z.2 ≤ -(K*|uE|^β)},
      |O q| ≤ C*|q.1|^a)
    (hΦU : ∀ q ∈ {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ uE ∧
        -(K*|z.1|^β) ≤ z.2 ∧ z.2 ≤ -(K*|uE|^β)},
      |partialU {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ uE ∧
        -(K*|z.1|^β) ≤ z.2 ∧ z.2 ≤ -(K*|uE|^β)} Φ q| ≤ P*|q.1|^(-1:ℝ))
    (hΦV : ∀ q ∈ {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ uE ∧
        -(K*|z.1|^β) ≤ z.2 ∧ z.2 ≤ -(K*|uE|^β)},
      |partialV {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ uE ∧
        -(K*|z.1|^β) ≤ z.2 ∧ z.2 ≤ -(K*|uE|^β)} Φ q| ≤ Q)
    (htrace : ∀ u ∈ Icc uIn uE,
      |partialU {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ uE ∧
        -(K*|z.1|^β) ≤ z.2 ∧ z.2 ≤ -(K*|uE|^β)}
        (fun z => Real.log (O z)) (u,-(K*|u|^β))| ≤ T*|u|^(-1:ℝ)) :
    ∀ q ∈ {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ uE ∧
        -(K*|z.1|^β) ≤ z.2 ∧ z.2 ≤ -(K*|uE|^β)},
      |partialU {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ uE ∧
        -(K*|z.1|^β) ≤ z.2 ∧ z.2 ≤ -(K*|uE|^β)} (fun z => Real.log (O z)) q| ≤
        (T+(|Λ|/2*C+P*Q)*K)*|q.1|^(-1:ℝ) := by
  let D := {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ uE ∧
    -(K*|z.1|^β) ≤ z.2 ∧ z.2 ≤ -(K*|uE|^β)}
  let G := |Λ|/2*C+P*Q
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hcal := realFirstStrip_calculus hu huE hK hβ hβ1
  have hX (q : ℝ × ℝ) (hq : q ∈ D) : 0 < |q.1| ∧ |q.1| ≤ 1 := by
    have hq0 := hq.2.1.trans_lt huE
    refine ⟨abs_pos.mpr hq0.ne,?_⟩
    rw [abs_of_neg hq0]
    linarith [hq.1]
  have hpoint (q : ℝ × ℝ) (hq : q ∈ D) :
      |(Λ/2)*O q-partialU D Φ q*partialV D Φ q| ≤ G*|q.1|^(-1:ℝ) := by
    have hpow := Real.rpow_le_rpow_of_exponent_ge (hX q hq).1 (hX q hq).2
      (show (-1:ℝ) ≤ a by linarith)
    have hOm := (hO q hq).trans (mul_le_mul_of_nonneg_left hpow hC)
    have h1 := mul_le_mul_of_nonneg_left hOm (by positivity : 0 ≤ |Λ|/2)
    have h2 := mul_le_mul (hΦU q hq) (hΦV q hq) (abs_nonneg _)
      (by positivity : 0 ≤ P*|q.1|^(-1:ℝ))
    have hh := (abs_sub _ _).trans (add_le_add
      (show |(Λ/2)*O q| ≤ |Λ|/2*(C*|q.1|^(-1:ℝ)) by
        simpa only [abs_mul,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] using h1)
      (show |partialU D Φ q*partialV D Φ q| ≤ P*|q.1|^(-1:ℝ)*Q by
        simpa only [abs_mul] using h2))
    exact hh.trans_eq (by dsimp [G]; ring)
  intro q hq
  have hs := realFirstStrip_vertical huE hK hq
  have hform := RiiOwnerB.lapse_partialU_integral hsol hs.1 hs.2.1
    (fun W hW => hcal.2.2.2 (hs.2.1 W hW))
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -(K*|q.1|^β)) (b := q.2)
    (f := fun W => (Λ/2)*O (q.1,W)-partialU D Φ (q.1,W)*partialV D Φ (q.1,W))
    (C := G*|q.1|^(-1:ℝ)) (by
      intro W hW
      rw [uIoc_of_le hs.1] at hW
      simpa only [Real.norm_eq_abs] using hpoint (q.1,W) (hs.2.1 W ⟨hW.1.le,hW.2⟩))
  have hlen : |q.2-(-(K*|q.1|^β))| ≤ K := by
    apply hs.2.2.trans
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_one (hX q hq).1.le (hX q hq).2 hβ.le) hK.le).trans_eq (mul_one K)
  have hint' := hint.trans (mul_le_mul_of_nonneg_left hlen
    (mul_nonneg hG (Real.rpow_nonneg (abs_nonneg _) _)))
  rw [Real.norm_eq_abs] at hint'
  rw [hform]
  have hh := (abs_add_le _ _).trans (add_le_add (htrace q.1 ⟨hq.1,hq.2.1⟩) hint')
  convert hh using 1
  dsimp [D,G]
  ring

end CriticalCollapse.EpsChainB
