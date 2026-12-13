module

public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripGeometry
public import CriticalCollapse.Proofs.RiiOwnerB.IncomingRadiusTransport

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set DoubleNull

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR-64-B1 (B1-uu), RR64B-CLOSE section 4.5: propagate the actual incoming
second-radius curve trace across the complete closed real-power first
strip. The differentiated radius wave equation and its integral formula
are imported, and all domain geometry and exponent comparisons are
proved here. The explicit coefficient is independent of the real
exponent, the cone endpoints and the solution fields. This is an analytic
component: existence and the numerical first-order/curve inputs remain
obligations of the complete RR-64-B1 export. -/
theorem realFirstStrip_incomingRadius_bound
    {a Λ uIn uE K C L M T : ℝ} {O R Φ : ℝ × ℝ → ℝ}
    (ha : 3/4 ≤ a) (ha1 : a < 1)
    (huIn : -1 ≤ uIn) (hu : uIn < uE) (huE : uE < 0)
    (hK : 0 < K) (hC : 0 ≤ C) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hsol : IsDoubleNullSolution 2 Λ
      {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uE ∧
        -(K*|p.1|^(2-a*(a+1))) ≤ p.2 ∧ p.2 ≤ -(K*|uE|^(2-a*(a+1)))} O R Φ)
    (hO : ∀ p ∈ {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ uE ∧
        -(K*|q.1|^(2-a*(a+1))) ≤ q.2 ∧ q.2 ≤ -(K*|uE|^(2-a*(a+1)))},
      |O p| ≤ C*|p.1|^a)
    (hR : ∀ p ∈ {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ uE ∧
        -(K*|q.1|^(2-a*(a+1))) ≤ q.2 ∧ q.2 ≤ -(K*|uE|^(2-a*(a+1)))},
      |R p| ≤ |p.1|)
    (hRU : ∀ p ∈ {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ uE ∧
        -(K*|q.1|^(2-a*(a+1))) ≤ q.2 ∧ q.2 ≤ -(K*|uE|^(2-a*(a+1)))},
      |partialU {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ uE ∧
        -(K*|q.1|^(2-a*(a+1))) ≤ q.2 ∧ q.2 ≤ -(K*|uE|^(2-a*(a+1)))} R p| ≤ M)
    (hLU : ∀ p ∈ {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ uE ∧
        -(K*|q.1|^(2-a*(a+1))) ≤ q.2 ∧ q.2 ≤ -(K*|uE|^(2-a*(a+1)))},
      |partialU {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ uE ∧
        -(K*|q.1|^(2-a*(a+1))) ≤ q.2 ∧ q.2 ≤ -(K*|uE|^(2-a*(a+1)))}
        (fun q => Real.log (O q)) p| ≤ L*|p.1|^(-1:ℝ))
    (htrace : ∀ u ∈ Icc uIn uE,
      |partialU {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ uE ∧
        -(K*|q.1|^(2-a*(a+1))) ≤ q.2 ∧ q.2 ≤ -(K*|uE|^(2-a*(a+1)))}
        (partialU {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ uE ∧
          -(K*|q.1|^(2-a*(a+1))) ≤ q.2 ∧ q.2 ≤ -(K*|uE|^(2-a*(a+1)))} R)
        (u,-(K*|u|^(2-a*(a+1))))| ≤ T*|u|) :
    ∀ p ∈ {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ uE ∧
        -(K*|q.1|^(2-a*(a+1))) ≤ q.2 ∧ q.2 ≤ -(K*|uE|^(2-a*(a+1)))},
      |partialU {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ uE ∧
        -(K*|q.1|^(2-a*(a+1))) ≤ q.2 ∧ q.2 ≤ -(K*|uE|^(2-a*(a+1)))}
        (partialU {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ uE ∧
          -(K*|q.1|^(2-a*(a+1))) ≤ q.2 ∧ q.2 ≤ -(K*|uE|^(2-a*(a+1)))} R) p| ≤
        (T+(|Λ|/2*C*(L+M))*K)*|p.1| := by
  let β := 2-a*(a+1)
  let D := {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ uE ∧
    -(K*|q.1|^β) ≤ q.2 ∧ q.2 ≤ -(K*|uE|^β)}
  let G := |Λ|/2*C*(L+M)
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hβ : 0 < β := by
    have hh := mul_pos (sub_pos.mpr ha1) (show 0 < a+2 by linarith)
    dsimp [β]; nlinarith only [hh]
  have hβ1 : β ≤ 1 := by
    have hh := mul_nonneg (show 0 ≤ a-3/4 by linarith) (show 0 ≤ a+7/4 by linarith)
    dsimp [β]; nlinarith only [hh]
  have hpow : 1 ≤ a+β := by
    have hh := mul_nonneg (sub_nonneg.mpr ha1.le) (show 0 ≤ 1+a by linarith)
    dsimp [β]; nlinarith only [hh]
  have hcal := realFirstStrip_calculus hu huE hK hβ hβ1
  have hcl : ∀ p ∈ D, p ∈ closure (interior D) := hcal.2.2.2
  have hX (p : ℝ × ℝ) (hp : p ∈ D) : 0 < |p.1| ∧ |p.1| ≤ 1 := by
    have hp0 := hp.2.1.trans_lt huE
    refine ⟨abs_pos.mpr hp0.ne,?_⟩
    rw [abs_of_neg hp0]
    linarith [hp.1]
  have hpoint (p : ℝ × ℝ) (hp : p ∈ D) :
      |(Λ/2)*O p*(partialU D (fun q => Real.log (O q)) p*R p+partialU D R p)| ≤
        G*|p.1|^a := by
    have hprod := mul_le_mul (hLU p hp) (hR p hp) (abs_nonneg _)
      (mul_nonneg hL (Real.rpow_nonneg (abs_nonneg _) _))
    rw [← abs_mul,Real.rpow_neg_one] at hprod
    have hprod' : |partialU D (fun q => Real.log (O q)) p*R p| ≤ L := by
      apply hprod.trans_eq
      field_simp [(hX p hp).1.ne']
    have hsum := (abs_add_le _ _).trans (add_le_add hprod' (hRU p hp))
    rw [abs_mul,abs_mul,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have hh := mul_le_mul
      (mul_le_mul_of_nonneg_left (hO p hp) (by positivity : 0 ≤ |Λ|/2))
      hsum (abs_nonneg _) (by positivity : 0 ≤ |Λ|/2*(C*|p.1|^a))
    exact hh.trans_eq (by dsimp [G]; ring)
  intro p hp
  have hs := realFirstStrip_vertical huE hK hp
  have hform := RiiOwnerB.incomingRadius_second_integral hsol hcl hs.1 hs.2.1
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -(K*|p.1|^β)) (b := p.2)
    (f := fun W => (Λ/2)*O (p.1,W)*
      (partialU D (fun q => Real.log (O q)) (p.1,W)*R (p.1,W)+partialU D R (p.1,W)))
    (C := G*|p.1|^a) (by
      intro W hW
      rw [uIoc_of_le hs.1] at hW
      simpa only [Real.norm_eq_abs] using hpoint (p.1,W) (hs.2.1 W ⟨hW.1.le,hW.2⟩))
  have hint' := hint.trans (mul_le_mul_of_nonneg_left hs.2.2
    (mul_nonneg hG (Real.rpow_nonneg (abs_nonneg _) _)))
  have he : (G*|p.1|^a)*(K*|p.1|^β) = G*K*|p.1|^(a+β) := by
    rw [← mul_assoc,mul_right_comm _ _ K,mul_assoc,← Real.rpow_add (hX p hp).1]
  rw [he,Real.norm_eq_abs] at hint'
  have hpw := Real.rpow_le_rpow_of_exponent_ge (hX p hp).1 (hX p hp).2 hpow
  rw [Real.rpow_one] at hpw
  have hint'' := hint'.trans (mul_le_mul_of_nonneg_left hpw (mul_nonneg hG hK.le))
  rw [hform]
  have hh := (abs_add_le _ _).trans (add_le_add (htrace p.1 ⟨hp.1,hp.2.1⟩) hint'')
  convert hh using 1
  dsimp [D,β,G]
  ring

end CriticalCollapse.EpsChainB
