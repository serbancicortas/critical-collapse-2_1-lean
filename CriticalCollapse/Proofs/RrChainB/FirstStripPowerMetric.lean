module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripPowerTransfer

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData Elem EpsChainB

/-- Graph node RR-64-B1 (B1-C0), RR-64-B §3.5: the three two-sided
physical comparisons give the metric rows on the actual closed power
image. The lapse and radius use the same reciprocal Jacobian. -/
theorem rr64B1_powerMetric {c Λ uIn eps gl gh dl dh N : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hd : cEps c eps ≠ 0)
    (ha : (cEps c eps)^2 < 1) (hgl : 0 < gl) (hgh : 0 < gh)
    (hdl : 0 < dl) (hdh : 0 < dh) :
    let a := (cEps c eps)^2
    let b := 1-a
    let m := 1/(2*b)
    let S := {p : ℝ × ℝ | p ∈ regionIIEps uIn (uEps eps) c Λ eps ∧
      p.2 ≤ vCurveEps c Λ eps (uEps eps)}
    let F := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
    let E := F '' S
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
    let R := r ∘ w
    let L := fun q => Ω (w q)/(b*(-(w q).2)^(b-1))
    m ≤ N → IsDoubleNullSolution 3 Λ S Ω r φ →
    (∀ p ∈ S,
      let U := |p.1|
      let W := (|p.2|^a*U^(-a)+U^(2:ℝ))⁻¹
      let T := 1+U^(a+2)*|p.2|^(-a)
      let P := U^a*|p.2|^(-a)
      (gl*W ≤ Ω p/partialV S r p ∧ Ω p/partialV S r p ≤ gh*W) ∧
      (dl*T ≤ partialV S r p ∧ partialV S r p ≤ dh*T) ∧
      gl*dl*P ≤ Ω p ∧ Ω p ≤ gh*dh*P) →
    ∀ q ∈ E,
      let U := |q.1|
      let W := (|q.2|^(2*m-1)*U^(-a)+U^(2:ℝ))⁻¹
      let T := U^(a+2)+|q.2|^(2*m-1)
      (gl*W ≤ L q/partialV E R q ∧ L q/partialV E R q ≤ gh*W) ∧
      (dl*T ≤ partialV E R q ∧ partialV E R q ≤ (2*N)*dh*T) ∧
      gl*dl*U^a ≤ L q ∧ L q ≤ (2*N)*gh*dh*U^a := by
  intro a b m S F E w R L hmN hSol H q hq U W T
  obtain ⟨p,hp,rfl⟩ := hq
  have hb : 0 < b := sub_pos.mpr ha
  have hneg := firstStrip_negativeOutgoing hΛ he hd _ hp
  have hy := abs_pos.mpr hneg.ne
  have hw : w (F p) = p := by
    simp only [w,F,negativePowerChart_inverse hb.ne' hneg,Prod.eta]
  have hm : 0 < m := by dsimp only [m]; positivity
  have hm₁ : 1 ≤ 2*m := by
    change 1 ≤ 2*(1/(2*b))
    rw [mul_one_div]
    apply (le_div_iff₀ (show 0 < 2*b by positivity)).2
    dsimp [b,a]
    nlinarith only [sq_nonneg (cEps c eps)]
  have hPow : |(F p).2|^(2*m-1) = |p.2|^a := by
    change |-( (-p.2)^b)|^(2*m-1) = _
    rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hneg.le) _),
      ← Real.rpow_mul (neg_nonneg.mpr hneg.le),← abs_of_neg hneg]
    congr 1
    change b*(2*(1/(2*b))-1) = a
    field_simp [hb.ne']
    dsimp only [b]
    ring
  have hJ : 0 < 2*m*|p.2|^a := by positivity
  have hL : L (F p) = (2*m*|p.2|^a)*Ω p := by
    dsimp only [L]
    rw [hw,div_eq_mul_inv,mul_comm]
    congr 1
    rw [← abs_of_neg hneg]
    have H := firstStripPower_reciprocalJacobian (v := p.2) ha
    change 2*m*|p.2|^a = ((1/(2*m))*|p.2|^(1/(2*m)-1))⁻¹ at H
    have hb' : 1/(2*m) = b := firstStripPower_exponent ha
    rw [hb'] at H
    exact H.symm
  have hR : partialV E R (F p) = (2*m*|p.2|^a)*partialV S r p :=
    (firstStripPower_partials (f := r) hΛ he hd ha hSol p hp
      (hSol.2.2.2.1.differentiableOn (by norm_num) p hp)).2
  obtain ⟨hγ,hν,hΩ⟩ := H p hp
  have hTa : |p.2|^a*(1+|p.1|^(a+2)*|p.2|^(-a)) = T := by
    change _ = |p.1|^(a+2)+|(F p).2|^(2*m-1)
    rw [hPow,Real.rpow_neg hy.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hy a)]
    ring
  have hPa : |p.2|^a*(|p.1|^a*|p.2|^(-a)) = U^a := by
    rw [Real.rpow_neg hy.le]
    dsimp only [U,F]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hy a)]
  have hQ : L (F p)/partialV E R (F p) = Ω p/partialV S r p := by
    rw [hL,hR,mul_div_mul_left _ _ hJ.ne']
  refine ⟨?_,?_,?_,?_⟩
  · rw [hQ]
    simpa only [W,hPow,U,F] using hγ
  · rw [hR]
    let G := 1+|p.1|^(a+2)*|p.2|^(-a)
    constructor
    · calc
        _ ≤ (2*m)*(dl*T) := le_mul_of_one_le_left (by positivity) hm₁
        _ = (2*m*|p.2|^a)*(dl*G) := by rw [← hTa]; dsimp only [G]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hν.1 hJ.le
    · calc
        _ ≤ (2*m*|p.2|^a)*(dh*G) := mul_le_mul_of_nonneg_left hν.2 hJ.le
        _ = (2*m)*dh*T := by rw [← hTa]; dsimp only [G]; ring
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hmN (show 0 ≤ 2*dh*T by positivity)]
  · rw [hL]
    have H := mul_le_mul_of_nonneg_left hΩ.1 hJ.le
    calc
      _ ≤ (2*m)*(gl*dl*U^a) := le_mul_of_one_le_left (by positivity) hm₁
      _ = (2*m)*(gl*dl*(|p.2|^a*(|p.1|^a*|p.2|^(-a)))) := by rw [hPa]
      _ = (2*m*|p.2|^a)*(gl*dl*(|p.1|^a*|p.2|^(-a))) := by ring
      _ ≤ _ := H
  · rw [hL]
    have H := mul_le_mul_of_nonneg_left hΩ.2 hJ.le
    calc
      _ ≤ (2*m*|p.2|^a)*(gh*dh*(|p.1|^a*|p.2|^(-a))) := H
      _ = (2*m)*gh*dh*(|p.2|^a*(|p.1|^a*|p.2|^(-a))) := by ring
      _ = (2*m)*gh*dh*U^a := by rw [hPa]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hmN (show 0 ≤ 2*gh*dh*U^a by positivity)]

end CriticalCollapse.RrChainB
