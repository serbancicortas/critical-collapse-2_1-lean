module

public import CriticalCollapse.Proofs.RrChainE.FirstStripEnergyDomain
public import CriticalCollapse.Proofs.RrChainE.FirstStripTriangleRestriction
public import CriticalCollapse.Proofs.RrChainE.FirstStripRadiusTransport

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set RiiEps DoubleNull

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.3).
The incoming radius derivative difference propagates from the prescribed
matching curve to every evaluation point of the first strip. Both the
curve width and the coefficient bound are uniform in the cone and epsilon. -/
theorem rr64c1_physicalRadiusTransport {n : ℕ} (hn : 4 ≤ n) {Λ eta M B : ℝ}
    (hΛ : Λ < 0) (heta : 0 < eta) (heta₁ : eta ≤ 1) (hM : 0 ≤ M) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ {uIn eps : ℝ} {O r phi OE rE phiE : ℝ × ℝ → ℝ},
      0 < eps → eps ≤ 1/16 → uIn < sourceConeCutoff eps → |uIn| ≤ 1 →
      let c := Elem.b0c n
      let a := c^2
      let theta := eta/(40*(n : ℝ))
      let D := firstStripSourceDomain n Λ uIn eps
      let t := fun x => -|NCData.vCurveEps c Λ eps x|^(1/(2*(n : ℝ)))
      IsDoubleNullSolution 3 Λ D O r phi →
      IsDoubleNullSolution 3 Λ D OE rE phiE →
      (∀ x ∈ Icc uIn (sourceConeCutoff eps),
        |partialU D rE (x,t x)-partialU D r (x,t x)| ≤ B*eps*|x|^2) →
      (∀ q ∈ D, |(Λ/2)*(OE q*rE q-O q*r q)| ≤ M*eps*|q.1|^(a+1)*
        ((1+Real.log (1/|q.1|))+(1+Real.log (1/|q.2|)))) →
      ∀ p ∈ D, |partialU D rE p-partialU D r p| ≤ C*eps*|p.1|^(2-theta) := by
  let a₀ := (Elem.b0c n)^2
  let beta := (a₀+2)*(1-a₀)
  let theta₀ := eta/(40*(n : ℝ))
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < n := by omega
  have ha₀ : 7/8 ≤ a₀ := (Elem.b0Par_c_sq_mem n hn).1.1
  have ha₁ : a₀ < 1 := (Elem.b0Par_c_sq_mem n hn).1.2
  have hBeta : beta ≤ 1 := by
    dsimp only [beta]
    have h := mul_le_mul (show a₀+2 ≤ 3 by linarith) (show 1-a₀ ≤ 1/8 by linarith)
      (show 0 ≤ 1-a₀ by linarith) (by norm_num : (0 : ℝ) ≤ 3)
    linarith only [h]
  have hMargin : 1 ≤ a₀+beta := by
    dsimp only [beta]
    nlinarith only [mul_nonneg (show 0 ≤ 1-a₀ by linarith) (show 0 ≤ 1+a₀ by linarith)]
  have ht : theta₀ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨by dsimp [theta₀]; positivity, ?_⟩
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  obtain ⟨K,hK,k,hk,hWidths⟩ := rr64c1_triangleCurveWidths hn hΛ
  let C := B+M/theta₀*(K+K^(1-theta₀)/(1-theta₀))
  have ht₀ : 0 < theta₀ := ht.1
  have htGap : 0 < 1-theta₀ := sub_pos.mpr ht.2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C+1,by linarith,?_⟩
  intro uIn eps O r phi OE rE phiE he he₁ hIn hSmall c a theta D t hSol hSolE hCurve hForce p hp
  have heLt : eps < 1 := he₁.trans_lt (by norm_num)
  let b := Function.invFunOn t (Icc uIn (sourceConeCutoff eps)) p.2
  obtain ⟨hub,hbEnd,hAt,hSub,hClosure,_⟩ := rr64c1_energyDomain hn hΛ he heLt hIn p hp
  change p.1 ≤ b at hub
  change b ≤ sourceConeCutoff eps at hbEnd
  change t b = p.2 at hAt
  have hEnd : sourceConeCutoff eps < 0 := Elem.uEps_neg he
  have hbNeg := hbEnd.trans_lt hEnd
  have hpNeg := hub.trans_lt hbNeg
  have hpIn : uIn ≤ p.1 := hp.1
  have hpWidth : |p.1| ≤ 1 := by
    refine le_trans ?_ hSmall
    rw [abs_of_neg hpNeg, abs_of_neg (hIn.trans hEnd)]
    exact neg_le_neg hpIn
  have hpLo : -1 ≤ p.1 := by rw [abs_of_neg hpNeg] at hpWidth; linarith
  have hcE : NCData.cEps c eps ≠ 0 :=
    mul_ne_zero (sub_pos.mpr heLt).ne' (Elem.b0Par_c_pos n hn).ne'
  obtain ⟨_,_,hEnds,_,_,hNegative,_,_⟩ :=
    rr64c1_matchingGeometry (n := n) hΛ hcE hn₀ hub hbNeg
  have hWidth := (hWidths he he₁ hpLo hub hbEnd).1
  have hyNeg : p.2 < 0 := by
    rw [← hAt]
    exact hNegative (right_mem_Icc.mpr hEnds)
  have hY : t p.1 ≤ p.2 := by rw [← hAt]; exact hEnds
  have hLine (y : ℝ) (hy : y ∈ Icc (t p.1) p.2) :
      (p.1,y) ∈ (Icc p.1 b ×ˢ Icc (t p.1) (t b)) ∩ {q | t q.1 ≤ q.2} :=
    ⟨⟨left_mem_Icc.mpr hub, hAt ▸ hy⟩,hy.1⟩
  have hBound := rr64c1_radiusTransportOnSlice (d := a) (beta := beta)
    hSol hSolE hY hyNeg ⟨abs_pos.mpr hpNeg.ne,hpWidth⟩ hBeta hMargin ht hK hM he.le hWidth
    (fun y hy => hSub (hLine y hy)) (fun y hy => hClosure (hLine y hy))
    (hCurve p.1 ⟨hpIn,hub.trans hbEnd⟩) (fun y hy => hForce (p.1,y) (hSub (hLine y hy)))
  exact hBound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he.le) (by positivity))

end CriticalCollapse.RrChainE
