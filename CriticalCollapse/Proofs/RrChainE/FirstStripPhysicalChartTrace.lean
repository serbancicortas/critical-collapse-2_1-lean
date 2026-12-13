module

public import CriticalCollapse.Proofs.RrChainE.FirstStripChartWeights
public import CriticalCollapse.Proofs.RrChainE.FirstStripPhysicalCurveWeights
public import CriticalCollapse.Proofs.RrChainE.FirstStripPointwiseWidth

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set RiiEps

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.2 and 2.6).
The chart factor and its inverse are within an incoming-power loss of one
throughout the inverse matching trace. The constant and the cone threshold
are fixed independently of the cone and epsilon. -/
theorem rr64c1_physicalChartTrace {n : ℕ} (hn : 4 ≤ n) {Λ eta : ℝ}
    (hΛ : Λ < 0) (heta : 0 < eta) (heta₁ : eta ≤ 1) :
    let c := Elem.b0c n
    let a := c^2
    let theta := eta/(40*(n : ℝ))
    ∃ U ∈ Ioc (0 : ℝ) 1, ∃ C > 0, ∀ {uIn eps : ℝ},
      0 < eps → eps ≤ 1/16 → uIn < sourceConeCutoff eps → |uIn| ≤ U →
      ∀ p ∈ firstStripSourceDomain n Λ uIn eps,
        let t := fun x => -|NCData.vCurveEps c Λ eps x|^(1/(2*(n : ℝ)))
        let b := Function.invFunOn t (Icc uIn (sourceConeCutoff eps)) p.2
        let s := Function.invFunOn t (Icc p.1 b)
        ∀ y ∈ Icc (t p.1) p.2,
          let mu := ((1-a)/(1-(NCData.cEps c eps)^2))*
            |y|^(2*(n : ℝ)*((NCData.cEps c eps)^2-a))
          |mu-1| ≤ C*eps*|s y|^(-theta) ∧
          |mu⁻¹-1| ≤ C*eps*|s y|^(-theta) := by
  intro c a theta
  have hn₀ : 0 < n := by omega
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 ≤ a := sq_nonneg _
  have ha₁ : a < 1 := by
    change (Elem.b0c n)^2 < 1
    rw [Elem.b0Par_c_sq n hn]
    have : 0 < 1/(2*(n : ℝ)) := by positivity
    linarith
  have ht : 0 < theta := by dsimp [theta]; positivity
  have ht₁ : theta ≤ 1 := by
    exact (div_le_iff₀ (show 0 < 40*(n : ℝ) by positivity)).2 (by linarith)
  obtain ⟨L,hL,U₁,hU₁,hWidth⟩ := rr64c1_physicalBulkWidth hn hΛ
  obtain ⟨U₂,hU₂,K,hK,k,hk,kV,hkV,hCurve⟩ := rr64c1_physicalCurveWeights hn hΛ
  let A := 2*a/(1-a)
  let d := theta/(a+2)
  let C := Real.exp (A+2*a*L)*A*d⁻¹*kV^(-d)
  have hC : 0 ≤ C := by dsimp [C,A,d]; positivity
  refine ⟨min U₁ U₂,⟨lt_min hU₁.1 hU₂.1,(min_le_left _ _).trans hU₁.2⟩,
    C+1,by linarith,?_⟩
  intro uIn eps he he₁ hIn hSmall p hp t b s y hy mu
  have heLt := he₁.trans_lt (show (1/16 : ℝ) < 1 by norm_num)
  have hbNeg : b < 0 := by
    have hb := (rr64c1_energyDomain hn hΛ he heLt hIn p hp).2.1
    exact hb.trans_lt (Elem.uEps_neg he)
  obtain ⟨hub,_,hAt,hSub,_,_⟩ := rr64c1_energyDomain hn hΛ he heLt hIn p hp
  change t b = p.2 at hAt
  have hcE : NCData.cEps c eps ≠ 0 :=
    mul_ne_zero (sub_pos.mpr heLt).ne' (Elem.b0Par_c_pos n hn).ne'
  have hy' : y ∈ Icc (t p.1) (t b) := hAt.symm ▸ hy
  obtain ⟨htc,_,_,hs,_,_,_,_⟩ :=
    rr64c1_matchingGeometry (n := n) hΛ hcE hn₀ hub hbNeg
  have hMono : MonotoneOn t (Icc p.1 b) := by
    intro x _ z hz hxz
    exact (rr64c1_matchingGeometry (n := n) hΛ hcE hn₀ hxz
      (hz.2.trans_lt hbNeg)).2.2.1
  have hyImage : y ∈ t '' Icc p.1 b := by
    rwa [htc.continuousOn.image_Icc_of_monotoneOn hub hMono]
  have hSy : t (s y) = y := Function.invFunOn_eq hyImage
  have hD : (s y,y) ∈ firstStripSourceDomain n Λ uIn eps :=
    hSub ⟨⟨hs hy',hy'⟩,hSy.le⟩
  obtain ⟨hsPos,hsOne,hyPos,hyLe,_,hLog⟩ :=
    hWidth he he₁ hIn (hSmall.trans (min_le_left _ _)) (s y,y) hD
  obtain ⟨_,_,hLower,_⟩ := (hCurve he he₁ hIn
    (hSmall.trans (min_le_right _ _)) p hp).2.2 y hy
  have hvPos : 0 < |y|^(2*(n : ℝ)) := Real.rpow_pos_of_pos hyPos _
  have hAe : (NCData.cEps c eps)^2 = (1-eps)^2*a := by
    change (((1-eps)*c)^2) = (1-eps)^2*c^2
    rw [mul_pow]
  have hMu : ((1-a)/(1-(1-eps)^2*a))*(|y|^(2*(n : ℝ)))^((1-eps)^2*a-a) = mu := by
    dsimp only [mu]
    rw [hAe]
    exact congrArg (fun z : ℝ => ((1-a)/(1-(1-eps)^2*a))*z)
      (Real.rpow_mul (abs_nonneg y) _ _).symm
  have h := rr64c1_matchingChartWeights ha ha₁ he.le heLt.le hvPos
    (hyLe.trans hsOne) hLog ht ht₁ hkV hsPos hLower
  change |((1-a)/(1-(1-eps)^2*a))*(|y|^(2*(n : ℝ)))^((1-eps)^2*a-a)-1| ≤
      C*eps*|s y|^(-theta) ∧
    |(((1-a)/(1-(1-eps)^2*a))*(|y|^(2*(n : ℝ)))^((1-eps)^2*a-a))⁻¹-1| ≤
      C*eps*|s y|^(-theta) at h
  rw [hMu] at h
  have hEnlarge : C*eps*|s y|^(-theta) ≤ (C+1)*eps*|s y|^(-theta) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) he.le)
      (Real.rpow_nonneg (abs_nonneg _) _)
  exact ⟨h.1.trans hEnlarge,h.2.trans hEnlarge⟩

end CriticalCollapse.RrChainE
