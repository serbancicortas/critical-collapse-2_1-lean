module

public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.RrChainB.CurvePhysicalChartJets

@[expose] public section

namespace CriticalCollapse.RrChainC
open Set GammaCe RrChainB

/-- Graph node RR-F1-T2 (RR-F1-DOWNSTREAM T2, (R-I)).
On a contained left-hand fibre, subtracting the clipped anomaly preserves
each of the three power-chart jets. The entire closed fibre can be used
up to the seam, with the left within-domain derivatives at the seam. -/
theorem rrF1T2_matchingConeLeftPowerRemainder
    {a b eps Λ m lo hi u : ℝ} {G : Set (ℝ × ℝ)} {ell : ℝ × ℝ → ℝ}
    (D : NonCollapsingSolutionData a b eps Λ) (ha : a < 0) (hm : 0 < m)
    (hhi : hi ≤ a) (hInterval : lo < hi)
    (hG : UniqueDiffOn ℝ G) (hLapse : ContDiffOn ℝ 3 ell G)
    (hFibre : ∀ v ∈ Icc lo hi, (u,v) ∈ G) :
    let P := fun v : ℝ => -|v|^(1/(2*m))
    let J := Icc (P lo) (P hi)
    let v := outgoingPowerInverse m
    let H := fun w => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,w))
    let E := fun V => if P a < V then H (v V) else H (v (P a))
    let L := fun V => ell (u,v V)-E V
    ContDiffOn ℝ 3 L J ∧
    ∀ V ∈ J,
      let p := (u,v V)
      let W := -V
      let j₁ := 2*m*W^(2*m-1)
      let j₂ := -(2*m)*(2*m-1)*W^(2*m-2)
      let j₃ := 2*m*(2*m-1)*(2*m-2)*W^(2*m-3)
      let e₁ := partialV G ell p
      let e₂ := partialV G (partialV G ell) p
      let e₃ := partialV G (partialV G (partialV G ell)) p
      derivWithin L J V = j₁*e₁ ∧
      iteratedDerivWithin 2 L J V = j₂*e₁+j₁^2*e₂ ∧
      iteratedDerivWithin 3 L J V = j₃*e₁+3*j₁*j₂*e₂+j₁^3*e₃ := by
  intro P J v H E L
  have hP : P hi ≤ P a := by
    apply neg_le_neg
    rw [abs_of_neg (hhi.trans_lt ha),abs_of_neg ha]
    exact Real.rpow_le_rpow (neg_nonneg.mpr ha.le) (neg_le_neg hhi) (by positivity)
  obtain ⟨_,hF,hJets⟩ := rr64A_physicalChartJets hInterval (hhi.trans_lt ha)
    hm hG hLapse hFibre
  let F := fun V => ell (u,v V)
  have hEq : EqOn L (fun V => F V-H (v (P a))) J := by
    intro V hV
    have hh : ¬ P a < V := not_lt_of_ge (hV.2.trans hP)
    dsimp only [L,E,F]
    rw [ite_eq_right hh]
  refine ⟨(hF.sub contDiffOn_const).congr hEq,?_⟩
  intro V hV p W j₁ j₂ j₃ e₁ e₂ e₃
  have hEqJet (j : ℕ) (hj : 0 < j) :
      iteratedDerivWithin j L J V = iteratedDerivWithin j F J V := by
    rw [iteratedDerivWithin_congr hEq hV]
    have hConst : (fun V => F V-H (v (P a))) = fun V => -H (v (P a))+F V := by
      funext V
      ring
    rw [hConst,iteratedDerivWithin_const_add hj]
  have hFirst := hEqJet 1 (by decide)
  simp only [iteratedDerivWithin_one] at hFirst
  rw [hFirst,hEqJet 2 (by decide),hEqJet 3 (by decide)]
  exact hJets V hV

end CriticalCollapse.RrChainC
