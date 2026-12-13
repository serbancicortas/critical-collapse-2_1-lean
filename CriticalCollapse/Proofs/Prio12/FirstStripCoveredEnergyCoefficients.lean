module

public import CriticalCollapse.Proofs.Prio12.FirstStripCoefficientBounds
public import CriticalCollapse.Proofs.Prio12.FirstStripCoveredBoundaryDerivatives

@[expose] public section

namespace CriticalCollapse.Prio12
open Set NCData DoubleNull Elem EpsChainB

/-- RR-64-B1, RR64B-CLOSE §§3.2–3.3. The improved physical radius
rows on a covered test set give the two wave coefficient errors
on its power image. Both radius derivatives are transferred from
the same ambient development. -/
theorem rr64b1_coveredEnergyCoefficients {c Λ eps n Cr Cu Cd : ℝ}
    (ha : (cEps c eps)^2 < 1) (hCr : 0 ≤ Cr) (hCu : 0 ≤ Cu) (hCd : 0 ≤ Cd)
    {D B G : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hBD : B ⊆ D) (hGB : G ⊆ B) (hB : UniqueDiffOn ℝ B)
    (hr : DifferentiableOn ℝ r D) (hNeg : ∀ p ∈ B, p.2 < 0) :
    let d := cEps c eps
    let a := d^2
    let b := 1-a
    let m := 1/(2*b)
    let α := alphaC d
    let F := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
    let T := F '' B
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
    let rW := r ∘ w
    let J := fun q : ℝ × ℝ => 2*m*|q.2|^(2*m-1)
    2 ≤ m → m ≤ n →
    (∀ p ∈ G, p.1 < 0 ∧ |p.1| ≤ 1 ∧ |p.1|/4 ≤ r p ∧
      |r p-|p.1|/2| ≤ Cr*|p.1|^(a+2) ∧ |partialU D r p+1/2| ≤ Cu*|p.1|^2 ∧
      (∃ e : ℝ, |e| ≤ Cd*|p.1|^(2-α) ∧ partialV D r p = dvRA d Λ p*(1+e))) →
    ∀ q ∈ F '' G,
      0 < rW q ∧
      |partialU T rW q/rW q+|q.1|⁻¹| ≤ (4*Cu+4*Cr)*|q.1|^a ∧
      |partialV T rW q/rW q-(2*J q*dvRA d Λ (w q)/|q.1|)| ≤
        (4*Cd+8*Cr)*(n*(1+|Λ|))*|q.1|^(1-α)*(|q.2|^(2*m-1)+|q.1|^(a+2)) := by
  intro d a b m α F T w rW J hm hmn hRows q hq
  obtain ⟨p,hp,rfl⟩ := hq
  have hpB := hGB hp
  obtain ⟨hu,hu₁,hr₀,hrE,hrU,e,he,hSlope⟩ := hRows p hp
  have hb : 0 < b := sub_pos.mpr ha
  have hpV := hNeg p hpB
  have hNegV : (F p).2 < 0 :=
    neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hpV) _)
  have hBack : w (F p) = p := by
    simp only [w,F,negativePowerChart_inverse hb.ne' hpV,Prod.eta]
  have hIndex : 2*m*(1-d^2) = 1 := by
    change 2*(1/(2*b))*b = 1
    field_simp
  have hInv : b⁻¹ = 2*m := by
    change b⁻¹ = 2*(1/(2*b))
    field_simp
  have hRef : 0 ≤ dvRA d Λ p := by unfold dvRA; positivity
  have hJ : 0 ≤ J (F p) := by dsimp only [J]; positivity
  have hDiff := rr64b1_coveredCurveFluxDerivative ha hBD hBD hB hr
    (differentiableOn_const (c := (0:ℝ))) hNeg hpB
  have hErr : EqOn (fun q => r (w q)-(0:ℝ)) rW T := fun q _ => sub_zero _
  have hU := hDiff.1
  have hV := hDiff.2
  change partialU T (fun q => r (w q)-0) (F p) = _ at hU
  change partialV T (fun q => r (w q)-0) (F p) = _ at hV
  have hU₀ : partialU D (fun _ => (0:ℝ)) p = 0 := by simp [partialU]
  have hV₀ : partialV D (fun _ => (0:ℝ)) p = 0 := by simp [partialV]
  rw [partialU_congr hErr (mem_image_of_mem F hpB),hU₀,sub_zero] at hU
  rw [partialV_congr hErr (mem_image_of_mem F hpB),hV₀,sub_zero] at hV
  have hV' : partialV T rW (F p) = J (F p)*partialV D r p := hV
  have hVerr : |partialV T rW (F p)-J (F p)*dvRA d Λ p| ≤
      Cd*(J (F p)*dvRA d Λ p)*|p.1|^(2-α) := by
    rw [hV',hSlope,show J (F p)*(dvRA d Λ p*(1+e))-J (F p)*dvRA d Λ p =
      (J (F p)*dvRA d Λ p)*e by ring,abs_mul,abs_of_nonneg (mul_nonneg hJ hRef)]
    calc
      _ ≤ (J (F p)*dvRA d Λ p)*(Cd*|p.1|^(2-α)) := mul_le_mul_of_nonneg_left he (mul_nonneg hJ hRef)
      _ = _ := by ring
  have hBack' : (p.1,negativePowerChart (2*m) (F p).2) = p := by
    simpa only [w,F,hInv] using hBack
  have hrW : rW (F p) = r p := congrArg r hBack
  refine ⟨lt_of_lt_of_le (div_pos (abs_pos.mpr hu.ne) (by norm_num)) (hrW.symm ▸ hr₀),?_⟩
  have hCoe := strip2B_realFirstStripCoefficientBounds (n := n) (Λ := Λ)
    (rv := partialV T rW (F p)) hCr hCu hCd hm hmn ha.le hIndex hu hu₁ hNegV hr₀ hrE hrU
  rw [hBack'] at hCoe
  have hCoe' := hCoe hVerr
  simpa only [hrW,hBack,hU,F,J,a,α,alphaC,d,mul_assoc] using hCoe'

end CriticalCollapse.Prio12
