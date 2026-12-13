module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripSmoothCorrectedChart
public import CriticalCollapse.Proofs.RrChainC.MatchingConePowerAnomaly

@[expose] public section
namespace CriticalCollapse.RrChainC

open Set GammaCe EpsChainB RrChainB

/-- RR-F1-CH (T1) and RR-64-B2-SIDES (§5.5). The actual clipped cone
anomaly gives a smooth outgoing reparametrization on either side of
the seam. A physical solution on the corresponding set carries the
same double-null equations and the exact transformed lapse there. -/
theorem rr64b2Sides_actualCorrectedSolution {a b eps Λ m A : ℝ}
    (D : NonCollapsingSolutionData a b eps Λ) (hb : b < 0) (hm : 0 < m)
    {S : Set (ℝ × ℝ)} {J : Set ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ S Ω r φ) (hNeg : ∀ p ∈ S, p.2 < 0)
    (hOrd : J.OrdConnected) (hNt : J.Nontrivial) :
    let q := 1/(2*m)
    let Q := fun z : ℝ => -|z|^q
    let v := outgoingPowerInverse m
    let H := fun z => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,z))
    let E := fun t => if Q a < t then H (v t) else H (v (Q a))
    let F := renormalizedV E (Q b)
    let w := fun p : ℝ × ℝ => (p.1,v (Function.invFunOn F J p.2))
    let chart := fun p : ℝ × ℝ => (p.1,F (Q p.2))
    let T := chart '' S
    let Ωhat := fun p => Ω (w p)/(q*(-(w p).2)^(q-1)*Real.exp (E (Function.invFunOn F J p.2)))
    A ≤ Q a → J ⊆ Icc A (Q b) →
    (J ⊆ Iic (Q a) ∨ J ⊆ Ici (Q a)) →
    (∀ p ∈ S, Q p.2 ∈ J) →
    IsDoubleNullSolution 3 Λ T Ωhat (r ∘ w) (φ ∘ w) ∧
    ∀ p ∈ S, w (chart p) = p ∧
      Ωhat (chart p) = (2*m*|Q p.2|^(2*m-1)*Ω p)*Real.exp (-E (Q p.2)) := by
  intro q Q v H E F w chart T Ωhat hA hJ hSide hSJ
  have ha : a < 0 := D.hab.trans hb
  have hQab : Q a < Q b := by
    apply neg_lt_neg
    rw [abs_of_neg ha,abs_of_neg hb]
    exact Real.rpow_lt_rpow (neg_nonneg.mpr hb.le) (neg_lt_neg D.hab) (by positivity)
  have hRight : ContDiffOn ℝ 3 E (Icc (Q a) (Q b)) :=
    (rrF1T2_matchingConePowerAnomaly D hb hm).1
  have hlEq : EqOn E (fun _ => H (v (Q a))) (Icc A (Q a)) :=
    fun t ht => ite_eq_right (not_lt_of_ge ht.2)
  have hLeft : ContDiffOn ℝ 3 E (Icc A (Q a)) := contDiffOn_const.congr hlEq
  have hE : ContinuousOn E (Icc A (Q b)) := by
    rw [← Icc_union_Icc_eq_Icc hA hQab.le]
    exact hLeft.continuousOn.union_of_isClosed hRight.continuousOn isClosed_Icc isClosed_Icc
  have hSmooth : ContDiffOn ℝ 3 E J := by
    rcases hSide with hl | hr
    · exact hLeft.mono fun t ht => ⟨(hJ ht).1,hl ht⟩
    · exact hRight.mono fun t ht => ⟨hr ht,(hJ ht).2⟩
  have hq : 0 < q := by dsimp only [q]; positivity
  have hQ (t : ℝ) (ht : t < 0) : negativePowerChart q t = Q t := by
    rw [negativePowerChart,show Q t = -|t|^q from rfl,abs_of_neg ht]
  have hw : negativePowerChart q⁻¹ = v := by
    have eq : q⁻¹ = 2*m := by dsimp only [q]; rw [one_div,inv_inv]
    rw [eq]
    rfl
  have hSame : (fun p : ℝ × ℝ => (p.1,F (negativePowerChart q p.2))) '' S = T := by
    exact Set.image_congr fun p hp => by rw [hQ _ (hNeg p hp)]
  have hD' p (hp : p ∈ S) : negativePowerChart q p.2 ∈ J := by
    rw [hQ _ (hNeg p hp)]
    exact hSJ p hp
  have hSol' := firstStrip_solution_powerAndCorrectedSide hq hNeg hE hJ hOrd hNt hSmooth hD' hSol
  dsimp only at hSol'
  rw [hw] at hSol'
  change IsDoubleNullSolution 3 Λ ((fun p : ℝ × ℝ => (p.1,F (negativePowerChart q p.2))) '' S)
    Ωhat (r ∘ w) (φ ∘ w) at hSol'
  rw [hSame] at hSol'
  obtain ⟨hDiffeo,_⟩ := firstStrip_correctedChart_sideDiffeo hE hJ hOrd hNt hSmooth
  refine ⟨hSol',?_⟩
  intro p hp
  have hInv : Function.invFunOn F J (F (Q p.2)) = Q p.2 := hDiffeo.leftInvOn (hSJ p hp)
  have hPow : v (Q p.2) = p.2 := rrF1ChDef_powerInverse_left hm (hNeg p hp)
  have hwP : w (chart p) = p := Prod.ext rfl ((congrArg v hInv).trans hPow)
  refine ⟨hwP,?_⟩
  change Ω (w (chart p))/(q*(-(w (chart p)).2)^(q-1)*
    Real.exp (E (Function.invFunOn F J (F (Q p.2))))) = _
  rw [hwP,hInv,Real.exp_neg]
  have hP : -(p.2) > 0 := neg_pos.mpr (hNeg p hp)
  have hα : q*(2*m-1) = -(q-1) := by
    have eq : q*(2*m) = 1 := by dsimp only [q]; field_simp
    linarith only [eq]
  have hAbs : |Q p.2|^(2*m-1) = (-(p.2))^(-(q-1)) := by
    change |-|(p.2)|^q|^(2*m-1) = _
    rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      abs_of_neg (hNeg p hp),← Real.rpow_mul hP.le,hα]
  rw [hAbs,Real.rpow_neg hP.le,div_eq_mul_inv,mul_inv_rev,mul_inv_rev]
  have hqi : q⁻¹ = 2*m := by dsimp only [q]; rw [one_div,inv_inv]
  rw [hqi]
  ring

end CriticalCollapse.RrChainC
