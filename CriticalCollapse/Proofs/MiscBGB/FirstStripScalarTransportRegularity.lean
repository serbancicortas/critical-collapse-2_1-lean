module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripScalarRegularity
public import CriticalCollapse.Proofs.MiscBGB.FirstStripScalarPropagation

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set NCData

/-- IIF-PHI closed-chart forcing regularity (II-F-CLOSE section 4.2).
Both transport sources are continuous consequences of the two solution
fields. Radius and multiplier nonvanishing are the only division domains. -/
theorem firstStrip_scalar_forcing_continuousOn {n : ℕ} {Lambda eps : ℝ}
    {D : Set (ℝ × ℝ)} {O r phi Oe re phie : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Lambda D O r phi)
    (hse : IsDoubleNullSolution 2 Lambda D Oe re phie)
    (hneg : ∀ p ∈ D, p.2 < 0)
    (hr : ∀ p ∈ D, r p ≠ 0) (hre : ∀ p ∈ D, re p ≠ 0)
    (hmu : ∀ p ∈ D, vEpsFactor n eps p.2 ≠ 0) :
    let mu := fun p : ℝ × ℝ => vEpsFactor n eps p.2
    let P := differenceV D n eps phie (fun p => (1-eps)*phi p)
    let Q := differenceU D phie (fun p => (1-eps)*phi p)
    let Ae := fun p => partialU D re p/re p
    let Be := fun p => mu p*partialV D re p/re p
    let Bc := fun p => partialV D re p/re p
    let Ab := fun p => partialU D r p/r p
    let Bb := fun p => partialV D r p/r p
    let G := fun p => -(1-eps)*((Ae p-Ab p)*partialV D phi p+(Be p-Bb p)*partialU D phi p)
    let H := fun p => -Ae p*(mu p)⁻¹*P p-(1-eps)*
      ((Ae p*(mu p)⁻¹-Ab p)*partialV D phi p+(Bc p-Bb p)*partialU D phi p)
    ContinuousOn (fun p => -Be p*Q p+G p) D ∧ ContinuousOn H D := by
  intro mu P Q Ae Be Bc Ab Bb G H
  have hD := hs.2.1
  have hPhi := hs.2.2.2.2.1
  have hPhiE := hse.2.2.2.2.1
  have hR : ContDiffOn ℝ 1 r D := hs.2.2.2.1.of_le (by norm_num)
  have hRe : ContDiffOn ℝ 1 re D := hse.2.2.2.1.of_le (by norm_num)
  have hPhi1 : ContDiffOn ℝ 1 phi D := hPhi.of_le (by norm_num)
  have hR1u := (Calc.contDiffOn_partialU hD hR).continuousOn
  have hRe1u := (Calc.contDiffOn_partialU hD hRe).continuousOn
  have hR1v := (Calc.contDiffOn_partialV hD hR).continuousOn
  have hRe1v := (Calc.contDiffOn_partialV hD hRe).continuousOn
  have hPhiU := (Calc.contDiffOn_partialU hD hPhi1).continuousOn
  have hPhiV := (Calc.contDiffOn_partialV hD hPhi1).continuousOn
  have hMu : ContinuousOn mu D := (firstStrip_multiplier_contDiffOn hneg n eps 0).continuousOn
  have hMuInv := hMu.inv₀ hmu
  obtain ⟨hP,hQ⟩ := firstStrip_scalar_differences_contDiffOn hD hneg hPhi hPhiE
  have hAe : ContinuousOn Ae D := hRe1u.div hRe.continuousOn hre
  have hBe : ContinuousOn Be D := (hMu.mul hRe1v).div hRe.continuousOn hre
  have hBc : ContinuousOn Bc D := hRe1v.div hRe.continuousOn hre
  have hAb : ContinuousOn Ab D := hR1u.div hR.continuousOn hr
  have hBb : ContinuousOn Bb D := hR1v.div hR.continuousOn hr
  have hG : ContinuousOn G D :=
    (((hAe.sub hAb).mul hPhiV).add ((hBe.sub hBb).mul hPhiU)).const_mul _
  exact ⟨(hBe.neg.mul hQ.continuousOn).add hG,
    ((hAe.neg.mul hMuInv).mul hP.continuousOn).sub
      (((((hAe.mul hMuInv).sub hAb).mul hPhiV).add
        ((hBc.sub hBb).mul hPhiU)).const_mul (1-eps))⟩

/-- IIF-PHI reflected outgoing transport (II-F-CLOSE section 4.4).
The reflected Q and epsilon radius have their exact one-sided derivatives;
the normalized scalar equation and the continuous forcing are derived
from the frozen wave equation, including at a closed chart boundary. -/
theorem firstStrip_scalar_outgoing_transport {n : ℕ} {Lambda eps u w b : ℝ}
    {D : Set (ℝ × ℝ)} {O r phi Oe re phie : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Lambda D O r phi)
    (hse : IsDoubleNullSolution 2 Lambda D Oe re phie)
    (hDense : D ⊆ closure (interior D))
    (hneg : ∀ p ∈ D, p.2 < 0)
    (hr : ∀ p ∈ D, r p ≠ 0) (hre : ∀ p ∈ D, re p ≠ 0)
    (hmu : ∀ p ∈ D, vEpsFactor n eps p.2 ≠ 0)
    (hwb : w ≤ b) (hSegment : ∀ t ∈ Icc w b, (u,-t) ∈ D) :
    let P := differenceV D n eps phie (fun p => (1-eps)*phi p)
    let Q := differenceU D phie (fun p => (1-eps)*phi p)
    let H := fun p => -(partialU D re p/re p)*(vEpsFactor n eps p.2)⁻¹*P p-(1-eps)*
      (((partialU D re p/re p)*(vEpsFactor n eps p.2)⁻¹-partialU D r p/r p)*partialV D phi p+
        (partialV D re p/re p-partialV D r p/r p)*partialU D phi p)
    ContinuousOn (fun t => re (u,-t)) (Icc w b) ∧
    ContinuousOn (fun t => Q (u,-t)) (Icc w b) ∧
    ContinuousOn (fun t => P (u,-t)) (Icc w b) ∧
    ContinuousOn (fun t => -H (u,-t)) (Icc w b) ∧
    (∀ t ∈ Ioo w b, HasDerivWithinAt (fun x => re (u,-x))
      (-partialV D re (u,-t)) (Ioi t) t) ∧
    (∀ t ∈ Ioo w b, HasDerivWithinAt (fun x => Q (u,-x))
      (-partialV D Q (u,-t)) (Ioi t) t) ∧
    ∀ t ∈ Icc w b,
      2*(-partialV D Q (u,-t))+(-partialV D re (u,-t))/re (u,-t)*Q (u,-t) = -H (u,-t) := by
  intro P Q H
  have hReg := firstStrip_scalar_differences_contDiffOn (n := n) (eps := eps) hs.2.1 hneg hs.2.2.2.2.1 hse.2.2.2.2.1
  have hR : ContDiffOn ℝ 1 re D := hse.2.2.2.1.of_le (by norm_num)
  have hRsl := reflected_chart_slice_REG hwb hs.2.1 hSegment hR
  have hPsl := reflected_chart_slice_REG hwb hs.2.1 hSegment hReg.1
  have hQsl := reflected_chart_slice_REG hwb hs.2.1 hSegment hReg.2
  have hc : ContinuousOn (fun t : ℝ => (u,-t)) (Icc w b) :=
    (continuous_const.prodMk continuous_neg).continuousOn
  have hH := (firstStrip_scalar_forcing_continuousOn hs hse hneg hr hre hmu).2
  refine ⟨hRsl.1,hQsl.1,hPsl.1,(hH.comp hc hSegment).neg,hRsl.2.1,hQsl.2.1,?_⟩
  intro t ht
  have hp := hSegment t ht
  have hId := (iifPhi_common_chart_identities (hneg _ hp).ne hs hse hp (hDense hp)
    (hr _ hp) (hre _ hp) (hmu _ hp)).2
  change 2*partialV D Q (u,-t)+(partialV D re (u,-t)/re (u,-t))*Q (u,-t) = H (u,-t) at hId
  linear_combination -hId

/-- IIF-PHI reflected incoming transport (II-F-CLOSE section 4.5).
The radius-weighted P derivative and its continuous forcing are obtained
from TP and the actual reflected characteristic, with no calculus input. -/
theorem firstStrip_scalar_incoming_transport {n : ℕ} {Lambda eps V s t : ℝ}
    {D : Set (ℝ × ℝ)} {O r phi Oe re phie : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Lambda D O r phi)
    (hse : IsDoubleNullSolution 2 Lambda D Oe re phie)
    (hDense : D ⊆ closure (interior D))
    (hneg : ∀ p ∈ D, p.2 < 0)
    (hr : ∀ p ∈ D, r p ≠ 0) (hre : ∀ p ∈ D, 0 < re p)
    (hmu : ∀ p ∈ D, vEpsFactor n eps p.2 ≠ 0)
    (hst : s ≤ t) (hSegment : ∀ x ∈ Icc s t, (-x,V) ∈ D) :
    let P := differenceV D n eps phie (fun p => (1-eps)*phi p)
    let Q := differenceU D phie (fun p => (1-eps)*phi p)
    let Ae := fun p => partialU D re p/re p
    let Be := fun p => vEpsFactor n eps p.2*partialV D re p/re p
    let Ab := fun p => partialU D r p/r p
    let Bb := fun p => partialV D r p/r p
    let G := fun p => -(1-eps)*((Ae p-Ab p)*partialV D phi p+(Be p-Bb p)*partialU D phi p)
    let F := fun x => -(Real.sqrt (re (-x,V))/2)*(-Be (-x,V)*Q (-x,V)+G (-x,V))
    ContinuousOn (fun x => Real.sqrt (re (-x,V))*P (-x,V)) (Icc s t) ∧
    ContinuousOn F (Icc s t) ∧
    (∀ x ∈ Ioo s t, HasDerivWithinAt
      (fun y => Real.sqrt (re (-y,V))*P (-y,V)) (F x) (Ioi x) x) := by
  intro P Q Ae Be Ab Bb G F
  have hReg := firstStrip_scalar_differences_contDiffOn (n := n) (eps := eps) hs.2.1 hneg hs.2.2.2.2.1 hse.2.2.2.2.1
  have hR : ContDiffOn ℝ 1 re D := hse.2.2.2.1.of_le (by norm_num)
  have hRsl := reflected_incoming_slice_REG hst hs.2.1 hSegment hR
  have hPsl := reflected_incoming_slice_REG hst hs.2.1 hSegment hReg.1
  have hc : ContinuousOn (fun x : ℝ => (-x,V)) (Icc s t) :=
    (continuous_neg.prodMk continuous_const).continuousOn
  have hG := (firstStrip_scalar_forcing_continuousOn hs hse hneg hr
    (fun p hp => (hre p hp).ne') hmu).1
  refine ⟨hRsl.1.sqrt.mul hPsl.1,
    (hRsl.1.sqrt.div_const 2).neg.mul (hG.comp hc hSegment),?_⟩
  intro x hx
  have hp := hSegment x ⟨hx.1.le,hx.2.le⟩
  have hId := (iifPhi_common_chart_identities (hneg _ hp).ne hs hse hp (hDense hp)
    (hr _ hp) (hre _ hp).ne' (hmu _ hp)).1
  change 2*partialU D P (-x,V)+Ae (-x,V)*P (-x,V) = -Be (-x,V)*Q (-x,V)+G (-x,V) at hId
  have hReflected : 2*(-partialU D P (-x,V))+
      (-partialU D re (-x,V))/re (-x,V)*P (-x,V) =
      -(-Be (-x,V)*Q (-x,V)+G (-x,V)) := by
    dsimp only [Ae] at hId
    linear_combination -hId
  have hDeriv := firstStrip_sqrt_transport (hre _ hp) (hRsl.2.1 x hx) (hPsl.2.1 x hx) hReflected
  convert hDeriv using 1 <;> dsimp only [F] <;> ring

end CriticalCollapse.MiscBGB
