module

public import CriticalCollapse.Proofs.EpsChainB.RealOutgoingLapse
public import CriticalCollapse.Proofs.EpsChainB.RealScalarWeight
public import CriticalCollapse.Proofs.RiiOwnerB.ScalarPointwise

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set NCData

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR-64-B1 (B1-Omega-V), RR64B-CLOSE section 4.4: on the literal source
power image the corrected outgoing lapse derivative has the precise
moving-endpoint weight and a uniform bound. One positive coefficient
precedes epsilon, both cone endpoints, all fields and the source anomaly
h-hat-1. The raw derivative retains the anomaly explicitly. Actual
perturbed-data existence and numerical scalar/C0/trace inputs remain
obligations; this component is not a full RR-64-B1 export. -/
theorem firstStripPower_outgoingLapse_uniform
    (c Λ C P Q T : ℝ) (hΛ : Λ < 0)
    (hC : 0 ≤ C) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hT : 0 ≤ T) :
    ∃ B > 0, ∀ eps : ℝ,
      let a := (cEps c eps)^2
      let m := 1/(2*(1-a))
      3/4 ≤ a → a < 1 → ∀ uIn uE : ℝ,
      -1 ≤ uIn → uE < 0 → ∀ O R Φ : ℝ × ℝ → ℝ, ∀ h₁ : ℝ → ℝ,
      let E := (fun z : ℝ × ℝ => (z.1,negativePowerChart (1-a) z.2)) ''
        {z : ℝ × ℝ | z ∈ regionIIEps uIn uE c Λ eps ∧ z.2 ≤ vCurveEps c Λ eps uE}
      IsDoubleNullSolution 2 Λ E O R Φ →
      (∀ q ∈ E, |O q| ≤ C*|q.1|^a ∧
        |partialU E Φ q-cEps c eps/(|q.1|)| ≤ P*|q.1|^(1-a*(a+1)) ∧
        |partialV E Φ q| ≤ Q*(|q.2|^(m-1)*|q.1|^(-(1/2):ℝ)+|q.1|^(a+1))) →
      (∀ u ∈ Icc uIn uE,
        let V := negativePowerChart (1-a) (vCurveEps c Λ eps u)
        |partialV E (fun z => Real.log (O z)) (u,V)-h₁ V| ≤ T*|V|^(m-1)*|u|^(-(1/2):ℝ)) →
      ∀ q ∈ E, ∃ s ∈ Icc q.1 uE,
        negativePowerChart (1-a) (vCurveEps c Λ eps s) = q.2 ∧ (s,q.2) ∈ E ∧
        (|partialV E (fun z => Real.log (O z)) q-h₁ q.2| +
          |partialV E (fun z => Real.log (O z)) (s,q.2)-h₁ q.2| ≤
          B*(|q.1|^(a+1)+|q.2|^(m-1)*|s|^(-(1/2):ℝ))) ∧
        |partialV E (fun z => Real.log (O z)) q-h₁ q.2| ≤ B ∧
        |partialV E (fun z => Real.log (O z)) q| ≤ B+|h₁ q.2| := by
  let H := max 1 (|Λ|^2)
  let L := 2*T+2*(|Λ|/2*C+(1+P)*Q)
  let B := L*(H+2)+1
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hLB : L ≤ B := by dsimp [B]; nlinarith [mul_nonneg hL hH]
  refine ⟨B,hB,?_⟩
  intro eps a m ha ha1 uIn uE huIn huE O R Φ h₁ E hsol hrows htrace q hq
  have hc : cEps c eps ≠ 0 := by
    intro hh
    have : 3/4 ≤ (0:ℝ) := by simpa only [a,hh,zero_pow (by norm_num : 2 ≠ 0)] using ha
    norm_num at this
  have hα : a*(a+1) ≤ 2 := by
    have hh := mul_nonneg (sub_nonneg.mpr ha1.le) (show 0 ≤ a+2 by linarith)
    nlinarith only [hh]
  have hce : |cEps c eps| ≤ 1 := abs_le.mpr ⟨by dsimp [a] at ha1; nlinarith,
    by dsimp [a] at ha1; nlinarith⟩
  have hβ : 0 < 2-a*(a+1) := by
    have hh := mul_pos (sub_pos.mpr ha1) (show 0 < a+2 by linarith)
    nlinarith only [hh]
  obtain ⟨hK,_⟩ := firstStripPower_coefficient_uniform hΛ ha ha1
  have he : E = {z : ℝ × ℝ | uIn ≤ z.1 ∧ z.1 ≤ uE ∧
      -((curveCoeffEps c Λ eps)^(1-a)*|z.1|^(2-a*(a+1))) ≤ z.2 ∧
        z.2 ≤ -((curveCoeffEps c Λ eps)^(1-a)*|uE|^(2-a*(a+1)))} :=
    firstStripPower_eq_realFirstStrip hΛ hc ha1 huE
  have hg := hq
  rw [he] at hg
  obtain ⟨s,⟨hs,hmatch⟩,_⟩ := realFirstStrip_matchingPoint huE hK hβ hg
  have hseg := realFirstStrip_horizontal huE hK hβ hg hs hmatch
  have hsE : (s,q.2) ∈ E := by rw [he]; exact hseg.2 s ⟨hs.1,le_rfl⟩
  have hcurve : negativePowerChart (1-a) (vCurveEps c Λ eps s) = q.2 := by
    rw [firstStripPower_matchingCurve hΛ hc]
    exact hmatch
  have hX (z : ℝ × ℝ) (hz : z ∈ E) : 0 < |z.1| ∧ |z.1| ≤ 1 := by
    rw [he] at hz
    have hz0 := hz.2.1.trans_lt huE
    refine ⟨abs_pos.mpr hz0.ne,?_⟩
    rw [abs_of_neg hz0]
    linarith [hz.1]
  have hPU : ∀ z ∈ E, |partialU E Φ z| ≤ (1+P)*|z.1|^(-1:ℝ) := by
    intro z hz
    exact RiiOwnerB.duPhi_bound_of_asymptotic (hX z hz).1 (hX z hz).2 hce hα hP
      (hrows z hz).2.1
  have ht := htrace s ⟨hg.1.trans hs.1,hs.2⟩
  dsimp only at ht
  rw [hcurve] at ht
  have hest : |partialV E (fun z => Real.log (O z)) q-h₁ q.2| +
      |partialV E (fun z => Real.log (O z)) (s,q.2)-h₁ q.2| ≤
        L*(|q.1|^(a+1)+|q.2|^(m-1)*|s|^(-(1/2):ℝ)) := by
    rw [he] at hsol hrows hPU ht ⊢
    exact realFirstStrip_outgoingLapse_bound (show 0 ≤ a by linarith) hβ huE hK
      hC (show 0 ≤ 1+P by positivity) hQ hT hsol
      (fun z hz => ⟨(hrows z hz).1,hPU z hz,(hrows z hz).2.2⟩) hg hs hmatch ht
  have hw := firstStripPower_scalarWeight_uniform hΛ ha ha1 huIn huE hsE
  have hx := Real.rpow_le_one (hX q hq).1.le (hX q hq).2
    (show 0 ≤ a+1 by linarith)
  have hsum : |partialV E (fun z => Real.log (O z)) q-h₁ q.2| +
      |partialV E (fun z => Real.log (O z)) (s,q.2)-h₁ q.2| ≤ B := by
    apply hest.trans
    apply (mul_le_mul_of_nonneg_left (add_le_add hx hw) hL).trans
    dsimp [B]
    nlinarith [mul_nonneg hL (by linarith : 0 ≤ H)]
  have hcorr : |partialV E (fun z => Real.log (O z)) q-h₁ q.2| ≤ B :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans hsum
  refine ⟨s,hs,hcurve,hsE,hest.trans (mul_le_mul_of_nonneg_right hLB (by positivity)),hcorr,?_⟩
  calc
    _ = |(partialV E (fun z => Real.log (O z)) q-h₁ q.2)+h₁ q.2| := by ring_nf
    _ ≤ |partialV E (fun z => Real.log (O z)) q-h₁ q.2|+|h₁ q.2| := abs_add_le _ _
    _ ≤ B+|h₁ q.2| := add_le_add hcorr le_rfl

end CriticalCollapse.EpsChainB
