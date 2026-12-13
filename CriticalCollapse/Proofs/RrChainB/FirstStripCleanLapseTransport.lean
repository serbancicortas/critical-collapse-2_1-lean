module

public import CriticalCollapse.Proofs.RrChainB.FirstStripLapsePointwise
public import CriticalCollapse.Proofs.Prio12.FirstStripEnergyIdentities
public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripSource
public import CriticalCollapse.Proofs.RrChainD.Transport

@[expose] public section

namespace CriticalCollapse.RrChainB

open Set DoubleNull NCData EpsChainB Prio12 RrChainD

/-- RR-64-B1, B1-ΩV (RR64B-CLOSE §4.4). On each closed incoming
segment of the actual first strip, the outgoing lapse equation transports
the curve derivative with the same outgoing-only correction at both ends. -/
theorem rr64B1_cleanLapseOnPowerStrip (A P : ℝ) (hA : 0 ≤ A) (hP : 0 ≤ P)
    {c Λ eps uIn uE : ℝ} (hΛ : Λ < 0)
    (ha₀ : 3/4 ≤ (cEps c eps)^2) (ha₁ : (cEps c eps)^2 < 1) (huE : uE < 0)
    {Ω r φ : ℝ × ℝ → ℝ} (H₁ : ℝ → ℝ) :
    let a := (cEps c eps)^2
    let b := 1-a
    let m := 1/(2*b)
    let β := 2-alphaEps c eps
    let K := (curveCoeffEps c Λ eps)^b
    let E := (fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)) ''
      {p : ℝ × ℝ | p ∈ regionIIEps uIn uE c Λ eps ∧ p.2 ≤ vCurveEps c Λ eps uE}
    let VC := fun u => negativePowerChart b (vCurveEps c Λ eps u)
    let uC := fun W : ℝ => -(|W|/K)^(1/β)
    let L := fun p : ℝ × ℝ => partialV E (fun q => Real.log (Ω q)) p - H₁ p.2
    IsDoubleNullSolution 3 Λ E Ω r φ →
    (∀ p ∈ E, |Ω p| ≤ P*|p.1|^a ∧ |partialU E φ p| ≤ P*|p.1|⁻¹ ∧
      |partialV E φ p| ≤ P*(|p.2|^(m-1)*|p.1|^(-(1/2):ℝ)+|p.1|^(a+1))) →
    (∀ u ∈ Icc uIn uE, |L (u,VC u)| ≤ A*|VC u|^(m-1)*|u|^(-(1/2):ℝ)) →
    ∀ p ∈ E,
      |L p|+|L (uC p.2,p.2)| ≤
        (1+2*A+2*(|Λ/2| * P+P^2))*(|p.1|^(a+1)+|p.2|^(m-1)*|uC p.2|^(-(1/2):ℝ)) := by
  intro a b m β K E VC uC L hSol hRows hCurve p hp
  have ha : 0 ≤ a := sq_nonneg _
  have hd : cEps c eps ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha₀)
  have hK : 0 < K := (firstStripPower_coefficient_uniform hΛ ha₀ ha₁).1
  have hβ : 0 < β := by
    have hx := mul_pos (sub_pos.mpr ha₁) (show 0 < a+2 by linarith)
    change 0 < 2-a*(a+1)
    nlinarith only [hx]
  have hE : E = {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ uE ∧
      -(K*|q.1|^β) ≤ q.2 ∧ q.2 ≤ -(K*|uE|^β)} :=
    firstStripPower_eq_realFirstStrip hΛ hd ha₁ huE
  have hp' := hp
  rw [hE] at hp'
  obtain ⟨s,⟨hs,hsEq⟩,_⟩ := realFirstStrip_matchingPoint huE hK hβ hp'
  obtain ⟨hs₀,hSeg⟩ := realFirstStrip_horizontal huE hK hβ hp' hs hsEq
  have hsU : uC p.2 = s := strip2B_realFirstStripMatchingTime hK hβ hs₀ hsEq
  have hsC : VC s = p.2 := (firstStripPower_matchingCurve hΛ hd s).trans hsEq
  have hV : 0 < |p.2| := abs_pos.mpr (hp'.2.2.2.trans_lt
    (neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr huE.ne) _)))).ne
  have hSeg' : MapsTo (fun x : ℝ => (x,p.2)) (Icc p.1 s) E := by
    intro x hx
    rw [hE]
    exact hSeg x hx
  have hs' : s ∈ Icc uIn uE := ⟨hp'.1.trans hs.1,hs.2⟩
  have hTrace := hCurve s hs'
  rw [hsC] at hTrace
  let ℓ := fun q : ℝ × ℝ => Real.log (Ω q)
  have hDiff : DifferentiableOn ℝ (partialV E ℓ) E :=
    (contDiffOn_partialV (n := 2) (strip2G_regularity hSol).2.1 hSol.2.1).differentiableOn (by norm_num)
  have hReg : ContinuousOn (fun x : ℝ =>
      (Λ/2)*Ω (x,p.2)-partialU E φ (x,p.2)*partialV E φ (x,p.2)) (Icc p.1 s) := by
    have hφ := hSol.2.2.2.2.1
    have hΩ := hSol.2.2.1.continuousOn
    exact (((hΩ.const_mul (Λ/2)).sub
      ((contDiffOn_partialU (n := 2) hφ hSol.2.1).continuousOn.mul
       (contDiffOn_partialV (n := 2) hφ hSol.2.1).continuousOn)).comp
       (continuous_id.prodMk continuous_const).continuousOn hSeg')
  rw [hsU]
  simpa only [neg_div] using rr64B1_outgoingLapseFromTransport A hA (m := m) (ell := fun x => L (x,p.2)) hP ha hV hs.1 hs₀
    (by simpa only [neg_div] using hTrace) (fun x hx => (hRows _ (hSeg' hx)).1)
    (fun x hx => by simpa only [← Real.rpow_neg_one] using (hRows _ (hSeg' hx)).2.1)
    (fun x hx => by simpa only [neg_div] using (hRows _ (hSeg' hx)).2.2) hReg (fun x hx => by
      have hpX := hSeg' hx
      have hpath : HasDerivAt (fun y : ℝ => (y,p.2)) ((1:ℝ),0) x :=
        (hasDerivAt_id x).prodMk (hasDerivAt_const x p.2)
      have hCalc := ((hDiff _ hpX).hasFDerivWithinAt.comp_hasDerivWithinAt x
        hpath.hasDerivWithinAt hSeg').sub_const (H₁ p.2)
      change HasDerivWithinAt (fun y => L (y,p.2)) (partialU E (partialV E ℓ) (x,p.2)) _ _ at hCalc
      rw [strip2G_lapseTransport hSol hpX] at hCalc
      convert hCalc using 1 <;> ring)

end CriticalCollapse.RrChainB
