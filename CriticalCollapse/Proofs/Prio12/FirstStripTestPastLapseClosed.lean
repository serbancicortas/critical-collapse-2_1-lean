module

public import CriticalCollapse.Proofs.Prio12.FirstStripTestPastLapse
public import CriticalCollapse.Proofs.Prio12.FirstStripMatchingLapse

@[expose] public section
namespace CriticalCollapse.Prio12
open Set Geom NCData Elem Rrx294 Riixi300 RrChainC

/-- RR-64-B1, L.1542–1546 and L.1582–1606. The lapse improvement
holds on the entire covered test past, including its matching edge.
The same A is used for the data in both arguments. -/
theorem rr64b1_testPastLapseClosed {n : ℕ} (hn : 4 ≤ n) {c Λ A Cφ : ℝ}
    (hc : c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ))) (hΛ : Λ < 0)
    (hA : 0 < A) (hCφ : 0 ≤ Cφ) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0, ∀ eps ∈ Ioc (0:ℝ) (1/16), ∀ X : ℝ,
      let t := uEps eps
      let d := cEps c eps
      let a := d^2
      let β := 2-alphaC d
      let S := firstStrip c Λ uIn eps
      ∀ (D Gpast : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      let γ := Model2.renormLapse D Ω r
      let θ := Model2.renormDvPhi D r φ
      IsBPast (kM uIn t X) Gpast → S ⊆ kM uIn t X → Gpast ⊆ D →
      IsDoubleNullSolution 2 Λ D Ω r φ →
      (∀ u ∈ Icc uIn t,
        let z := (u,vCurve d Λ u)
        |r z-(z.2-u)/2| ≤ A*|u|^3 ∧
        |partialU D r z+1/2| ≤ A*|u|^2 ∧
        abs (θ z^2*partialV D r z-a/|z.2|) ≤ A*(|u|^β*|z.2|^(-1:ℝ)) ∧
        |Real.log (γ z/(4*|Λ|⁻¹*|u|^(-alphaC d)))| ≤ A*|u|^β) →
      (∀ p ∈ S ∩ Gpast,
        |γ p-gammaA d Λ p| ≤ |p.1|^(β/2)*(|p.2|^a*|p.1|^(-a)+|p.1|^2)⁻¹ ∧
        |partialV D r p-dvRA d Λ p| ≤ |p.1|^(β/2)*(1+|p.1|^(a+2)*|p.2|^(-a))) →
      (∀ p ∈ S ∩ Gpast,
        (∫ u in p.1..uCurve d Λ p.2, ∫ v in vCurve d Λ u..p.2,
          |partialU D φ (u,v)*partialV D φ (u,v)|) ≤ Cφ*|p.1|^β) →
      ∀ p ∈ S ∩ Gpast,
        |γ p/gammaA d Λ p-1| ≤ C*|p.1|^β ∧
        |γ p/gammaA d Λ p-1| ≤ (1/2)*|p.1|^(β/2) ∧
        |γ p-gammaA d Λ p| ≤ (1/2)*|p.1|^(β/2)*(|p.2|^a*|p.1|^(-a)+|p.1|^2)⁻¹ := by
  obtain ⟨UL,hUL,C,hC,HL⟩ := rr64b1_testPastLapseFromBulk hn hc hΛ hA hCφ
  obtain ⟨UM,hUM,HM⟩ := rr64b1_matchingLapse hn hc hΛ hA
  let U := min UL UM
  refine ⟨U,lt_min hUL hUM,max C (2*A),hC.trans_le (le_max_left _ _),?_⟩
  intro uIn hu eps he X t d a β S D Gpast Ω r φ γ θ hPast hSP hSub hSol hCurve hWeak hBulk p hp
  have huL : uIn ∈ Ico (-UL) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have huM : uIn ∈ Ico (-UM) 0 := ⟨(neg_le_neg (min_le_right _ _)).trans hu.1,hu.2⟩
  have hpV : vCurve d Λ p.1 ≤ p.2 := by
    simpa only [Eps290.vCurveEps_eq_vCurve] using hp.1.1.2.2.1
  rcases hpV.lt_or_eq with hpOff | hpOn
  · obtain ⟨hStrong,hHalf,hAbs⟩ := HL uIn huL eps he X D Gpast Ω r φ
      hPast hSP hSub hSol hCurve hWeak hBulk p hp hpOff
    exact ⟨hStrong.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      hHalf,hAbs⟩
  · obtain ⟨hStrong,hHalf,hAbs⟩ := HM uIn huM eps he X D Gpast Ω r φ
      hPast hSP hSub hSol
      (fun u hu => ⟨(hCurve u hu).1,(hCurve u hu).2.1,(hCurve u hu).2.2.2⟩)
      hWeak p hp hpOn.symm
    exact ⟨hStrong.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
      hHalf,hAbs⟩

end CriticalCollapse.Prio12
