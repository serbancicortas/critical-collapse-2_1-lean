module

public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.FirstStripSideJets

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Function DoubleNull Cond.FirstStripFrozen

/-- Proposition 6.2, M2 (L.2399, L.2565). On a strict side of the
first-strip seam, the three highest outgoing estimates in the
corrected coordinate give the literal power-chart estimates, with
the original within-domain carrier at the closed outer edge. -/
theorem firstStripHighJets_toPowerCarrier
    {S G D : Set (ℝ × ℝ)} {I : Set ℝ} {χ H : ℝ → ℝ}
    {r L R ℒ : ℝ × ℝ → ℝ} {a m N C uc : ℝ} {p : ℝ × ℝ}
    (hG : IsOpen G) (hS : UniqueDiffOn ℝ S) (hD : UniqueDiffOn ℝ D)
    (hp : p ∈ S ∩ G) (hI : MapsTo Prod.snd (S ∩ G) I)
    (hχ : ∀ v ∈ I, HasDerivWithinAt χ (Real.exp (H v)) I v)
    (hmap : MapsTo (fun q : ℝ × ℝ => (q.1,χ q.2)) (S ∩ G) D)
    (hH : ∀ q ∈ S ∩ G, ContDiffAt ℝ 3 H q.2)
    (hR : ContDiffOn ℝ 4 R D) (hℒ : ContDiffOn ℝ 3 ℒ D)
    (hr : ContDiffOn ℝ 3 r (S ∩ G)) (hL : ContDiffOn ℝ 3 L (S ∩ G))
    (hrEq : EqOn (fun q : ℝ × ℝ => R (q.1,χ q.2)) r (S ∩ G))
    (hLEq : EqOn (fun q : ℝ × ℝ => ℒ (q.1,χ q.2)) L (S ∩ G))
    (hm : 3 ≤ m) (hmN : m ≤ N) (hC : 0 ≤ C)
    (hlo : (1/2 : ℝ)*|p.2| ≤ |χ p.2|) (hhi : |χ p.2| ≤ 2*|p.2|) :
    let U := |p.1|
    let W := |χ p.2|
    let V := |p.2|
    let z := (p.1,χ p.2)
    let K := C * (2:ℝ)^(2*N)
    |((partialV D)^[3] R) z| ≤ C*(U^(3*a+4)+U^(a+2)*W^(m-2)*|uc|^(-(1/2):ℝ)+W^(2*m-3)) →
    |((partialV D)^[3] ℒ) z| ≤ C*(U^(3*a+3)+W^(m-2)*|uc|^(-(1/2):ℝ)+W^(m-3)*U^(-(1/2):ℝ)) →
    |((partialV D)^[4] R) z| ≤ C*(U^(4*a+5)+U^(a+2)*W^(m-2)*|uc|^(-(1/2):ℝ)+W^(m-3)) →
    |dVh3 S H r p| ≤ K*(U^(3*a+4)+U^(a+2)*V^(m-2)*|uc|^(-(1/2):ℝ)+V^(2*m-3)) ∧
    |dVh3 S H L p| ≤ K*(U^(3*a+3)+V^(m-2)*|uc|^(-(1/2):ℝ)+V^(m-3)*U^(-(1/2):ℝ)) ∧
    |dVh4 S H r p| ≤ K*(U^(4*a+5)+U^(a+2)*V^(m-2)*|uc|^(-(1/2):ℝ)+V^(m-3)) := by
  intro U W V z K hR₃ hL₃ hR₄
  have hSide := hS.inter hG
  have hDiff (q : ℝ × ℝ) (hq : q ∈ S ∩ G) : DifferentiableAt ℝ H q.2 :=
    (hH q hq).differentiableAt (by norm_num)
  have hDiff' (q : ℝ × ℝ) (hq : q ∈ S ∩ G) : DifferentiableAt ℝ (deriv H) q.2 :=
    ((hH q hq).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hWeightedR := Cond.mainNoncollapsing_renormalizedIterates hSide hDiff hDiff' hr
  have hWeightedL := Cond.mainNoncollapsing_renormalizedIterates hSide hDiff hDiff' hL
  have hOpenR := Cond.mainNoncollapsing_weightedJets_openRestriction (S := S) hG
    (H := H) (f := r) (g := r) (fun _ _ => rfl)
  have hOpenL := Cond.mainNoncollapsing_weightedJets_openRestriction (S := S) hG
    (H := H) (f := L) (g := L) (fun _ _ => rfl)
  have hEqR₃ : ((partialV D)^[3] R) z = dVh3 S H r p :=
    (Cond.mainNoncollapsing_renormalizedChartJets 3 hSide hD hI hχ
      (hR.of_le (by norm_num)) hmap hrEq hp).trans
      ((hWeightedR.1 hp).trans (hOpenR.1 hp))
  have hEqL₃ : ((partialV D)^[3] ℒ) z = dVh3 S H L p :=
    (Cond.mainNoncollapsing_renormalizedChartJets 3 hSide hD hI hχ hℒ hmap hLEq hp).trans
      ((hWeightedL.1 hp).trans (hOpenL.1 hp))
  have hEqR₄ : ((partialV D)^[4] R) z = dVh4 S H r p :=
    (Cond.mainNoncollapsing_renormalizedChartJets 4 hSide hD hI hχ hR hmap hrEq hp).trans
      ((hWeightedR.2 hp).trans (hOpenR.2 hp))
  obtain ⟨hA,hB,hE⟩ := Cond.mainNoncollapsing_firstStripHighWeights
    (a := a) (uc := uc) hm hmN (abs_nonneg p.1) hlo hhi
  rw [← hEqR₃,← hEqL₃,← hEqR₄]
  exact ⟨hR₃.trans (by simpa only [K,mul_assoc] using mul_le_mul_of_nonneg_left hA hC),
    hL₃.trans (by simpa only [K,mul_assoc] using mul_le_mul_of_nonneg_left hB hC),
    hR₄.trans (by simpa only [K,mul_assoc] using mul_le_mul_of_nonneg_left hE hC)⟩

end CriticalCollapse.NonColl
