module

public import CriticalCollapse.Proofs.RrChainA.FirstRadiusMajorants
public import CriticalCollapse.Proofs.RrChainA.FirstLapseTransport

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact NCData Elem Ri211 Ria279 Rij276 Rrx294

/-- K3a–K3c on the same closed Region I solution. The analytic inputs are
the radius and physical first-lapse bounds on that solution, and the
T2-6 bound on its own prescribed cone. -/
theorem r63b4_radiusFirstOnRegion {uIn a c Λ eps A B C E : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ha : a < 0) (hce : cEps c eps ≠ 0)
    (hd1 : (cEps c eps)^2 < 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hE : 0 ≤ E) :
    let G := regionIEps uIn a c Λ eps
    let ce := cEps c eps
    let P := (|Λ|/2)*(B+A)
    let Q := (|Λ|/2)*(C+A)
    IsDoubleNullSolution 2 Λ G Ω r φ →
    HasCenterData G (phiCenterLog ce) Ω r φ → G ⊆ closure (interior G) →
    (∀ p ∈ G,
      (p.2-p.1)/4 ≤ r p ∧ r p ≤ p.2-p.1 ∧
      |partialV G r p| ≤ 1 ∧ |partialU G r p| ≤ 1 ∧
      Ω p ≤ A*(|p.1|/|p.2|)^(ce^2) ∧
      |partialV G Ω p| ≤ B*(|p.1|/|p.2|)^(ce^2)/|p.2| ∧
      |partialU G Ω p| ≤ C*(|p.1|/|p.2|)^(ce^2)/|p.1|) →
    (∀ p ∈ G, a < p.2 →
      |partialV G (partialV G r) (a,p.2)| ≤ E*(p.2-p.1)*(|p.1|/|p.2|)^(ce^2+1)) →
    ∀ p ∈ G,
      |partialU G (partialV G (partialV G r)) p| ≤ P*(|p.1|/|p.2|)^(ce^2+1) ∧
      |partialV G (partialU G (partialU G r)) p| ≤ Q*(|p.1|/|p.2|)^(ce^2) ∧
      |partialV G (partialV G r) p| ≤ (4*(E+P))*r p*(|p.1|/|p.2|)^(ce^2+1) ∧
      |partialU G (partialU G r) p| ≤ (Q/(1-ce^2))*|p.1| := by
  intro G ce P Q hs hd hCl hRows hCone p hp
  have hK : 0 < curveCoeffEps c Λ eps := rrP_curveCoefficient_pos hΛ
  have hG := r63b3srcClipped_epsRegion8 (uIn := uIn) (Λ := Λ) hce ha
  have hG0 : G ⊆ D0 := hG.trans (regionK_subset_D0 hK)
  have hPv : 0 ≤ P := by dsimp [P]; positivity
  have hQu : 0 ≤ Q := by dsimp [Q]; positivity
  have hD : 0 ≤ ce^2+1 := by positivity
  obtain ⟨huv,hv⟩ := hG0 hp
  have hMixed (q : ℝ × ℝ) (hq : q ∈ G) :=
    let ⟨_,hr,hv',hu',hl,hlv,hlu⟩ := hRows q hq
    r63b4_radiusMixedThirdBounds (d := ce^2) hs hG0 hCl hA hq
      ⟨(hd.1 q hq).1,hr⟩ hv' hu' hl hlv hlu
  have hVert (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (p.1,t) ∈ G :=
    ⟨hp.1,hp.2.1,ht.1,ht.2.trans hp.2.2.2⟩
  have hCentreU := (r63b4_radiusSecondCentre hs hd (hVert p.1 ⟨le_rfl,huv⟩)).1
  have hU := r63b4_incomingRadiusSecondTransport hs.2.1 hs.2.2.2.1 huv hv hd1 hQu
    hVert hCentreU (fun t ht => (hMixed _ (hVert t ⟨ht.1.le,ht.2.le⟩)).2)
  have hU' : |partialU G (partialU G r) p| ≤ Q/(1-ce^2)*|p.1| :=
    hU.trans_eq (by ring)
  let w := (|p.1|/|p.2|)^(ce^2+1)
  let gap := p.2-p.1
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hV : |partialV G (partialV G r) p| ≤ (E+P)*gap*w := by
    by_cases hAbove : a < p.2
    · have hHor := (rrP_outgoingTransportSegment hΛ hce ha hp hAbove.le).2
      have hTr := r63b4_outgoingRadiusSecondTransport hs.2.1 hs.2.2.2.1 hp.2.1 hAbove.le
        hv hD hPv hHor (fun s ht => (hMixed _ (hHor s ⟨ht.1.le,ht.2.le⟩)).1)
      exact (hTr.trans (add_le_add (hCone p hp hAbove) le_rfl)).trans_eq (by
        dsimp only [w,gap,Prod.mk.eta]; ring)
    · have hHor (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (t,p.2) ∈ G := by
        have hAbs : |t| ≤ |p.1| := by
          rw [abs_of_neg (ht.2.trans_lt hv),abs_of_neg (huv.trans_lt hv)]
          exact neg_le_neg ht.1
        have hm := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg t) hAbs (by positivity : 0 ≤ ce^2+2)) hK.le
        refine ⟨hp.1.trans ht.1,ht.2.trans (le_of_not_gt hAbove),ht.2,?_⟩
        have he := hp.2.2.2
        change p.2 ≤ vCurveEps c Λ eps t
        rw [rrP_curveFormula hce] at he ⊢
        linarith only [hm,he]
      have hCentreV := (r63b4_radiusSecondCentre hs hd (hHor p.2 ⟨huv,le_rfl⟩)).2
      have hTr := r63b4_outgoingRadiusSecondTransport hs.2.1 hs.2.2.2.1 huv le_rfl
        hv hD hPv hHor (fun s ht => (hMixed _ (hHor s ⟨ht.1.le,ht.2.le⟩)).1)
      rw [hCentreV,abs_zero,zero_add,Prod.mk.eta] at hTr
      exact hTr.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hE) (sub_nonneg.mpr huv)) hw)
  refine ⟨(hMixed p hp).1,(hMixed p hp).2,?_,hU'⟩
  have hGap : gap ≤ 4*r p := by have h := (hRows p hp).1; dsimp [gap]; linarith only [h]
  calc
    _ ≤ (E+P)*gap*w := hV
    _ ≤ (E+P)*(4*r p)*w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGap (add_nonneg hE hPv)) hw
    _ = _ := by ring

end CriticalCollapse.RrChainA
