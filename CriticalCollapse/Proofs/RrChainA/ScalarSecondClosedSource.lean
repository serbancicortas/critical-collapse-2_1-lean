module

public import CriticalCollapse.Proofs.RrChainA.WeightedSecondAboveSeam
public import CriticalCollapse.Proofs.RrChainA.HigherScalarBelowSeam

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact NCData Elem Ri211 MiscBGB Rij276

/-- The K5b physical scalar estimates on all of Region I. The
off-centre transport above the seam and closed reference comparison
below it use one prescribed development. -/
theorem r63b4_scalarSecondClosed_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/(200*(n : ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn < 0, |uIn| ≤ U →
    ∀ eps : ℝ, 0 < eps → eps < e → uIn < uEps eps →
    let a := uEps eps
    let G := regionIEps uIn a c Λ eps
    let ce := cEps c eps
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      let f := fun q => φ q-phi ce q
      IsDoubleNullSolution 3 Λ G Ω r φ ∧ HasCenterData G (phiCenterLog ce) Ω r φ ∧
      (∀ v, (a,v) ∈ G →
        r (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        φ (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) ∧
      ∀ p ∈ G,
        |partialV G (partialV G f) p| ≤ B*r p*|p.1|^(ce^2)*|p.2|^(-ce^2-1) ∧
        |partialU G (partialV G (partialV G f)) p| ≤ B*|p.1|^(ce^2)*|p.2|^(-ce^2-1) := by
  obtain ⟨A,hA,UA,hUA,eA,heA,hecap,HA⟩ := r63b4_weightedSecondAboveSeam_source hn hΛ
  obtain ⟨B,hB,UB,hUB,eB,heB,_,HB⟩ := r63b4_higherScalarBelowSeam_source hn hΛ
  have hAM : A ≤ max A B := le_max_left _ _
  have hBM : B ≤ max A B := le_max_right _ _
  refine ⟨max A B,hA.trans_le (le_max_left _ _),min UA UB,lt_min hUA hUB,
    min eA eB,lt_min heA heB,(min_le_left _ _).trans hecap,?_⟩
  intro c hc uIn hu hU eps he hE hi a G ce
  obtain ⟨Ω,r,φ,hs,hd,hcone,hAbove⟩ :=
    HA c hc uIn hu (hU.trans (min_le_left _ _)) eps he (hE.trans_le (min_le_left _ _)) hi
  have hBelow := HB c hc uIn hu (hU.trans (min_le_right _ _)) eps he
    (hE.trans_le (min_le_right _ _)) hi Ω r φ hs hd
  refine ⟨Ω,r,φ,hs,hd,hcone,?_⟩
  intro p hp
  have hr := (hd.1 p hp).1
  by_cases hpa : a < p.2
  · have hh := (hAbove p hp hpa).2
    exact ⟨hh.1.trans (by gcongr),hh.2.trans (by gcongr)⟩
  · have hh := hBelow p hp (le_of_not_gt hpa)
    exact ⟨hh.1.trans (by gcongr),hh.2.1.trans (by gcongr)⟩

end CriticalCollapse.RrChainA
