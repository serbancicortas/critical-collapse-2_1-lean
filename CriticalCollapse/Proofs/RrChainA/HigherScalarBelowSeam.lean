module

public import CriticalCollapse.Proofs.RrChainA.CenterSource

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact NCData Elem Ri211 Ria279 Riabc272 Rij276 MiscBGB Rrx294

/-- The clean K5b, K5g and K6b physical jets through the seam. The
RR-63-A identification transfers the scalar and radius derivatives
from the closed overlap, including its centre endpoint. -/
theorem r63b4_higherScalarBelowSeam_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/(200*(n : ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn < 0, |uIn| ≤ U →
    ∀ eps : ℝ, 0 < eps → eps < e → uIn < uEps eps →
    let a := uEps eps
    let G := regionIEps uIn a c Λ eps
    let ce := cEps c eps
    ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ G Ω r φ → HasCenterData G (phiCenterLog ce) Ω r φ →
      let f := fun q => φ q-phi ce q
      ∀ p ∈ G, p.2 ≤ a →
        |partialV G (partialV G f) p| ≤ B*r p*|p.1|^(ce^2)*|p.2|^(-ce^2-1) ∧
        |partialU G (partialV G (partialV G f)) p| ≤ B*|p.1|^(ce^2)*|p.2|^(-ce^2-1) ∧
        |partialV G (partialV G (partialV G r)) p| ≤ B*|p.1|^(ce^2+2)*|p.2|^(-ce^2-2) ∧
        |partialV G (partialV G (partialV G f)) p| ≤ B*|p.1|^(ce^2+1)*|p.2|^(-ce^2-2) := by
  obtain ⟨_,_,B,hB,U,hU,_,_,_,_,e,he,_,hecap,H⟩ := rr63a_source (eta := 1) hn hΛ one_pos
  refine ⟨B,hB,U,hU,e,he,hecap,?_⟩
  intro c hc uIn hu hU' eps he' hE hi a G ce Ω r φ hs hd f
  let S := G ∩ {p | p.2 ≤ a}
  let D := regionK (ce^2) (curveCoeffEps c Λ eps) uIn
  obtain ⟨_,Ω',r',φ',hS,hSol,_,_,_,_,_,_,_,hMid,hSecond,hThird,_⟩ :=
    H c hc uIn hu hU' eps he' hE hi
  have hSD : S ⊆ D := hS.1
  have hSG : S ⊆ G := inter_subset_left
  have hDiffS : UniqueDiffOn ℝ S := (hS.2.1 2 le_rfl).2.1
  have hs' : IsDoubleNullSolution 3 Λ D Ω' r' φ' := hSol 3 (by norm_num)
  obtain ⟨_,hr,hφ,_,_,_⟩ := hS.2.2.2 Ω r φ (LocRi191.gtContU_solution_two hs) hd
  have h16 : eps ≤ 1/16 := by
    have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
    exact (hE.le.trans hecap).trans
      ((div_le_iff₀ (by positivity : 0 < 200*(n:ℝ)^2)).2
        (by nlinarith only [hnR,sq_nonneg ((n:ℝ)-4)]))
  have hc₀ := (rrP_parameterShifts (rrP_sourceParameterBounds hn hc).1
    (rrP_sourceParameterBounds hn hc).2 he'.le h16).2.2.2.1
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hc₀])
  have hD0 : D ⊆ D0 := regionK_subset_D0 (rrP_curveCoefficient_pos hΛ)
  have hG0 : G ⊆ D0 := (r63b3srcClipped_epsRegion8 hce (uEps_neg he')).trans hD0
  let f' := fun q => φ' q-phi ce q
  have hφG : ContDiffOn ℝ 3 (phi ce) D0 := (garfExact_smooth ce).2.of_le (by norm_num)
  have hf : ContDiffOn ℝ 3 f G := hs.2.2.2.2.1.sub (hφG.mono hG0)
  have hf' : ContDiffOn ℝ 3 f' D := hs'.2.2.2.2.1.sub (hφG.mono hD0)
  have hfe : EqOn f f' S := fun q hq => by dsimp [f,f']; rw [hφ hq]
  have hCompare {g g' : ℝ × ℝ → ℝ} (hg : DifferentiableOn ℝ g G)
      (hg' : DifferentiableOn ℝ g' D) (he : EqOn g g' S) :=
    rr63a_partialAgreement hSG hSD hDiffS hg hg' he
  have hf1 := contDiffOn_partialV (n := 2) hf hs.2.1
  have hf1' := contDiffOn_partialV (n := 2) hf' hs'.2.1
  have hf2 := contDiffOn_partialV (n := 1) hf1 hs.2.1
  have hf2' := contDiffOn_partialV (n := 1) hf1' hs'.2.1
  have he1 := (hCompare (hf.differentiableOn (by norm_num)) (hf'.differentiableOn (by norm_num)) hfe).2
  have he2 := (hCompare (hf1.differentiableOn (by norm_num)) (hf1'.differentiableOn (by norm_num)) he1).2
  obtain ⟨heU,he3⟩ := hCompare (hf2.differentiableOn one_ne_zero) (hf2'.differentiableOn one_ne_zero) he2
  have hrG : ContDiffOn ℝ 3 r G := hs.2.2.2.1.of_le (by norm_num)
  have hrD : ContDiffOn ℝ 3 r' D := hs'.2.2.2.1.of_le (by norm_num)
  have hr1 := contDiffOn_partialV (n := 2) hrG hs.2.1
  have hr1' := contDiffOn_partialV (n := 2) hrD hs'.2.1
  have hr2 := contDiffOn_partialV (n := 1) hr1 hs.2.1
  have hr2' := contDiffOn_partialV (n := 1) hr1' hs'.2.1
  have hre1 := (hCompare (hrG.differentiableOn (by norm_num)) (hrD.differentiableOn (by norm_num)) hr).2
  have hre2 := (hCompare (hr1.differentiableOn (by norm_num)) (hr1'.differentiableOn (by norm_num)) hre1).2
  have hre3 := (hCompare (hr2.differentiableOn one_ne_zero) (hr2'.differentiableOn one_ne_zero) hre2).2
  intro p hp hLow
  have hpS : p ∈ S := ⟨hp,hLow⟩
  have hpD := hSD hpS
  rw [he2 hpS,heU hpS,hre3 hpS,he3 hpS,hr hpS]
  have hC2 := hMid.2.2.1 p hpD
  exact ⟨hC2.2.2.1,hC2.2.2.2,(hSecond p hpD).2.2.2.2.2.2.1,hThird.2.1 p hpD⟩

end CriticalCollapse.RrChainA
