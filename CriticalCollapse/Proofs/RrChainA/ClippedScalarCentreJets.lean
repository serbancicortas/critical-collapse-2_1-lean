module

public import CriticalCollapse.Proofs.RrChainA.ClippedMixedData
public import CriticalCollapse.Proofs.Ria279.P1Jets

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact NCData Elem Ria279 Rij276 Ri211 Rrx294

/-- K4a: both first scalar-error jets and their outgoing derivatives
vanish on the closed centre of the prescribed clipped development. -/
theorem r63b4_clippedScalarCentreJets {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, e ≤ 1/(200*(n : ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn < 0, |uIn| ≤ U →
    ∀ eps : ℝ, 0 < eps → eps < e → uIn < uEps eps →
    let G := regionIEps uIn (uEps eps) c Λ eps
    let ce := cEps c eps
    ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ G Ω r φ →
      HasCenterData G (phiCenterLog ce) Ω r φ →
      let f := fun q => φ q-phi ce q
      ∀ t, (t,t) ∈ G →
        partialU G f (t,t) = 0 ∧ partialV G f (t,t) = 0 ∧
        partialV G (partialU G f) (t,t) = 0 ∧ partialV G (partialV G f) (t,t) = 0 := by
  obtain ⟨_,_,_,_,UR,hUR,_,_,_,_,eR,heR,_,hecap,HR⟩ := rr63a_source (eta := 1) hn hΛ one_pos
  obtain ⟨UM,hUM,eM,heM,_,HM⟩ := r63b3_sourceMixedData hn hΛ
  refine ⟨min UR UM,lt_min hUR hUM,min eR eM,lt_min heR heM,
    (min_le_left _ _).trans hecap,?_⟩
  intro c hc uIn hu hU eps he he' hi G ce Ω r φ hs hd f
  obtain ⟨_,Ω',r',φ',hS,hSol,hd',_⟩ :=
    HR c hc uIn hu (hU.trans (min_le_left _ _)) eps he (he'.trans_le (min_le_left _ _)) hi
  let S := G ∩ {p | p.2 ≤ uEps eps}
  let K := curveCoeffEps c Λ eps
  let D := regionK (ce^2) K uIn
  let g := fun q => φ' q-phi ce q
  have hP1 := (HM c hc uIn hu (hU.trans (min_le_right _ _)) eps he
    (he'.trans_le (min_le_right _ _)) hi).1
  have hK : 0 < K := rrP_curveCoefficient_pos hΛ
  have hG0 : G ⊆ D0 := by
    have hce : ce ≠ 0 := by
      have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
      have hcap : eps ≤ 1/16 :=
        ((he'.le.trans (min_le_left _ _)).trans hecap).trans
          ((div_le_iff₀ (by positivity : 0 < 200*(n:ℝ)^2)).2
            (by nlinarith only [hnR,sq_nonneg ((n:ℝ)-4)]))
      have hc0 := (rrP_sourceParameterBounds hn hc).1
      exact mul_ne_zero (by linarith only [hcap]) (sq_pos_iff.mp (by linarith only [hc0]))
    exact (r63b3srcClipped_epsRegion8 hce (uEps_neg he)).trans (regionK_subset_D0 hK)
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hs' : IsDoubleNullSolution 2 Λ D Ω' r' φ' := hSol 2 le_rfl
  have hgj := (regionI_scalarJets_of_p1 hK hu hP1 hs' hd').1
  have hpure : ContDiffOn ℝ 2 (phi ce) D0 := (garfExact_smooth ce).2.of_le (by norm_num)
  have hf : ContDiffOn ℝ 2 f G := (hs.2.2.2.2.1.of_le (by norm_num)).sub (hpure.mono hG0)
  have hg : ContDiffOn ℝ 2 g D := hs'.2.2.2.2.1.sub (hpure.mono hD0)
  have hEq : EqOn f g S := by
    intro p hp
    change φ p-phi ce p = φ' p-phi ce p
    rw [(hS.2.2.2 Ω r φ (LocRi191.gtContU_solution_two hs) hd).2.2.1 hp]
  have hdiff : UniqueDiffOn ℝ S := (hS.2.1 2 le_rfl).2.1
  have hAgree {f₁ f₂ : ℝ × ℝ → ℝ} (h₁ : DifferentiableOn ℝ f₁ G)
      (h₂ : DifferentiableOn ℝ f₂ D) (hEq : EqOn f₁ f₂ S) :=
    rr63a_partialAgreement (show S ⊆ G from inter_subset_left) hS.1 hdiff h₁ h₂ hEq
  obtain ⟨hU₁,hV₁⟩ := hAgree (hf.differentiableOn (by norm_num)) (hg.differentiableOn (by norm_num)) hEq
  have hUV := (hAgree ((contDiffOn_partialU (n := 1) hf hs.2.1).differentiableOn one_ne_zero)
    ((contDiffOn_partialU (n := 1) hg hs'.2.1).differentiableOn one_ne_zero) hU₁).2
  have hVV := (hAgree ((contDiffOn_partialV (n := 1) hf hs.2.1).differentiableOn one_ne_zero)
    ((contDiffOn_partialV (n := 1) hg hs'.2.1).differentiableOn one_ne_zero) hV₁).2
  intro t ht
  have htS : (t,t) ∈ S := ⟨ht,ht.2.1⟩
  rw [hU₁ htS,hV₁ htS,hUV htS,hVV htS]
  exact hgj t (hS.1 htS)

end CriticalCollapse.RrChainA
