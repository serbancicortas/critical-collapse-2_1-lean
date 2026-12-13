module

public import CriticalCollapse.Proofs.RrChainA.CenterSource

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact NCData Elem Ri211 Ria279 Rij276

/-- RR-F1-L1 (R-I) and R63B-4, closed below-seam lapse rows.
RR-63-A identifies all centre-side fields with the smooth auxiliary
solution. The pure outgoing derivatives transfer through the uniquely
differentiable closed common subregion, including at the seam. -/
theorem rrF1L1_cleanBelowSeam_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/(200*(n : ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn < 0, |uIn| ≤ U →
    ∀ eps : ℝ, 0 < eps → eps < e → uIn < uEps eps →
    let a := uEps eps
    let G := regionIEps uIn a c Λ eps
    let ce := cEps c eps
    let δ := (1-ce^2)*(3+2*ce^2)/2
    ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ G Ω r φ →
      HasCenterData G (phiCenterLog ce) Ω r φ →
      let L := logLapseError Ω ce
      ∀ p ∈ G, p.2 ≤ a →
        let X := |p.1|/|p.2|
        |L p| ≤ B*r p*(|p.1|^(ce^2+1/2)*|p.2|^(-ce^2+1/2)) ∧
        |Ω p-lapse ce p| ≤ B*r p*(|p.1|^(2*ce^2+1/2)*|p.2|^(-2*ce^2+1/2)) ∧
        |partialV G L p| ≤ B*|p.1|^δ*Real.sqrt X ∧
        |partialV G L p| ≤ B*r p*(|p.1|^(ce^2+1/2)*|p.2|^(-ce^2-1/2)) ∧
        |partialV G (partialV G L) p+Λ/2| ≤ B*X^(ce^2+1) ∧
        |partialV G (partialV G (partialV G L)) p| ≤ B*|p.1|^(ce^2+1)*|p.2|^(-ce^2-2) := by
  obtain ⟨_,_,B,hB,U,hU,_,_,_,_,e,he,_,hecap,H⟩ := rr63a_source (eta := 1) hn hΛ one_pos
  refine ⟨B,hB,U,hU,e,he,hecap,?_⟩
  intro c hc uIn huIn hu eps heps he' hIn a G ce δ Ω r φ hs hd L
  let S := G ∩ {p | p.2 ≤ a}
  let D := regionK (ce^2) (curveCoeffEps c Λ eps) uIn
  obtain ⟨_,Ω',r',φ',hS,hSolution,_,_,_,_,_,_,hFirst,hMiddle,hSecond,hThird,_⟩ := H c hc uIn huIn hu eps heps he' hIn
  have hSD : S ⊆ D := hS.1
  have hSG : S ⊆ G := inter_subset_left
  have hDiffS : UniqueDiffOn ℝ S := (hS.2.1 2 le_rfl).2.1
  have hs' : IsDoubleNullSolution 3 Λ D Ω' r' φ' := hSolution 3 (by norm_num)
  obtain ⟨hΩ,hr,_,_,_,_⟩ := hS.2.2.2 Ω r φ (LocRi191.gtContU_solution_two hs) hd
  have hD0 : D ⊆ D0 := regionK_subset_D0 (rrP_curveCoefficient_pos hΛ)
  have hG0 : G ⊆ D0 := fun p hp =>
    ⟨hp.2.2.1,hp.2.2.2.trans_lt (vCurveEps_neg c Λ eps p.1 hΛ
      (by
        have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
        have hc0 : c ≠ 0 := sq_pos_iff.mp (by
          rw [hc]
          exact div_pos (by linarith only [hnR]) (by positivity))
        have he16 : eps ≤ 1/16 := (he'.le.trans hecap).trans
          ((div_le_iff₀ (by positivity : 0 < 200*(n:ℝ)^2)).2
            (by nlinarith only [hnR,sq_nonneg ((n:ℝ)-4)]))
        exact mul_ne_zero (by linarith only [he16]) hc0)
      (hp.2.1.trans_lt (uEps_neg heps)))⟩
  let L' := logLapseError Ω' ce
  let ℓ := fun q => Real.log (Ω' q)
  let ℓG := fun q => Real.log (lapse ce q)
  have hGarf := garfExact_solution ce 3 (by norm_num)
  have hℓG : ContDiffOn ℝ 3 ℓG D0 :=
    hGarf.2.2.1.log (fun q hq => (hGarf.2.2.2.2.2.1 q hq).ne')
  have hℓ : ContDiffOn ℝ 3 ℓ D :=
    hs'.2.2.1.log (fun q hq => (hs'.2.2.2.2.2.1 q hq).ne')
  have hL : ContDiffOn ℝ 3 L G :=
    (hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')).sub (hℓG.mono hG0)
  have hL' : ContDiffOn ℝ 3 L' D := hℓ.sub (hℓG.mono hD0)
  have hLeq : EqOn L L' S := fun p hp => by
    dsimp [L,L',logLapseError]
    rw [hΩ hp]
  have hL₁ := (rr63a_partialAgreement hSG hSD hDiffS
    (hL.differentiableOn (by norm_num)) (hL'.differentiableOn (by norm_num)) hLeq).2
  have hVD := contDiffOn_partialV (n := 2) hL hs.2.1
  have hVD' := contDiffOn_partialV (n := 2) hL' hs'.2.1
  have hL₂ := (rr63a_partialAgreement hSG hSD hDiffS
    (hVD.differentiableOn (by norm_num)) (hVD'.differentiableOn (by norm_num)) hL₁).2
  have hL₃ := (rr63a_partialAgreement hSG hSD hDiffS
    ((contDiffOn_partialV (n := 1) hVD hs.2.1).differentiableOn one_ne_zero)
    ((contDiffOn_partialV (n := 1) hVD' hs'.2.1).differentiableOn one_ne_zero) hL₂).2
  have hErr₂ : EqOn (partialV D (partialV D L'))
      (fun q => partialV D (partialV D ℓ) q-partialV D (partialV D ℓG) q) D := by
    have h1 : EqOn (partialV D L') (fun q => partialV D ℓ q-partialV D ℓG q) D := by
      intro q hq
      exact partialV_sub (hs'.2.1 q hq) (hℓ.differentiableOn (by norm_num) q hq)
        ((hℓG.mono hD0).differentiableOn (by norm_num) q hq)
    intro q hq
    rw [partialV_congr h1 hq]
    exact partialV_sub (hs'.2.1 q hq)
      ((contDiffOn_partialV (n := 2) hℓ hs'.2.1).differentiableOn (by norm_num) q hq)
      ((contDiffOn_partialV (n := 2) (hℓG.mono hD0) hs'.2.1).differentiableOn (by norm_num) q hq)
  intro p hp hpLow X
  have hpS : p ∈ S := ⟨hp,hpLow⟩
  have hpD := hSD hpS
  rw [hLeq hpS,hΩ hpS,hr hpS,hL₁ hpS,hL₂ hpS,hL₃ hpS,hErr₂ hpD]
  have hBasic := hFirst p hpD
  have hImproved := hMiddle.2.2.2 p hpD
  exact ⟨hImproved.2.2.2.1,hImproved.2.2.2.2,
    by simpa only [mul_assoc] using hBasic.2.2.2.2.2.2.2.1,
    hImproved.2.2.1,(hSecond p hpD).2.2.1,(hThird.2.2.2.2.1 p hpD).2⟩

end CriticalCollapse.RrChainA
