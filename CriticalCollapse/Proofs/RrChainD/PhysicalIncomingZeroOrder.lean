module

public import CriticalCollapse.Proofs.RrChainC.ZeroOrderSourceGeometry

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Elem NCData Rrx294 GammaCe RrChainA RrChainC

/-- STRIP2-CLOSE §§2.3 and 4.1. On each closed physical bootstrap
substrip, the approximate coefficients and the two incoming radius rows
suffice for the zeroth-order estimates. The incoming rows are used
directly in the physical chart. -/
theorem strip2Z0_fromPhysicalIncoming {n : ℕ} {c Λ C_N : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0)
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ))) (hCN : 0 ≤ C_N) :
    ∃ U > 0, U ≤ 1 ∧ ∃ epsR > 0, epsR ≤ 1/16 ∧
      ∃ A ≥ (1 : ℝ), ∃ B ≥ (0 : ℝ),
      ∀ uIn ∈ Ico (-U) 0, ∀ eps : ℝ,
      0 < eps → eps < epsR → eps < eps1 uIn → uIn ≤ uEps eps →
      ∀ (D : NonCollapsingInteriorData (uEps eps) eps Λ)
        (E : NonCollapsingExteriorData D (epsilonSeam c Λ eps)
          (epsilonVSeam n c Λ eps) 0),
      let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ S D.OmegaSq D.radius D.phi →
      HasCenterData S (phiCenterLog c) D.OmegaSq D.radius D.phi →
      (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
        E.radius (uEps eps,V) = D.radius (Eiib299.chartW n (uEps eps,V))) →
      (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
        E.OmegaSq (uEps eps,V) = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*
          D.OmegaSq (Eiib299.chartW n (uEps eps,V))) →
      ∀ uStar ∈ Ico uIn (uEps eps), ∀ O R P : ℝ × ℝ → ℝ,
      let G := strip2 uStar (uEps eps) (epsilonVSeam n c Λ eps)
      let a := (cEps c eps)^2
      let gEnd := fun V => E.OmegaEpsSq (uEps eps,V)/
        partialV E.domainEps E.radiusEps (uEps eps,V)
      let rVEnd := fun V => partialV E.domain E.radius (uEps eps,V)
      let ga := stripGammaA Λ a (uEps eps) gEnd
      let va := stripDvRA Λ a (uEps eps) gEnd rVEnd
      IsDoubleNullSolution 3 Λ G O R P →
      (∀ u ∈ Icc uStar (uEps eps),
        |R (u,epsilonVSeam n c Λ eps)-|u|/2| ≤ C_N*|u|^(c^2+2) ∧
        |partialU G R (u,epsilonVSeam n c Λ eps)+1/2| ≤ C_N*|u|^2) →
      (∀ p ∈ G,
        0 < partialV G R p ∧
        |Real.log ((O p/partialV G R p)/ga p)| ≤ 1/2 ∧
        |Real.log (partialV G R p/va p)| ≤ 1/2) →
      ∀ p ∈ G,
        (|p.1|^(c^2+2)+|p.2|^(2*(n : ℝ)-1))/(2*A) ≤ partialV G R p ∧
        partialV G R p ≤ 2*A*(|p.1|^(c^2+2)+|p.2|^(2*(n : ℝ)-1)) ∧
        ga p/2 ≤ O p/partialV G R p ∧ O p/partialV G R p ≤ 2*ga p ∧
        |p.1|^(c^2)/(4*A^2) ≤ O p ∧ O p ≤ 4*A^2*|p.1|^(c^2) ∧
        |R p-|p.1|/2| ≤ (2*A*(2+B))*|p.1|^(c^2+2) ∧
        |partialU G R p+1/2| ≤
          (A+|Λ|/2*(4*A^2)*(1/2+2*A*(2+B)))*|p.1|^(c^2+1) := by
  obtain ⟨U2,hU2,BG,hBG,HBG⟩ := rr651_sourceComparisons n hn Λ hΛ
  obtain ⟨_,_,K,hK,eW,heW,heW1,HW⟩ := rrP_uniformVSeam hn hΛ
  let U := min 1 U2
  let e := min eW (1/16 : ℝ)
  let A := 4*(1+C_N+BG)
  let B := 4*K^(2*(n : ℝ))
  have hA : 1 ≤ A := by dsimp only [A]; linarith only [hCN,hBG]
  have hA0 : 0 < A := by linarith only [hA]
  have hAA : C_N ≤ A := by dsimp only [A]; linarith only [hCN,hBG]
  have hBGA : BG ≤ A := by dsimp only [A]; linarith only [hCN,hBG]
  have hBGA4 : 4*BG ≤ A := by dsimp only [A]; linarith only [hCN]
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨U,lt_min zero_lt_one hU2,min_le_left _ _,
    e,lt_min heW (by norm_num),
    min_le_right _ _,A,hA,B,hB,?_⟩
  intro uIn huIn eps heps heCut heps1 hu D E S hSol hData hradius hlapse
  have hu2 : uIn ∈ Ico (-U2) 0 :=
    ⟨(neg_le_neg (min_le_right 1 U2)).trans huIn.1,huIn.2⟩
  have he16 : eps ≤ 1/16 := heCut.le.trans (min_le_right _ _)
  have heW' : eps ≤ eW := heCut.le.trans (min_le_left _ _)
  have HBg := (HBG c eps uIn 0 hc heps he16 hu2 hu le_rfl D E
    hSol hData hradius hlapse).2.2
  have hVC := rrP_actualVSeamUnit D E heps
  have hWidth := HW c eps hc heps heW'
  have hc1 : c^2 ≤ 1 := (rrP_sourceParameterBounds hn hc).2.le
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  intro uStar huStar O R P G a gEnd rVEnd ga va hBootSol hN hBoot p hp
  have hpBg : p ∈ strip2 uIn (uEps eps) (epsilonVSeam n c Λ eps) :=
    ⟨huStar.1.trans hp.1,hp.2⟩
  have hpU : p.1 ∈ Icc uStar (uEps eps) := ⟨hp.1,hp.2.1⟩
  have hu0 : p.1 < 0 := hp.2.1.trans_lt (uEps_neg heps)
  have hU0 : 0 < |p.1| := abs_pos.mpr hu0.ne
  have hUle : |p.1| ≤ 1 := by
    rw [abs_of_neg hu0]
    have hU1' : U ≤ 1 := min_le_left _ _
    linarith only [hpBg.1,huIn.1,hU1']
  have hTU : |uEps eps| ≤ |p.1| := by
    rw [abs_of_neg (uEps_neg heps),abs_of_neg hu0]
    linarith only [hp.2.1]
  have hcone : ∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, (p.1,V) ∈ G :=
    fun V hV => ⟨hp.1,hp.2.1,hV⟩
  have happrox : ∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0,
      (|p.1|^(c^2+2)+|V|^(2*(n : ℝ)-1))/A ≤ va (p.1,V) ∧
      va (p.1,V) ≤ A*(|p.1|^(c^2+2)+|V|^(2*(n : ℝ)-1)) ∧
      |p.1|^(c^2)/(A*(|p.1|^(c^2+2)+|V|^(2*(n : ℝ)-1))) ≤ ga (p.1,V) ∧
      ga (p.1,V) ≤ A*|p.1|^(c^2)/(|p.1|^(c^2+2)+|V|^(2*(n : ℝ)-1)) := by
    intro V hV
    have row := HBg (p.1,V) ⟨hpBg.1,hpBg.2.1,hV⟩
    have shift := strip2Z0_sourcePower hn hc heps he16 hTU hUle 0
    simp only [add_zero] at shift
    exact strip2Z0_sourceCoefficients hU0 (by positivity) hBG hA0 hBGA hBGA4 shift
      ⟨row.2.2.2.2.1,row.2.2.2.2.2.1⟩
      ⟨row.2.2.2.2.2.2.1,row.2.2.2.2.2.2.2⟩
  obtain ⟨hN0,hN1⟩ := hN p.1 hpU
  have hdatum : |R (p.1,epsilonVSeam n c Λ eps)-|p.1|/2| ≤ A*|p.1|^(c^2+2) ∧
      |partialU G R (p.1,epsilonVSeam n c Λ eps)+1/2| ≤ A*|p.1|^2 :=
    ⟨hN0.trans (mul_le_mul_of_nonneg_right hAA (by positivity)),
     hN1.trans (mul_le_mul_of_nonneg_right hAA (sq_nonneg _))⟩
  exact strip2Z0_bootstrapSegment hBootSol hA hB hU0 hUle (sq_nonneg c) hc1
    (by linarith only [hnR]) hVC.2
    (strip2Z0_sourceWidth hn hc heps he16 rfl hTU hUle (abs_nonneg _) hK.le hWidth.2.1)
    hcone (fun V hV => by
      rw [RrChainD.strip2_closureInterior huStar.2 hVC.1]
      exact hcone V hV)
    (fun V hV => (hBoot _ (hcone V hV)).1) happrox
    (fun V hV => (hBoot _ (hcone V hV)).2) hdatum p.2 ⟨hp.2.2.1,hp.2.2.2⟩

end CriticalCollapse.RrChainD
