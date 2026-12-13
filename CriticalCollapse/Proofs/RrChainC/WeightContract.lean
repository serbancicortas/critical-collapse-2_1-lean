module

public import CriticalCollapse.Proofs.RrChainC.FirstStripComparison

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory NCData Elem Rrx294 RrChainA

/-- Graph node RR-64-B-W (RR-64-B §§1.3,4.1--4.3): the entire
weight lemma and both corollaries, conditional on the complete RR-64-B1
conclusion. The predecessor retains existence, both energy estimates,
both relative errors, every C0 comparison, all scalar/lapse/uu estimates,
and the original-power-chart lapse correction. Both charts' first-order
statements are expressed in physical coordinates by their source
pullbacks, including the integration density. Constants and thresholds
precede the incoming endpoint and epsilon. -/
theorem rr64bW_of_inputs {n : ℕ} {c Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0)
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)))
    (Omega r phi : ℝ → ℝ → ℝ × ℝ → ℝ) (H : ℝ → ℝ → ℝ → ℝ)
    (hRR64B1 : ∃ U0 > 0, ∃ epsR > 0, ∃ A ≥ (1 : ℝ),
      ∀ uIn ∈ Ico (-U0) 0, ∀ eps : ℝ,
      0 < eps → eps < epsR → eps < eps1 uIn → uIn ≤ uEps eps →
      let S := firstStrip c Λ uIn eps
      let O := Omega uIn eps
      let R := r uIn eps
      let P := phi uIn eps
      let a := (cEps c eps)^2
      let m := firstStripIndex c eps
      let psi := firstStripPsi S c Λ eps R P
      let G := fun p => O p/partialV S R p
      let L := firstStripLogLapse c eps (H uIn eps) O
      IsDoubleNullSolution 3 Λ S O R P ∧
      (∀ p ∈ S,
        |G p/gammaA (cEps c eps) Λ p-1| ≤ A*|p.1|^(2-alphaEps c eps) ∧
        |partialV S R p/dvRA (cEps c eps) Λ p-1| ≤ A*|p.1|^(2-alphaEps c eps) ∧
        |R p-|p.1|/2| ≤ A*|p.1|^(a+2) ∧
        |partialU S R p+1/2| ≤ A*|p.1|^2 ∧
        |partialU S P p-(cEps c eps/|p.1|)| ≤ A*|p.1|^(1-alphaEps c eps) ∧
        |partialU S (partialU S R) p| ≤ A*|p.1|) ∧
      ∀ corrected : Bool,
        let J := firstStripJacobian c eps (H uIn eps) corrected
        let D := firstStripDerivative S c eps (H uIn eps) corrected
        let V := firstStripChart c Λ eps (H uIn eps) corrected
        ∀ p ∈ S,
        ((∫ t in vCurveEps c Λ eps p.1..p.2,
          J t*(partialV S psi (p.1,t))^2)+
          (∫ s in p.1..inverseEpsilonCurve c Λ eps p.2,
            ∫ t in vCurveEps c Λ eps s..p.2,
              |s|⁻¹*J t*(partialV S psi (s,t))^2) ≤
          A*|p.1|^(2+(4*m-1)/(8*m^2))) ∧
        ((∫ s in p.1..inverseEpsilonCurve c Λ eps p.2,
          |s|^a*(partialU S psi (s,p.2))^2) ≤ A*|p.1|^((5*m-1)/(4*m^2))) ∧
        A⁻¹*|p.1| ≤ R p ∧ R p ≤ A*|p.1| ∧
        A⁻¹*(|p.1|^2+|V p.2|^(2*m-1)*|p.1|^(-a))⁻¹ ≤ G p ∧
        G p ≤ A*(|p.1|^2+|V p.2|^(2*m-1)*|p.1|^(-a))⁻¹ ∧
        A⁻¹*(|p.1|^(a+2)+|V p.2|^(2*m-1)) ≤ D R p ∧
        D R p ≤ A*(|p.1|^(a+2)+|V p.2|^(2*m-1)) ∧
        A⁻¹*|p.1|^a ≤ J p.2*O p ∧ J p.2*O p ≤ A*|p.1|^a ∧
        |D P p| ≤ A*(|V p.2|^(m-1)*|p.1|^(-(1/2 : ℝ))+|p.1|^(a+1)) ∧
        |partialU S (D P) p| ≤ A*(|V p.2|^(m-1)*|p.1|^(-(3/2 : ℝ))+|p.1|^a) ∧
        |partialU S L p| ≤ A*|p.1|^(-1 : ℝ) ∧
        |D L p|+|D L (inverseEpsilonCurve c Λ eps p.2,p.2)| ≤
          A*(|p.1|^(a+1)+|V p.2|^(m-1)*
            |inverseEpsilonCurve c Λ eps p.2|^(-(1/2 : ℝ)))) :
    ∃ U > 0, U ≤ 1 ∧ ∃ epsR > 0, epsR ≤ 1/16 ∧
      ∃ cW > 0, ∃ C > 0,
      ∀ uIn ∈ Ico (-U) 0, ∀ eps : ℝ,
      0 < eps → eps < epsR → eps < eps1 uIn → uIn ≤ uEps eps →
      ∀ p ∈ firstStrip c Λ uIn eps,
        let S := firstStrip c Λ uIn eps
        let b := inverseEpsilonCurve c Λ eps p.2
        let X := |p.1|^(c^2+2)
        let Y := |p.2|^(c^2)
        let Xe := |p.1|^((cEps c eps)^2+2)
        let Ye := |p.2|^((cEps c eps)^2)
        (∀ s ∈ Icc p.1 b,
          let Xp := |s|^(c^2+2)
          let Xpe := |s|^((cEps c eps)^2+2)
          let ratio := partialV S (r uIn eps) (s,p.2)/partialV S (r uIn eps) p
          let weight := ratio^2*|Λ| *(Omega uIn eps (s,p.2)/
            partialV S (r uIn eps) (s,p.2))*r uIn eps (s,p.2)
          (s,p.2) ∈ S ∧
          C⁻¹*(Xp+Y)/(X+Y) ≤ ratio ∧ ratio ≤ 1 ∧
          cW*((Xp+Y)*Xp/((X+Y)^2*|s|)) ≤ weight ∧
          weight ≤ C*((Xp+Y)*Xp/((X+Y)^2*|s|)) ∧
          cW*((Xpe+Ye)*Xpe/((Xe+Ye)^2*|s|)) ≤ weight ∧
          weight ≤ C*((Xpe+Ye)*Xpe/((Xe+Ye)^2*|s|)) ∧
          (Y ≤ Xp → weight ≤ 4*C*Xp^2/(X^2*|s|)) ∧
          weight ≤ C*Xp/((X+Y)*|s|)) ∧
        C⁻¹*Y/(X+Y) ≤ partialV S (r uIn eps) (b,p.2)/partialV S (r uIn eps) p ∧
        partialV S (r uIn eps) (b,p.2)/partialV S (r uIn eps) p ≤ 1 := by
  obtain ⟨U0,hU0,eps0,heps0,A,hA,HB1⟩ := hRR64B1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hLambdaAbs : 0 < |Λ| := abs_pos.mpr hΛ.ne
  let B := 2*(n : ℝ)*A
  have hB : 0 < B := by dsimp only [B]; positivity
  obtain ⟨U1,hU1,hU11,e1,he1,he11,HW⟩ := rr64bW_uniformActualSegment (A := B) hn hΛ hB
  let C := max (256*B^2) (65536*|Λ| *B^6)
  have hC : 0 < C := (by positivity : (0 : ℝ) < 256*B^2).trans_le (le_max_left _ _)
  have hCw : 65536*|Λ| *B^6 ≤ C := le_max_right _ _
  have hCr : 256*B^2 ≤ C := le_max_left _ _
  refine ⟨min U0 U1,lt_min hU0 hU1,(min_le_right _ _).trans hU11,
    min eps0 e1,lt_min heps0 he1,(min_le_right _ _).trans he11,
    |Λ|/(65536*B^6),by positivity,C,hC,?_⟩
  intro uIn huIn eps heps heCut heps1 huEps p hp
  have h0 : uIn ∈ Ico (-U0) 0 := ⟨by linarith [huIn.1,min_le_left U0 U1],huIn.2⟩
  have h1 : -U1 ≤ uIn := by linarith [huIn.1,min_le_right U0 U1]
  have he0 : eps < eps0 := heCut.trans_le (min_le_left _ _)
  have he1' : eps ≤ e1 := heCut.le.trans (min_le_right _ _)
  have he16 : eps ≤ 1/16 := he1'.trans he11
  have hm := rr64bW_indexBounds hn hc heps.le he16
  have hshift := rrP_parameterShifts (rrP_sourceParameterBounds hn hc).1
    (rrP_sourceParameterBounds hn hc).2 heps.le he16
  have hce : cEps c eps ≠ 0 := by
    apply sq_pos_iff.mp
    linarith [hshift.2.2.2.1]
  have hvp : p.2 < 0 := hp.2.trans_lt
    (vCurveEps_neg c Λ eps _ hΛ hce (uEps_neg heps))
  have HB := HB1 uIn h0 eps heps he0 heps1 huEps
  dsimp only at HB
  have hfirst : ∀ q ∈ firstStrip c Λ uIn eps,
      let Xe := |q.1|^((cEps c eps)^2+2)
      let Ye := |q.2|^((cEps c eps)^2)
      (Xe+Ye)/(B*Ye) ≤ partialV (firstStrip c Λ uIn eps) (r uIn eps) q ∧
      partialV (firstStrip c Λ uIn eps) (r uIn eps) q ≤ B*(Xe+Ye)/Ye ∧
      Xe/(B*(Xe+Ye)*|q.1|^2) ≤ Omega uIn eps q/partialV (firstStrip c Λ uIn eps) (r uIn eps) q ∧
      Omega uIn eps q/partialV (firstStrip c Λ uIn eps) (r uIn eps) q ≤ B*Xe/((Xe+Ye)*|q.1|^2) ∧
      |q.1|/B ≤ r uIn eps q ∧ r uIn eps q ≤ B*|q.1| := by
    intro q hq
    have hu : q.1 < 0 := hq.1.2.1.trans_lt (uEps_neg heps)
    have hv : q.2 < 0 := hq.2.trans_lt
      (vCurveEps_neg c Λ eps _ hΛ hce (uEps_neg heps))
    have row := HB.2.2 false q hq
    simp only [firstStripChart,Bool.false_eq_true,ite_false,
      firstStripDerivative,firstStripJacobian,mul_one] at row
    rw [rr64bW_powerChartWeight hm.2.2] at row
    obtain ⟨_,_,hr0,hr1,hg0,hg1,hv0,hv1,_⟩ := row
    exact rr64bW_fromPowerC0 hnR hA hm.1 hm.2.1 (abs_pos.mpr hu.ne)
      (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _) hr0 hr1 hg0 hg1 hv0 hv1
  have HWp := HW c eps uIn hc heps he1' h1 (Omega uIn eps) (r uIn eps) (phi uIn eps)
    HB.1 hfirst p hp
  dsimp only at HWp ⊢
  have huP : p.1 < 0 := hp.1.2.1.trans_lt (uEps_neg heps)
  have hY : 0 < |p.2|^(c^2) := Real.rpow_pos_of_pos (abs_pos.mpr hvp.ne) _
  have hX : 0 < |p.1|^(c^2+2) := Real.rpow_pos_of_pos (abs_pos.mpr huP.ne) _
  have hratio : C⁻¹ ≤ (256*B^2)⁻¹ := inv_anti₀ (by positivity) hCr
  have hratio' : ∀ z y : ℝ, 0 ≤ z → 0 < y →
      C⁻¹*z/y ≤ z/(256*B^2*y) := by
    intro z y hz hy
    calc
      C⁻¹*z/y ≤ (256*B^2)⁻¹*z/y := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hratio hz) hy.le
      _ = _ := by ring
  refine ⟨?_,?_,HWp.2.2⟩
  · intro s hs
    have hs0 : s < 0 := hs.2.trans_lt (rr64bW_inverseCurve hΛ hce hvp).1
    obtain ⟨hseg,hlo,hhi,w0,w1,we0,we1,ws,wg⟩ := HWp.1 s hs
    refine ⟨hseg,(hratio' _ _ (by positivity) (by positivity)).trans hlo,hhi,w0,?_,we0,?_,?_,?_⟩
    · exact w1.trans (mul_le_mul_of_nonneg_right hCw (by positivity))
    · exact we1.trans (mul_le_mul_of_nonneg_right hCw (by positivity))
    · intro hdom
      exact (ws hdom).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCw (by norm_num))
          (sq_nonneg _)) (by positivity))
    · exact wg.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCw (by positivity)) (by positivity))
  · exact (hratio' _ _ (by positivity) (by positivity)).trans HWp.2.1

end CriticalCollapse.RrChainC
