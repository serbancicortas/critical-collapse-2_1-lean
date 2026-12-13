module

public import CriticalCollapse.Proofs.RrChainC.FirstStripIncomingScalar
public import CriticalCollapse.Proofs.RrChainC.FirstStripComparison
public import CriticalCollapse.Proofs.EpsChainB.PowerChartSolution
public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripSource
public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripGeometry
public import CriticalCollapse.Proofs.RiiEps.RealBulk

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set NCData Elem Rrx294 EpsChainB

/-- RR-64-B1, RR64B-CLOSE §4.1. On the source first strip the
power-chart outgoing flux and approximation bounds propagate the
matching incoming scalar estimate to every point, including the seam.
All transports use restrictions of the same solution. -/
theorem rr64b1_scalarFromSliceEnergy {n : ℕ} {Λ B C L M : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ A > 0, ∀ {c uIn eps : ℝ}, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      uIn ∈ Ico (-1 : ℝ) 0 → eps ∈ Ioc (0 : ℝ) (1/16) → uIn < uEps eps →
      let d := cEps c eps
      let b := 1-d^2
      let m := 1/(2*b)
      let β := 2-alphaC d
      let K := (curveCoeffEps c Λ eps)^b
      let S := firstStrip c Λ uIn eps
      let F := fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)
      let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
      let E := F '' S
      let Vc := fun u : ℝ => -(K*|u|^β)
      ∀ Ω r φ Φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ S Ω r φ →
      ContDiffOn ℝ 1 Φ E →
      (∀ p ∈ S, |p.1|/4 ≤ r p ∧ r p ≤ |p.1| ∧ |r p-|p.1|/2| ≤ C*|p.1|^(d^2+2) ∧
        |partialU S r p+1/2| ≤ 1/2) →
      (∀ u ∈ Icc uIn (uEps eps),
        abs (partialU S φ (u,vCurveEps c Λ eps u)-d/|u|) ≤ L*|u|^(1-alphaC d)) →
      (∀ p ∈ E, |partialV E Φ p| ≤ B*(|p.1|^(-(1/2):ℝ)*|p.2|^(m-1))) →
      (∀ p ∈ E,
        (∫ W in Vc p.1..p.2, (partialV E ((φ ∘ w)-Φ) (p.1,W))^2) ≤
          M*|p.1|^(RiiEps.energyOne m)) →
      ∀ p ∈ S, abs (partialU S φ p-d/|p.1|) ≤ A*|p.1|^(1-alphaC d) := by
  let Kmax := max 1 (|Λ|^2)
  let A := 2*(Real.sqrt Kmax*Real.sqrt (2*(M+(B*Kmax^((n:ℝ)-1))^2*Kmax))+L+2*C)
  have hKmax : 1 ≤ Kmax := le_max_left _ _
  refine ⟨A+1,by dsimp only [A]; positivity,?_⟩
  intro c uIn eps hc huIn he hu d b m β K S F w E Vc Ω r φ Φ hSol hΦ hR hTrace hGradient hFlux p hp
  have hpar := RrChainA.rrP_sourceParameterBounds hn hc
  have hshift := rrP_parameterShifts hpar.1 hpar.2 he.1.le he.2
  have ha : (3/4:ℝ) ≤ d^2 := hshift.2.2.2.1.le
  have ha₁ : d^2 < 1 := hshift.2.2.2.2.1.trans_lt hpar.2
  have hb : 0 < b := sub_pos.mpr ha₁
  have hd := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha)
  have ht := uEps_neg he.1
  have hβ : 0 < β := (Riid288.curveC_exponents ha ha₁).2.1
  have hβ₁ : β ≤ 1 := by
    change 2-d^2*(d^2+1) ≤ 1
    nlinarith only [ha,sq_nonneg (d^2-(3/4:ℝ))]
  obtain ⟨hK,hK'⟩ := firstStripPower_coefficient_uniform (c := c) (eps := eps) hΛ ha ha₁
  have hE : E = {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ uEps eps ∧ Vc q.1 ≤ q.2 ∧ q.2 ≤ Vc (uEps eps)} :=
    firstStripPower_eq_realFirstStrip hΛ hd ha₁ ht
  have hInt : E ⊆ closure (interior E) := by
    rw [hE]
    exact (realFirstStrip_calculus hu ht hK hβ hβ₁).2.2.2
  have hNeg (q) (hq : q ∈ S) : q.2 < 0 :=
    hq.2.trans_lt (vCurveEps_neg c Λ eps _ hΛ hd ht)
  have hSolE := (negativePowerChart_solution_iff (p := b) hb hNeg 2).mpr hSol
  have hw (q : ℝ × ℝ) (hq : q ∈ S) : w (F q) = q :=
    Prod.ext rfl (negativePowerChart_inverse hb.ne' (hNeg q hq))
  have hwMem (q : ℝ × ℝ) (hq : q ∈ E) : w q ∈ S := by
    obtain ⟨z,hz,rfl⟩ := hq
    exact (hw z hz).symm ▸ hz
  have hq : F p ∈ E := mem_image_of_mem F hp
  have hq' := hq
  rw [hE] at hq'
  obtain ⟨hordered,hsegment,_⟩ := realFirstStrip_vertical ht hK hq'
  have hseg (V : ℝ) (hV : V ∈ Icc (Vc p.1) (F p).2) : (p.1,V) ∈ E := by
    rw [hE]
    exact hsegment V hV
  have hp0 := hp.1.2.1.trans_lt ht
  have hp1 : |p.1| ≤ 1 := by rw [abs_of_neg hp0]; linarith only [hp.1.1,huIn.1]
  have hVc (u : ℝ) : negativePowerChart b (vCurveEps c Λ eps u) = Vc u :=
    firstStripPower_matchingCurve hΛ hd u
  have hMatch : (p.1,vCurveEps c Λ eps p.1) ∈ S := by
    exact ⟨⟨hp.1.1,hp.1.2.1,le_rfl,(vCurveEps_neg c Λ eps _ hΛ hd hp0).le⟩,
      hp.1.2.2.1.trans hp.2⟩
  have hPart (q : ℝ × ℝ) (hq : q ∈ S) :
      partialU E (r ∘ w) (F q) = partialU S r q ∧
      partialU E (φ ∘ w) (F q) = partialU S φ q := by
    exact ⟨(negativePowerChart_partials hb hNeg hSol.2.1 hq
      (hSol.2.2.2.1.differentiableOn (by norm_num) _ hq)).1,
      (negativePowerChart_partials hb hNeg hSol.2.1 hq
      (hSol.2.2.2.2.1.differentiableOn (by norm_num) _ hq)).1⟩
  have hPartE (q : ℝ × ℝ) (hq : q ∈ E) : partialU E (r ∘ w) q = partialU S r (w q) := by
    obtain ⟨z,hz,rfl⟩ := hq
    rw [hw z hz]
    exact (hPart z hz).1
  have hEnd : (p.1,Vc p.1) = F (p.1,vCurveEps c Λ eps p.1) :=
    Prod.ext rfl (hVc p.1).symm
  have hRadDiff :
      |(r ∘ w) (p.1,Vc p.1)-(r ∘ w) (p.1,(F p).2)| ≤ 2*C*|p.1|^(d^2+2) := by
    rw [hEnd,show (p.1,(F p).2) = F p from rfl]
    simp only [Function.comp_apply,hw _ hMatch,hw _ hp]
    have h := abs_sub_le (r (p.1,vCurveEps c Λ eps p.1)) (|p.1|/2) (r p)
    rw [abs_sub_comm (|p.1|/2)] at h
    exact h.trans ((add_le_add (hR _ hMatch).2.2.1 (hR _ hp).2.2.1).trans_eq (by ring))
  obtain ⟨hm,hmn,_⟩ := rr64bW_indexBounds hn hc he.1.le he.2
  change 1 ≤ 2*m at hm
  change m ≤ (n : ℝ) at hmn
  have hδ : β ≤ RiiEps.energyOne m := by
    unfold RiiEps.energyOne
    linarith only [hβ₁,div_nonneg (show 0 ≤ 4*m-1 by linarith only [hm]) (by positivity : 0 ≤ 8*m^2)]
  have hWidth : |Vc p.1| ≤ Kmax*|p.1|^β := by
    dsimp only [Vc]
    rw [abs_neg,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right hK' (by positivity)
  have H := rr64b1_firstStripIncomingScalar hKmax hB hM hL hC ha ha₁ hmn hδ hp0 hp1
    hordered (hq'.2.2.2.trans (neg_nonpos.mpr (mul_nonneg hK.le (Real.rpow_nonneg (abs_nonneg _) _)))) hWidth hSolE hseg
    (fun V hV => hInt (hseg V hV))
    (fun V hV => ⟨(hR _ (hwMem _ (hseg V hV))).1,(hR _ (hwMem _ (hseg V hV))).2.1⟩)
    (fun V hV => by
      rw [hPartE _ (hseg V hV)]
      have h := abs_le.mp (hR _ (hwMem _ (hseg V hV))).2.2.2
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩)
    hRadDiff
    (by rw [hEnd,(hPart _ hMatch).2]; exact hTrace p.1 ⟨hp.1.1,hp.1.2.1⟩)
    hΦ (fun V hV => hGradient _ (hseg V hV)) (hFlux _ hq)
  rw [show (p.1,(F p).2) = F p from rfl,(hPart _ hp).2] at H
  exact H.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))

end CriticalCollapse.RrChainC
