module

public import CriticalCollapse.Proofs.Prio7.ImprovedScalarRows
public import CriticalCollapse.Proofs.Prio7.ZeroLapseFromSeam
public import CriticalCollapse.Proofs.RrChainA.ImprovedLapseOnRegion
public import CriticalCollapse.Proofs.RrChainA.CleanLapseBelowSeam
public import CriticalCollapse.Proofs.RrChainA.AnomalyOnCone

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull NCData Elem Ri211 Ria279 RrChainA Rrx294 GarfExact Rij276 GammaCe MiscBGB

private theorem logLapseError_of_comparison {Ω : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} {c Q : ℝ} (hp : p ∈ D0) (hc : c^2 ≤ 1) (hQ : 0 < Q)
    (hLo : Q⁻¹*(|p.1|/|p.2|)^(c^2) ≤ Ω p)
    (hHi : Ω p ≤ Q*(|p.1|/|p.2|)^(c^2)) :
    |logLapseError Ω c p| ≤ |Real.log Q|+|Real.log (16*Q)| := by
  let X := (|p.1|/|p.2|)^(c^2)
  have hX : 0 < X := Real.rpow_pos_of_pos
    (div_pos (abs_pos.mpr (hp.1.trans_lt hp.2).ne) (abs_pos.mpr hp.2.ne)) _
  have hΓ := GarfEight.garfEight_lapseSize c hp
  have hUpper : lapse c p ≤ X := hΓ.2.2.1
  have hLower : X/16 ≤ lapse c p := by
    have hpow : (1/16:ℝ) ≤ (4:ℝ)^(-2*c^2) := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
        (show (-2:ℝ) ≤ -2*c^2 by linarith only [hc])
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4),Real.rpow_two] at h
      norm_num at h ⊢
      exact h
    have h := mul_le_mul_of_nonneg_right hpow hX.le
    rw [show X/16 = (1/16)*X by ring]
    exact h.trans hΓ.2.1
  have hGpos : 0 < lapse c p := (by positivity : 0 < X/16).trans_le hLower
  have hΩpos : 0 < Ω p := (mul_pos (inv_pos.mpr hQ) hX).trans_le hLo
  have hrLo : Q⁻¹ ≤ Ω p/lapse c p :=
    (le_div_iff₀ hGpos).2 ((mul_le_mul_of_nonneg_left hUpper (inv_nonneg.mpr hQ.le)).trans hLo)
  have hrHi : Ω p/lapse c p ≤ 16*Q := by
    apply (div_le_iff₀ hGpos).2
    exact hHi.trans (by
      have h := mul_le_mul_of_nonneg_left hLower (show 0 ≤ 16*Q by positivity)
      change Ω p ≤ Q*X at hHi
      nlinarith only [h])
  have hl := Real.log_le_log (inv_pos.mpr hQ) hrLo
  have hh := Real.log_le_log (div_pos hΩpos hGpos) hrHi
  rw [Real.log_inv,Real.log_div hΩpos.ne' hGpos.ne'] at hl
  rw [Real.log_div hΩpos.ne' hGpos.ne'] at hh
  exact abs_le.mpr ⟨by
    dsimp [logLapseError]
    linarith only [hl,le_abs_self (Real.log Q),abs_nonneg (Real.log (16*Q))],
    by
      dsimp [logLapseError]
      linarith only [hh,le_abs_self (Real.log (16*Q)),abs_nonneg (Real.log Q)]⟩

private theorem physicalLapseAt {a b eps c Λ u v K M T : ℝ}
    (D : NonCollapsingSolutionData a b eps Λ)
    (hG : D.domainEps ⊆ D0) (hc : 3/4 ≤ c^2)
    (hua : u ≤ a) (huv : u ≤ v) (hvb : v ≤ b) (hv : v < 0) (hK : 0 ≤ K)
    (hSeg : ∀ t ∈ Icc u v, (u,t) ∈ D.domainEps)
    (hd : HasCenterData D.domainEps (phiCenterLog c) D.OmegaEpsSq D.radiusEps D.phiEps)
    (hR : ∀ t ∈ Icc u v, 0 ≤ partialV D.domainEps D.radiusEps (u,t)) :
    let L := logLapseError D.OmegaEpsSq c
    let h1 := fun t => eps*(2-eps)*(partialV D.domain (partialV D.domain D.radius) (a,t)/
      partialV D.domain D.radius (a,t))
    let H := if a < v then eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,v)) else 0
    let r := D.radiusEps (u,v)
    let W := r*|u|^(2*c^2+1/2)*|v|^(-2*c^2+1/2)
    |L (u,v)| ≤ M →
    |H| ≤ T →
    (∀ t ∈ Icc u v,
      |partialV D.domainEps L (u,t)-(if a < t then h1 t else 0)| ≤
        K*D.radiusEps (u,t)*(|u|^(c^2+1/2)*|t|^(-c^2-1/2))) →
    |D.OmegaEpsSq (u,v)-lapse c (u,v)| ≤
      (1+K+Real.exp M*(4*K+1))*(W+lapse c (u,v)*|H|) := by
  intro L h1 H r W hLog hAn hSigned
  have hResult := (r63b4_zeroLapseFromSignedSeam D hG hc hua huv hvb hv hK hSeg hd hR
    hLog hAn hSigned).2
  have hp := hSeg v ⟨huv,le_rfl⟩
  have hr : 0 ≤ r := (hd.1 _ hp).1
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hA : 0 ≤ lapse c (u,v)*|H| :=
    mul_nonneg ((garfExact_solution c 2 le_rfl).2.2.2.2.2.1 _ (hG hp)).le (abs_nonneg _)
  exact hResult.trans (by
    nlinarith only [mul_nonneg (show 0 ≤ 1+K by positivity) (add_nonneg hW hA),
      mul_nonneg ((Real.exp_pos M).le) hW,
      mul_nonneg (show 0 ≤ (Real.exp M)*(4*K) by positivity) hA])

/-- R63B-4 K4d–K4e (RR-63B-STEPS §5.2). On the development yielding
the improved scalar estimates, the improved first lapse derivative
keeps its signed cone anomaly, and the physical lapse keeps the exact
absolute logarithmic anomaly at order zero. -/
theorem r63b4_constructedImprovedLapseRows {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ Q > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/(200*(n:ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
    ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
    let a := uEps eps
    let G := regionIEps uIn a c Λ eps
    let ce := cEps c eps
    ∃ D : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn ∧ D.domainEps = G ∧
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi ∧
      HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps ∧
      (∀ v, (a,v) ∈ G →
        D.radiusEps (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        D.phiEps (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) ∧
      let L := logLapseError D.OmegaEpsSq ce
      let h1 := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))
      let H := fun v => if a < v then eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,v)) else 0
      ∀ p ∈ G,
        let r := D.radiusEps p
        let Z := |p.1|^(ce^2+1/2)*|p.2|^(-ce^2-1/2)
        |partialV G L p-(if a < p.2 then h1 p.2 else 0)| ≤ Q*r*Z ∧
        |partialV G L p| ≤ Q*r*Z+(if a < p.2 then |h1 p.2| else 0) ∧
        |D.OmegaEpsSq p-lapse ce p| ≤
          Q*(r*|p.1|^(2*ce^2+1/2)*|p.2|^(-2*ce^2+1/2)+lapse ce p*|H p.2|) := by
  obtain ⟨B,hB,U₀,hU₀,e₀,he₀,heCap,H₀⟩ := r63b4_constructedImprovedScalarRows hn hΛ
  obtain ⟨E,hE,U₁,hU₁,e₁,he₁,he16,H₁⟩ := r63b4_improvedLapseAboveSeam hn hΛ
  obtain ⟨C,hC,U₂,hU₂,e₂,he₂,_,H₂⟩ := rrF1L1_cleanBelowSeam_source hn hΛ
  obtain ⟨T,hT,_,_,U₃,hU₃,_,H₃⟩ := rrF1H_onPrescribedCone hn hΛ
  let U := min (min U₀ U₁) (min U₂ (min U₃ (1/2)))
  let e := min e₀ (min e₁ e₂)
  let J := E+(4/3)*B+4*B+4*B*B+2*|Λ| *B
  let K := J+C
  let M := |Real.log B|+|Real.log (16*B)|
  let Q := 1+K+Real.exp M*(4*K+1)
  have hJ : 0 < J := by dsimp [J]; positivity
  have hK : 0 < K := add_pos hJ hC
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hKQ : K ≤ Q := by
    dsimp only [Q]
    linarith only [show 0 ≤ Real.exp M*(4*K+1) by positivity]
  refine ⟨Q,hQ,U,lt_min (lt_min hU₀ hU₁) (lt_min hU₂ (lt_min hU₃ (by norm_num))),
    e,lt_min he₀ (lt_min he₁ he₂),(min_le_left _ _).trans heCap,?_⟩
  intro c hc uIn hu eps he a G ce
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have hU₀' : U ≤ U₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hU₁' := huAbs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hU₂' := huAbs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hU₃' := huAbs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have huCut := huAbs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hu1 : -1 < uIn := by rw [abs_of_neg hu.2] at huCut; linarith only [huCut]
  have hε := he.2.trans_le (min_le_left _ _)
  have he₁' := hε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have he₂' := hε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have heps1 := he.2.trans_le (min_le_right e (eps1 uIn))
  have hIn := ((bn01_between_iff hu.2 hu1 he.1).2 heps1).1
  have ha := uEps_neg he.1
  have he16' := he₁'.le.trans he16
  obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc₀ hc₁ he.1.le he16'
  have hd₀ : 3/4 ≤ ce^2 := hShift.2.2.2.1.le
  have hd₁ : ce^2 ≤ 1 := hShift.2.2.2.2.1.trans hc₁.le
  obtain ⟨D,hDB,hDE,hdB,hd,hCone,hGeo,hRows⟩ := H₀ c hc uIn
    ⟨(neg_le_neg hU₀').trans hu.1,hu.2⟩ eps
    ⟨he.1,lt_min (hε.trans_le (min_le_left _ _)) heps1⟩
  change D.domainEps = G at hDE
  let L := logLapseError D.OmegaEpsSq ce
  let h1 := fun v => eps*(2-eps)*
    (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))
  have hs : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq D.radiusEps D.phiEps := by
    rw [← hDE]; exact D.solutionEps
  have hG0 : G ⊆ D0 := r63b3srcClipped_epsD07 hΛ ha
  have hTop := (r63b3_regionIEps_compactPast (uIn := uIn) (c := c) (Λ := Λ)
    (eps := eps) ha).2.1
  have hUpper := H₁ c eps uIn hc he.1 he₁'.le hu.2 hU₁'
    D hDB hDE hdB hd B hB.le B hB.le B hB.le (by
      intro p hp
      obtain ⟨hg,_,hu',hr,hsm,_,hΩ⟩ := hGeo p hp
      obtain ⟨_,_,_,hφu,hφv,_⟩ := hRows p hp
      have huB := hφu.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hB.le)
      exact ⟨hg,hr,hsm,hu',hφv,by simpa only [mul_assoc] using huB,hΩ⟩)
  have hLower := H₂ c hc uIn hu.2 hU₂' eps he.1 he₂' hIn
    D.OmegaEpsSq D.radiusEps D.phiEps hs hd
  have hH := (H₃ c uIn eps hc hu.2 hU₃' he.1 he16' D hDB hdB).1
  have hSigned (p : ℝ × ℝ) (hp : p ∈ G) :
      |partialV G L p-(if a < p.2 then h1 p.2 else 0)| ≤
        K*D.radiusEps p*(|p.1|^(ce^2+1/2)*|p.2|^(-ce^2-1/2)) := by
    have hr := (hd.1 p hp).1
    have hZ : 0 ≤ |p.1|^(ce^2+1/2)*|p.2|^(-ce^2-1/2) := by positivity
    have hJ' : J ≤ K := by dsimp only [K]; linarith only [hC]
    have hC' : C ≤ K := by dsimp only [K]; linarith only [hJ]
    by_cases hpHigh : a < p.2
    · rw [if_pos hpHigh]
      exact (hUpper p hp hpHigh).1.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJ' hr) hZ)
    · rw [if_neg hpHigh,sub_zero]
      exact ((hLower p hp (le_of_not_gt hpHigh)).2.2.2.1).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' hr) hZ)
  refine ⟨D,hDB,hDE,hdB,hd,hCone,?_⟩
  intro L' h1' H p hp r Z
  have hr : 0 ≤ r := (hd.1 p hp).1
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hSigned' : |partialV G L p-(if a < p.2 then h1 p.2 else 0)| ≤ Q*r*Z :=
    (hSigned p hp).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKQ hr) hZ)
  refine ⟨hSigned',?_,?_⟩
  · have hh := abs_add_le (partialV G L p-(if a < p.2 then h1 p.2 else 0))
      (if a < p.2 then h1 p.2 else 0)
    rw [sub_add_cancel] at hh
    have habs : |(if a < p.2 then h1 p.2 else 0)| =
        (if a < p.2 then |h1 p.2| else 0) := by
      split <;> simp
    exact hh.trans (add_le_add hSigned' habs.le)
  · have hLog : |L p| ≤ M := logLapseError_of_comparison (hG0 hp) hd₁ hB
      (hGeo p hp).2.2.2.2.2.1 (hGeo p hp).2.2.2.2.2.2
    have hAn : |H p.2| ≤ T := by
      by_cases hpHigh : a < p.2
      · have hT' := (hH p.2 ⟨hpHigh.le,(hTop hp).2.2.2⟩).2.2.2.1
        have hAu : |a| ≤ 1 := by
          rw [abs_of_neg ha]
          linarith only [hIn,hu1]
        have hExp : 0 ≤ 2-c^2*(c^2+1) := by
          nlinarith only [mul_nonneg (sub_nonneg.mpr hc₁.le) (show 0 ≤ c^2+2 by positivity)]
        have hPow := Real.rpow_le_one (abs_nonneg a) hAu hExp
        dsimp only [H]
        rw [if_pos hpHigh]
        exact hT'.trans (by
          calc
            _ ≤ T*1*1 := mul_le_mul
              (mul_le_mul_of_nonneg_left (he16'.trans (by norm_num : (1:ℝ)/16 ≤ 1)) hT.le)
              hPow (by positivity) (by positivity)
            _ = _ := by ring)
      · simp [H,hpHigh,hT.le]
    have hseg (v : ℝ) (hv : v ∈ Icc p.1 p.2) : (p.1,v) ∈ G :=
      ⟨hp.1,hp.2.1,hv.1,hv.2.trans hp.2.2.2⟩
    have hResult := physicalLapseAt (K := K) (M := M) (T := T)
      D (by rw [hDE]; exact hG0) hd₀ hp.2.1 (hG0 hp).1 (hTop hp).2.2.2 (hG0 hp).2 hK.le
      (by rw [hDE]; exact hseg) (by rw [hDE]; exact hd)
      (by rw [hDE]; exact fun t ht => (hGeo _ (hseg t ht)).2.1)
      (by simpa only [Prod.mk.eta] using hLog) hAn
      (by rw [hDE]; exact fun t ht => hSigned _ (hseg t ht))
    simpa only [Prod.mk.eta] using hResult

end CriticalCollapse.Prio7
