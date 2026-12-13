module

/- Signed incoming comparison for Proposition 6.4. Proof adapted from
   NonColl/PrescribedRegionIRadiusDifference.lean for the fixed interface. -/

public import CriticalCollapse.Proofs.RrChainB.ConstructedContracts
public import CriticalCollapse.Proofs.Prio12.BackgroundConeIdentification
public import CriticalCollapse.Proofs.Prio12.MixedRegionICoverage
public import CriticalCollapse.Proofs.RiEps.EpsilonOrder

@[expose] public section

namespace CriticalCollapse.Cond.FirstStripMargin

open Set B0 B0x287 DoubleNull Elem GammaCe LocRi191 MiscBGB NCData Prio12 Ri211 RiEps
  RrChainA RrChainB Rrx294

/-- Graph nodes RR-63-C and BN-05e (TeX L.2515–2528 and BNASM-CLOSE §5.2).
The landed Region I radius and first-derivative differences hold on the
standing background and any Region I restriction with the prescribed centre
and cone traces. The whole compact region is identified by mixed uniqueness.
The cubic bound holds on its matching curve, including both endpoints. -/
theorem prescribedRegionIRadiusDifference {n : ℕ} {Λ θ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hθ : θ ∈ Ioc (0 : ℝ) (1 / (40 * (n : ℝ)))) :
    ∃ U > 0, U ≤ 1 ∧ ∃ e > 0, ∃ C > 0,
    ∀ uIn ∈ Ico (-U) (0 : ℝ), ∀ V₀ > 0, ∀ Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω₀ r₀ φ₀ →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ω₀) (r₀ ∘ toUV n) (φ₀ ∘ toUV n) →
    ∀ ε ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let t := uEps ε
      let c := b0c n
      let I := regionIEps uIn t c Λ ε
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ I Ω r φ →
      HasCenterData I (phiCenterLog (cEps c ε)) Ω r φ →
      (∀ v, (t, v) ∈ I → r (t, v) = r₀ (toUV n (t, v)) ∧
        φ (t, v) = (1 - ε) * φ₀ (toUV n (t, v))) →
      (∀ p ∈ I,
        let R₀ := r₀ ∘ toUV n
        |partialV I r p - partialV I R₀ p| ≤ C * ε * (R₀ p)^2 * |p.1 / p.2|^(c^2 + θ) ∧
        |partialU I r p - partialU I R₀ p| ≤ C * ε * R₀ p * |p.1| ∧
        |r p - R₀ p| ≤ C * ε * (R₀ p)^2 * |p.1|) ∧
      (∀ u ∈ Icc uIn t,
        let p := (u, vCurveEps c Λ ε u)
        p ∈ I ∧ |r p - r₀ (u, b0Vchart n p.2)| ≤ C * ε * |u| ^ (3 : ℕ)) := by
  obtain ⟨C, hC, UC, hUC, eC, heC, HC⟩ := rr63C_constructedSourceContract hn hΛ hθ
  obtain ⟨UR, hUR, _, HR⟩ := rr63Dc2I2_backgroundRadiusUpper hn hΛ
  obtain ⟨UO, hUO, HO⟩ := epsilonRegion_uniform_order hn hΛ
  let UG := bgSourceCutoff hn hΛ
  let U := min UC (min UR (min UO UG))
  let eΛ := 1 / (16 * (1 + |Real.log |Λ| / Real.log 4|))
  let e := min eC (min (1/16) eΛ)
  have heΛ : 0 < eΛ := by
    dsimp [eΛ]
    positivity
  have hUO' : U ≤ UO := min_le_of_right_le (min_le_of_right_le (min_le_left _ _))
  have hU1 : U ≤ 1 := hUO'.trans (hUO.2.trans (by norm_num))
  refine ⟨U, lt_min hUC (lt_min hUR (lt_min hUO.1 (bgSourceCutoff_pos hn hΛ))),
    hU1, e, lt_min heC (lt_min (by norm_num) heΛ), C, hC, ?_⟩
  intro uIn hu V₀ hV₀ Ω₀ r₀ φ₀ hS₀ hCentre₀ ε hε t c I Ω r φ hS hCentre hTrace
  have hUcut {U' : ℝ} (h : U ≤ U') : uIn ∈ Ico (-U') 0 :=
    ⟨(neg_le_neg h).trans hu.1, hu.2⟩
  have hecut {e' : ℝ} (h : e ≤ e') : ε ∈ Ioo (0 : ℝ) (min e' (eps1 uIn)) :=
    ⟨hε.1, hε.2.trans_le (min_le_min h le_rfl)⟩
  have hUAbs : |uIn| ≤ U := by
    rw [abs_of_neg hu.2]
    exact neg_le.mp hu.1
  have hc := b0c_sq_eq n hn
  obtain ⟨hcLo, hcHi⟩ := rrP_sourceParameterBounds hn hc
  have he16 := hecut ((min_le_right _ _).trans (min_le_left _ _))
  have he16' : ε ≤ 1/16 := he16.2.le.trans (min_le_left _ _)
  have ht : t < 0 := uEps_neg hε.1
  obtain ⟨hIn, hWidth, _⟩ := HO c hc uIn (hUcut hUO') ε he16
  obtain ⟨S, hDb, hDe, _, hr₀, hφ₀, hCb, hCe, hRows⟩ :=
    HC c hc uIn (hUcut (min_le_left _ _)) ε (hecut (min_le_left _ _))
  have hIncl : I ⊆ S.domain := by
    rw [hDb]
    exact rrP_enlargedRegionInclusion hΛ hcLo hcHi hε.1 he16'
      ((neg_le_neg hU1).trans hu.1)
      (hε.2.le.trans ((min_le_left _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
  have hNegDomain : I ⊆ b0D uIn := by
    intro p hp
    have hp' := hIncl hp
    rw [hDb] at hp'
    have hK := rrP_curveCoefficient_pos (c := c) (eps := 0) hΛ
    have hNeg : p.2 < 0 := hp'.2.2.2.trans_lt
      (neg_neg_of_pos (mul_pos (div_pos hK (by norm_num))
        (Real.rpow_pos_of_pos (abs_pos.mpr hp'.2.1.ne) _)))
    exact ⟨hp.1, hp.2.2.1, hNeg⟩
  have hStanding := rr64A_standingBackgroundNegative hn hΛ
    (hUcut (min_le_of_right_le (min_le_of_right_le (min_le_right _ _))))
    hV₀ hS₀ hCentre₀
  have hR₀ (p : ℝ × ℝ) (hp : p ∈ I) : S.radius p = r₀ (toUV n p) :=
    (hr₀ (hIncl hp)).trans (hStanding p (hNegDomain hp)).2.1.symm
  have hΦ₀ (p : ℝ × ℝ) (hp : p ∈ I) : S.phi p = φ₀ (toUV n p) := by
    rw [hφ₀ (hIncl hp)]
    simpa only [show c / b0c n = 1 from div_self (b0Par_c_pos n hn).ne', one_mul]
      using (hStanding p (hNegDomain hp)).2.2.symm
  have hSolE : IsDoubleNullSolution 3 Λ I S.OmegaEpsSq S.radiusEps S.phiEps := by
    change IsDoubleNullSolution 3 Λ (regionIEps uIn (uEps ε) c Λ ε)
      S.OmegaEpsSq S.radiusEps S.phiEps
    rw [← hDe]
    exact S.solutionEps
  have hCentreE : HasCenterData I (phiCenterLog (cEps c ε)) S.OmegaEpsSq
      S.radiusEps S.phiEps := by
    change HasCenterData (regionIEps uIn (uEps ε) c Λ ε) (phiCenterLog (cEps c ε))
      S.OmegaEpsSq S.radiusEps S.phiEps
    rw [← hDe]
    exact hCe
  have hSame (v : ℝ) (hv : v ∈ Icc t (vCurveEps c Λ ε t)) :
      r (t, v) = S.radiusEps (t, v) ∧ φ (t, v) = S.phiEps (t, v) := by
    have hp : (t, v) ∈ I := ⟨hIn.le, le_rfl, hv.1, hv.2⟩
    obtain ⟨hr, hφ⟩ := hTrace v hp
    rw [S.radius_data v hv, S.scalar_data v hv, hR₀ _ hp, hΦ₀ _ hp]
    exact ⟨hr, hφ⟩
  have hPos (v : ℝ) (hv : v ∈ Icc t (vCurveEps c Λ ε t)) :
      partialV I S.radiusEps (t, v) > 0 := by
    change partialV (regionIEps uIn (uEps ε) c Λ ε) S.radiusEps (t, v) > 0
    rw [← hDe, S.dRadius_eq hv]
    exact S.dRadius_pos v hv
  have hSameRegion := rr64A_regionIPrescribedUniqueness hΛ ht hIn.le
    (hWidth t ⟨hIn.le, le_rfl⟩) hS hSolE hCentre hCentreE
    (fun v hv => (hSame v hv).1) (fun v hv => (hSame v hv).2) hPos
  have hSolB := gtContU_solution_two S.solution
  have hCentreB := hCb
  rw [hDb] at hSolB hCentreB
  have hRadiusUpper := HR c uIn hc hu.2
    (hUAbs.trans (min_le_of_right_le (min_le_left _ _))) S.OmegaSq S.radius S.phi hSolB hCentreB
  have hEqE : EqOn r S.radiusEps I := fun p hp => (hSameRegion p hp).2.1
  have hEqB : EqOn (r₀ ∘ toUV n) S.radius I := fun p hp => (hR₀ p hp).symm
  have hDom : S.domainEps = I := hDe
  refine ⟨?_, ?_⟩
  · intro p hp R₀
    have hpE : p ∈ S.domainEps := hDe.symm ▸ hp
    have hdiffE := hSolE.2.2.2.1.differentiableOn (by norm_num) p hp
    have hdiffB := (S.solution.2.2.2.1.differentiableOn (by norm_num)).mono hIncl p hp
    obtain ⟨_, _, hv, hu, hr⟩ := hRows p hpE
    change |partialV S.domainEps (radiusDifference S.radius S.radiusEps) p| ≤ _ at hv
    change |partialU S.domainEps (radiusDifference S.radius S.radiusEps) p| ≤ _ at hu
    rw [hDom] at hv hu
    change |partialV I (fun q => S.radiusEps q - S.radius q) p| ≤ _ at hv
    change |partialU I (fun q => S.radiusEps q - S.radius q) p| ≤ _ at hu
    rw [partialV_sub (hS.2.1 p hp) hdiffE hdiffB] at hv
    rw [partialU_sub (hS.2.1 p hp) hdiffE hdiffB] at hu
    change |S.radiusEps p - S.radius p| ≤ _ at hr
    have hR₀eq : R₀ p = S.radius p := hEqB hp
    rw [partialV_congr hEqE hp, partialV_congr hEqB hp,
      partialU_congr hEqE hp, partialU_congr hEqB hp, hEqE hp, hR₀eq]
    exact ⟨hv, hu, hr⟩
  · intro u hu' p
    have hp : p ∈ I := ⟨hu'.1, hu'.2, (hWidth u hu').le, le_rfl⟩
    have hpB := hIncl hp
    have hpE : p ∈ S.domainEps := hDe.symm ▸ hp
    have hrUpper := (hRadiusUpper p (hDb ▸ hpB)).2
    have hrNonneg := (hCb.1 p hpB).1
    have hBound := (hRows p hpE).2.2.2.2
    change |S.radiusEps p - S.radius p| ≤ _ at hBound
    refine ⟨hp, ?_⟩
    change |r p - r₀ (toUV n p)| ≤ C * ε * |u| ^ (3 : ℕ)
    rw [hEqE hp, ← hR₀ p hp]
    calc
      _ ≤ C * ε * (S.radius p)^2 * |p.1| := hBound
      _ ≤ C * ε * |p.1|^2 * |p.1| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrNonneg hrUpper 2)
            (mul_nonneg hC.le hε.1.le)) (abs_nonneg _)
      _ = _ := by ring

end CriticalCollapse.Cond.FirstStripMargin
