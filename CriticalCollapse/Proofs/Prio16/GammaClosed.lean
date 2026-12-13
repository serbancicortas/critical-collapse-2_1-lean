module

public import CriticalCollapse.Proofs.MiscBGB.U9Closed
public import CriticalCollapse.Proofs.RrChainA.ThresholdPowers
public import CriticalCollapse.Proofs.RrChainB.DBSourceLogJet
public import CriticalCollapse.Proofs.RrChainB.I2ConstructedData

@[expose] public section
namespace CriticalCollapse.Prio16
open Set DoubleNull NCData GammaCe Elem Ri211 RrChainB

/-- RIE-G01, RIEPS-CLOSE §§4.2–4.4: the zeroth and first outgoing gamma
differences at the same point of the prescribed Region I epsilon solution.
The analytic conversion uses the closed C bootstrap and the derived outgoing
logarithmic jet. The mixed development and background identification are
supplied by the source construction. The common difference range respects
the U9-BG strip cutoff and the I2 absorption cutoff. The estimates apply
to every source carrier with the displayed domains and centre data. -/
theorem rieG01 {n : ℕ} {Λ η : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (hη : η ∈ Ioc (0 : ℝ) 1) :
    let θ := η / (40 * (n : ℝ))
    ∃ C > 0, ∃ uD > 0, uD ≤ MiscBGB.bgSourceCutoff hn hΛ ∧
      ∃ epsRR > 0, epsRR ≤ 1 / 16 ∧ epsRR ≤ 1 / (200 * (n : ℝ)^2) ∧
      epsRR ≤ 1 / (16 * (1 + |Real.log |Λ| / Real.log 4|)) ∧
      ∀ c : ℝ, c^2 = (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) →
      ∀ uIn ∈ Ico (-uD) (0 : ℝ),
      ∀ eps ∈ Ioo (0 : ℝ) (min epsRR (eps1 uIn)),
      (∃ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c Λ eps (uEps eps)) eps Λ,
        S.domain = regionK (c^2) (curveCoeffEps c Λ 0 / 4) uIn ∧
        S.domainEps = regionIEps uIn (uEps eps) c Λ eps ∧
        EqOn S.OmegaSq (MiscBGB.bgSourceLapse hn hΛ uIn) S.domain ∧
        EqOn S.radius (MiscBGB.bgSourceRadius hn hΛ uIn) S.domain ∧
        EqOn S.phi (fun p => (c / b0c n) * MiscBGB.bgSourceScalar hn hΛ uIn p) S.domain ∧
        HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi ∧
        HasCenterData S.domainEps (phiCenterLog (cEps c eps)) S.OmegaEpsSq S.radiusEps S.phiEps) ∧
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c Λ eps (uEps eps)) eps Λ,
      S.domain = regionK (c^2) (curveCoeffEps c Λ 0 / 4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c Λ eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog (cEps c eps)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let g := fun p => S.OmegaSq p / partialV S.domain S.radius p
      let ge := fun p => S.OmegaEpsSq p / partialV D S.radiusEps p
      ∀ p ∈ D,
        |ge p - g p| ≤ C * θ⁻¹ * eps * |p.1 / p.2|^(c^2 + 4 * θ) ∧
        |partialV D (fun q => ge q - g q) p| ≤
          C * θ⁻¹ * eps * |p.2|⁻¹ * |p.1 / p.2|^(c^2 + 4 * θ) := by
  intro θ
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < 40 * (n : ℝ) := by positivity
  have ht : θ ∈ Ioc (0 : ℝ) (1 / (40 * (n : ℝ))) :=
    ⟨div_pos hη.1 hden, div_le_div_of_nonneg_right hη.2 hden.le⟩
  obtain ⟨K, hK, UG, hUG, eG, heG, HG⟩ := rr63E_sourceContract hn hΛ ht
  obtain ⟨US, hUS, _, eS, heS, _, HS⟩ := rr63Dc2I2_constructedSourceData hn hΛ ht
  obtain ⟨_, _, _, _, UB, hUB, _, hUBbg, eB, heB, heB16, _⟩ := MiscBGB.u9Bg hn hΛ
  obtain ⟨UI, hUI, eI, heI, _, _, C2, hC2, _⟩ := rr63Dc2I2_uniformSourceContract hn hΛ ht
  obtain ⟨e1, he1, _, _⟩ := RrChainA.rrP_commonCutoffPowers hn hη.1
  let s := (2 * (n : ℝ) - 1) / (2 * (n : ℝ))
  let UI2 := (1 / (2 * C2)) ^ (2 - s * (s + 1))⁻¹
  let uD := min UG (min US (min UB (min UI UI2)))
  let eP4 := 1 / (16 * (1 + |Real.log |Λ| / Real.log 4|))
  let eN := 1 / (200 * (n : ℝ)^2)
  let epsRR := min eG (min eS (min eB (min eI (min e1 (min eP4 eN)))))
  have hUI2 : 0 < UI2 := Real.rpow_pos_of_pos (by positivity) _
  have huD : 0 < uD := lt_min hUG (lt_min hUS (lt_min hUB (lt_min hUI hUI2)))
  have heP4 : 0 < eP4 := by dsimp [eP4]; positivity
  have heN : 0 < eN := by dsimp [eN]; positivity
  have heRR : 0 < epsRR := lt_min heG (lt_min heS (lt_min heB (lt_min heI
    (lt_min he1 (lt_min heP4 heN)))))
  have huBG : uD ≤ UB := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have heBG : epsRR ≤ eB := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have heTail : epsRR ≤ min eP4 eN :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have heRRP4 : epsRR ≤ eP4 := heTail.trans (min_le_left _ _)
  have heRRN : epsRR ≤ eN := heTail.trans (min_le_right _ _)
  refine ⟨K * θ, mul_pos hK ht.1, uD, huD, huBG.trans hUBbg, epsRR, heRR,
    heBG.trans heB16, heRRN, heRRP4, ?_⟩
  intro c hc uIn hu eps he
  have liftU {U : ℝ} (hU : uD ≤ U) : uIn ∈ Ico (-U) 0 :=
    ⟨(neg_le_neg hU).trans hu.1, hu.2⟩
  have liftE {e : ℝ} (hE : epsRR ≤ e) : eps ∈ Ioo 0 (min e (eps1 uIn)) :=
    ⟨he.1, he.2.trans_le (min_le_min hE le_rfl)⟩
  have huS : uD ≤ US := (min_le_right _ _).trans (min_le_left _ _)
  have heS' : epsRR ≤ eS := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨HS c hc uIn (liftU huS) eps (liftE heS'), ?_⟩
  intro S hB hE hdB hdE D g ge p hp
  have hscale : K * θ * θ⁻¹ = K := by
    rw [mul_assoc, mul_inv_cancel₀ ht.1.ne', mul_one]
  rw [hscale]
  exact HG c hc uIn (liftU (min_le_left _ _)) eps (liftE (min_le_left _ _))
    S hB hE hdB hdE p hp

end CriticalCollapse.Prio16
