module

public import CriticalCollapse.Proofs.RrChainB.I2FullCoverage
public import CriticalCollapse.Proofs.NonColl.LandedBackgroundJetCompatibility
public import CriticalCollapse.Proofs.RrChainD.SourceSeamInWholeCone

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set B0 B0x287 Elem NCData Rrx294 Ri211 Gcc258 Geom LocRi191

/-- STRIP2-G/J source preparation (GT-CONT §2.9, P₂).
The actual mixed development covers the Region I part of P₂ when
given the prescribed negative outgoing radius and scalar from the
same standing B0 background. This supplies Region I coverage directly
in the ambient chart of Definition 6.2. -/
theorem strip2G_sourceRegionICoverage {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1/2 ∧ ∃ e > 0, e ≤ 1/16 ∧
    ∀ uIn ∈ Ico (-U) (0 : ℝ), ∀ V0 > (0 : ℝ),
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0, r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u) /
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)) = 1/2) →
    ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
    let t := uEps eps
    let c := b0c n
    let v := epsilonSeam c Λ eps
    let a := phiCenterLog (cEps c eps)
    ∀ X : ℝ, v ≤ X →
    ∀ XL : ℝ → ℝ × ℝ × ℝ,
    ∀ {η : ℝ} {OD RD FD : ℝ × ℝ → ℝ},
    MixedData 3 Λ uIn t X η a XL OD RD FD →
    ∀ d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X)
      centerLine a (fun p => Real.exp (mixedDatum t a XL p).2.1)
      (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2),
    IsMaximalBackwardDevelopment d →
    (∀ w ∈ Icc t v,
      d.radius (t,w) = r (t,b0Vchart n w) ∧
      d.scalar (t,w) = (1-eps)*φ (t,b0Vchart n w)) →
    regionIEps uIn t c Λ eps ⊆ d.domain := by
  have hθ : (1/(40*(n:ℝ))) ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) := by
    refine ⟨one_div_pos.mpr (mul_pos (by norm_num) ?_),le_rfl⟩
    exact_mod_cast (by omega : 0 < n)
  obtain ⟨UC,hUC,hUC1,eC,heC,heC16,HC⟩ :=
    RrChainB.rr63Dc2I2_fullCoverageFromSourceData hn hΛ hθ
  obtain ⟨US,hUS,eS,heS,_,HS⟩ := strip2G_sourceSeamBetween n hn hΛ
  let K := curveCoeffEps (b0c n) Λ 0/4
  have hK : 0 < K := div_pos (RrChainA.rrP_curveCoefficient_pos hΛ) (by norm_num)
  let U := min UC (min US (1/(1+K)))
  have hKU : U ≤ 1/(1+K) := (min_le_right _ _).trans (min_le_right _ _)
  have hU1 : U ≤ 1/2 := (min_le_left _ _).trans hUC1
  refine ⟨U,lt_min hUC (lt_min hUS (by positivity)),hU1,min eC eS,lt_min heC heS,
    (min_le_left _ _).trans heC16,?_⟩
  intro uIn hu V0 hV0 Ω r φ hB eps he t c v a X hX XL η OD RD FD hMix d hd hTrace
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have hut : uIn < t := ((bn01_between_iff hu.2
    (by linarith only [hu.1,hU1]) he.1).mpr (he.2.trans_le (min_le_right _ _))).1
  obtain ⟨htv,hvb,hb0,_,_⟩ := HS uIn hu.2
    (huAbs.trans ((min_le_right _ _).trans (min_le_left _ _))) eps he.1
    (he.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))) hut
  have hc := b0c_sq_eq n hn
  let B := regionK (c^2) K uIn
  have hSub : B ⊆ b0D uIn := fun p hp =>
    ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt (neg_neg_of_pos
      (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)))⟩
  have hPow : |uIn|^(c^2+1) ≤ |uIn| := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (abs_pos.mpr hu.2.ne) (huAbs.trans (hU1.trans (by norm_num)))
      (show (1:ℝ) ≤ c^2+1 by linarith only [sq_nonneg c])
  have hProd : K*|uIn|^(c^2+1) < 1 := calc
    _ ≤ K*(1/(1+K)) := mul_le_mul_of_nonneg_left (hPow.trans (huAbs.trans hKU)) hK.le
    _ < 1 := by rw [mul_one_div,div_lt_iff₀ (by positivity)]; linarith
  have hUD : UniqueDiffOn ℝ B := Riabc272.riaBc_region_uniqueDiff (sq_nonneg c) hK hu.2 hProd
  obtain ⟨hSol,hCentre⟩ :=
    NonColl.nonCollapsingDataDefinition_smoothPaperBackground hn hΛ hu.2 hV0 hB
  have hSolB := Model2.isDoubleNullSolution_mono (hSol 3 (by norm_num)) hSub hUD
  have hCentreB := LocRi191.hasCenterData_restrict (hSol 2 le_rfl) hCentre hSub hUD
  have hCoeff : b0K n Λ = 4*K := by
    dsimp only [K]
    rw [mul_div_cancel₀ (curveCoeffEps (b0c n) Λ 0) (by norm_num : (4:ℝ) ≠ 0)]
    simp only [b0K, b0z, curveCoeffEps, zEps, cEps, sub_zero, one_mul]
    rfl
  have hCone (w : ℝ) (hw : w ∈ Icc t v) : (t,w) ∈ B := by
    have hP : 0 ≤ |t|^(c^2+2) := Real.rpow_nonneg (abs_nonneg _) _
    refine ⟨hut.le,uEps_neg he.1,hw.1,hw.2.trans (hvb.le.trans ?_)⟩
    change b0vC n Λ t ≤ -(K*|t|^(c^2+2))
    rw [b0vC,hCoeff]
    change -(4*K)*|t|^(c^2+2) ≤ _
    nlinarith only [mul_nonneg hK.le hP]
  have huC : uIn ∈ Ico (-UC) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have heC' : eps ∈ Ioo 0 (min eC (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (he.2.trans_le (min_le_right _ _))⟩
  apply HC c hc uIn huC eps heC' (paperLapse n Ω) (fun p => r (toUV n p))
    (fun p => φ (toUV n p)) hSolB hCentreB X hX htv XL ?_ hMix d hd
  intro w hw
  have hData : (t,w) ∈ dataM uIn t X := Or.inr ⟨rfl,hw.1,hw.2.trans hX⟩
  have hR : d.radius (t,w) = (XL w).1 := by simpa [mixedDatum] using d.data.2.1 hData
  have hF : d.scalar (t,w) = (XL w).2.2 := by simpa [mixedDatum] using d.data.2.2 hData
  exact ⟨hCone w hw,hR.symm.trans (hTrace w hw).1,hF.symm.trans (hTrace w hw).2⟩

end CriticalCollapse.RrChainD
