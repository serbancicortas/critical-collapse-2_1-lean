module

public import CriticalCollapse.Proofs.Skel.O2_MJ
public import CriticalCollapse.Proofs.O2Chain.FirstSourceEnergy
public import CriticalCollapse.Proofs.O2Chain.CharacteristicDual
public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripSource
public import CriticalCollapse.Proofs.EpsChainB.PowerChartSolution

@[expose] public section

namespace CriticalCollapse.Cond.O2MJ

open Set Geom O2Chain NCData EpsChainB Elem

theorem strip_mem {c Λ uIn ε : ℝ} (hε : 0 < ε) (hΛ : Λ < 0)
    (hd : 0 < (cEps c ε)^2) (p : ℝ × ℝ) :
    p ∈ RrChainC.firstStrip c Λ uIn ε ↔
      p.1 ∈ Icc uIn (uEps ε) ∧ vCurve (cEps c ε) Λ p.1 ≤ p.2 ∧
        p.2 ≤ vCurve (cEps c ε) Λ (uEps ε) := by
  have hv : vCurve (cEps c ε) Λ (uEps ε) < 0 := by
    rw [Riid288.vCurve_eq hd]
    exact neg_neg_of_pos (mul_pos (Riid288.curveK_pos _ hΛ)
      (Real.rpow_pos_of_pos (abs_pos.mpr (uEps_neg hε).ne) _))
  simp only [RrChainC.firstStrip, regionIIEps, Rrx294.epsilonSeam,
    Eps290.vCurveEps_eq_vCurve, mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨⟨h₁,h₂,h₃,_⟩,h₄⟩
    exact ⟨⟨h₁,h₂⟩,h₃,h₄⟩
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    exact ⟨⟨h₁,h₂,h₃,h₄.trans hv.le⟩,h₄⟩

theorem strip_differentiable {c Λ uIn ε : ℝ} (hΛ : Λ < 0)
    (hε : 0 < ε) (hu : uIn < uEps ε)
    (hd : 0 < (cEps c ε)^2) (hd₁ : (cEps c ε)^2 < 1)
    (hβ : 2 - alphaEps c ε ≤ 1) :
    UniqueDiffOn ℝ (RrChainC.firstStrip c Λ uIn ε) := by
  let S := RrChainC.firstStrip c Λ uIn ε
  have he := uEps_neg hε
  have hne : cEps c ε ≠ 0 := by
    intro h
    simp [h] at hd
  have hNeg : ∀ p ∈ S, p.2 < 0 := fun p hp =>
    hp.2.trans_lt (vCurveEps_neg c Λ ε _ hΛ hne he)
  have hp := sub_pos.mpr hd₁
  have hβ₀ : 0 < 2 - alphaEps c ε := by
    change 0 < 2 - (cEps c ε)^2 * ((cEps c ε)^2 + 1)
    rw [show (2 - (cEps c ε)^2 * ((cEps c ε)^2 + 1)) =
      (1 - (cEps c ε)^2) * ((cEps c ε)^2 + 2) by ring]
    exact mul_pos hp (by linarith)
  have hK : 0 < (curveCoeffEps c Λ ε) ^ (1 - (cEps c ε)^2) := by
    unfold curveCoeffEps
    exact Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)) _
  apply (negativePowerChart_nullReparam hp hNeg 2).symm.uniqueDiffOn_image (by norm_num)
  change UniqueDiffOn ℝ ((fun q : ℝ × ℝ =>
    (q.1, negativePowerChart (1 - (cEps c ε)^2) q.2)) ''
      {q | q ∈ regionIIEps uIn (uEps ε) c Λ ε ∧ q.2 ≤ vCurveEps c Λ ε (uEps ε)})
  rw [firstStripPower_eq_realFirstStrip hΛ hne hd₁ he]
  exact (realFirstStrip_calculus hu he hK hβ₀ hβ).2.2.1

theorem region_in_past {c Λ uIn ε : ℝ} {T : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hε : 0 < ε) (hΛ : Λ < 0) (hd : 0 < (cEps c ε)^2)
    (hT : IsBPast (RrChainC.firstStrip c Λ uIn ε) T) (hp : p ∈ T) :
    characteristicRegion (cEps c ε) Λ p.1 p.2 ⊆ T := by
  have hs := (strip_mem hε hΛ hd p).mp (hT.1 hp)
  have he := uEps_neg hε
  have hv : p.2 < 0 := hs.2.2.trans_lt (by
    rw [Riid288.vCurve_eq hd]
    exact neg_neg_of_pos (mul_pos (Riid288.curveK_pos _ hΛ)
      (Real.rpow_pos_of_pos (abs_pos.mpr he.ne) _)))
  have hb := o2Mj_characteristicEndpoint hd hΛ hv
  have hb' : uCurve (cEps c ε) Λ p.2 ≤ uEps ε :=
    (o2Mj_curveMonotone hd hΛ).le_iff_le hb.le he.le |>.mp (by
      rw [Riid288.vCurve_uCurve hd hΛ hv]
      exact hs.2.2)
  intro w hw
  exact hT.2 p hp w ((strip_mem hε hΛ hd w).mpr
    ⟨⟨hs.1.1.trans hw.1,hw.2.1.trans hb'⟩,hw.2.2.1,hw.2.2.2.trans hs.2.2⟩)
    ⟨hw.1,hw.2.2.2⟩

end CriticalCollapse.Cond.O2MJ
