module

public import CriticalCollapse.Proofs.RrChainD.FirstStripWeightedTraceExtension
public import CriticalCollapse.Proofs.EpsChainB.FirstStripResidualWeight
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set NCData Elem EpsChainB RrChainC DoubleNull

/-- RR64B-CLOSE §3.1 (T4), manuscript L.1457–1472 and L.1643.
The two gradient bounds and the physical mixed residual estimate hold
on the closed first strip using only its finite matching traces. -/
theorem rr64b1_finiteApproximateInputs (c Λ T L : ℝ)
    (hc : c^2 < 1) (hΛ : Λ < 0) (hT : 0 ≤ T) (hL : 0 ≤ L) :
    ∃ U > 0, ∃ B > 0,
      ∀ eps ∈ Ioc (0:ℝ) 1, ∀ uIn ∈ Ico (-U) 0,
        let d := cEps c eps
        let t := uEps eps
        let S := firstStrip c Λ uIn eps
        let a := d^2
        let m := 1/(2*(1-a))
        let I := Icc uIn t
        let J := Icc (vCurve d Λ uIn) (vCurve d Λ t)
        3/4 ≤ a → uIn < t → UniqueDiffOn ℝ S →
        ∀ θ φC : ℝ → ℝ, ContDiffOn ℝ 1 θ J → ContDiffOn ℝ 2 φC I →
        (∀ v ∈ J, |θ v| ≤ T*|v|^(-(1/2):ℝ)) →
        (∀ u ∈ I, |derivWithin φC I u| ≤ L*|u|⁻¹) →
        let Φ := phiA d Λ θ φC
        ContDiffOn ℝ 2 Φ S ∧ ∀ p ∈ S,
          let V := negativePowerChart (1-a) p.2
          |partialU S Φ p| ≤ B*|p.1|⁻¹ ∧
          |partialV S Φ p| ≤ B*(|p.1|^(-(1/2):ℝ)*|p.2|^(-(1/2):ℝ)) ∧
          |p.1| * |V|^(4*m-2) *
            (2*partialU S (partialV S Φ) p +
              (-p.1/2)⁻¹ * (-(1/2)) * partialV S Φ p +
              (-p.1/2)⁻¹ * dvRA d Λ p * partialU S Φ p)^2 ≤
            B*(|p.1|^(2-2*alphaC d)*|V|^(2*m-2)+|p.1|^(2*a+1)) := by
  let T₁ := 2*(T+1)
  let L₁ := 2*(L+1)
  have hT₁ : 0 ≤ T₁ := by dsimp [T₁]; positivity
  have hL₁ : 0 ≤ L₁ := by dsimp [L₁]; positivity
  obtain ⟨P,hP,HP⟩ := firstStrip_approximateScalarPhysical_uniform c Λ T₁ hc hΛ hT₁
  obtain ⟨UI,hUI,Bu,hBu,HU⟩ := firstStrip_approximateIncoming_uniform c Λ T₁ L₁ hc hΛ hT₁ hL₁
  obtain ⟨UF,hUF,Bf,hBf,HF⟩ := firstStrip_approximateResidualWeight_uniform c Λ T₁ L₁ hc hΛ hT₁ hL₁
  let U := min 1 (min UI UF)
  let B := P+Bu+Bf
  refine ⟨U,lt_min one_pos (lt_min hUI hUF),B,by dsimp [B]; positivity,?_⟩
  intro eps he uIn hu d t S a m I J ha hIn hS θ φC hθ hφ hθbound hφbound Φ
  have he' : eps ∈ Icc (0:ℝ) 1 := ⟨he.1.le,he.2⟩
  have hu' {b : ℝ} (hb : U ≤ b) : uIn ∈ Ico (-b) 0 :=
    ⟨(neg_le_neg hb).trans hu.1,hu.2⟩
  have hda : |d| ≤ |c| := by
    change |(1-eps)*c| ≤ |c|
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr he.2)]
    exact mul_le_of_le_one_left (abs_nonneg c) (by linarith only [he.1])
  have hdc : d^2 ≤ c^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg d) (abs_nonneg c)).mpr hda
  have ha₁ := hdc.trans_lt hc
  have ha₀ : 0 < d^2 := (by norm_num : (0:ℝ) < 3/4).trans_le ha
  have hd := sq_pos_iff.mp ha₀
  have ht := uEps_neg he.1
  have hvt : vCurve d Λ t < 0 := by
    rw [← Eps290.vCurveEps_eq_vCurve c Λ eps]
    exact vCurveEps_neg c Λ eps t hΛ hd ht
  have hmono : StrictMonoOn (vCurve d Λ) (Iio 0) := by
    intro x hx y hy hxy
    rw [Riid288.vCurve_eq ha₀,Riid288.vCurve_eq ha₀,abs_of_neg hx,abs_of_neg hy]
    exact neg_lt_neg (mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow (neg_nonneg.mpr hy.le) (neg_lt_neg hxy) (by positivity))
      (Riid288.curveK_pos d hΛ))
  obtain ⟨θE,hθE,hθEq,hθEbound⟩ :=
    rr64b1_extendWeightedTheta (hmono hu.2 ht hIn) hvt hT hθ hθbound
  obtain ⟨φE,hφE,hφEq,hφEbound⟩ := rr64b1_extendWeightedScalar hIn ht hL hφ hφbound
  let R := regionII d Λ uIn
  let ΦE := phiA d Λ θE φE
  have hCap : Rrx294.epsilonSeam c Λ eps = vCurve d Λ t := by
    simp only [Rrx294.epsilonSeam,Eps290.vCurveEps_eq_vCurve,d,t]
  have hSR : S ⊆ R := fun _ hp =>
    Eps290.regionIIEps_mem_regionII ht hp.1 (hp.2.trans_lt (hCap.symm ▸ hvt))
  have hSame : EqOn ΦE Φ S := by
    intro p hp
    have huP : p.1 ∈ I := ⟨hp.1.1,hp.1.2.1⟩
    change phiA d Λ θE φE p = phiA d Λ θ φC p
    simp only [phiA,hφEq huP]
    congr 1
    apply intervalIntegral.integral_congr
    intro v hv
    have hpv : vCurve d Λ p.1 ≤ p.2 := (hSR hp).2.2.1
    rw [uIcc_of_le hpv] at hv
    have hvJ : v ∈ J :=
      ⟨(hmono.monotoneOn hu.2 (huP.2.trans_lt ht) huP.1).trans hv.1,
        hv.2.trans (hCap ▸ hp.2)⟩
    simp only [thetaA,hθEq hvJ]
  have hR : UniqueDiffOn ℝ R := Phias301.regionII_uniqueDiffOn hd hΛ
  have hReg : ContDiffOn ℝ 2 ΦE R :=
    Duphia302.phiA_contDiffOn_two hd ha₁ hΛ hu.2 θE φE hθE hφE
  have hDer := hReg.differentiableOn (by norm_num)
  have hUeq : EqOn (partialU S Φ) (partialU R ΦE) S := fun p hp =>
    (partialU_congr hSame hp).symm.trans (Model2.partialU_subset hSR hS hp (hDer p (hSR hp)))
  have hVeq : EqOn (partialV S Φ) (partialV R ΦE) S := fun p hp =>
    (partialV_congr hSame hp).symm.trans (Model2.partialV_subset hSR hS hp (hDer p (hSR hp)))
  have hVreg := (contDiffOn_partialV (n := 1) hReg hR).differentiableOn one_ne_zero
  refine ⟨(hReg.mono hSR).congr hSame.symm,?_⟩
  intro p hp V
  have hMix := (partialU_congr hVeq hp).trans (Model2.partialU_subset hSR hS hp (hVreg p (hSR hp)))
  rw [hUeq hp,hVeq hp,hMix]
  refine ⟨?_,?_,?_⟩
  · exact (HU eps he' ha uIn (hu' ((min_le_right _ _).trans (min_le_left _ _)))
      θE φE hθE hφE hθEbound hφEbound p (hSR hp)).trans
      (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by positivity))
  · exact ((HP eps he' ha uIn (hu' (min_le_left _ _)) θE φE hθE
      (hφE.of_le (by norm_num)) hθEbound).2 p (hSR hp)).trans
      (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by positivity))
  · exact (HF eps he' ha uIn (hu' ((min_le_right _ _).trans (min_le_right _ _)))
      θE φE hθE hφE hθEbound hφEbound p (hSR hp)).trans
      (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by positivity))

end CriticalCollapse.RrChainD
