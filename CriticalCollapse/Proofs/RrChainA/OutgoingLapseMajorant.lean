module

public import CriticalCollapse.Proofs.Rij276.LapseKernels
public import CriticalCollapse.Proofs.Rij276.LapseIdentity
public import CriticalCollapse.Proofs.Rij276.NullMajorants
public import CriticalCollapse.Proofs.GarfProv.Solves

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull GarfExact Rij276

/-- R63B-4 K2b (arXiv v1 L.1204, Rule V of RR-63B-STEPS):
the clean incoming first log-lapse derivative is bounded by integrating
the source majorant from the centre on the entire outgoing segment. -/
theorem r63b4_firstIncomingLapseBound {G : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    {c Λ A B C : ℝ} (hs : IsDoubleNullSolution 2 Λ G Ω r φ)
    (hd : HasCenterData G (phiCenterLog c) Ω r φ) (hG0 : G ⊆ D0)
    (hc0 : 1/2 ≤ c^2) (hc : c^2 < 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    let δ := (1-c^2)*(3+2*c^2)/2
    let L := logLapseError Ω c
    ∀ p ∈ G, |p.1| ≤ 1 →
      (∀ t ∈ Icc p.1 p.2, (p.1,t) ∈ G) →
      (∀ t ∈ Ioo p.1 p.2, (p.1,t) ∈ closure (interior G)) →
      (∀ t ∈ Icc p.1 p.2,
        |partialU G (partialV G L) (p.1,t)| ≤
          A*(|p.1|/|t|)^(c^2)+B*|p.1|^(δ-1)+C*(|p.1|^δ*|p.1*t|^(-(1:ℝ)/2))) →
      |partialU G L p| ≤ (A/(1-c^2)+B+2*C)*|p.1|^δ := by
  intro δ L p hp hU1 hSeg hClose hForce
  obtain ⟨huv,hv⟩ := hG0 hp
  have hU := abs_pos.mpr (huv.trans_lt hv).ne
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    have h := mul_nonneg (sub_nonneg.mpr hc.le) (show 0 ≤ c^2-1/2 by linarith)
    nlinarith only [h,hc0,hc]
  have hGarf0 := garfExact_solution c 2 le_rfl
  have hGarf := Model2.isDoubleNullSolution_mono hGarf0 hG0 hs.2.1
  have hΩ (q : ℝ × ℝ) (hq : q ∈ G) := (hs.2.2.2.2.2.1 q hq).ne'
  have hΩG (q : ℝ × ℝ) (hq : q ∈ G) := (hGarf.2.2.2.2.2.1 q hq).ne'
  have hlogO : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) G := hs.2.2.1.log hΩ
  have hlogG : ContDiffOn ℝ 2 (fun q => Real.log (lapse c q)) G := hGarf.2.2.1.log hΩG
  have hL : ContDiffOn ℝ 2 L G := hlogO.sub hlogG
  have hCenter : (p.1,p.1) ∈ G := hSeg p.1 ⟨le_rfl,huv⟩
  have hCenterG := hG0 hCenter
  have hZero : partialU G L (p.1,p.1) = 0 := by
    have hdU := (hd.2 _ hCenter rfl).2.2.2.2.2.1
    have hgU := ((GarfProv.explicit_center c).2 _ hCenterG rfl).2.2.2.2.2.1
    have hDiffO := hs.2.2.1.differentiableOn (by norm_num) _ hCenter
    have hDiffG := hGarf.2.2.1.differentiableOn (by norm_num) _ hCenter
    have eG := Model2.partialU_subset hG0 hs.2.1 hCenter
      (hGarf0.2.2.1.differentiableOn (by norm_num) _ hCenterG)
    change partialU G (fun q => Real.log (Ω q)-Real.log (lapse c q)) (p.1,p.1) = 0
    rw [partialU_sub (hs.2.1 _ hCenter) (hlogO.differentiableOn (by norm_num) _ hCenter)
      (hlogG.differentiableOn (by norm_num) _ hCenter),
      GT03.partialU_log (hs.2.1 _ hCenter) hDiffO (hΩ _ hCenter),
      GT03.partialU_log (hs.2.1 _ hCenter) hDiffG (hΩG _ hCenter),hdU,eG,hgU]
    simp
  have hJet : ContDiffOn ℝ 1 (partialU G L) G := contDiffOn_partialU hL hs.2.1
  let M := fun t => A*(|p.1|/|t|)^(c^2)+B*|p.1|^(δ-1)+C*(|p.1|^δ*|p.1*t|^(-(1:ℝ)/2))
  have hM : ContinuousOn M (Icc p.1 p.2) := by
    have hr : ContinuousOn (fun t => (|p.1|/|t|)^(c^2)) (Icc p.1 p.2) := by
      apply ContinuousOn.rpow_const
      · exact continuousOn_const.div continuous_abs.continuousOn (fun t ht => (abs_pos.mpr (ht.2.trans_lt hv).ne).ne')
      · intro t ht
        exact Or.inl (div_pos hU (abs_pos.mpr (ht.2.trans_lt hv).ne)).ne'
    have hk : ContinuousOn (fun t => |p.1*t|^(-(1:ℝ)/2)) (Icc p.1 p.2) :=
      ((continuous_abs.comp (continuous_const.mul continuous_id)).continuousOn).rpow_const
        (fun t ht => Or.inl (abs_ne_zero.mpr (mul_ne_zero (huv.trans_lt hv).ne (ht.2.trans_lt hv).ne)))
    exact ((hr.const_mul A).add continuousOn_const).add ((hk.const_mul _).const_mul C)
  have hMain := outgoing_null_majorant huv
    (hJet.continuousOn.comp (by fun_prop) hSeg) hSeg
    (fun t ht => hJet.differentiableOn one_ne_zero _ (hSeg t ⟨ht.1.le,ht.2.le⟩))
    (fun t ht => by
      have ht' := hSeg t ⟨ht.1.le,ht.2.le⟩
      rw [← partialU_partialV_comm hL hs.2.1 ht' (hClose t ht)]
      exact hForce t ⟨ht.1.le,ht.2.le⟩)
    (hM.intervalIntegrable_of_Icc (μ := volume) huv)
  rw [hZero,sub_zero,Prod.mk.eta] at hMain
  have hPow : |p.1| ≤ |p.1|^δ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hU hU1 hδ1
  calc
    _ ≤ ∫ t in p.1..p.2, M t := hMain
    _ ≤ (A/(1-c^2))*|p.1|+(B+2*C)*|p.1|^δ :=
      outgoing_lapse_kernel_integral huv hv hc hA hB hC
    _ ≤ (A/(1-c^2))*|p.1|^δ+(B+2*C)*|p.1|^δ :=
      add_le_add (mul_le_mul_of_nonneg_left hPow (div_nonneg hA (sub_nonneg.mpr hc.le))) le_rfl
    _ = _ := by ring

end CriticalCollapse.RrChainA
