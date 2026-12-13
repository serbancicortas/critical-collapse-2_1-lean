module

public import CriticalCollapse.Proofs.BnChainA.PhysicalConeRay
public import CriticalCollapse.Proofs.BnChainA.CommonConeJets
public import CriticalCollapse.Proofs.BnChainA.SourceConeMixedData

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set B0 B0x287 B0ChainB Prio9 Elem Geom Gcc258 GtCore148 Eps290
open scoped ContDiff

/-- BND-O1, the mixed datum on the retained cone. The physical Def. 6.1 traces and the corresponding normalized
paper-chart background give an actual C3 corner and the full mixed datum
in the BNC-01 chart. The cutoff may be anywhere on the original exterior
interval. Positivity and Raychaudhuri hold up to the closed endpoints. -/
theorem bndO1_mixed_data_from_source_cone {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 a B vStar ε : ℝ} (hΛ : Λ < 0) (hu : uIn < a)
    (ha : a < vStar) (hStar : vStar < 0) (hB : B ∈ Icc (0:ℝ) V0)
    {Ω r φ : ℝ × ℝ → ℝ} {O R P G : ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (b0D uIn) (paperLapse n Ω)
      (fun p => r (toUV n p)) (fun p => φ (toUV n p)))
    (hcentre : HasCenterData (b0D uIn) (fun t => -b0c n*Real.log (-t))
      (paperLapse n Ω) (fun p => r (toUV n p)) (fun p => φ (toUV n p)))
    (hdata : ∀ V ∈ Icc (b0VGamma n a) V0, R V = r (a,V) ∧ P V = (1-ε)*φ (a,V))
    (hO : O a = 1)
    (hGneg : ∀ V ∈ Ico (b0VGamma n a) 0,
      G V = 2*(n:ℝ)*|V|^((2*n-1:ℕ):ℝ)*O (GammaCe.inverseOutgoingChart n V))
    (cR : ContDiffOn ℝ 4 R (Icc (b0VGamma n a) V0))
    (cP : ContDiffOn ℝ 3 P (Icc (b0VGamma n a) V0))
    (cG : ContDiffOn ℝ 3 G (Icc (b0VGamma n a) V0))
    (pG : ∀ V ∈ Icc (b0VGamma n a) V0, 0 < G V)
    (hSlope : ∀ V ∈ Icc (b0VGamma n a) V0, 0 < derivWithin R (Icc (b0VGamma n a) V0) V)
    (hRay : ∀ V ∈ Icc (b0VGamma n a) V0,
      derivWithin (fun t => Real.log (G t)) (Icc (b0VGamma n a) V0) V *
        derivWithin R (Icc (b0VGamma n a) V0) V =
      derivWithin (derivWithin R (Icc (b0VGamma n a) V0)) (Icc (b0VGamma n a) V0) V +
        R V * (derivWithin P (Icc (b0VGamma n a) V0) V)^2) :
    let H := bnc01CommonCoordinate n vStar
    let T := Icc (b0VGamma n a) B
    let S := Icc a (H B)
    let F := Function.invFunOn H T
    let rc := R ∘ F
    let fc := P ∘ F
    let wc := fun ξ => Real.log (derivWithin F S ξ * G (F ξ))
    let A := fun u => -((1-ε)*b0c n)*Real.log (-u)
    ∃ δ > 0, ∃ O₁ r₁ φ₁ : ℝ × ℝ → ℝ,
      MixedData 3 Λ uIn a (H B) δ A (fun ξ => (rc ξ,wc ξ,fc ξ)) O₁ r₁ φ₁ ∧
      (∀ ξ ∈ S, 0 < derivWithin rc S ξ) := by
  intro H T S F rc fc wc A
  let T₀ := Icc (b0VGamma n a) V0
  have ha0 := ha.trans hStar
  have hAB : b0VGamma n a < B := (b0Vchart_neg ha0).trans_le hB.1
  have hAB₀ := hAB.trans_le hB.2
  have hsub : T ⊆ T₀ := Icc_subset_Icc le_rfl hB.2
  have hT := uniqueDiffOn_Icc hAB
  have hT₀ := uniqueDiffOn_Icc hAB₀
  have hW₀ : ContDiffOn ℝ 3 (fun t => Real.log (G t)) T₀ := cG.log (fun V hV => (pG V hV).ne')
  have hR₂ : ContDiffOn ℝ 2 R T₀ := cR.of_le (by norm_num)
  have hP₁ : ContDiffOn ℝ 1 P T₀ := cP.of_le (by norm_num)
  have hder : ∀ V ∈ T, 0 < derivWithin R T V := by
    intro V hV
    rw [derivWithin_subset hsub (hT V hV) (hR₂.differentiableOn (by norm_num) V (hsub hV))]
    exact hSlope V (hsub hV)
  have hRayT : ∀ V ∈ T, derivWithin (fun t => Real.log (G t)) T V * derivWithin R T V =
      derivWithin (derivWithin R T) T V + R V*(derivWithin P T V)^2 := by
    intro V hV
    have hq := raychaudhuriCoefficient_restrict hsub hT hT₀ 0 hR₂ hP₁ hV
    have hdlog := derivWithin_subset hsub (hT V hV)
      (hW₀.differentiableOn (by norm_num) V (hsub hV))
    have hq₀ : raychaudhuriCoefficient T₀ 0 R P V =
        derivWithin (fun t => Real.log (G t)) T₀ V := by
      simp only [raychaudhuriCoefficient,sub_zero,one_mul]
      exact (div_eq_iff (hSlope V (hsub hV)).ne').mpr (hRay V (hsub hV)).symm
    rw [hq₀,← hdlog] at hq
    simp only [raychaudhuriCoefficient,sub_zero,one_mul] at hq
    exact ((div_eq_iff (hder V hV).ne').mp hq).symm
  have hn1 : 1 ≤ n := by omega
  have hStart : H (b0VGamma n a) = a := bnc01_common_centre hn1 hStar ha.le
  have hMid : H (b0VGamma n vStar) = vStar := bnc01_common_centre hn1 hStar le_rfl
  have hBStar : vStar ≤ H B := by
    rw [← hMid]
    exact (bnc01_common_smooth hn1 hStar).2.1.monotone ((b0Vchart_neg hStar).le.trans hB.1)
  obtain ⟨cr,cf,cw,hSlopeC,hRayC⟩ := bndO1_common_cone_ray (n := n) hn1 hStar hAB
    (cR.mono hsub) (cG.mono hsub) (cP.mono hsub) (fun V hV => pG V (hsub hV)) hder hRayT
  change bnc01CommonCoordinate n vStar (b0VGamma n a) = a at hStart
  rw [hStart] at cr cf cw hSlopeC hRayC
  have hCast : ((2*n-1:ℕ):ℝ)=2*(n:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*n)]
    norm_num
  have hTrace (v : ℝ) (hv : v ∈ Icc a vStar) :
      R (b0Vchart n v)=r (a,b0Vchart n v) ∧
      G (b0Vchart n v)=(2*(n:ℝ)*|b0Vchart n v|^(2*(n:ℝ)-1))*O v ∧
      P (b0Vchart n v)=(1-ε)*φ (a,b0Vchart n v) := by
    have hv0 := hv.2.trans_lt hStar
    have hlo : b0VGamma n a ≤ b0Vchart n v := (b0Vchart_le_iff hn1 ha0 hv0).mpr hv.1
    have hhi : b0Vchart n v < 0 := b0Vchart_neg hv0
    obtain ⟨hr,hp⟩ := hdata _ ⟨hlo,hhi.le.trans (hB.1.trans hB.2)⟩
    refine ⟨hr,?_,hp⟩
    simpa only [bnc01_power_inverse hn1 hv0,hCast] using hGneg _ ⟨hlo,hhi⟩
  have trace := bndO1_common_cone_negative_trace hn ha hStar hB.1 hTrace
  have hw0 : wc a=0 := by
    have hh := (trace a ⟨le_rfl,ha.le⟩).2.1
    change wc a = _ at hh
    simpa only [hO,Real.log_one] using hh
  obtain ⟨hr0,hr1,hr2,hr3,hr4,hf0,hf1,hf2,hf3⟩ :=
    bndO1_common_cone_jets (ε := ε) hΛ hu ha hStar hBStar hs hcentre cr cf
      (fun v hv => (trace v hv).1) (fun v hv => (trace v hv).2.2)
  have hA : ContDiffOn ℝ ∞ A (Icc uIn a) :=
    contDiffOn_const.mul (contDiffOn_id.neg.log (fun t ht => (neg_pos.mpr (ht.2.trans_lt ha0)).ne'))
  exact bndO1_mixed_data_from_cone hΛ hu (ha.trans_le hBStar) hA cr cw cf hw0 hr0 hr1 hr2 hr3 hr4
    hf0 hf1 hf2 hf3 (fun v hv => by simpa only [sq] using hRayC v hv) hSlopeC

end CriticalCollapse.BnChainA
