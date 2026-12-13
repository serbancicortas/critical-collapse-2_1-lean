module

public import CriticalCollapse.Proofs.B0Univ.Exterior
public import CriticalCollapse.Proofs.C3Fwd.GammaTrace
public import CriticalCollapse.Proofs.C3Fwd.GammaExterior
public import CriticalCollapse.Proofs.MgEndA.ApplicationSource
public import CriticalCollapse.Proofs.RiiOwnerC.ActualCurveData
public import CriticalCollapse.Proofs.SealMG.Main

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0Univ

open Set B0 B0x287 Elem CextO B0ChainB

/-- Full MG-APP on the supplied B0-SOL background, with the absolute
B0-IN51 estimates on its exterior. The Region II boundary trace and the
exterior variation both apply to these same fields. -/
theorem mgApp_on_any_background
    (n : ℕ) (hn : 4 ≤ n) (Λ kappa CE : ℝ) (hΛ : Λ < 0)
    (hkappa : 0 < kappa) (hCE : 0 < CE) :
    ∃ U > 0, ∀ {uIn V0 : ℝ}, |uIn| ≤ U → uIn < 0 → 0 < V0 →
    ∀ {O r phi Ominus rminus phiminus : ℝ × ℝ → ℝ},
    ∀ (_hSol :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) O r phi ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n O) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => phi (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) O r (u, b0VGamma n u) = 0 ∧
        phi (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2)
    (_hIn51 :
      IsDoubleNullSolution 3 Λ (regionExt uIn V0) O r phi ∧
      EqOn O Ominus (coneC0minus uIn) ∧ EqOn r rminus (coneC0minus uIn) ∧
      EqOn phi phiminus (coneC0minus uIn) ∧
      ∀ p ∈ regionExt uIn V0,
        CE⁻¹ * |Real.log (-p.1)| ≤ |phi p| ∧ |phi p| ≤ CE * |Real.log (-p.1)| ∧
        CE⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V0) phi p| ∧
        |partialU (regionExt uIn V0) phi p| ≤ CE * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] phi) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) phi))) p| ≤
              CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ CE * |p.1| ^ (b0c n ^ 2 + 2) ∧
        |partialU (regionExt uIn V0) r p + 1 / 2| ≤
          CE * |p.1| ^ (b0c n ^ 2 + 1) ∧
        |partialV (regionExt uIn V0) r p - kappa / 2 * |p.1| ^ (b0c n ^ 2 + 2)| ≤
          CE * |p.1| ^ (b0c n ^ 2 + 2) * |p.1| ^ (2 - b0alpha n) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V0))^[i] r) p| ≤
          CE * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1) + 1)) ∧
        |partialU (regionExt uIn V0) r p| ≤ CE ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V0))^[i - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) r))) p| ≤
              CE * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1))) ∧
        CE⁻¹ * |p.1| ^ (b0c n ^ 2) ≤ O p ∧ O p ≤ CE * |p.1| ^ (b0c n ^ 2) ∧
        |partialU (regionExt uIn V0) O p| ≤ CE * |p.1| ^ (b0c n ^ 2 - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] (fun q => Real.log (O q))) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0)
              (partialV (regionExt uIn V0) (fun q => Real.log (O q))))) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1))),
    ∃ CG > 0, ∃ ε₁ : ℝ, 0 < ε₁ ∧
      IsGreatest {t : ℝ | t ≤ 1 ∧ ∀ ε ∈ Ioo 0 t,
        |uEps ε| < |uIn| ∧ CG * |uEps ε|^(2-b0alpha n) ≤ 1/100 ∧
        |MgEndA.radiusError r V0 ε| ≤ 1/100 ∧
        (2:ℝ)^(ε*(2-ε))*(MgEndA.physicalGamma (b0P n uIn V0) O r (uEps ε,V0))^(-ε*(2-ε)) ≤ 129/1600} ε₁ ∧
      ∀ ε ∈ Ioo 0 ε₁,
        0 < forwardRadius r V0 ε ∧
        ContDiffOn ℝ 3 (forwardDatum n r phi V0 ε) (Icc 0 (forwardRadius r V0 ε)) ∧
        Elem.dataMass Λ (forwardRadius r V0 ε) (forwardDatum n r phi V0 ε) (forwardRadius r V0 ε) ≤
          1-(7/4)/Elem.dataGamma (forwardRadius r V0 ε) (forwardDatum n r phi V0 ε) (forwardRadius r V0 ε) ∧
        Elem.dataMass Λ (forwardRadius r V0 ε) (forwardDatum n r phi V0 ε) (forwardRadius r V0 ε) < 1 ∧
        ∀ (D : Set (ℝ × ℝ)) (Ω' r' phi' : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 2 Λ (forwardRadius r V0 ε) (forwardDatum n r phi V0 ε) D Ω' r' phi' →
          D = domainOfDependence (forwardRadius r V0 ε) := by
  obtain ⟨A,hA,UC,hUC,hCurve⟩ := RiiOwnerC.actualSource_curveData n hn Λ hΛ
  obtain ⟨UG,hUG,B,hB,hTrace⟩ := C3Fwd.mgApp_gammaTrace_on_background n hn Λ hΛ A hA
  let UE := min (1/2) ((kappa/(4*CE))^(1/(2-b0alpha n)))
  have hUE : 0 < UE := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  let Ushape := b0K n Λ ^ (-(1 / (b0c n ^ 2 + 1)))
  have hUshape : 0 < Ushape := Real.rpow_pos_of_pos (b0K_pos n hΛ) _
  refine ⟨min UC (min UG (min UE (Ushape/2))),
    lt_min hUC (lt_min hUG (lt_min hUE (half_pos hUshape))),?_⟩
  intro uIn V0 hu huIn hV0 O r phi Ominus rminus phiminus hSol hIn51
  have hcutC : uIn ∈ Ico (-UC) 0 := by
    have h := hu.trans (min_le_left _ _)
    rw [abs_of_neg huIn] at h
    exact ⟨by linarith [h],huIn⟩
  have hcutG : uIn ∈ Ico (-UG) 0 := by
    have h := hu.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [abs_of_neg huIn] at h
    exact ⟨by linarith [h],huIn⟩
  have hsmall : |uIn| ≤ UE := hu.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hshape : |uIn| ≤ Ushape/2 := hu.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hP1 := (b0Par_P1 n hn hΛ huIn).2 (hshape.trans_lt (by linarith only [hUshape]))
  have hExt := B0ChainB.b0Extpos_of_inputs hn kappa CE hkappa hCE hsmall hIn51
  obtain ⟨hsuv,hcenter⟩ :=
    NonColl.nonCollapsingDataDefinition_smoothPaperBackground hn hΛ huIn hV0 hSol
  have hcurve := hCurve (b0c n) (b0c_sq_eq n hn) uIn hcutC _ _ _ (hsuv 2 le_rfl) hcenter
  have hpos := MgEndA.mgApp_radiusPositive_of_inputs hn hΛ huIn hV0 hSol hExt
  have htrace := hTrace uIn hcutG V0 hV0 hP1 O r phi hSol.1 hpos (hsuv 2 le_rfl) hcenter hcurve
  let D := Ico uIn 0 ×ˢ Icc 0 V0
  have hD : regionExt uIn V0 = D := by
    ext p
    simp only [D,regionExt,mem_ofPred_eq,mem_prod,mem_Ico,mem_Icc,and_assoc]
  have hDP : D ⊆ b0P n uIn V0 :=
    fun p hp => ⟨hp.1.1,hp.1.2,(b0Vchart_neg (n := n) hp.1.2).le.trans hp.2.1,hp.2.2⟩
  have hTraceEq (u : ℝ) (hu : u ∈ Ico uIn 0) :
      O (u,0) = Ominus (u,0) ∧ r (u,0) = rminus (u,0) ∧
        phi (u,0) = phiminus (u,0) :=
    ⟨hIn51.2.1 ⟨hu.1,hu.2,rfl⟩,hIn51.2.2.1 ⟨hu.1,hu.2,rfl⟩,
      hIn51.2.2.2.1 ⟨hu.1,hu.2,rfl⟩⟩
  have hExterior := And.intro hIn51.1 (And.intro hTraceEq hIn51.2.2.2.2)
  rw [hD] at hExterior
  have hVariation := MgEndA.mgAppMass_gammaPhysicalRelative_of_inputs
    hSol (by simpa only [neg_div,sub_neg_eq_add,mul_assoc] using hExterior) hn hkappa hCE hsmall hV0
  have hU1 : |uIn| ≤ 1 := (hsmall.trans (min_le_left _ _)).trans (by norm_num)
  have hΓ : ∀ u ∈ Ico uIn 0, 0 < MgEndA.physicalGamma (b0P n uIn V0) O r (u,0) := by
    intro u hu
    have hpD : (u,0) ∈ D := ⟨hu,⟨le_rfl,hV0.le⟩⟩
    have hp := hDP hpD
    exact div_pos (hSol.1.2.2.2.2.2.1 _ hp) (hpos _ hp)
  obtain ⟨CG,hCG,e0,e1,hGamma⟩ :=
    C3Fwd.mgApp_gammaExterior_of_trace_and_variation hn hΛ huIn hU1 hV0 hB (by positivity)
      (MgEndA.physicalGamma (b0P n uIn V0) O r) hΓ htrace hVariation
  exact ⟨CG,hCG,MgEndA.mgApp_source_of_inputs hn hΛ huIn hV0 hSol
    hExt e0 e1 (by simpa only [neg_div,sub_neg_eq_add,mul_assoc] using hExterior) hGamma SealMG.massGap_finiteCone_proof⟩

end CriticalCollapse.B0Univ
