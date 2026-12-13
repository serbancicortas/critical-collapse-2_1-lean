module

public import CriticalCollapse.Proofs.C3Fwd.GammaTrace
public import CriticalCollapse.Proofs.C3Fwd.GammaExterior
public import CriticalCollapse.Proofs.MgEndA.ApplicationSource
public import CriticalCollapse.Proofs.RiiOwnerC.ActualCurveData
public import CriticalCollapse.Proofs.SealMG.Main

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set B0 B0x287 Elem CextO C3Fwd

/-- MG-APP ( and L.858–868) on every prescribed
source background. The curve-data constant, gamma trace, and cone
threshold precede the cone and the background fields. The argument of
C3Fwd.MassGapApplication applies to these fixed fields using the same
trace and exterior variation results and the sealed finite-cone proof. -/
theorem mgApp_prescribed_background (n : ℕ) (hn : 4 ≤ n)
    (Λ : ℝ) (hΛ : Λ < 0) (κ C : ℝ) (hκ : 0 < κ) (hC : 0 < C) :
    ∃ U > 0, ∀ uIn V0 : ℝ, uIn < 0 → 0 < V0 → |uIn| ≤ U →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2) →
      (∀ p ∈ regionExt uIn V0,
        κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
        0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2)) →
      (∀ p ∈ regionExt uIn V0,
        C⁻¹ * |Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C * |Real.log (-p.1)| ∧
        C⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V0) φ p| ∧
        |partialU (regionExt uIn V0) φ p| ≤ C * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] φ) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) φ))) p| ≤
              C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ∧
        |partialU (regionExt uIn V0) r p + 1 / 2| ≤
          C * |p.1| ^ (b0c n ^ (2 : ℕ) + 1) ∧
        |partialV (regionExt uIn V0) r p - κ / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| ≤
          C * (|κ / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| * |p.1| ^ (2 - b0alpha n)) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V0))^[i] r) p| ≤
          C * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1) + 1)) ∧
        |partialU (regionExt uIn V0) r p| ≤ C ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V0))^[i - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) r))) p| ≤
              C * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        C⁻¹ * |p.1| ^ (b0c n ^ (2 : ℕ)) ≤ Ω p ∧ Ω p ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ)) ∧
        |partialU (regionExt uIn V0) Ω p| ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ) - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] (fun q => Real.log (Ω q))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0)
              (partialV (regionExt uIn V0) (fun q => Real.log (Ω q))))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1))) →
      ∃ εMG > 0, ∀ ε ∈ Ioo 0 εMG,
        let R := forwardRadius r V0 ε
        let d := forwardDatum n r φ V0 ε
        uEps ε ∈ Ico uIn 0 ∧
        ContDiffOn ℝ 3 d (Icc 0 R) ∧
        dataMass Λ R d R ≤ 1 - (7/4 : ℝ) / dataGamma R d R ∧
        1 - (7/4 : ℝ) / dataGamma R d R < 1 ∧
        ∀ (D : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 2 Λ R d D Ω' r' φ' → D = domainOfDependence R := by
  obtain ⟨A,hA,UC,hUC,hCurve⟩ := RiiOwnerC.actualSource_curveData n hn Λ hΛ
  obtain ⟨UG,hUG,B,hB,hTrace⟩ := mgApp_gammaTrace_on_background n hn Λ hΛ A hA
  let CE := max C (C*(κ/2))
  have hCCE : C ≤ CE := le_max_left _ _
  have hKCE : C*(κ/2) ≤ CE := le_max_right _ _
  have hCE : 0 < CE := hC.trans_le hCCE
  let UE := min (1/2) ((κ/(4*CE))^(1/(2-b0alpha n)))
  have hUE : 0 < UE := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  let Ushape := b0K n Λ ^ (-(1 / (b0c n ^ 2 + 1)))
  have hUshape : 0 < Ushape := Real.rpow_pos_of_pos (b0K_pos n hΛ) _
  refine ⟨min UC (min UG (min UE (Ushape/2))),
    lt_min hUC (lt_min hUG (lt_min hUE (by positivity))),?_⟩
  intro uIn V0 huIn hV0 hu Ω r φ hsol hExt hRows
  have hcutC : uIn ∈ Ico (-UC) 0 := by
    have h := hu.trans (min_le_left _ _)
    rw [abs_of_neg huIn] at h
    exact ⟨by linarith only [h],huIn⟩
  have hcutG : uIn ∈ Ico (-UG) 0 := by
    have h := hu.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [abs_of_neg huIn] at h
    exact ⟨by linarith only [h],huIn⟩
  have hsmall : |uIn| ≤ UE := hu.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hshape : |uIn| ≤ Ushape/2 := hu.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hP1 := (b0Par_P1 n hn hΛ huIn).2 (hshape.trans_lt (by linarith only [hUshape]))
  obtain ⟨hsuv,hcenter⟩ := NonColl.nonCollapsingDataDefinition_smoothPaperBackground hn hΛ huIn hV0 hsol
  have hcurve := hCurve (b0c n) (b0c_sq_eq n hn) uIn hcutC _ _ _ (hsuv 2 le_rfl) hcenter
  have hpos := MgEndA.mgApp_radiusPositive_of_inputs hn hΛ huIn hV0 hsol hExt
  have htrace := hTrace uIn hcutG V0 hV0 hP1 Ω r φ hsol.1 hpos (hsuv 2 le_rfl) hcenter hcurve
  let D := Ico uIn 0 ×ˢ Icc 0 V0
  have hD : regionExt uIn V0 = D := by
    ext p
    simp only [D,regionExt,mem_ofPred_eq,mem_prod,mem_Ico,mem_Icc,and_assoc]
  have hDP : D ⊆ b0P n uIn V0 :=
    fun p hp => ⟨hp.1.1,hp.1.2,(b0Vchart_neg (n := n) hp.1.2).le.trans hp.2.1,hp.2.2⟩
  have hsD := Model2.isDoubleNullSolution_mono hsol.1 hDP
    ((uniqueDiffOn_Ico uIn 0).prod (uniqueDiffOn_Icc hV0))
  rw [hD] at hRows
  have hRows' :
      (∀ p ∈ D,
            CE⁻¹ * |Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ CE * |Real.log (-p.1)| ∧
            CE⁻¹ * |p.1|⁻¹ ≤ |partialU D φ p| ∧ |partialU D φ p| ≤ CE * |p.1|⁻¹ ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV D)^[j] φ) p| ≤ CE * |p.1| ^ ((j : ℝ) * ((b0c n) ^ 2 + 1))) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV D)^[j - 1] (partialU D (partialV D φ))) p| ≤
                CE * |p.1| ^ ((j : ℝ) * ((b0c n) ^ 2 + 1) - 1)) ∧
            |r p - -p.1 / 2| ≤ CE * |p.1| ^ ((b0c n) ^ 2 + 2) ∧
            |partialU D r p + 1 / 2| ≤ CE * |p.1| ^ ((b0c n) ^ 2 + 1) ∧
            |partialV D r p - κ / 2 * |p.1| ^ ((b0c n) ^ 2 + 2)| ≤
              CE * (|p.1| ^ ((b0c n) ^ 2 + 2) * |p.1| ^ (2 - (b0alpha n))) ∧
            (∀ i : ℕ, i ≤ 3 + 1 →
              |((partialV D)^[i] r) p| ≤ CE * |p.1| ^ ((i : ℝ) * ((b0c n) ^ 2 + 1) + 1)) ∧
            |partialU D r p| ≤ CE ∧
            (∀ i : ℕ, 1 ≤ i → i ≤ 3 + 1 →
              |((partialV D)^[i - 1] (partialU D (partialV D r))) p| ≤
                CE * |p.1| ^ ((i : ℝ) * ((b0c n) ^ 2 + 1))) ∧
            CE⁻¹ * |p.1| ^ ((b0c n) ^ 2) ≤ Ω p ∧ Ω p ≤ CE * |p.1| ^ ((b0c n) ^ 2) ∧
            |partialU D Ω p| ≤ CE * |p.1| ^ ((b0c n) ^ 2 - 1) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV D)^[j] (fun q => Real.log (Ω q))) p| ≤ CE * |p.1| ^ ((j : ℝ) * ((b0c n) ^ 2 + 1))) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV D)^[j - 1] (partialU D (partialV D (fun q => Real.log (Ω q))))) p| ≤
                CE * |p.1| ^ ((j : ℝ) * ((b0c n) ^ 2 + 1) - 1))) := by
    intro p hp
    obtain ⟨p1,p2,pu1,pu2,pv,puv,rerr,ruerr,rvκ,rv,ru,ruv,o1,o2,ou,lv,luv⟩ := hRows p hp
    have hInv : CE⁻¹ ≤ C⁻¹ := inv_anti₀ hC hCCE
    have lower {x y : ℝ} (hx : 0 ≤ x) (hy : C⁻¹*x ≤ y) : CE⁻¹*x ≤ y :=
      (mul_le_mul_of_nonneg_right hInv hx).trans hy
    have upper {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ C*x) : y ≤ CE*x :=
      hy.trans (mul_le_mul_of_nonneg_right hCCE hx)
    have hrLead : 0 ≤ κ/2*|p.1|^(b0c n^2+2) := by positivity
    have hRel : |partialV D r p-κ/2*|p.1|^(b0c n^2+2)| ≤
        CE*(|p.1|^(b0c n^2+2)*|p.1|^(2-b0alpha n)) := by
      apply rvκ.trans
      rw [abs_of_nonneg hrLead,show C*((κ/2*|p.1|^(b0c n^2+2))*|p.1|^(2-b0alpha n)) =
        (C*(κ/2))*(|p.1|^(b0c n^2+2)*|p.1|^(2-b0alpha n)) by ring]
      exact mul_le_mul_of_nonneg_right hKCE (by positivity)
    refine ⟨lower (abs_nonneg _) p1,upper (abs_nonneg _) p2,lower (by positivity) pu1,
      upper (by positivity) pu2,fun j hj hj' => upper (by positivity) (pv j hj hj'),
      fun j hj hj' => upper (by positivity) (puv j hj hj'),?_,upper (by positivity) ruerr,
      hRel,fun i hi => upper (by positivity) (rv i hi),ru.trans hCCE,
      fun i hi hi' => upper (by positivity) (ruv i hi hi'),lower (by positivity) o1,
      upper (by positivity) o2,upper (by positivity) ou,
      fun j hj hj' => upper (by positivity) (lv j hj hj'),
      fun j hj hj' => upper (by positivity) (luv j hj hj')⟩
    simpa only [neg_div,sub_neg_eq_add] using upper (by positivity) rerr
  have hIn51 := And.intro hsD (And.intro (show ∀ u ∈ Ico uIn 0,
    Ω (u,0) = Ω (u,0) ∧ r (u,0) = r (u,0) ∧ φ (u,0) = φ (u,0)
    from fun _ _ => ⟨rfl,rfl,rfl⟩) hRows')
  have hVariation := MgEndA.mgAppMass_gammaPhysicalRelative_of_inputs
    hsol hIn51 hn hκ hCE hsmall hV0
  have hU1 : |uIn| ≤ 1 := (hsmall.trans (min_le_left _ _)).trans (by norm_num)
  have hΓ : ∀ u ∈ Ico uIn 0, 0 < MgEndA.physicalGamma (b0P n uIn V0) Ω r (u,0) := by
    intro u hu
    have hpD : (u,0) ∈ D := ⟨hu,⟨le_rfl,hV0.le⟩⟩
    have hp := hDP hpD
    exact div_pos (hsol.1.2.2.2.2.2.1 _ hp) (hpos _ hp)
  obtain ⟨CG,_,e0,e1,hGamma⟩ :=
    mgApp_gammaExterior_of_trace_and_variation hn hΛ huIn hU1 hV0 hB (by positivity)
      (MgEndA.physicalGamma (b0P n uIn V0) Ω r) hΓ htrace hVariation
  obtain ⟨εMG,hεMG,hgreat,hmass⟩ := MgEndA.mgApp_source_of_inputs hn hΛ huIn hV0 hsol
    hExt e0 e1 hIn51 hGamma SealMG.massGap_finiteCone_proof
  refine ⟨εMG,hεMG,?_⟩
  intro ε hε
  obtain ⟨_,hd,hm,_,hmax⟩ := hmass ε hε
  have hue := uEps_neg hε.1
  have hUe : |uEps ε| < |uIn| := (hgreat.1.2 ε hε).1
  rw [abs_of_neg hue,abs_of_neg huIn] at hUe
  have huε : uEps ε ∈ Ico uIn 0 := ⟨by linarith only [hUe],hue⟩
  have hg : 0 < dataGamma (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε)
      (forwardRadius r V0 ε) := mul_pos (by norm_num) (dataOmega2_pos _ _ _)
  exact ⟨huε,hd,hm,sub_lt_self _ (div_pos (by norm_num) hg),hmax⟩

end CriticalCollapse.BnChainE
