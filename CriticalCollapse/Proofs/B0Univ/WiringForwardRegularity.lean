module

public import CriticalCollapse.Proofs.B0Univ.Background
public import CriticalCollapse.Proofs.B0Univ.WiringForward
public import CriticalCollapse.Proofs.BnChainB.FiniteCone
public import CriticalCollapse.Proofs.C3Fwd.ExactC3
public import CriticalCollapse.Proofs.C3Fwd.ForwardBackgroundComplete
public import CriticalCollapse.Proofs.RiiOwnerB.BootstrapClosure

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0Univ

open Set B0 B0x287 Elem CextO C3Fwd MeasureTheory
open scoped ENNReal

/-- H4-AREA exterior trace (H4-CHECK L.227–246). A larger coefficient
expresses the absolute IN51 radius error in the relative form. -/
private theorem h4Area_exterior_of_absolute_in51
    {n : ℕ} (hn : 4 ≤ n) {Λ kappa CE uIn V0 : ℝ}
    (hkappa : 0 < kappa) (hCE : 0 < CE) (huIn : uIn < 0) (hV0 : 0 < V0)
    {O r phi Ominus rminus phiminus : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ (b0P n uIn V0) O r phi)
    (hPos : ∀ p ∈ regionExt uIn V0, r (p.1,0) ≤ r p ∧ |p.1|/2 ≤ r (p.1,0))
    (hIn51 :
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
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1))) :
    ∀ u ∈ Ico uIn 0, ContDiffOn ℝ 4 (fun V => phi (u,V)) (Icc 0 V0) := by
  let C := max CE (CE / (kappa/2))
  exact h4Area_exteriorFourth_for_source_rows hn huIn hV0 hSol hPos
    (C := C) (κ := kappa) (by
      intro p hp
      obtain ⟨p1,p2,pu1,pu2,pv,puv,rerr,ruerr,rvκ,rv,ru,ruv,o1,o2,ou,lv,luv⟩ :=
        hIn51.2.2.2.2 p hp
      have hLE : CE ≤ C := le_max_left _ _
      have lower {a b : ℝ} (ha : 0 ≤ a) (hab : CE⁻¹*a ≤ b) : C⁻¹*a ≤ b :=
        (mul_le_mul_of_nonneg_right (inv_anti₀ hCE hLE) ha).trans hab
      have upper {a b : ℝ} (ha : 0 ≤ a) (hab : b ≤ CE*a) : b ≤ C*a :=
        hab.trans (mul_le_mul_of_nonneg_right hLE ha)
      have hK : 0 < kappa/2 := half_pos hkappa
      have hAbs : 0 ≤ kappa/2*|p.1|^(b0c n^2+2) := by positivity
      refine ⟨lower (abs_nonneg _) p1,upper (abs_nonneg _) p2,lower (by positivity) pu1,
        upper (by positivity) pu2,fun j hj hj' => upper (by positivity) (pv j hj hj'),
        fun j hj hj' => upper (by positivity) (puv j hj hj'),upper (by positivity) rerr,
        upper (by positivity) ruerr,?_,fun i hi => upper (by positivity) (rv i hi),ru.trans hLE,
        fun i hi hi' => upper (by positivity) (ruv i hi hi'),lower (by positivity) o1,
        upper (by positivity) o2,upper (by positivity) ou,
        fun j hj hj' => upper (by positivity) (lv j hj hj'),
        fun j hj hj' => upper (by positivity) (luv j hj hj')⟩
      rw [abs_of_nonneg hAbs]
      calc
        _ ≤ CE * |p.1|^(b0c n^2+2) * |p.1|^(2-b0alpha n) := rvκ
        _ = (CE / (kappa/2)) * (kappa/2*|p.1|^(b0c n^2+2)*|p.1|^(2-b0alpha n)) := by
          field_simp [hK.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- H4-RII (H4-CHECK L.173–194). Centre-data uniqueness identifies the
Region II source integral on the supplied background. -/
private theorem h4Area_regionIIIntegral_on_any_background
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar E : ℝ, 0 < U ∧ 0 < Vstar ∧ 0 < E ∧
    ∀ {uIn V0 : ℝ}, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∀ {O r phi : ℝ × ℝ → ℝ},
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
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2),
    let D := toUV n '' B0.regionII n Λ uIn
    let curve := fun V => uCurve (b0c n) Λ (-|V|^(2*n))
    ∀ p ∈ D,
      (∫ t in p.1..curve p.2,
        |((partialV D)^[3] (fun q => partialV D r q*partialU D phi q/
          (2*Real.sqrt (r q)))) (t,p.2)|) ≤
        E*(((Upg277.h4RiiMonomials n).map
          (fun m => if 0 < m.1+1 then |p.1|^(m.1+1) else 1)).sum+|p.2|^(Upg277.h4RiiBeta n)) := by
  obtain ⟨UB,VB,_,_,CI,hUB,hVB,_,_,hCI,hBackground⟩ := B0ChainC.b0Bg_source n hn Λ hΛ
  obtain ⟨_,_,UU,hUU,_,_,hUnique⟩ := RiiOwnerB.bootstrapClosureII n hn Λ hΛ
  obtain ⟨UI,E,hUI,hE,hIntegral⟩ := h4Area_regionIIIntegral_for_source_rows n hn Λ hΛ CI hCI
  obtain ⟨_,_,hJet⟩ := h4Area_matchingCurveJet n hn Λ hΛ
  let hc := (b0Par_c_sq_mem n hn).2 (b0Par_c_sq_mem n hn).1
  let UF := R1fu287.r1fU_UF Λ hΛ (b0c n) hc.1 hc.2
  have hUF : 0 < UF := (R1fu287.r1fU Λ hΛ (b0c n) hc.1 hc.2).2.2.2.2.1
  let Ushape := b0K n Λ ^ (-(1 / (b0c n ^ 2 + 1)))
  have hUshape : 0 < Ushape := Real.rpow_pos_of_pos (b0K_pos n hΛ) _
  refine ⟨min UB (min UU (min UI (min UF (Ushape/2)))), VB, E,
    lt_min hUB (lt_min hUU (lt_min hUI (lt_min hUF (half_pos hUshape)))), hVB, hE, ?_⟩
  intro uIn V0 hSize huIn hV0 hV O r phi hSol
  have hUB' : |uIn| ≤ UB := hSize.trans (by simp)
  have hUU' : |uIn| ≤ UU := hSize.trans (by simp)
  have hUI' : |uIn| ≤ UI := hSize.trans (by simp)
  have hUF' : |uIn| ≤ UF := hSize.trans (by simp)
  have hShape' : |uIn| ≤ Ushape/2 := hSize.trans (by simp)
  have hP1 := (b0Par_P1 n hn hΛ huIn).2 (hShape'.trans_lt (by linarith only [hUshape]))
  have hCutU : uIn ∈ Ico (-UU) 0 := by
    rw [abs_of_neg huIn] at hUU'
    exact ⟨by linarith,huIn⟩
  have hCutF : uIn ∈ Ico (-UF) 0 := by
    rw [abs_of_neg huIn] at hUF'
    exact ⟨by linarith,huIn⟩
  obtain ⟨Oref,rref,phiref,hRef,_,_,_,_,hEst⟩ := hBackground uIn V0 hUB' huIn hV0 hV
  obtain ⟨_,_Oa,_ra,_pa,_,_,_,_,_,_,_,hUnic,_⟩ := hUnique (b0c n) (b0c_sq_eq n hn) uIn hCutU
  obtain ⟨hNative,hCentre⟩ :=
    NonColl.nonCollapsingDataDefinition_smoothPaperBackground hn hΛ huIn hV0 hSol
  obtain ⟨hNativeRef,hCentreRef⟩ :=
    NonColl.nonCollapsingDataDefinition_smoothPaperBackground hn hΛ huIn hV0 hRef
  have hHere := hUnic _ _ _ (hNative 2 le_rfl) hCentre
  have hThere := hUnic _ _ _ (hNativeRef 2 le_rfl) hCentreRef
  let D := toUV n '' B0.regionII n Λ uIn
  have hEqual (p : ℝ × ℝ) (hp : p ∈ D) :
      O p = Oref p ∧ r p = rref p ∧ phi p = phiref p := by
    obtain ⟨q,hq,rfl⟩ := hp
    have hMem : q ∈ b0D uIn := by
      rw [← regionI_union_regionII hΛ hP1]
      exact Or.inr hq
    have hL := (hHere.1 hMem).symm.trans (hThere.1 hMem)
    let J := 2*(n:ℝ)*|b0Vchart n q.2|^(2*(n:ℝ)-1)
    have hJ : 0 < J := (MgEndA.centreChartJacobian hn hMem.2.2).1
    change O (toUV n q) / J = Oref (toUV n q) / J at hL
    exact ⟨(div_left_inj' hJ.ne').mp hL,
      (hHere.2.1 hMem).symm.trans (hThere.2.1 hMem),
      (hHere.2.2 hMem).symm.trans (hThere.2.2 hMem)⟩
  obtain ⟨hSol5Ref,hPosRef,_⟩ := hJet uIn hCutF V0 hV0 Oref rref phiref hRef
  have hSol4Ref := Trans.isDoubleNullSolution_of_le hSol5Ref (by norm_num : 2 ≤ 4) (by norm_num)
  have hRefInt := hIntegral uIn hUI' huIn Oref rref phiref hSol4Ref hPosRef hEst.2.2.1.1
    (fun q hq => ⟨(hEst.2.2.1.2.1 q hq).1,(hEst.2.2.1.2.1 q hq).2.1⟩)
  have hIntEq : EqOn
      ((partialV D)^[3] (fun q => partialV D r q*partialU D phi q/(2*Real.sqrt (r q))))
      ((partialV D)^[3] (fun q => partialV D rref q*partialU D phiref q/(2*Real.sqrt (rref q)))) D := by
    apply Calc.iterate_partialV_congr
    intro q hq
    have hr : EqOn r rref D := fun z hz => (hEqual z hz).2.1
    have hp : EqOn phi phiref D := fun z hz => (hEqual z hz).2.2
    dsimp only
    rw [Calc.partialV_congr hr hq,Calc.partialU_congr hp hq,hr hq]
  dsimp only
  intro p hp
  have hD : D = regionIIV n (b0c n) Λ uIn := (B0ChainA.hyp51_frozen_chart hn Λ uIn).1
  have hRay := RiiOwnerB.regionIIV_horizontal hn (b0c_sq_eq n hn) hΛ
    (hD ▸ (show p ∈ D from hp))
  have hMaps : p.1 ≤ uCurve (b0c n) Λ (-|p.2|^(2*n)) ∧
      ∀ t ∈ Icc p.1 (uCurve (b0c n) Λ (-|p.2|^(2*n))), (t,p.2) ∈ D := by
    simpa only [hD] using hRay
  refine le_trans (le_of_eq ?_) (hRefInt p hp)
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hMaps.1] at hx
  exact congrArg abs (hIntEq (hMaps.2 x hx))

/-- H4-AREA Region II trace (H4-CHECK L.165–204). The prescribed centre
data identify the reference Region II integrand on the supplied carrier. -/
private theorem h4Area_regionII_on_any_background
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ {uIn V0 : ℝ}, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∀ {O r phi : ℝ × ℝ → ℝ},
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
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2),
    (∀ u ∈ Ico uIn 0, 0 < r (u,0)) →
    (∀ u ∈ Ico uIn 0, u < b0vC n Λ u) ∧
    ∀ u ∈ Ico uIn 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ V ∈ Ico (b0VC n Λ u) 0,
      |iteratedDerivWithin 4 (fun W => phi (u,W)) (Icc (b0VC n Λ u) 0) V| ≤
        C*(1+|V|^(forwardHolderExponent n-1)) := by
  obtain ⟨UI,Vstar,E,hUI,hVstar,hE,hIntegral⟩ := h4Area_regionIIIntegral_on_any_background n hn Λ hΛ
  obtain ⟨A,hA,hJet⟩ := h4Area_matchingCurveJet n hn Λ hΛ
  let hc := (b0Par_c_sq_mem n hn).2 (b0Par_c_sq_mem n hn).1
  let UF := R1fu287.r1fU_UF Λ hΛ (b0c n) hc.1 hc.2
  have hUF : 0 < UF := (R1fu287.r1fU Λ hΛ (b0c n) hc.1 hc.2).2.2.2.2.1
  let Ushape := b0K n Λ ^ (-(1 / (b0c n ^ 2 + 1)))
  have hUshape : 0 < Ushape := Real.rpow_pos_of_pos (b0K_pos n hΛ) _
  refine ⟨min UI (min UF (min 1 (Ushape/2))), Vstar,
    lt_min hUI (lt_min hUF (lt_min zero_lt_one (half_pos hUshape))), hVstar, ?_⟩
  intro uIn V0 hSize huIn hV0 hV O r phi hSol hr0
  have hUI' : |uIn| ≤ UI := hSize.trans (by simp)
  have hUF' : |uIn| ≤ UF := hSize.trans (by simp)
  have hOne : |uIn| ≤ 1 := hSize.trans (by simp)
  have hShape' : |uIn| ≤ Ushape/2 := hSize.trans (by simp)
  have hP1 := (b0Par_P1 n hn hΛ huIn).2 (hShape'.trans_lt (by linarith only [hUshape]))
  have hCutF : uIn ∈ Ico (-UF) 0 := by
    rw [abs_of_neg huIn] at hUF'
    exact ⟨by linarith,huIn⟩
  obtain ⟨hSol5,hDpos,hInit⟩ := hJet uIn hCutF V0 hV0 O r phi hSol
  refine ⟨hP1,?_⟩
  intro u hu
  have hn1 : 1 ≤ n := by omega
  have huU : |u| ≤ 1 := by
    rw [abs_of_neg huIn] at hOne
    rw [abs_of_neg hu.2]
    linarith only [hu.1,hOne]
  have hUFu : -UF ≤ u := hCutF.1.trans hu.1
  exact h4Area_regionIIFourth_on_cone hn hΛ hV0 hu huU (hP1 u hu)
    hUF hUFu hA.le hE.le hSol.1 hSol5 hDpos (hr0 u hu) hInit (by
      dsimp only
      intro V hCut
      exact hIntegral hUI' huIn hV0 hV hSol (u,V)
        ((reg41_region_iff hn1 hΛ).2 ⟨hu.1,hu.2,hCut.1,hCut.2⟩))

/-- The C3 forward upgrade on a supplied B0 solution. Native
centre-data uniqueness transfers the Region II source integral to that
solution, and the full IN51 rows supply its exterior trace regularity. -/
theorem c3Fwd_on_any_background_of_maximalC2
    (n : ℕ) (hn : 4 ≤ n) (Λ kappa CE : ℝ) (hΛ : Λ < 0)
    (hkappa : 0 < kappa) (hCE : 0 < CE) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ {uIn V0 : ℝ}, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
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
    ∀ e > 0, uEps e ∈ Ico uIn 0 →
    let R := forwardRadius r V0 e
    let d := forwardDatum n r phi V0 e
    (∃ ΩF rF φF : ℝ × ℝ → ℝ,
      IsMaximalDevelopment 2 Λ R d (domainOfDependence R) ΩF rF φF) ∧
    (∀ (D : Set (ℝ × ℝ)) (ΩF rF φF : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 2 Λ R d D ΩF rF φF → D = domainOfDependence R) →
    ∀ (D : Set (ℝ × ℝ)) (ΩF rF φF : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 2 Λ R d D ΩF rF φF →
        ContDiffOn ℝ 3 ΩF (domainOfDependence R) ∧
        ContDiffOn ℝ 4 rF (domainOfDependence R) ∧
        ContDiffOn ℝ 3 φF (domainOfDependence R) := by
  obtain ⟨UL,Vstar,hUL,hVstar,hSource⟩ := h4Area_regionII_on_any_background n hn Λ hΛ
  let UE := min (1/2) ((kappa/(4*CE))^(1/(2-b0alpha n)))
  have hUE : 0 < UE := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨min UL UE,Vstar,lt_min hUL hUE,hVstar,?_⟩
  intro uIn V0 huInSize huIn hV0 hV O r phi Ominus rminus phiminus hSol hIn51
  have hExt := B0ChainB.b0Extpos_of_inputs hn kappa CE hkappa hCE (huInSize.trans (min_le_right _ _)) hIn51
  have hRpos := b0Rpos_on_any_background hn hΛ hV0 hSol hExt ⟨le_rfl,huIn⟩
  have hr0 (u : ℝ) (hu : u ∈ Ico uIn 0) : 0 < r (u,0) := by
    have h := hRpos.2 (u,0) ⟨hu.1,hu.2,le_rfl,hV0.le⟩
    exact h.2.2.trans_le h.2.1
  have hPos : ∀ p ∈ regionExt uIn V0, r (p.1,0) ≤ r p ∧ |p.1|/2 ≤ r (p.1,0) :=
    fun p hp => ⟨(hRpos.2 p hp).1,(hRpos.2 p hp).2.1⟩
  have hRight := h4Area_exterior_of_absolute_in51 hn hkappa hCE huIn hV0 hSol.1 hPos hIn51
  obtain ⟨hP1,hLeft⟩ := hSource (huInSize.trans (min_le_left _ _)) huIn hV0 hV hSol hr0
  intro e he hu R d hMax Dmax ΩF rF φF hF
  let u := uEps e
  have hR : 0 < forwardRadius r V0 e :=
    (hr0 u hu).trans_le (hRpos.2 (u,V0) ⟨hu.1,hu.2,hV0.le,le_rfl⟩).1
  have hData := h4Area_transfer_on_source_cone hn hΛ huIn hV0 he hu (hP1 u hu)
    hSol hExt (hLeft u hu) (hRight u hu)
  have hD1 := c3D1_transport_classes hR hData.2.2.1.1 hData.2.2.1.2
    hData.1.1 hData.2.2.2.2.2 hData.2.2.2.2.1
  exact c3Fwd_routeAnchor_of_exact_inputs hn hΛ hF hD1 hMax

end CriticalCollapse.B0Univ
